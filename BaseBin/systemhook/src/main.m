#include "common/common.h"
#include "roothider.h"

#import <Foundation/Foundation.h>

#include <mach-o/dyld.h>
#include <mach-o/dyld_images.h>
#include <mach-o/getsect.h>
#include <dlfcn.h>
#include <sys/stat.h>
#include <paths.h>
#include <util.h>
#include <ptrauth.h>
#include <libjailbreak/jbclient_xpc.h>
#include <libjailbreak/codesign.h>
#include <libjailbreak/jbroot.h>
#include <libjailbreak/hookd.h>
#include "../dyldhook/src/dyld_jbinfo.h"
#include "common/hookd_external.h"
#include <choma/CSBlob.h>
#include "litehook.h"
#include "sandbox.h"
#include "common/private.h"
#include "common/inline.h"

#include <unistd.h>

#import <objc/runtime.h>
#import <UIKit/UIKit.h>

#import <sys/utsname.h>
#import <sys/sysctl.h>

#import "dobby.h"

#import <sys/fcntl.h>

#import <stdio.h>

#include<pthread.h>

#import <mach/mach.h>
#include <sys/mman.h>

#import <mach/vm_region.h>
#import <unistd.h>

#include <mach-o/dyld.h>
#include <mach-o/loader.h>

#include <objc/message.h>
#include <UIKit/UIKit.h>
#include <dispatch/dispatch.h>

#include <string.h>
#include <mach/thread_act.h>
//#include <mach/mach_vm.h>
#include <mach/exception.h>
#include <mach/task.h>
#include <sys/sysctl.h>
#include <sys/ucontext.h>

#include <mach/thread_status.h>
#include <mach/arm/thread_status.h>

#include <mach/thread_status.h>

#include <dispatch/dispatch.h>

#include <mach-o/dyld.h>
#include <dlfcn.h>
#include <libproc.h>

#include <xpc/xpc.h>


bool gFullyDebugged = false;
static void *gLibSandboxHandle;
char *JB_BootUUID = NULL;
char *JB_RootPath = NULL;
char *get_jbroot(void) { return JB_RootPath; }

static char gExecutablePath[PATH_MAX];
static int load_executable_path(void)
{
	char executablePath[PATH_MAX];
	uint32_t bufsize = PATH_MAX;
	if (_NSGetExecutablePath(executablePath, &bufsize) == 0) {
		if (realpath(executablePath, gExecutablePath) != NULL) return 0;
	}
	return -1;
}

static char *JB_SandboxExtensions = NULL;

void consume_tokenized_sandbox_extensions(char *sandboxExtensions)
{
	if (sandboxExtensions[0] == '\0') return;

	char *it = sandboxExtensions;
	char *last = sandboxExtensions;
	while (*(++it) != '\0') {
		if (*it == '|') {
			*it = '\0';
			sandbox_extension_consume(last);
			last = &it[1];
			*it = '|';
		}
	}
	sandbox_extension_consume(last);
}

void *(*sandbox_apply_orig)(void *) = NULL;
void *sandbox_apply_hook(void *a1)
{
	void *r = sandbox_apply_orig(a1);
	consume_tokenized_sandbox_extensions(JB_SandboxExtensions);
	return r;
}

int dyld_hook_routine(void **dyld, int idx, void *hook, void **orig, uint16_t pacSalt)
{
	if (!dyld) return -1;

	uint64_t dyldPacDiversifier = ((uint64_t)dyld & ~(0xFFFFull << 48)) | (0x63FAull << 48);
	void **dyldFuncPtrs = ptrauth_auth_data(*dyld, ptrauth_key_process_independent_data, dyldPacDiversifier);
	if (!dyldFuncPtrs) return -1;

	if (vm_protect(mach_task_self_, (mach_vm_address_t)&dyldFuncPtrs[idx], sizeof(void *), false, VM_PROT_READ | VM_PROT_WRITE) == 0) {
		uint64_t location = (uint64_t)&dyldFuncPtrs[idx];
		uint64_t pacDiversifier = (location & ~(0xFFFFull << 48)) | ((uint64_t)pacSalt << 48);

		*orig = ptrauth_auth_and_resign(dyldFuncPtrs[idx], ptrauth_key_process_independent_code, pacDiversifier, ptrauth_key_function_pointer, 0);
		dyldFuncPtrs[idx] = ptrauth_auth_and_resign(hook, ptrauth_key_function_pointer, 0, ptrauth_key_process_independent_code, pacDiversifier);
		vm_protect(mach_task_self_, (mach_vm_address_t)&dyldFuncPtrs[idx], sizeof(void *), false, VM_PROT_READ);
		return 0;
	}

	return -1;
}

// dlsym calls use __builtin_return_address(0) to determine what library called it
// Since we hook them, if we just call the original function on our own, the return address will always point to systemhook
// Therefore we must ensure the call to the original function is a tail call, which ensures that the stack and lr are restored and the compiler turns the call into a direct branch
// This is done via __attribute__((musttail)), this way __builtin_return_address(0) will point to the original calling library instead of systemhook

void *(*dyld_dlsym_orig)(void *dyld, void *handle, const char *name);
void *dyld_dlsym_hook(void *dyld, void *handle, const char *name)
{
	if (handle == gLibSandboxHandle && !strcmp(name, "sandbox_apply")) {
		// We abuse the fact that libsystem_sandbox will call dlsym to get the sandbox_apply pointer here
		// Because we can just return a different pointer, we avoid doing instruction replacements
		return sandbox_apply_hook;
	}
	__attribute__((musttail)) return dyld_dlsym_orig(dyld, handle, name);
}

int ptrace_hook(int request, pid_t pid, caddr_t addr, int data)
{
	int r = ptrace_inline(request, pid, addr, data);

	// ptrace works on any process when the caller is unsandboxed,
	// but when the victim process does not have the get-task-allow entitlement,
	// it will fail to set the debug flags, therefore we patch ptrace to manually apply them
	// processes that have tweak injection enabled will have their debug flags already set
	// this is only relevant for ones that don't, e.g. if you disable tweak injection on an app via choicy
	// but still want to be able to attach a debugger to them
	if (r == 0 && (request == PT_ATTACHEXC || request == PT_ATTACH)) {
		jbclient_platform_set_process_debugged(pid, true);
		jbclient_platform_set_process_debugged(getpid(), true);
	}

	return r;
}

#ifndef __arm64e__

// The NECP subsystem is the only thing in the kernel that ever checks CS_VALID on userspace processes (Only on iOS >=16)
// In order to not break system functionality, we need to readd CS_VALID before any of these are invoked

int necp_match_policy_hook(uint8_t *parameters, size_t parameters_size, void *returned_result)
{
	jbclient_cs_revalidate();
	return syscall(SYS_necp_match_policy, parameters, parameters_size, returned_result);
}

int necp_open_hook(int flags)
{
	jbclient_cs_revalidate();
	return syscall(SYS_necp_open, flags);
}

int necp_client_action_hook(int necp_fd, uint32_t action, uuid_t client_id, size_t client_id_len, uint8_t *buffer, size_t buffer_size)
{
	jbclient_cs_revalidate();
	return syscall(SYS_necp_client_action, necp_fd, action, client_id, client_id_len, buffer, buffer_size);
}

int necp_session_open_hook(int flags)
{
	jbclient_cs_revalidate();
	return syscall(SYS_necp_session_open, flags);
}

int necp_session_action_hook(int necp_fd, uint32_t action, uint8_t *in_buffer, size_t in_buffer_length, uint8_t *out_buffer, size_t out_buffer_length)
{
	jbclient_cs_revalidate();
	return syscall(SYS_necp_session_action, necp_fd, action, in_buffer, in_buffer_length, out_buffer, out_buffer_length);
}

// For the userland, there are multiple processes that will check CS_VALID for one reason or another
// As we inject system wide (or at least almost system wide), we can just patch the source of the info though - csops itself
// Additionally we also remove CS_DEBUGGED while we're at it, as on arm64e this also is not set and everything is fine
// That way we have unified behaviour between both arm64 and arm64e

int csops_hook(pid_t pid, unsigned int ops, void *useraddr, size_t usersize)
{
	int rv = syscall(SYS_csops, pid, ops, useraddr, usersize);
	if (rv != 0) return rv;
	if (ops == CS_OPS_STATUS) {
		if (useraddr && usersize == sizeof(uint32_t)) {
			uint32_t* csflag = (uint32_t *)useraddr;
			*csflag |= CS_VALID;
			*csflag &= ~CS_DEBUGGED;
			if (pid == getpid() && gFullyDebugged) {
				*csflag |= CS_DEBUGGED;
			}
		}
	}
	return rv;
}

int csops_audittoken_hook(pid_t pid, unsigned int ops, void *useraddr, size_t usersize, audit_token_t *token)
{
	int rv = syscall(SYS_csops_audittoken, pid, ops, useraddr, usersize, token);
	if (rv != 0) return rv;
	if (ops == CS_OPS_STATUS) {
		if (useraddr && usersize == sizeof(uint32_t)) {
			uint32_t* csflag = (uint32_t *)useraddr;
			*csflag |= CS_VALID;
			*csflag &= ~CS_DEBUGGED;
			if (pid == getpid() && gFullyDebugged) {
				*csflag |= CS_DEBUGGED;
			}
		}
	}
	return rv;
}

#endif

bool should_enable_tweaks(void)
{
	if (access(JBROOT_PATH("/basebin/.safe_mode"), F_OK) == 0) {
		return false;
	}

	char *tweaksDisabledEnv = getenv("DISABLE_TWEAKS");
	if (tweaksDisabledEnv) {
		if (!strcmp(tweaksDisabledEnv, "1")) {
			return false;
		}
	}

	if (jbclient_dopamine_is_jailbroken(NULL)) {
		// Probe whether we are the Dopamine app
		// Only the Dopamine app is allowed to contact this domain
		// In this case we want to disable tweak injection to prevent jailbreak detections etc messing with the app functionality
		return false;
	}

/******************* roothide specific ***************/
const char *safeModeValue = getenv("_SafeMode");
if (safeModeValue) {
	if (!strcmp(safeModeValue, "1")) {
		return false;
	}
}
const char *msSafeModeValue = getenv("_MSSafeMode");
if (msSafeModeValue) {
	if (!strcmp(msSafeModeValue, "1")) {
		return false;
	}
}
/******************* roothide specific *************/


	const char *tweaksDisabledPathSuffixes[] = {
		// System binaries
		"/usr/libexec/xpcproxy",
	};
	for (size_t i = 0; i < sizeof(tweaksDisabledPathSuffixes) / sizeof(const char*); i++) {
		if (string_has_suffix(gExecutablePath, tweaksDisabledPathSuffixes[i])) return false;
	}

	if (__builtin_available(iOS 16.0, *)) {
		// These seem to be problematic on iOS 16+ (dyld gets stuck in a weird way when opening TweakLoader)
		const char *iOS16TweaksDisabledPaths[] = {
			"/usr/libexec/logd",
			"/usr/libexec/logd_helper", // logd->logd_helper->tweakloader->CFBundleGetMainBundle->logd deadlock, observed on iOS16, unkown on ios15
			"/usr/sbin/notifyd",
			"/usr/libexec/usermanagerd",
		};
		for (size_t i = 0; i < sizeof(iOS16TweaksDisabledPaths) / sizeof(const char*); i++) {
			if (!strcmp(gExecutablePath, iOS16TweaksDisabledPaths[i])) return false;
		}
	}

	return true;
}

int __posix_spawn_hook(pid_t *restrict pid, const char *restrict path, struct _posix_spawn_args_desc *desc, char *const argv[restrict], char * const envp[restrict])
{
	return roothide_systemhook___posix_spawn_prehook(pid, path, desc, argv, envp, (void *)roothide_systemhook___posix_spawn_posthook, jbclient_trust_file_by_path, jbclient_platform_set_process_debugged, jbclient_jbsettings_get_double("jetsamMultiplier"));
}

int __posix_spawn_hook_with_filter(pid_t *restrict pid, const char *restrict path, char *const argv[restrict], char * const envp[restrict], struct _posix_spawn_args_desc *desc, int *ret)
{
	*ret = roothide_systemhook___posix_spawn_prehook(pid, path, desc, argv, envp, (void *)roothide_systemhook___posix_spawn_posthook, jbclient_trust_file_by_path, jbclient_platform_set_process_debugged, jbclient_jbsettings_get_double("jetsamMultiplier"));
	return 1;
}

int __execve_hook(const char *path, char *const argv[], char *const envp[])
{
	return roothide_systemhook___execve_prehook(path, argv, envp, (void *)roothide_systemhook___execve_posthook, jbclient_trust_file_by_path);
}

xpc_object_t copy_entitlements_xpc(void)
{
	pid_t pid = getpid();
	CS_GenericBlob hdr = {0};

	// Get size (will fail with ERANGE)
	if (csops(pid, CS_OPS_ENTITLEMENTS_BLOB, &hdr, sizeof(hdr)) != 0) {
		if (errno != ERANGE) {
			return NULL;
		}
	}

hdr.length = ntohl(hdr.length);

	if (hdr.length <= sizeof(hdr)) {
		// No entitlements
		return NULL;
	}

	// Get blob
	void *buf = malloc(hdr.length);
	if (!buf)
		return NULL;

	if (csops(pid, CS_OPS_ENTITLEMENTS_BLOB, buf, hdr.length) != 0) {
		free(buf);
		return NULL;
	}

	// Skip cs_blob header
	const void *plist = (const uint8_t *)buf + sizeof(CS_GenericBlob);
	size_t plist_size = hdr.length - sizeof(CS_GenericBlob);

	// Convert to XPC dictionary
	xpc_object_t obj = xpc_create_from_plist(plist, plist_size);

	free(buf);

	if (!obj || xpc_get_type(obj) != XPC_TYPE_DICTIONARY) {
		if (obj) xpc_release(obj);
		return NULL;
	}

	return obj;
}

bool process_requires_hookd(void)
{
	xpc_object_t entitlementsXdict = copy_entitlements_xpc();
	if (!entitlementsXdict) return true;

	bool requiresHookd = xpc_dictionary_get_bool(entitlementsXdict, "com.apple.private.cs.debugger") != true;
	xpc_release(entitlementsXdict);
	return requiresHookd;
}

const struct mach_header_64 *get_dyld_mach_header(void)
{
	static const struct mach_header_64 *dyldMachHeader = NULL;
	static dispatch_once_t onceToken;
	dispatch_once (&onceToken, ^{
		task_dyld_info_data_t dyldInfo;
		uint32_t count = TASK_DYLD_INFO_COUNT;
		kern_return_t kr = task_info(mach_task_self_, TASK_DYLD_INFO, (task_info_t)&dyldInfo, &count);
		if (kr == KERN_SUCCESS) {
			struct dyld_all_image_infos *infos = (struct dyld_all_image_infos *)dyldInfo.all_image_info_addr;
			dyldMachHeader = (const struct mach_header_64 *)infos->dyldImageLoadAddress;
		}
	});
	return dyldMachHeader;
}

int parse_dyldhook_jbinfo(char **jbRootPathOut, char **bootUUIDOut, char **sandboxExtensionsOut, bool *fullyDebuggedOut)
{
	// Get dyld header
	const struct mach_header_64 *dyldHeader = get_dyld_mach_header();
	if (!dyldHeader) return -1;

	// Check if dyld LC_UUID contains dopamine magic
	uuid_t dyldUUID;
	if (!_dyld_get_image_uuid((const struct mach_header *)dyldHeader, dyldUUID)) return -2;
	if (!string_has_prefix((char *)dyldUUID, "DOPA")) return -3;

	// If so, get __jbinfo section
	size_t jbInfoSize = 0;
	struct dyld_jbinfo *jbInfo = (struct dyld_jbinfo *)getsectiondata(dyldHeader, "__DATA", "__jbinfo", &jbInfoSize);
	if (!jbInfo) return -4;

	// Check if dyld already performed check-in
	if (jbInfo->state != DYLD_STATE_CHECKED_IN) return -5;

	// If so, parse jbinfo
	if (jbRootPathOut)        *jbRootPathOut        = jbInfo->jbRootPath;
	if (bootUUIDOut)          *bootUUIDOut          = jbInfo->bootUUID;
	if (sandboxExtensionsOut) *sandboxExtensionsOut = jbInfo->sandboxExtensions;
	if (fullyDebuggedOut)     *fullyDebuggedOut     = jbInfo->fullyDebugged;

	return 0;
}

// ---------- 黑名单路径 ----------
static NSArray *jailbreakPaths = nil;

// ---------- 保存原始函数指针 ----------
// 对于 C 函数，通过 dlsym 获取原始地址（假设未被 litehook 修改符号表）
static int (*orig_access)(const char *, int);
static int (*orig_stat)(const char *, struct stat *);
static int (*orig_lstat)(const char *, struct stat *);
static int (*orig_open)(const char *, int, ...);
static FILE *(*orig_fopen)(const char *, const char *);
static pid_t (*orig_fork)(void);
// 保存原始函数指针
static int (*orig_fstat)(int fd, struct stat *buf);


static char *(*orig_getenv)(const char *);
static const char *(*orig_dyld_get_image_name)(uint32_t);
static void *(*orig_dlopen)(const char *, int);
static void *(*orig_dlsym)(void *, const char *);
static uint32_t (*orig_dyld_image_count)(void);
static int (*orig_dladdr)(const void *addr, Dl_info *info);

// ---------- 原始函数指针 ----------
static int (*orig_stat64)(const char *path, struct stat64 *buf);
static int (*orig_mkdir)(const char *path, mode_t mode);
static int (*orig_rmdir)(const char *path);
static int (*orig_rename)(const char *oldpath, const char *newpath);


// ---------- 辅助函数：检查路径是否在黑名单中 ----------
static BOOL isJailbreakPath(const char *path) {
    if (!path) return NO;
    
    if (!jailbreakPaths)
    {
        jailbreakPaths = @[
                    @"/Applications/Cydia.app",
                    @"/Applications/Sileo.app",
                    @"/Applications/Zebra.app",
                    @"/bin/bash",
                    @"/bin/sh",
                    @"/usr/sbin/sshd",
                    @"/usr/libexec/ssh-keysign",
                    @"/etc/apt",
                    @"/etc/ssh/sshd_config",
                    @"/Library/MobileSubstrate/MobileSubstrate.dylib",
                    @"/Library/MobileSubstrate/DynamicLibraries",
                    @"/var/lib/cydia",
                    @"/var/cache/apt",
                    @"/var/tmp/cydia.log",
                    @"/private/var/lib/apt",
                    @"/private/var/stash",
                    @"systemhook",
                    @"roothide",
					@"basebin",
					@"Troll",
					@"sign",
					@"jb",
					@"libjail",
                ];
    }
    
    NSString *nsPath = [NSString stringWithUTF8String:path];
    for (NSString *black in jailbreakPaths) {
        if ([nsPath hasPrefix:black] || [nsPath isEqualToString:black]) {
            return YES;
        }
    }
    return NO;
}

// ---------- 辅助函数：检查路径是否在反作弊文件中 ----------
static BOOL isdocPath(const char *path) {
    if (!path) return NO;
    
    NSString *nsPath = [NSString stringWithUTF8String:path];
    
    if ([nsPath hasPrefix:@"ano"])//|| [nsPath hasPrefix:@"Library"]
    {
        return YES;
    }
   
    return NO;
}


// ---------- 线程黑名单管理（专为 stat 钩子） ----------
#define MAX_STAT_BLACKLISTED_THREADS 200
static pthread_t stat_blacklisted_threads[MAX_STAT_BLACKLISTED_THREADS];
static int stat_blacklist_count = 0;
static pthread_mutex_t stat_blacklist_mutex = PTHREAD_MUTEX_INITIALIZER;



// 检查线程是否已在 stat 黑名单中
static int isStatThreadBlacklisted(pthread_t thread) {
    for (int i = 0; i < stat_blacklist_count; i++) {
        if (pthread_equal(stat_blacklisted_threads[i], thread)) {
            return 1;
        }
    }
    return 0;
}

// 将当前线程加入 stat 黑名单（若未满且未加入）
static void addCurrentStatThreadToBlacklist(void) {
    pthread_t current = pthread_self();
    pthread_mutex_lock(&stat_blacklist_mutex);
    if (stat_blacklist_count < MAX_STAT_BLACKLISTED_THREADS && !isStatThreadBlacklisted(current)) {
        stat_blacklisted_threads[stat_blacklist_count++] = current;
        NSLog(@"小罪ADD: addCurrentStatThreadToBlacklist：线程 %p 已加入 stat/access/lstat 黑名单", (void *)current);
    }
    pthread_mutex_unlock(&stat_blacklist_mutex);
}


bool issjz = false;


// ---------- 1. 文件操作类 ----------
int hooked_access(const char *path, int amode) {

	if (strstr(path, "/DeltaForceClient.app") != NULL) 
	{
        return orig_access(path, amode);
    }

	if (strstr(path, "/smoba.app") != NULL) 
	{
	    return orig_access(path, amode);
	}

	if(
		(strcmp(path,"/private/var/containers/Bundle/Application") == 0 )||
		(strcmp(path,"/Applications") == 0 )||
		(strcmp(path,"/private/var/mobile/Containers/Data/Application") == 0 )||
		(strstr(path, "Containers/Data/Application") != NULL) ||
		(strstr(path, "/PrivateFrameworks/") != NULL) ||
		(strstr(path, "/Frameworks/") != NULL) 
		
	)
	{
		return orig_access(path, amode);
	}

	if(issjz)
	{
		// 检查当前线程是否在黑名单中（刚加入的线程肯定在）
	    pthread_mutex_lock(&stat_blacklist_mutex);
	    int is_blacklisted = isStatThreadBlacklisted(pthread_self());
	    pthread_mutex_unlock(&stat_blacklist_mutex);
	
		if (is_blacklisted) 
		{
			NSLog(@"小罪ADD: hooked_access 命中 is_blacklisted黑名单线程 ! path:%s",path);
			NSLog(@"小罪ADD: [+] Hooked hooked_access called. Stack trace:\n%@", [NSThread callStackSymbols]);
	      
	        errno = ENOENT;
	        return -1;
	    }
	}
	
    if (isJailbreakPath(path)) {

		NSLog(@"小罪ADD: hooked_access called ! 命中isJailbreakPath: path:%s",path);
		NSLog(@"小罪ADD: [+] Hooked hooked_access called. Stack trace:\n%@", [NSThread callStackSymbols]);
		addCurrentStatThreadToBlacklist();
        errno = ENOENT;
        return -1;
    }

	if (isdocPath(path)) {
		NSLog(@"小罪ADD: hooked_access called ! 命中isdocPath: path:%s",path);
		NSLog(@"小罪ADD: [+] Hooked hooked_access called. Stack trace:\n%@", [NSThread callStackSymbols]);
        //return 0;
    }

	
	
    return orig_access(path, amode);
}

// ---------- 钩子函数：stat ----------
int hooked_stat(const char *path, struct stat *buf) {
	int rt =  -1;

	if (strstr(path, "/DeltaForceClient.app") != NULL) 
	{
        return orig_stat(path, buf);
    }

	if (strstr(path, "/smoba.app") != NULL) 
	{
        return orig_stat(path, buf);
    }

	if(
		(strcmp(path,"/private/var/containers/Bundle/Application") == 0 )||
		(strcmp(path,"/Applications") == 0 )||
		(strcmp(path,"/private/var/mobile/Containers/Data/Application") == 0 )||
		(strstr(path, "Containers/Data/Application") != NULL) ||
		(strstr(path, "/PrivateFrameworks/") != NULL) ||
		(strstr(path, "/Frameworks/") != NULL) 
		
	)
	{
		return orig_stat(path, buf);
	}

	if(issjz)
	{
		// 检查当前线程是否在黑名单中（刚加入的线程肯定在）
	    pthread_mutex_lock(&stat_blacklist_mutex);
	    int is_blacklisted = isStatThreadBlacklisted(pthread_self());
	    pthread_mutex_unlock(&stat_blacklist_mutex);
	
		if (is_blacklisted) 
		{
			NSLog(@"小罪ADD: hooked_stat 命中 is_blacklisted黑名单线程 ! path:%s",path);
			NSLog(@"小罪ADD: [+] Hooked hooked_stat called. Stack trace:\n%@", [NSThread callStackSymbols]);
	      
	        errno = ENOENT;
	        return -1;
	    }
	}
    
    
    if (isJailbreakPath(path)) 
	{
		NSLog(@"小罪ADD: hooked_stat 命中 isJailbreakPath ! path:%s",path);
		NSLog(@"小罪ADD: [+] Hooked hooked_stat called. Stack trace:\n%@", [NSThread callStackSymbols]);
        addCurrentStatThreadToBlacklist();
		errno = ENOENT;
        return -1;
    }

	if (isdocPath(path)) 
	{
		NSLog(@"小罪ADD: hooked_stat 命中 isdocPath ! path:%s",path);
		NSLog(@"小罪ADD: [+] Hooked hooked_stat called. Stack trace:\n%@", [NSThread callStackSymbols]);
        //return 0;
    }

	rt = orig_stat(path, buf);
	
    return rt;
}

// ---------- 钩子函数：lstat ----------
int hooked_lstat(const char *path, struct stat *buf) {

	int rt = -1;

	if (strstr(path, "/DeltaForceClient.app") != NULL) 
	{
        return orig_lstat(path, buf);
    }

	if (strstr(path, "/smoba.app") != NULL) 
	{
        return orig_lstat(path, buf);
    }

	if(
		(strcmp(path,"/private/var/containers/Bundle/Application") == 0 )||
		(strcmp(path,"/Applications") == 0 )||
		(strcmp(path,"/private/var/mobile/Containers/Data/Application") == 0 )||
		(strstr(path, "Containers/Data/Application") != NULL) ||
		(strstr(path, "/PrivateFrameworks/") != NULL) ||
		(strstr(path, "/Frameworks/") != NULL) 
		
	)
	{
		return orig_lstat(path, buf);
	}

	if(issjz)
	{
		// 检查当前线程是否在黑名单中（刚加入的线程肯定在）
	    pthread_mutex_lock(&stat_blacklist_mutex);
	    int is_blacklisted = isStatThreadBlacklisted(pthread_self());
	    pthread_mutex_unlock(&stat_blacklist_mutex);
	
		if (is_blacklisted) 
		{
			NSLog(@"小罪ADD: hooked_lstat 命中 is_blacklisted黑名单线程 ! path:%s",path);
			NSLog(@"小罪ADD: [+] Hooked hooked_stat called. Stack trace:\n%@", [NSThread callStackSymbols]);
	      
	        errno = ENOENT;
	        return -1;
	    }
	}
    
    
    if (isJailbreakPath(path)) {
		NSLog(@"小罪ADD: hooked_lstat 命中 isJailbreakPath ! path:%s",path);
		NSLog(@"小罪ADD: [+] Hooked hooked_lstat called. Stack trace:\n%@", [NSThread callStackSymbols]);
		addCurrentStatThreadToBlacklist();
        errno = ENOENT;
        return -1;
    }

	if (isdocPath(path)) 
	{
		NSLog(@"小罪ADD: hooked_lstat 命中 isJailbreakPath ! path:%s",path);
		NSLog(@"小罪ADD: [+] Hooked hooked_lstat called. Stack trace:\n%@", [NSThread callStackSymbols]);
        //return 0;
    }

	rt = orig_lstat(path, buf);

	return rt;

	//return orig_lstat(path, buf);
    //return syscall(190, path, buf);
}

int hooked_open(const char *path, int flags, ...) {
	//NSLog(@"小罪ADD: hooked_open called ! path:%s",path);

	
	
    if (isJailbreakPath(path)) {
		NSLog(@"小罪ADD: hooked_open 命中 isJailbreakPath ! path:%s",path);
		NSLog(@"小罪ADD: [+] Hooked hooked_open called. Stack trace:\n%@", [NSThread callStackSymbols]);
        errno = ENOENT;
        return -1;
    }

	if (isdocPath(path)) {
		NSLog(@"小罪ADD: hooked_open 命中 isdocPath ! path:%s",path);
		NSLog(@"小罪ADD: [+] Hooked hooked_open called. Stack trace:\n%@", [NSThread callStackSymbols]);
        //errno = ENOENT;
        //return -1;
    }
	
    // 处理可变参数
    mode_t mode = 0;
    if (flags & O_CREAT) {
        va_list ap;
        va_start(ap, flags);
        mode = va_arg(ap, int);
        va_end(ap);
        return orig_open(path, flags, mode);
    }
    return orig_open(path, flags, mode);
}

FILE *hooked_fopen(const char *filename, const char *mode) {
    // 检查文件路径是否在黑名单中
    if (isJailbreakPath(filename)) 
	{
		NSLog(@"小罪ADD: hooked_fopen 命中 isJailbreakPath ! filename:%s,mode:%s",filename,mode);
		NSLog(@"小罪ADD: [+] Hooked hooked_fopen called. Stack trace:\n%@", [NSThread callStackSymbols]);
        errno = ENOENT;          // 假装文件不存在
        return NULL;
    }

	if (isdocPath(filename)) {
		NSLog(@"小罪ADD: hooked_fopen 命中 isdocPath ! filename:%s,mode:%s",filename,mode);
		NSLog(@"小罪ADD: [+] Hooked hooked_fopen called. Stack trace:\n%@", [NSThread callStackSymbols]);
        //errno = ENOENT;
        //return NULL;
    }
    // 调用原始 fopen
    return orig_fopen(filename, mode);
}



// ---------- 2. 环境变量检测 ----------
static __thread int in_hook = 0;  // 线程局部变量

char *hooked_getenv(const char *name) {

    if (strcmp(name, "DYLD_INSERT_LIBRARIES") == 0) {
		NSLog(@"小罪ADD: hooked_getenv 命中 name ! filename:%s",name);
		NSLog(@"小罪ADD: [+] Hooked hooked_getenv called. Stack trace:\n%@", [NSThread callStackSymbols]);
        return NULL;
    }
    return orig_getenv(name);
}

// ---------- 3. 动态库检测 ----------
const char *hooked_dyld_get_image_name(uint32_t index) {
    const char *name = orig_dyld_get_image_name(index);
	
    if (name) {
        NSString *nsName = [NSString stringWithUTF8String:name];
        NSArray *blacklistedLibs = @[@"MobileSubstrate", @"Substrate", @"CydiaSubstrate", @"Frida", @"systemhook", @"roothide", @"hook",@"Troll",@"sign",@"jb",@"libjail"];
        for (NSString *lib in blacklistedLibs) {
            if ([nsName containsString:lib]) {
			NSLog(@"小罪ADD: hooked_dyld_get_image_name called 命中 blacklistedLibs! lib:%@ ,name:%s",lib,name);
                //return "/usr/lib/libSystem.B.dylib";
				return "";
            }
        }
    }
    return name;
}

void *hooked_dlsym(void *handle, const char *symbol) {

	//NSLog(@"小罪ADD: hooked_dlsym called ! symbol:%s",symbol);
    if (symbol) {
        NSString *nsSymbol = [NSString stringWithUTF8String:symbol];
        NSArray *blacklistedSymbols = @[@"MSHook", @"Substrate", @"Jailbreak", @"root", @"Root",@"fish",@"systemhook",@"Troll",
@"jb",@"libjail"];
        for (NSString *sym in blacklistedSymbols) {
            if ([nsSymbol containsString:sym]) {
			NSLog(@"小罪ADD: hooked_dlsym called 命中 blacklistedSymbols! symbol:%s,sym:%@",symbol,sym);
                return NULL;
            }
        }
    }
    return orig_dlsym(handle, symbol);
}

pid_t hooked_fork(void) {
NSLog(@"小罪ADD: hooked_fork called !");
    // 某些检测会尝试fork，可返回错误
    errno = EPERM;
    return -1;
}

long selfdylibadd = 0;
long selfdylibend = 0;
long selfdylibsize = 0x20000;
long selfdylibheadersize = 0xB68;

static long Getselfdylibadd() {
    uint32_t count = _dyld_image_count();
    for (int i = 0; i < count; i++) {
        const char * path = (const char *)_dyld_get_image_name(i);
        
        NSString *res = [NSString stringWithUTF8String:path];
        
        long linshiptr = (long)_dyld_get_image_vmaddr_slide(i);
        
        if([res hasSuffix:@"/usr/lib/libswiftPrivate_BiomeStreams.dylib"])// && linshiptr < 0x100000000
        {
            //continue;
            return linshiptr;
        }
    }
    return 0;
}

// ---------- 2. mkdir Hook ----------
int hooked_mkdir(const char *path, mode_t mode) {
    if (isJailbreakPath(path)) {
		NSLog(@"小罪ADD: hooked_mkdir 命中 isJailbreakPath ! path:%s",path);
		NSLog(@"小罪ADD: [+] Hooked hooked_mkdir called. Stack trace:\n%@", [NSThread callStackSymbols]);
        errno = EACCES;  // 权限不足，阻止创建
        return -1;
    }

	if (isdocPath(path)) {
		//NSLog(@"小罪ADD: hooked_mkdir 命中 isdocPath ! path:%s",path);
        //return 0;
		NSLog(@"小罪ADD: [+] Hooked hooked_mkdir called. Stack trace:\n%@", [NSThread callStackSymbols]);
    }
	
    return orig_mkdir(path, mode);
}

// ---------- 3. rmdir Hook ----------
int hooked_rmdir(const char *path) {

    if (isJailbreakPath(path)) {
		NSLog(@"小罪ADD: hooked_rmdir 命中 isJailbreakPath ! path:%s",path);
		NSLog(@"小罪ADD: [+] Hooked hooked_rmdir called. Stack trace:\n%@", [NSThread callStackSymbols]);
        errno = EACCES;  // 权限不足，阻止创建
        return -1;
    }

	if (isdocPath(path)) {
		//NSLog(@"小罪ADD: hooked_rmdir 命中 isdocPath ! path:%s",path);
        //return 0;
		NSLog(@"小罪ADD: [+] Hooked hooked_rmdir called. Stack trace:\n%@", [NSThread callStackSymbols]);
    }
    return orig_rmdir(path);
}

// ---------- 4. rename Hook ----------
int hooked_rename(const char *oldpath, const char *newpath) {
    // 检查旧路径或新路径是否在黑名单中
    if (isJailbreakPath(oldpath) || isJailbreakPath(newpath)) {
		NSLog(@"小罪ADD: [+] Hooked hooked_rename called. Stack trace:\n%@", [NSThread callStackSymbols]);
        errno = EACCES;
        return -1;
    }

	if (isJailbreakPath(oldpath) || isJailbreakPath(newpath))
	{
		NSLog(@"小罪ADD: hooked_rename 命中 isJailbreakPath ! oldpath:%s , newpath:%s",oldpath,newpath);
		NSLog(@"小罪ADD: [+] Hooked hooked_rename called. Stack trace:\n%@", [NSThread callStackSymbols]);
        errno = EACCES;  // 权限不足，阻止创建
        return -1;
    }

	if (isdocPath(oldpath) || isdocPath(newpath))
	{
		NSLog(@"小罪ADD: hooked_rename 命中 isdocPath ! oldpath:%s , newpath:%s",oldpath,newpath);
		NSLog(@"小罪ADD: [+] Hooked hooked_rename called. Stack trace:\n%@", [NSThread callStackSymbols]);
        //return 0;
    }

	
	
    return orig_rename(oldpath, newpath);
}

extern  kern_return_t mach_vm_protect
(
 vm_map_t target_task,
 mach_vm_address_t address,
 mach_vm_size_t size,
 boolean_t set_maximum,
 vm_prot_t new_protection
 );
extern  kern_return_t
mach_vm_region_recurse(
                       vm_map_t                 map,
                       mach_vm_address_t        *address,
                       mach_vm_size_t           *size,
                       uint32_t                 *depth,
                       vm_region_recurse_info_t info,
                       mach_msg_type_number_t   *infoCnt);

extern  kern_return_t
mach_vm_read_overwrite(
                       vm_map_t           target_task,
                       mach_vm_address_t  address,
                       mach_vm_size_t     size,
                       mach_vm_address_t  data,
                       mach_vm_size_t     *outsize);

extern  kern_return_t
mach_vm_write(
              vm_map_t                          map,
              mach_vm_address_t                 address,
              pointer_t                         data,
              __unused mach_msg_type_number_t   size);




extern  kern_return_t
mach_vm_region
(
    mach_port_t target_task,
    mach_vm_address_t *address,
    mach_vm_size_t *size,
    vm_region_flavor_t flavor,
    vm_region_info_t info,
    mach_msg_type_number_t *infoCnt,
    mach_port_t *object_name
);
 
extern  kern_return_t mach_vm_allocate
(
    vm_map_t target,
    mach_vm_address_t *address,
    mach_vm_size_t size,
    int flags
);

extern  kern_return_t mach_vm_deallocate(vm_map_t target, mach_vm_address_t address, mach_vm_size_t size);

extern  kern_return_t mach_vm_remap
 (
  vm_map_t dst, mach_vm_address_t *dst_addr, mach_vm_size_t size, mach_vm_offset_t mask, int flags, vm_map_t src, mach_vm_address_t src_addr, boolean_t copy, vm_prot_t *cur_prot, vm_prot_t *max_prot, vm_inherit_t inherit
  );

extern  kern_return_t
mach_vm_region_recurse(
                       vm_map_t                 map,
                       mach_vm_address_t        *address,
                       mach_vm_size_t           *size,
                       uint32_t                 *depth,
                       vm_region_recurse_info_t info,
                       mach_msg_type_number_t   *infoCnt);

extern  kern_return_t
mach_vm_read_overwrite(
                       vm_map_t           target_task,
                       mach_vm_address_t  address,
                       mach_vm_size_t     size,
                       mach_vm_address_t  data,
                       mach_vm_size_t     *outsize);

extern  kern_return_t mach_vm_read(vm_map_t target_task, mach_vm_address_t address, mach_vm_size_t size, vm_offset_t *data, mach_msg_type_number_t *dataCnt);


extern 
kern_return_t mach_vm_page_query(vm_map_read_t target_map, mach_vm_offset_t offset, integer_t *disposition, integer_t *ref_count);


bool 是否缺页(long address)
{
	

    //内存属性
    
    
    mach_port_t object_name;
    mach_vm_size_t region_size=0;
    mach_vm_address_t region_base = (uint64_t)address;
    
    vm_region_basic_info_data_64_t info = {0};
    mach_msg_type_number_t info_cnt = VM_REGION_BASIC_INFO_COUNT_64;
    
    
    kern_return_t kr = mach_vm_region(mach_task_self(), &region_base, &region_size,
                                      VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &info_cnt, &object_name);
    if(kr != KERN_SUCCESS) {
        //NSLog(@"mach_vm_region failed! %p", region_base);
        return true;
    }

    long addbase = (long)address & ~(PAGE_SIZE-1);
    long juliptr = address - addbase ;
    
    int pqueryinfo;
    kern_return_t    ret;
    pqueryinfo = 0;
    int numref;
    int mincoreinfo=0;
    
    ret = mach_vm_page_query(mach_task_self(), addbase, &pqueryinfo, &numref);
    
    if (ret != KERN_SUCCESS)
    {
        pqueryinfo = 0;
        //NSLog(@"小罪add : mach_vm_page_query call fail !");
    }
    
    /*
    if (pqueryinfo & VM_PAGE_QUERY_PAGE_PRESENT) mincoreinfo |= MINCORE_INCORE;
    if (pqueryinfo & VM_PAGE_QUERY_PAGE_REF)     mincoreinfo |= MINCORE_REFERENCED;
    if (pqueryinfo & VM_PAGE_QUERY_PAGE_DIRTY)   mincoreinfo |= MINCORE_MODIFIED;
    */
    if (pqueryinfo & VM_PAGE_QUERY_PAGE_PRESENT)
    {
        mincoreinfo |= MINCORE_INCORE;
     }
     if (pqueryinfo & VM_PAGE_QUERY_PAGE_REF)
     {
        mincoreinfo |= MINCORE_REFERENCED;
    }
    if (pqueryinfo & VM_PAGE_QUERY_PAGE_DIRTY)
    {
        mincoreinfo |= MINCORE_MODIFIED;
    }
    if (pqueryinfo & VM_PAGE_QUERY_PAGE_PAGED_OUT)
    {
        mincoreinfo |= MINCORE_PAGED_OUT;
    }
    if (pqueryinfo & VM_PAGE_QUERY_PAGE_COPIED)
    {
        mincoreinfo |= MINCORE_COPIED;
    }
    if ((pqueryinfo & VM_PAGE_QUERY_PAGE_EXTERNAL) == 0)
    {
        mincoreinfo |= MINCORE_ANONYMOUS;
    }
    //NSLog(@"小罪add : pqueryinfo:%d numref:%d mincoreinfo:%d",pqueryinfo,numref,mincoreinfo);
    
    if(pqueryinfo == 0 || numref == 0 || mincoreinfo == 0)
    {
        //NSLog(@"小罪add : 缺页地址:%lx",addbase);
        
        return true;
    }
        
    
    
    
    /*
    vm_prot_t cur_prot=0,  max_prot=0;
     
    kr = mach_vm_remap (mach_task_self(), (mach_vm_address_t *)&selfpage, PAGE_SIZE, 0, VM_FLAGS_FIXED | VM_FLAGS_OVERWRITE, task, (mach_vm_address_t)addbase,false, &cur_prot, &max_prot, VM_INHERIT_NONE);

    //kern_return_t kr = mach_vm_remap (mach_task_self(), (mach_vm_address_t *)&shijuaddbase, PAGE_SIZE, 0, VM_FLAGS_ANYWHERE, task, (mach_vm_address_t)new_page,true, &cur_prot, &max_prot, VM_INHERIT_SHARE);

    if (kr != KERN_SUCCESS) {
        
        
        NSLog(@"小罪add remap failed");
        return false;

        //NSLog(@"小罪add remap failed");
        // 处理错误
        //jinggao(@"remap failed");
    }
    else{
        NSLog(@"小罪add remap success");
    }
    */
    

    /*
    getchar();
    
    //char* state = NULL;

    //unsigned char state;
    
    //unsigned char *state = (unsigned char *)malloc(1);
    
    unsigned char vec = 0;
    
    //mincore(<#const void *#>, size_t, <#char *#>)
    int jieguo = mincore((void *)addbase,PAGE_SIZE,(char *)&vec);
    
    if(jieguo != -1)
    {
        NSLog(@"小罪add jieguo:%d , state:%d ?",jieguo,vec);
        
        
        NSLog(@"小罪add 是否incore： %d",vec);
        
        //NSLog(@"小罪add 是否incore： %s",state ? "In core" : "Not in core");
        
        if(vec & 1)
        {
            NSLog(@"小罪add 内存页在物理中");
        }
        else
        {
            NSLog(@"小罪add 内存页不在物理中");
        }
 
        //free(state);
        
        long testimageadd = Read_Longself(selfpage+juliptr);
        
        NSLog(@"小罪add testimageadd :%lx",testimageadd);
        
    }
    else
    {
        NSLog(@"小罪add mincore fail");
        //return false;
    }
    */
    //vm_inherit
    
    return false;
}


BOOL isValidAddress (uintptr_t address)
{
    return address && address > 0x100000000 && address < 0xFFFFFFFFF;
}

void Read_Datanew(long Src,int Size,void* Dst)
{
	if (!isValidAddress(Src) ){
        return ;
    }

	if(是否缺页(Src) == true)
    {
         return ;
    }
	
    vm_copy(mach_task_self(),(vm_address_t)Src,Size,(vm_address_t)Dst);
    return ;
}



long Read_Long(long src)
{
    long Buff=0;
    
    //Buff = read<long>(src);
    Read_Datanew(src,8,&Buff);
    return Buff;
}

int Read_Int(long src)
{
    int Buff=0;
    //Buff = read<int>(src);
    Read_Datanew(src,4,&Buff);
    return Buff;
}

short Read_Short(long src)
{
    short Buff=0;
    //Buff = read<unsigned short int>(src);
    Read_Datanew(src,2,&Buff);
    return Buff;
}

unichar Read_unichar(long src)
{
    unichar Buff=0;
    //Buff = read<unsigned short int>(src);
    Read_Datanew(src,sizeof(unichar),&Buff);
    return Buff;
}


float Read_Float(long src)
{
    float Buff=0;
    //Buff = read<float>(src);
    Read_Datanew(src,4,&Buff);
    return Buff;
}

char Read_Char(long src)
{
    char Buff=0;
    //Buff = read<float>(src);
    Read_Datanew(src,1,&Buff);
    return Buff;
}

void forcewritenew(mach_vm_address_t addres,int data)
{
 
    int size = 4;
    
    
    mach_port_t object_name;
    mach_vm_size_t region_size=0;
    mach_vm_address_t region_base = (uint64_t)addres;
    
    vm_region_basic_info_data_64_t info = {0};
    mach_msg_type_number_t info_cnt = VM_REGION_BASIC_INFO_COUNT_64;
    kern_return_t kr = mach_vm_region(mach_task_self(), &region_base, &region_size,
                                      VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &info_cnt, &object_name);
    if(kr != KERN_SUCCESS) {
        NSLog(@"mach_vm_region failed! %p", region_base);
        return ;
    }
    
    
    vm_address_t base = 0;
    if(!(info.protection & VM_PROT_WRITE)) {
        //NSLog(@"unwritable region %p %x : %x", region_base, region_size, info.protection);
        base = (uint64_t)addres & ~PAGE_MASK;
        //c1越狱这里可能失败, 不能同时rwx??? c1这里返回成功但是实际上并没有成功!!!!
        //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, info.protection|VM_PROT_WRITE|VM_PROT_COPY);
        kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, info.protection|VM_PROT_WRITE|VM_PROT_COPY);
        if(kr != KERN_SUCCESS) {
            //NSLog(@"vm_protect failed! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
            
            //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
            kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
            if(kr != KERN_SUCCESS) {
                //NSLog(@"vm_protect failed2! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
                
                //NSLog(@"mprotect=%d, %d, %s", mprotect((void*)base, PAGE_SIZE, info.protection|VM_PROT_WRITE), errno, strerror(errno));
                
                return ;
            }
        }
    }
    
    //kern_return_t error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
    kern_return_t error = mach_vm_write(mach_task_self(), addres, (vm_address_t)&data, size);
    if(error != KERN_SUCCESS && base)
    {
        //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
        kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
        
        if(kr != KERN_SUCCESS) {
            //NSLog(@"vm_protect again failed! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
        } else {
            //error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
            error = mach_vm_write(mach_task_self(), addres, (vm_address_t)&data, size);
        }
        
    }
    
    if(error == KERN_SUCCESS && base)
    {
        vm_protect(mach_task_self(), base, PAGE_SIZE, false, info.protection);
    }
    
    //vm_protect(mach_task_self(), addres, size, NO, VM_PROT_READ | VM_PROT_WRITE|VM_PROT_COPY);
    //vm_write(mach_task_self(),addres,(vm_address_t)&data,size);
    //vm_protect(mach_task_self(), addres, size, NO, VM_PROT_READ |VM_PROT_EXECUTE);
    
    //kr = mynewmach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
    //kern_return_t kr = mach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
    //kern_return_t error = mach_vm_write(task, addres, (vm_address_t)&data, size);
    //kern_return_t error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
    //kr = mynewmach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ |VM_PROT_EXECUTE);
    //kr = mach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ |VM_PROT_EXECUTE);
}

void forcewritenewlong(mach_vm_address_t addres,uint64_t data)
{
 
    int size = 8;
    
    
    mach_port_t object_name;
    mach_vm_size_t region_size=0;
    mach_vm_address_t region_base = (uint64_t)addres;
    
    vm_region_basic_info_data_64_t info = {0};
    mach_msg_type_number_t info_cnt = VM_REGION_BASIC_INFO_COUNT_64;
    kern_return_t kr = mach_vm_region(mach_task_self(), &region_base, &region_size,
                                      VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &info_cnt, &object_name);
    if(kr != KERN_SUCCESS) {
        NSLog(@"mach_vm_region failed! %p", region_base);
        return ;
    }
    
    
    vm_address_t base = 0;
    if(!(info.protection & VM_PROT_WRITE)) {
        //NSLog(@"unwritable region %p %x : %x", region_base, region_size, info.protection);
        base = (uint64_t)addres & ~PAGE_MASK;
        //c1越狱这里可能失败, 不能同时rwx??? c1这里返回成功但是实际上并没有成功!!!!
        //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, info.protection|VM_PROT_WRITE|VM_PROT_COPY);
        kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, info.protection|VM_PROT_WRITE|VM_PROT_COPY);
        if(kr != KERN_SUCCESS) {
            //NSLog(@"vm_protect failed! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
            
            //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
            kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
            if(kr != KERN_SUCCESS) {
                //NSLog(@"vm_protect failed2! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
                
                //NSLog(@"mprotect=%d, %d, %s", mprotect((void*)base, PAGE_SIZE, info.protection|VM_PROT_WRITE), errno, strerror(errno));
                
                return ;
            }
        }
    }
    
    //kern_return_t error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
    kern_return_t error = mach_vm_write(mach_task_self(), addres, (vm_address_t)&data, size);
    if(error != KERN_SUCCESS && base)
    {
        //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
        kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
        
        if(kr != KERN_SUCCESS) {
            //NSLog(@"vm_protect again failed! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
        } else {
            //error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
            error = mach_vm_write(mach_task_self(), addres, (vm_address_t)&data, size);
        }
        
    }
    
    if(error == KERN_SUCCESS && base)
    {
        vm_protect(mach_task_self(), base, PAGE_SIZE, false, info.protection);
    }
    
    //vm_protect(mach_task_self(), addres, size, NO, VM_PROT_READ | VM_PROT_WRITE|VM_PROT_COPY);
    //vm_write(mach_task_self(),addres,(vm_address_t)&data,size);
    //vm_protect(mach_task_self(), addres, size, NO, VM_PROT_READ |VM_PROT_EXECUTE);
    
    //kr = mynewmach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
    //kern_return_t kr = mach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
    //kern_return_t error = mach_vm_write(task, addres, (vm_address_t)&data, size);
    //kern_return_t error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
    //kr = mynewmach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ |VM_PROT_EXECUTE);
    //kr = mach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ |VM_PROT_EXECUTE);
}

void forcewritenewint(mach_vm_address_t addres,int data)
{
 
    int size = 4;
    
    
    mach_port_t object_name;
    mach_vm_size_t region_size=0;
    mach_vm_address_t region_base = (uint64_t)addres;
    
    vm_region_basic_info_data_64_t info = {0};
    mach_msg_type_number_t info_cnt = VM_REGION_BASIC_INFO_COUNT_64;
    kern_return_t kr = mach_vm_region(mach_task_self(), &region_base, &region_size,
                                      VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &info_cnt, &object_name);
    if(kr != KERN_SUCCESS) {
        NSLog(@"mach_vm_region failed! %p", region_base);
        return ;
    }
    
    
    vm_address_t base = 0;
    if(!(info.protection & VM_PROT_WRITE)) {
        //NSLog(@"unwritable region %p %x : %x", region_base, region_size, info.protection);
        base = (uint64_t)addres & ~PAGE_MASK;
        //c1越狱这里可能失败, 不能同时rwx??? c1这里返回成功但是实际上并没有成功!!!!
        //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, info.protection|VM_PROT_WRITE|VM_PROT_COPY);
        kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, info.protection|VM_PROT_WRITE|VM_PROT_COPY);
        if(kr != KERN_SUCCESS) {
            //NSLog(@"vm_protect failed! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
            
            //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
            kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
            if(kr != KERN_SUCCESS) {
                //NSLog(@"vm_protect failed2! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
                
                //NSLog(@"mprotect=%d, %d, %s", mprotect((void*)base, PAGE_SIZE, info.protection|VM_PROT_WRITE), errno, strerror(errno));
                
                return ;
            }
        }
    }
    
    //kern_return_t error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
    kern_return_t error = mach_vm_write(mach_task_self(), addres, (vm_address_t)&data, size);
    if(error != KERN_SUCCESS && base)
    {
        //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
        kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
        
        if(kr != KERN_SUCCESS) {
            //NSLog(@"vm_protect again failed! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
        } else {
            //error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
            error = mach_vm_write(mach_task_self(), addres, (vm_address_t)&data, size);
        }
        
    }
    
    if(error == KERN_SUCCESS && base)
    {
        vm_protect(mach_task_self(), base, PAGE_SIZE, false, info.protection);
    }
    
    //vm_protect(mach_task_self(), addres, size, NO, VM_PROT_READ | VM_PROT_WRITE|VM_PROT_COPY);
    //vm_write(mach_task_self(),addres,(vm_address_t)&data,size);
    //vm_protect(mach_task_self(), addres, size, NO, VM_PROT_READ |VM_PROT_EXECUTE);
    
    //kr = mynewmach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
    //kern_return_t kr = mach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
    //kern_return_t error = mach_vm_write(task, addres, (vm_address_t)&data, size);
    //kern_return_t error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
    //kr = mynewmach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ |VM_PROT_EXECUTE);
    //kr = mach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ |VM_PROT_EXECUTE);
}

void forcewritenewfloat(mach_vm_address_t addres,float data)
{
 
    int size = 4;
    
    
    mach_port_t object_name;
    mach_vm_size_t region_size=0;
    mach_vm_address_t region_base = (uint64_t)addres;
    
    vm_region_basic_info_data_64_t info = {0};
    mach_msg_type_number_t info_cnt = VM_REGION_BASIC_INFO_COUNT_64;
    kern_return_t kr = mach_vm_region(mach_task_self(), &region_base, &region_size,
                                      VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &info_cnt, &object_name);
    if(kr != KERN_SUCCESS) {
        NSLog(@"mach_vm_region failed! %p", region_base);
        return ;
    }
    
    
    vm_address_t base = 0;
    if(!(info.protection & VM_PROT_WRITE)) {
        //NSLog(@"unwritable region %p %x : %x", region_base, region_size, info.protection);
        base = (uint64_t)addres & ~PAGE_MASK;
        //c1越狱这里可能失败, 不能同时rwx??? c1这里返回成功但是实际上并没有成功!!!!
        //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, info.protection|VM_PROT_WRITE|VM_PROT_COPY);
        kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, info.protection|VM_PROT_WRITE|VM_PROT_COPY);
        if(kr != KERN_SUCCESS) {
            //NSLog(@"vm_protect failed! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
            
            //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
            kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
            if(kr != KERN_SUCCESS) {
                //NSLog(@"vm_protect failed2! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
                
                //NSLog(@"mprotect=%d, %d, %s", mprotect((void*)base, PAGE_SIZE, info.protection|VM_PROT_WRITE), errno, strerror(errno));
                
                return ;
            }
        }
    }
    
    //kern_return_t error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
    kern_return_t error = mach_vm_write(mach_task_self(), addres, (vm_address_t)&data, size);
    if(error != KERN_SUCCESS && base)
    {
        //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
        kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
        
        if(kr != KERN_SUCCESS) {
            //NSLog(@"vm_protect again failed! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
        } else {
            //error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
            error = mach_vm_write(mach_task_self(), addres, (vm_address_t)&data, size);
        }
        
    }
    
    if(error == KERN_SUCCESS && base)
    {
        vm_protect(mach_task_self(), base, PAGE_SIZE, false, info.protection);
    }
    
    //vm_protect(mach_task_self(), addres, size, NO, VM_PROT_READ | VM_PROT_WRITE|VM_PROT_COPY);
    //vm_write(mach_task_self(),addres,(vm_address_t)&data,size);
    //vm_protect(mach_task_self(), addres, size, NO, VM_PROT_READ |VM_PROT_EXECUTE);
    
    //kr = mynewmach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
    //kern_return_t kr = mach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
    //kern_return_t error = mach_vm_write(task, addres, (vm_address_t)&data, size);
    //kern_return_t error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
    //kr = mynewmach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ |VM_PROT_EXECUTE);
    //kr = mach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ |VM_PROT_EXECUTE);
}

void forcewritenewchar(mach_vm_address_t addres,char data)
{
 
    int size = 1;
    
    
    mach_port_t object_name;
    mach_vm_size_t region_size=0;
    mach_vm_address_t region_base = (uint64_t)addres;
    
    vm_region_basic_info_data_64_t info = {0};
    mach_msg_type_number_t info_cnt = VM_REGION_BASIC_INFO_COUNT_64;
    kern_return_t kr = mach_vm_region(mach_task_self(), &region_base, &region_size,
                                      VM_REGION_BASIC_INFO_64, (vm_region_info_t)&info, &info_cnt, &object_name);
    if(kr != KERN_SUCCESS) {
        NSLog(@"mach_vm_region failed! %p", region_base);
        return ;
    }
    
    
    vm_address_t base = 0;
    if(!(info.protection & VM_PROT_WRITE)) {
        //NSLog(@"unwritable region %p %x : %x", region_base, region_size, info.protection);
        base = (uint64_t)addres & ~PAGE_MASK;
        //c1越狱这里可能失败, 不能同时rwx??? c1这里返回成功但是实际上并没有成功!!!!
        //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, info.protection|VM_PROT_WRITE|VM_PROT_COPY);
        kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, info.protection|VM_PROT_WRITE|VM_PROT_COPY);
        if(kr != KERN_SUCCESS) {
            //NSLog(@"vm_protect failed! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
            
            //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
            kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
            if(kr != KERN_SUCCESS) {
                //NSLog(@"vm_protect failed2! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
                
                //NSLog(@"mprotect=%d, %d, %s", mprotect((void*)base, PAGE_SIZE, info.protection|VM_PROT_WRITE), errno, strerror(errno));
                
                return ;
            }
        }
    }
    
    //kern_return_t error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
    kern_return_t error = mach_vm_write(mach_task_self(), addres, (vm_address_t)&data, size);
    if(error != KERN_SUCCESS && base)
    {
        //kr = mynewmach_vm_protect(task, base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
        kr = mach_vm_protect(mach_task_self(), base, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
        
        if(kr != KERN_SUCCESS) {
            //NSLog(@"vm_protect again failed! kr=%d [%p %x] : %x", kr, base, PAGE_SIZE, info.protection);
        } else {
            //error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
            error = mach_vm_write(mach_task_self(), addres, (vm_address_t)&data, size);
        }
        
    }
    
    if(error == KERN_SUCCESS && base)
    {
        vm_protect(mach_task_self(), base, PAGE_SIZE, false, info.protection);
    }
    
    //vm_protect(mach_task_self(), addres, size, NO, VM_PROT_READ | VM_PROT_WRITE|VM_PROT_COPY);
    //vm_write(mach_task_self(),addres,(vm_address_t)&data,size);
    //vm_protect(mach_task_self(), addres, size, NO, VM_PROT_READ |VM_PROT_EXECUTE);
    
    //kr = mynewmach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
    //kern_return_t kr = mach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ|VM_PROT_WRITE|VM_PROT_COPY);
    //kern_return_t error = mach_vm_write(task, addres, (vm_address_t)&data, size);
    //kern_return_t error = mynewmach_vm_write(task, addres, (vm_address_t)&data, size);
    //kr = mynewmach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ |VM_PROT_EXECUTE);
    //kr = mach_vm_protect(task, addres, PAGE_SIZE, false, VM_PROT_READ |VM_PROT_EXECUTE);
}



long Imageaddress = 0;

static long Get_Imageaddress_base() {
    uint32_t count = _dyld_image_count();
    for (int i = 0; i < count; i++) {
        const char * path = (const char *)_dyld_get_image_name(i);
        
        NSString *res = [NSString stringWithUTF8String:path];
        
        long linshiptr = (long)_dyld_get_image_vmaddr_slide(i);
        
        if([res hasSuffix:@"DeltaForceClient.app/DeltaForceClient"])// && linshiptr < 0x100000000
        {
            //continue;
            return linshiptr + 0x100000000;
        }
    }
    return 0;
}

long tersafeaddnew = 0;

static long tersafeadd = 0;
static int tersafesize = 0;
static long tersafebakadd = 0;

static long Get_tersafe_base() {
    uint32_t count = _dyld_image_count();
    for (int i = 0; i < count; i++) {
        const char * path = (const char *)_dyld_get_image_name(i);
        
        NSString *res = [NSString stringWithUTF8String:path];
        
        long linshiptr = (long)_dyld_get_image_vmaddr_slide(i);
        
        //if([res hasSuffix:@"tersafe"])// && linshiptr < 0x100000000
		if([res hasSuffix:@"anogs"])// && linshiptr < 0x100000000
        {
            //continue;
            return linshiptr;
        }
    }
    return 0;
}


// 定义原函数类型
typedef kern_return_t (*task_get_exception_ports_t)(
    task_t task,
    exception_mask_t exception_mask,
    exception_mask_array_t masks,
    mach_msg_type_number_t *masksCnt,
    exception_port_array_t ports,
    exception_behavior_array_t behaviors,
    thread_state_flavor_array_t flavors
);

typedef kern_return_t (*task_get_special_port_t)(
    task_t task,
    int which_port,
    mach_port_t *special_port
);

// 全局原函数指针
static task_get_exception_ports_t original_task_get_exception_ports = NULL;
static task_get_special_port_t original_task_get_special_port = NULL;

kern_return_t replaced_task_get_exception_ports(
    task_t task,
    exception_mask_t exception_mask,
    exception_mask_array_t masks,
    mach_msg_type_number_t *masksCnt,
    exception_port_array_t ports,
    exception_behavior_array_t behaviors,
    thread_state_flavor_array_t flavors)
{
	void *caller_return_address = __builtin_return_address(0);

    if((uint64_t)caller_return_address >= (uint64_t)(tersafeadd) && (uint64_t)caller_return_address <= (uint64_t)(tersafeadd + 0x2CB040))
    {
        // 在此处添加自定义逻辑，例如记录调用栈或拒绝某些进程创建
         NSLog(@"小罪ADD: replaced_task_get_exception_ports called");
         NSLog(@"小罪ADD: [+] Hooked replaced_task_get_exception_ports called. Stack trace:\n%@", [NSThread callStackSymbols]);
  
    }
	
	//NSLog(@"小罪ADD: systemhook: replaced_task_get_exception_ports call!");
	//NSLog(@"小罪ADD: [+] replaced_task_get_exception_ports called. Stack trace:\n%@", [NSThread callStackSymbols]);
	//thread_suspend(mach_thread_self());
	
    // 调用原函数获取真实的异常端口配置
    kern_return_t kr = original_task_get_exception_ports(task, exception_mask, masks, masksCnt, ports, behaviors, flavors);
    if (kr == KERN_SUCCESS && masksCnt && *masksCnt > 0) {
        mach_msg_type_number_t new_count = 0;
        for (mach_msg_type_number_t i = 0; i < *masksCnt; i++) {
            // 如果掩码中包含 EXC_MASK_BREAKPOINT，则跳过该条目
            if (!(masks[i] & EXC_MASK_BREAKPOINT)) {
                if (new_count != i) 
				{
                    masks[new_count] = masks[i];
                    ports[new_count] = ports[i];
                    behaviors[new_count] = behaviors[i];
                    flavors[new_count] = flavors[i];
                }
                new_count++;
            }
			else
			{
				//NSLog(@"小罪ADD: systemhook: replaced_task_get_exception_ports :检测出调试端口");
				ports[i] = MACH_PORT_NULL;
				//NSLog(@"小罪ADD: [+] Hooked replaced_task_get_exception_ports called. Stack trace:\n%@", [NSThread callStackSymbols]);
			}
        }
        *masksCnt = new_count;
    }
    return kr;
}

kern_return_t replaced_task_get_special_port(
    task_t task,
    int which_port,
    mach_port_t *special_port)
{
	NSLog(@"小罪ADD: systemhook: replaced_task_get_special_port call!");
	NSLog(@"小罪ADD: [+] replaced_task_get_special_port called. Stack trace:\n%@", [NSThread callStackSymbols]);
	//kern_return_t kr = thread_suspend(mach_thread_self());
	
    // 如果是当前任务且请求的是 bootstrap 端口（which_port = 4）
    if (task == mach_task_self() && which_port == 4) 
	{
		// // 方式一：直接返回失败，反作弊将无法获取 bootstrap 端口
    	return original_task_get_special_port(task, which_port, special_port);
 
    }
	// 方式二：返回成功但端口为 MACH_PORT_NULL（需根据反作弊逻辑选择）
        // *special_port = MACH_PORT_NULL;
        // return KERN_SUCCESS;
	return KERN_FAILURE;
    
}



// ==================== 辅助函数：清除调试状态中的硬件断点 ====================

static void clear_hardware_breakpoints_in_state(thread_state_t state, mach_msg_type_number_t *stateCnt) {
    if (!state || !stateCnt || *stateCnt < ARM_DEBUG_STATE64_COUNT) {
        return;
    }
    
    // 强制转换为系统定义的调试状态结构体类型
    arm_debug_state64_t *debug_state = (arm_debug_state64_t *)state;
    
    // 清除所有硬件断点 (最多 16 个)
    for (int i = 0; i < 16; i++) {
        // 将控制寄存器的 ENABLE 位 (bit 0) 设为 0
        debug_state->__bcr[i] &= ~1;      // 禁用断点
        debug_state->__bvr[i] = 0;        // 清空地址
        
        // 同时清空观察点
        debug_state->__wcr[i] &= ~1;
        debug_state->__wvr[i] = 0;
    }
}

typedef kern_return_t (*thread_get_state_t)(
    thread_act_t target_thread,
    thread_state_flavor_t flavor,
    thread_state_t old_state,
    mach_msg_type_number_t *old_stateCnt
);

static thread_get_state_t original_thread_get_state = NULL;

// ==================== Hook: thread_get_state ====================
// 拦截读取线程状态的调用，伪造无硬件断点的状态返回

kern_return_t replaced_thread_get_state(
    thread_act_t target_thread,
    thread_state_flavor_t flavor,
    thread_state_t old_state,
    mach_msg_type_number_t *old_stateCnt)
{
    // 调用原函数获取真实状态
    kern_return_t kr = original_thread_get_state(target_thread, flavor, old_state, old_stateCnt);
	
    
    if (kr == KERN_SUCCESS && flavor == ARM_DEBUG_STATE64) 
	{
        void *caller_return_address = __builtin_return_address(0);

	    if((uint64_t)caller_return_address >= (uint64_t)(tersafeadd) && (uint64_t)caller_return_address <= (uint64_t)(tersafeadd + 0x2CB040))
	    {
	        // 在此处添加自定义逻辑，例如记录调用栈或拒绝某些进程创建
	         NSLog(@"小罪ADD: replaced_thread_get_state called");
	         NSLog(@"小罪ADD: [+] Hooked replaced_thread_get_state called. Stack trace:\n%@", [NSThread callStackSymbols]);
	    }
		
		// 如果是读取调试状态，清除所有硬件断点信息
		//NSLog(@"小罪ADD: systemhook: replaced_thread_get_state :检测出正在读取ARM_DEBUG_STATE64");
		//NSLog(@"小罪ADD: [+] Hooked replaced_thread_get_state called. Stack trace:\n%@", [NSThread callStackSymbols]);
        clear_hardware_breakpoints_in_state(old_state, old_stateCnt);
		//thread_suspend(target_thread);
    }
    
    return kr;
}

/*
// 定义原函数类型
typedef kern_return_t (*my_task_info_func_t)(
    task_name_t target_task,
    task_flavor_t flavor,
    task_info_t task_info_out,
    mach_msg_type_number_t *task_info_outCnt
);
*/

typedef kern_return_t (*my_task_info_func_t)(task_name_t, task_flavor_t, task_info_t, mach_msg_type_number_t *);

// 全局原函数指针
static my_task_info_func_t original_task_info = NULL;

// ============ 统一的内存钳制阈值与辅助函数 ============
// 说明：TASK_BASIC_INFO / MACH_TASK_BASIC_INFO / TASK_VM_INFO
// 三个 flavor 返回的内存字段必须用同一套上限，避免交叉校验时暴露不一致。
static const mach_vm_size_t kNormalizedResidentUpper    = 512ULL * 1024 * 1024;   // 512 MB
static const mach_vm_size_t kNormalizedVirtualUpper     = 2048ULL * 1024 * 1024;  // 2 GB
static const mach_vm_size_t kNormalizedFootprintUpper   = 512ULL * 1024 * 1024;   // 512 MB

static inline mach_vm_size_t normalize_mem(mach_vm_size_t v, mach_vm_size_t upper) {
    return (v > upper) ? upper : v;
}

//#import <mach/mach_vm.h>
#import <mach-o/dyld_images.h>
#import <pthread.h>

// 需要隐藏的模块名子串（与 proc_regionfilename hook 保持一致）
static const char *kHiddenModuleSubstring = "libswiftPrivate_BiomeStreams";

// 一次性分配的固定容量。实际进程镜像数通常几百, 4096 足够。
#define kMaxCleanImages 4096

static struct dyld_all_image_infos *g_clean_dyld_infos = NULL;
static struct dyld_image_info        *g_clean_info_array = NULL;
static uint32_t                       g_clean_count      = 0;
static pthread_mutex_t                g_clean_lock       = PTHREAD_MUTEX_INITIALIZER;

static inline BOOL should_hide_image(const char *path) {
    if (!path) return NO;
    return strstr(path, kHiddenModuleSubstring) != NULL;
}

// 惰性分配：只在首次或之前分配失败时调用
static kern_return_t ensure_clean_buffers_allocated(void) {
    if (g_clean_dyld_infos && g_clean_info_array) {
        return KERN_SUCCESS;
    }

    // --- 1. 分配 dyld_all_image_infos 结构副本 ---
    vm_size_t infos_size = (vm_size_t)sizeof(struct dyld_all_image_infos);
    vm_address_t infos_addr = 0;
    kern_return_t kr = vm_allocate(mach_task_self(), &infos_addr, infos_size, VM_FLAGS_ANYWHERE);
    if (kr != KERN_SUCCESS) {
        NSLog(@"小罪ADD: systemhook: [DYLD] vm_allocate infos 失败 kr=0x%x", kr);
        return kr;
    }
    g_clean_dyld_infos = (struct dyld_all_image_infos *)infos_addr;

    // --- 2. 分配 infoArray 副本（固定容量） ---
    vm_size_t array_size = (vm_size_t)(sizeof(struct dyld_image_info) * kMaxCleanImages);
    vm_address_t array_addr = 0;
    kr = vm_allocate(mach_task_self(), &array_addr, array_size, VM_FLAGS_ANYWHERE);
    if (kr != KERN_SUCCESS) {
        // 回滚已分配的 infos
        vm_deallocate(mach_task_self(), (vm_address_t)g_clean_dyld_infos, infos_size);
        g_clean_dyld_infos = NULL;
        NSLog(@"小罪ADD: systemhook: [DYLD] vm_allocate array 失败 kr=0x%x", kr);
        return kr;
    }
    g_clean_info_array = (struct dyld_image_info *)array_addr;
    return KERN_SUCCESS;
}

static void build_clean_dyld_infos(struct dyld_all_image_infos *real_infos) {
    if (!real_infos || real_infos->infoArrayCount == 0) return;

    pthread_mutex_lock(&g_clean_lock);

    if (ensure_clean_buffers_allocated() != KERN_SUCCESS) {
        pthread_mutex_unlock(&g_clean_lock);
        return;
    }

    // 复制结构体本身
    memcpy(g_clean_dyld_infos, real_infos, sizeof(struct dyld_all_image_infos));

    uint32_t orig_count = real_infos->infoArrayCount;
    struct dyld_image_info *orig_array = (struct dyld_image_info *)real_infos->infoArray;
    if (!orig_array) {
        pthread_mutex_unlock(&g_clean_lock);
        return;
    }

    // 过滤：只保留不被隐藏的条目
    uint32_t new_count = 0;
    for (uint32_t i = 0; i < orig_count && new_count < kMaxCleanImages; i++) {
        if (should_hide_image(orig_array[i].imageFilePath)) {
            continue;
        }
        g_clean_info_array[new_count] = orig_array[i];
        new_count++;
    }

    g_clean_dyld_infos->infoArrayCount = new_count;
    g_clean_dyld_infos->infoArray      = (const struct dyld_image_info *)g_clean_info_array;
    g_clean_count                      = new_count;

    pthread_mutex_unlock(&g_clean_lock);

    NSLog(@"小罪ADD: systemhook: [DYLD] 副本刷新完成, 原始 %u -> 过滤后 %u",
          orig_count, new_count);
}


kern_return_t replaced_task_info(
    task_name_t target_task,
    task_flavor_t flavor,
    task_info_t task_info_out,
    mach_msg_type_number_t *task_info_outCnt)
{
    void *caller_return_address = __builtin_return_address(0);

    BOOL from_tersafe = ((uint64_t)caller_return_address >= (uint64_t)(tersafeadd) &&
                         (uint64_t)caller_return_address <= (uint64_t)(tersafeadd + 0x2CB040));

    if (from_tersafe) {
        NSLog(@"小罪ADD: systemhook: replaced_task_info called from tersafe (arm64e)");
        NSLog(@"小罪ADD: systemhook: [+] target_task=0x%x, flavor=0x%x (%d)",
              target_task, flavor, flavor);
    }

    // 调用原函数
    kern_return_t kr = original_task_info(target_task, flavor, task_info_out, task_info_outCnt);

    // 仅在 tersafe 调用且成功时做数据修正
    if (kr != KERN_SUCCESS || !from_tersafe || task_info_out == NULL) {
        return kr;
    }

    switch (flavor) {

        // ============ 0x12: TASK_BASIC_INFO (arm64e 下即 TASK_BASIC_INFO_64) ============
        case TASK_BASIC_INFO: {
            task_basic_info_64_t info = (task_basic_info_64_t)task_info_out;

            if (info->suspend_count > 0) {
                info->suspend_count = 0;
            }
            info->resident_size = normalize_mem(info->resident_size, kNormalizedResidentUpper);
            info->virtual_size  = normalize_mem(info->virtual_size, kNormalizedVirtualUpper);

            NSLog(@"小罪ADD: systemhook: [+] TASK_BASIC_INFO (0x12) 已修正");
            break;
        }

        // ============ 0x14: MACH_TASK_BASIC_INFO ============
        case MACH_TASK_BASIC_INFO: {
            mach_task_basic_info_t info = (mach_task_basic_info_t)task_info_out;

            if (info->suspend_count > 0) {
                info->suspend_count = 0;
            }
            info->resident_size     = normalize_mem(info->resident_size, kNormalizedResidentUpper);
            info->resident_size_max = normalize_mem(info->resident_size_max, kNormalizedResidentUpper);
            info->virtual_size      = normalize_mem(info->virtual_size, kNormalizedVirtualUpper);

            NSLog(@"小罪ADD: systemhook: [+] MACH_TASK_BASIC_INFO (0x14) 已修正");
            break;
        }

        // ============ 0x16: TASK_VM_INFO ============
        case TASK_VM_INFO: {
            task_vm_info_t info = (task_vm_info_t)task_info_out;

            info->phys_footprint     = normalize_mem(info->phys_footprint, kNormalizedFootprintUpper);
            info->resident_size      = normalize_mem(info->resident_size, kNormalizedResidentUpper);
            info->resident_size_peak = normalize_mem(info->resident_size_peak, kNormalizedResidentUpper);

            NSLog(@"小罪ADD: systemhook: [+] TASK_VM_INFO (0x16) 已修正");
            break;
        }

        // ============ 0x13: TASK_EXTMOD_INFO ============
        case TASK_EXTMOD_INFO: {
            task_extmod_info_t info = (task_extmod_info_t)task_info_out;

            // 不修改 task_uuid，只清零外部触碰计数器
            info->extmod_statistics.task_for_pid_count        = 0;
            info->extmod_statistics.task_for_pid_caller_count = 0;
            info->extmod_statistics.thread_creation_count     = 0;
            info->extmod_statistics.thread_set_state_count    = 0;

            NSLog(@"小罪ADD: systemhook: [+] TASK_EXTMOD_INFO (0x13) 计数器已归零");
            break;
        }

        // ============ 0x3: TASK_THREAD_TIMES_INFO ============
        case TASK_THREAD_TIMES_INFO: {
            // 时间字段反映累计线程运行时间；清零反而异常。
            // 此处仅记录，不做实质修改，交由上层一致性校验。
            task_thread_times_info_t info = (task_thread_times_info_t)task_info_out;
            NSLog(@"小罪ADD: systemhook: [+] TASK_THREAD_TIMES_INFO (0x3) user=%d.%06d sys=%d.%06d (未修改)",
                  info->user_time.seconds, info->user_time.microseconds,
                  info->system_time.seconds, info->system_time.microseconds);
            break;
        }

        // ============ 0x11: TASK_DYLD_INFO ============
        case TASK_DYLD_INFO: {
	    	task_dyld_info_t info = (task_dyld_info_t)task_info_out;
		    if (info->all_image_info_addr == 0) {
		        NSLog(@"小罪ADD: systemhook: [DYLD] all_image_info_addr=0, 跳过");
		        break;
		    }

		    struct dyld_all_image_infos *real_infos =
		        (struct dyld_all_image_infos *)(uintptr_t)info->all_image_info_addr;
		
		    build_clean_dyld_infos(real_infos);
		
		    if (g_clean_dyld_infos) {
		        info->all_image_info_addr = (mach_vm_address_t)(uintptr_t)g_clean_dyld_infos;
		        info->all_image_info_size = (mach_vm_size_t)sizeof(struct dyld_all_image_infos);
		    }
		
		    NSLog(@"小罪ADD: systemhook: [+] TASK_DYLD_INFO (0x11) 已替换为过滤副本 "
		          @"(addr=0x%llx, count=%u)",
		          (unsigned long long)info->all_image_info_addr, g_clean_count);
		    break;
		}

        // ============ 以下 flavor 仅观察，不篡改（身份/状态基线） ============
        case TASK_SECURITY_TOKEN: {
            NSLog(@"小罪ADD: systemhook: [+] TASK_SECURITY_TOKEN (0xD) 仅观察");
            break;
        }
        case TASK_AUDIT_TOKEN: {
            NSLog(@"小罪ADD: systemhook: [+] TASK_AUDIT_TOKEN (0xF) 仅观察");
            break;
        }
        case TASK_FLAGS_INFO: {
            NSLog(@"小罪ADD: systemhook: [+] TASK_FLAGS_INFO (0x1C) 仅观察");
            break;
        }
        case TASK_EVENTS_INFO: {
            NSLog(@"小罪ADD: systemhook: [+] TASK_EVENTS_INFO (0x2) 仅观察");
            break;
        }

        default: {
            NSLog(@"小罪ADD: systemhook: [+] flavor = 0x%x 未处理", flavor);
            break;
        }
    }

    return kr;
}

/*
kern_return_t replaced_task_info(
    task_name_t target_task,
    task_flavor_t flavor,
    task_info_t task_info_out,
    mach_msg_type_number_t *task_info_outCnt)
{
    void *caller_return_address = __builtin_return_address(0);

    // 仅监控 tersafe 模块的调用（地址范围与前面保持一致）
    if ((uint64_t)caller_return_address >= (uint64_t)(tersafeadd) &&
        (uint64_t)caller_return_address <= (uint64_t)(tersafeadd + 0x2CB040))
    {
        NSLog(@"小罪ADD: systemhook: replaced_task_info called from tersafe");
        NSLog(@"小罪ADD: systemhook: [+] target_task=0x%x, flavor=%d", target_task, flavor);
        NSLog(@"小罪ADD: systemhook: [+] Stack trace:\n%@", [NSThread callStackSymbols]);

        // 在此处根据 flavor 添加自定义逻辑
        switch (flavor) {
            case TASK_BASIC_INFO:
                NSLog(@"小罪ADD: systemhook: [+] flavor = TASK_BASIC_INFO(0x%x)",flavor);
                break;
            case TASK_THREAD_TIMES_INFO:
                NSLog(@"小罪ADD: systemhook: [+] flavor = TASK_THREAD_TIMES_INFO(0x%x)",flavor);
                break;
            case TASK_DYLD_INFO:
                NSLog(@"小罪ADD: systemhook: [+] flavor = TASK_DYLD_INFO(0x%x)",flavor);
                break;
            //case TASK_ALL_IMAGE_INFO:
                //NSLog(@"小罪ADD: systemhook: [+] flavor = TASK_ALL_IMAGE_INFO(0x%x)",flavor);
                //break;
            default:
                NSLog(@"小罪ADD: systemhook: [+] flavor = 0x%x (other)", flavor);
                break;
        }
    }

    // 调用原函数
    kern_return_t kr = original_task_info(target_task, flavor, task_info_out, task_info_outCnt);

    // 若需要在 tersafe 调用时对返回值做处理，可在此扩展
    // if (is_from_tersafe && kr == KERN_SUCCESS && task_info_out && task_info_outCnt) {
    //     // 例如修改某些字段
    // }

    return kr;
}
*/

typedef int (*proc_regionfilename_t)(int pid, uint64_t address, char *buf, uint32_t buf_size);
proc_regionfilename_t orig_proc_regionfilename = NULL;

// Hook 函数实现
int hooked_proc_regionfilename(int pid, uint64_t address, char *buf, uint32_t buf_size) {
    // 如果 buf 为空，直接调用原函数
    if (!buf || buf_size == 0) {
        return orig_proc_regionfilename(pid, tersafeadd, buf, buf_size);
    }


    // 关键逻辑：检查 address 是否属于你想隐藏的模块
    Dl_info info;
    if (dladdr((void *)address, &info) && info.dli_fname) {
        // 匹配需要隐藏的模块路径
        //if (strcmp(info.dli_fname, HIDE_PATH) == 0) 
		if(strstr(info.dli_fname, "libswiftPrivate_BiomeStreams") != NULL)
		{
			//NSLog(@"小罪ADD: systemhook: 主线程 hooked_proc_regionfilename called");
			//NSLog(@"小罪ADD: [+] Hooked hooked_proc_regionfilename called. Stack trace:\n%@", [NSThread callStackSymbols]);
			//return orig_proc_regionfilename(pid, tersafeadd, buf, buf_size);
			return orig_proc_regionfilename(pid, 0, buf, buf_size);
        }
    }

    // 默认情况，调用原函数
    return orig_proc_regionfilename(pid, address, buf, buf_size);
}

// 原始函数指针
static xpc_object_t (*orig_xpc_dictionary_create_empty)(void) = NULL;

// 替换函数
xpc_object_t hooked_xpc_dictionary_create_empty(void) 
{	
	void *caller_return_address = __builtin_return_address(0);

	if((uint64_t)caller_return_address >= (uint64_t)(tersafeadd) && (uint64_t)caller_return_address <= (uint64_t)(tersafeadd + 0x2CB040))
	{
		// 在此处添加自定义逻辑，例如记录调用栈或拒绝某些进程创建
     	NSLog(@"小罪ADD: hooked_xpc_dictionary_create_empty called");
	 	NSLog(@"小罪ADD: [+] Hooked hooked_xpc_dictionary_create_empty called. Stack trace:\n%@", [NSThread callStackSymbols]);
   	
		return 0 ;
	}
	
     
    // 调用原函数，保持行为不变
    return orig_xpc_dictionary_create_empty();
	
}

void* duquthread(void* aa)
{
	    sleep(1);
		
		if(!selfdylibadd)
		{
			
			selfdylibadd = Getselfdylibadd();
		}

		int huomiansize = 0;//sizeof(struct mach_header_64);

		NSLog(@"小罪ADD: systemhook: hooked_launch_method: 抹除selfdylibadd前：%lx succedd！Read_Long(selfdylibadd+0x10):%lx",selfdylibadd,Read_Long(selfdylibadd+0x10));


		mprotect((void *)selfdylibadd, (size_t)selfdylibheadersize, PROT_READ | PROT_WRITE);
		vm_protect(mach_task_self(), (vm_address_t)selfdylibadd, (vm_size_t)selfdylibheadersize, false, VM_PROT_READ | VM_PROT_WRITE);
		//memset((void *)selfdylibadd + huomiansize, 0, (size_t)(selfdylibheadersize - huomiansize)); // 仅抹除前 4KB
		memcpy((void *)selfdylibadd, (void *)tersafeadd, 0xF50);
		//memcpy((void *)selfdylibadd, (void *)Imageaddress, 0xF50);
		
		NSLog(@"小罪ADD: systemhook: hooked_launch_method: 抹除selfdylibadd：%lx succedd！Read_Long(selfdylibadd+0x10):%lx",selfdylibadd,Read_Long(selfdylibadd+0x10));

		while(1)
		{
			
			uint64_t yueyuptr2 =  (uint64_t)(tersafeadd + 0x2C3500);
            char yueyuptr2count = Read_Char(yueyuptr2);
            if( yueyuptr2count != (char)1)
            {
                forcewritenewchar(yueyuptr2,(char)1);
                NSLog(@"小罪ADD: ensurereporter: yueyuptr2: 0x%llx ,yueyuptr2count: %d", yueyuptr2,Read_Char(yueyuptr2));
            }
		
			uint64_t yueyuptr3=  (uint64_t)(tersafeadd + 0x2C3508);
			long yueyuptr3count = Read_Long(yueyuptr3);
			if( yueyuptr3count != 0)
			{
				forcewritenewlong(yueyuptr3,0);
				NSLog(@"小罪ADD: ensurereporter: yueyuptr3: 0x%llx ,yueyuptr3count: %lx", yueyuptr3,Read_Long(yueyuptr3));
			}

			uint64_t ret0add = (uint64_t)(tersafeadd + 0x55A8);//mov w0,#0
        	uint64_t ret1add = (uint64_t)(tersafeadd + 0x5548);//mov w0,#1
			
			uint64_t shangbaoptr1 =  (uint64_t)(tersafeadd + 0x2B40B0); //_ZTIN5MRPCS10CErrorInfoE
	        uint64_t shangbaoptr2 = Read_Long(shangbaoptr1);
			
	        if( shangbaoptr2 != ret1add && shangbaoptr2 != 0)
	        {
	            forcewritenewlong(shangbaoptr1,ret1add);
	            NSLog(@"小罪ADD: ensurereporter: shangbaoptr1:0x%llx ,shangbaoptr2: 0x%llx ,retadd:0x%llx",shangbaoptr1 - tersafeadd,Read_Long(shangbaoptr1),ret1add);
	        }
			
		}
		return 0;



}


__attribute__((constructor)) static void initializer(void)
{
	if (load_executable_path() == 0) {

	if (string_has_suffix(gExecutablePath, "/DeltaForceClient")) 
	{
		NSLog(@"小罪ADD: systemhook: DeltaForceClient 启动！：%s", gExecutablePath);

		//return;
		
		
		// Unset DYLD_INSERT_LIBRARIES attempt at making jailbreak detection harder
		const char *dyldInsertLibraries = getenv("DYLD_INSERT_LIBRARIES");
		if (dyldInsertLibraries) 
		{
			unsetenv("DYLD_INSERT_LIBRARIES");
			NSLog(@"小罪ADD: systemhook: unsetenv DYLD_INSERT_LIBRARIES success,getenv(DYLD_INSERT_LIBRARIES):%s",getenv("DYLD_INSERT_LIBRARIES"));
		}

		const char *SafeModestr = getenv("_SafeMode");
		if (SafeModestr) 
		{
			unsetenv("_SafeMode");
			NSLog(@"小罪ADD: systemhook: unsetenv _SafeMode success");
		}

		const char *MSSafeModestr = getenv("_MSSafeMode");
		if (MSSafeModestr) 
		{
			unsetenv("_MSSafeMode");
			NSLog(@"小罪ADD: systemhook: unsetenv MSSafeModestr success");
		}

		const char *DISABLE_TWEAKSstr = getenv("DISABLE_TWEAKS");
		if (DISABLE_TWEAKSstr) 
		{
			unsetenv("DISABLE_TWEAKS");
			NSLog(@"小罪ADD: systemhook: unsetenv DISABLE_TWEAKSstr success");
		}

		return;

		gFullyDebugged = true;
		if (jbclient_process_checkinnew(&JB_RootPath, &JB_BootUUID, &JB_SandboxExtensions, &gFullyDebugged, NULL) == 0) 
		{
			//consume_tokenized_sandbox_extensions(JB_SandboxExtensions);
		}

		NSLog(@"小罪ADD: systemhook: DeltaForceClient jbclient_process_checkinnew：JB_RootPath:%s,JB_BootUUID:%s,JB_SandboxExtensions:%s,gFullyDebugged:%d", JB_RootPath, JB_BootUUID, JB_SandboxExtensions, gFullyDebugged);


		/*
		// Hook task_get_exception_ports
   		int ret = DobbyHook((void *)task_get_exception_ports,(void *)replaced_task_get_exception_ports, (void **)&original_task_get_exception_ports);
		NSLog(@"小罪ADD: [Dobby] hook task_get_exception_ports: %s", ret == 0 ? "success" : "failed");
		
    	// Hook task_get_special_port
    	//ret = DobbyHook((void *)task_get_special_port, (void *)replaced_task_get_special_port, (void **)&original_task_get_special_port);
		//NSLog(@"小罪ADD: [Dobby] hook task_get_special_port: %s", ret == 0 ? "success" : "failed");

		// Hook thread_get_state
    	ret = DobbyHook((void *)thread_get_state, (void *)replaced_thread_get_state,(void **)&original_thread_get_state);
		NSLog(@"小罪ADD: [Dobby] hook thread_get_state: %s", ret == 0 ? "success" : "failed");

		//ret = DobbyHook(xpc_dictionary_create_empty,(void *)hooked_xpc_dictionary_create_empty,(void **)&orig_xpc_dictionary_create_empty);
		//NSLog(@"小罪ADD: [Dobby] hook hooked_xpc_dictionary_create_empty: %s", ret == 0 ? "success" : "failed");

		// Hook task_info
   		//ret = DobbyHook((void *)task_info,(void *)replaced_task_info, (void **)&original_task_info);
		//NSLog(@"小罪ADD: [Dobby] hook task_info: %s", ret == 0 ? "success" : "failed");
		*/
		
		/*
		ret = DobbyHook((void *)stat, (void *)hooked_stat, (void **)&orig_stat);
        NSLog(@"小罪ADD: [Dobby] hook stat: %s", ret == 0 ? "success" : "failed");

		ret = DobbyHook((void *)access, (void *)hooked_access, (void **)&orig_access);
        NSLog(@"小罪ADD: [Dobby] hook access: %s", ret == 0 ? "success" : "failed");

		// rename
        ret = DobbyHook((void *)rename, (void *)hooked_rename, (void **)&orig_rename);
        NSLog(@"小罪ADD: [Dobby] hook rename: %s", ret == 0 ? "success" : "failed");

		ret = DobbyHook((void *)open, (void *)hooked_open, (void **)&orig_open);
        NSLog(@"小罪ADD: [Dobby] hook open: %s", ret == 0 ? "success" : "failed");

		// 环境变量
        ret = DobbyHook((void *)getenv, (void *)hooked_getenv, (void **)&orig_getenv);
        NSLog(@"小罪ADD: [Dobby] hook getenv: %s", ret == 0 ? "success" : "failed");

		ret = DobbyHook((void *)lstat, (void *)hooked_lstat, (void **)&orig_lstat);
        NSLog(@"小罪ADD: [Dobby] hook lstat: %s", ret == 0 ? "success" : "failed");

		ret = DobbyHook((void *)fopen, (void *)hooked_fopen, (void **)&orig_fopen);
        NSLog(@"小罪ADD: [Dobby] hook fopen: %s", ret == 0 ? "success" : "failed");

		// mkdir
        ret = DobbyHook((void *)mkdir, (void *)hooked_mkdir, (void **)&orig_mkdir);
        NSLog(@"小罪ADD: [Dobby] hook mkdir: %s", ret == 0 ? "success" : "failed");

		// rmdir
        ret = DobbyHook((void *)rmdir, (void *)hooked_rmdir, (void **)&orig_rmdir);
        NSLog(@"小罪ADD: [Dobby] hook rmdir: %s", ret == 0 ? "success" : "failed");

		//ret = DobbyHook((void *)dladdr, (void *)hooked_dladdr, (void **)&orig_dladdr); //这个好像也会直接三方
		//NSLog(@"小罪ADD: [Dobby] hook dladdr: %s", ret == 0 ? "success" : "failed");
		
		*/

		//ret = DobbyHook((void *)proc_regionfilename, (void *)hooked_proc_regionfilename, (void **)&orig_proc_regionfilename);
		//NSLog(@"小罪ADD: [Dobby] hook proc_regionfilename: %s", ret == 0 ? "success" : "failed");

		while(!Imageaddress)
		{
			Imageaddress = Get_Imageaddress_base();
		}
		
		while(!tersafeadd)
		{
			tersafeadd = Get_tersafe_base();
		}
	
		NSLog(@"小罪ADD: systemhook: Imageaddress:%lx,Read_Long(Imageaddress):%lx",Imageaddress,Read_Long(Imageaddress));
		NSLog(@"小罪ADD: systemhook: tersafeadd:%lx,Read_Long(tersafeadd):%lx",tersafeadd,Read_Long(tersafeadd));

		pthread_t thread2;
        pthread_create(&thread2, NULL, duquthread, NULL);

		return;

		
	}

	}

	/***** roothide specific ****/
	roothide_init();
	/***** roothide specific ****/

	// Under normal circumstances, dyldhook will have already handled the check-in, so get the check-in information from the __jbinfo section
	// For more information on the check-in process, check the comments in dyldhook
	if (parse_dyldhook_jbinfo(&JB_RootPath, &JB_BootUUID, &JB_SandboxExtensions, &gFullyDebugged) != 0) {
		// If under any circumstances dyldhook has *not* performed a check-in, do it now
		// This code path is taken inside xpcproxy on iOS 16, because launchd apparently no longer passes it a bootstrap port
		if (jbclient_process_checkin(&JB_RootPath, &JB_BootUUID, &JB_SandboxExtensions, &gFullyDebugged, NULL) == 0) {
			consume_tokenized_sandbox_extensions(JB_SandboxExtensions);
		}
		else {
			// If neither dyldhook nor systemhook managed to perform the check-in, something is very wrong and the best thing we can do is bail out
			// Should realistically never happen though
			return;
		}
	}

	// Unset DYLD_INSERT_LIBRARIES, but only if systemhook itself is the only thing contained in it
	// Feeable attempt at making jailbreak detection harder
	const char *dyldInsertLibraries = getenv("DYLD_INSERT_LIBRARIES");
	if (dyldInsertLibraries) {
		if (!strcmp(dyldInsertLibraries, HOOK_DYLIB_PATH)) {
			unsetenv("DYLD_INSERT_LIBRARIES");
		}
	}

	// On iOS 26+, hooks have to be applied through hookd
	if (__builtin_available(iOS 19.0, *)) {

		// If available, use jbclient_mach_hookd_send_msg inside dyld instead...
		// The reason for this is that dyldhook in itself is fully self contained without calling any external code
		// We want to make sure no external code is invoked when some binary calls vm_protect
		// This is mainly due to the fact if the binary is trying to remove the executable flag of a page our logic depends on, the binary will crash
		// Frida is notorious for this, it hooks something in libsystem in every process it injects to
		// Alternatively we could also
		// - Implement inline mach_msg* syscalls into systemhook
		// - Refactor all logic involving hookd into it's own library and implement the inline syscalls there
		// But for now this works, the only problem could be something trying to hook a page in dyld itself....
		void *dyld_jbclient_mach_hookd_send_msg = litehook_find_symbol(get_dyld_mach_header(), "_jbclient_mach_hookd_send_msg");
		if (dyld_jbclient_mach_hookd_send_msg) {
			hookd_send_msg = dyld_jbclient_mach_hookd_send_msg;
		}

/**************************** roothide specfic **********************/
		if(!dyld_jbclient_mach_hookd_send_msg) {
			extern int inline_jbclient_mach_hookd_send_msg(struct hookd_mach_msg *hookdMsg, struct hookd_mach_msg_reply *hookdReply);
			hookd_send_msg = inline_jbclient_mach_hookd_send_msg;
		}
/********************************************************************/

		if (process_requires_hookd()) {
			litehook_hook_memory = litehook_hook_memory_hookd;
			litehook_hook_function(mach_vm_protect, mach_vm_protect_fixed);
			init_hookd_external_support();
		}
	}

	// Apply posix_spawn / execve hooks
	if (__builtin_available(iOS 16.0, *)) {
		litehook_hook_function(__posix_spawn, __posix_spawn_hook);
		litehook_hook_function(__execve,      __execve_hook);
	}
	else {
		// On iOS 15 there is a way to hook posix_spawn and execve without doing instruction replacements
		// Unfortunately Apple decided to remove these in iOS 16 :(

		void **posix_spawn_with_filter = litehook_find_dsc_symbol("/usr/lib/system/libsystem_kernel.dylib", "_posix_spawn_with_filter");
		void **execve_with_filter      = litehook_find_dsc_symbol("/usr/lib/system/libsystem_kernel.dylib", "_execve_with_filter");

		*posix_spawn_with_filter = __posix_spawn_hook_with_filter;
		*execve_with_filter      = __execve_hook;
	}

	// Hook the dyld_shared_cache __fcntl to jump to the dyld __fcntl instead
	// This makes it so that library validation is also bypassed if someone calls fcntl in userspace to attach a signature manually
	void *dyld___fcntl = litehook_find_symbol(get_dyld_mach_header(), "___fcntl");
	extern int __fcntl(int fd, int op, ... /* arg */ );
	litehook_hook_function(__fcntl, dyld___fcntl);

	// Initialize stuff neccessary for sandbox_apply hook
	gLibSandboxHandle = dlopen("/usr/lib/libsandbox.1.dylib", RTLD_FIRST | RTLD_LOCAL | RTLD_LAZY);
	sandbox_apply_orig = dlsym(gLibSandboxHandle, "sandbox_apply");

	// Apply dyld hooks
	void ***gDyldPtr = litehook_find_dsc_symbol("/usr/lib/system/libdyld.dylib", "__ZN5dyld45gDyldE");
	if (gDyldPtr) {
		// TODO: Maybe we can just rebind sandbox_apply instead?
		dyld_hook_routine(*gDyldPtr, 17, (void *)&dyld_dlsym_hook, (void **)&dyld_dlsym_orig, 0x839D);
	} else {
		void ***gAPIsPtr = litehook_find_dsc_symbol("/usr/lib/system/libdyld.dylib", "__ZN5dyld45gAPIsE");
		if (gAPIsPtr) {
			dyld_hook_routine(*gAPIsPtr, 16, (void *)&dyld_dlsym_hook, (void **)&dyld_dlsym_orig, 0x839D);
		}
	}


/*************************** roothide *************************/
/* after unsandboxing jbroot and applying library-trust-hook */
roothide_init_with_checkin(JB_RootPath); // will hook dlopen* if necessary
/*************************** roothide ************************/


#ifdef __arm64e__
	// Since pages have been modified in this process, we need to load forkfix to ensure forking will work
	// Optimization: If the process cannot fork at all due to sandbox, we don't need to do anything
	if (sandbox_check(getpid(), "process-fork", SANDBOX_CHECK_NO_REPORT, NULL) == 0) {
		dlopen(JBROOT_PATH("/basebin/forkfix.dylib"), RTLD_NOW);
	}
#endif

	if (load_executable_path() == 0) {
		// Load rootlesshooks / watchdoghook when neccessary
		if (!strcmp(gExecutablePath, "/usr/sbin/cfprefsd") ||
			!strcmp(gExecutablePath, "/System/Library/CoreServices/SpringBoard.app/SpringBoard") ||
			!strcmp(gExecutablePath, "/usr/libexec/lsd")) {
			dlopen(JBROOT_PATH("/basebin/roothidehooks.dylib"), RTLD_NOW);
		}
		else if (!strcmp(gExecutablePath, "/usr/libexec/watchdogd")) {
			dlopen(JBROOT_PATH("/basebin/watchdoghook.dylib"), RTLD_NOW);
		}

		// ptrace hook to allow attaching a debugger to processes that systemhook did not inject into
		// e.g. allows attaching debugserver to an app where tweak injection has been disabled via choicy
		// since we want to keep hooks minimal and debugserver is the only thing I can think of that would
		// call ptrace and expect it to allow invalid pages, we only hook it in debugserver
		// this check is a bit shit since we rely on the name of the binary, but who cares ¯\_(ツ)_/¯
		if (string_has_suffix(gExecutablePath, "/debugserver")) {
			litehook_hook_function(ptrace, ptrace_hook);
		}

#ifndef __arm64e__
		// On arm64, writing to executable pages removes CS_VALID from the csflags of the process
		// These hooks are neccessary to get the system to behave with this (since multiple system APIs check for CS_VALID and produce failures if it's not set)
		// They are ugly but needed
		litehook_hook_function(csops, csops_hook);
		litehook_hook_function(csops_audittoken, csops_audittoken_hook);
		if (__builtin_available(iOS 16.0, *)) {
			litehook_hook_function(necp_match_policy, necp_match_policy_hook);
			litehook_hook_function(necp_open, necp_open_hook);
			litehook_hook_function(necp_client_action, necp_client_action_hook);
			litehook_hook_function(necp_session_open, necp_session_open_hook);
			litehook_hook_function(necp_session_action, necp_session_action_hook);
		}
#endif


/******************* roothide *****************/
roothide_init_with_executable(gExecutablePath);
/******************* roothide ****************/


		// Load tweaks if desired
		// We can hardcode /var/jb here since if it doesn't exist, loading TweakLoader.dylib is not going to work anyways
		if (should_enable_tweaks()) {
			const char *tweakLoaderPath = JBROOT_PATH("/usr/lib/TweakLoader.dylib");
			if (access(tweakLoaderPath, F_OK) == 0) {
				void *tweakLoaderHandle = dlopen(tweakLoaderPath, RTLD_NOW);
				if (tweakLoaderHandle != NULL) {
					dlclose(tweakLoaderHandle);
				}
			}
		}

#ifndef __arm64e__
		// Feeable attempt at adding back CS_VALID
		jbclient_cs_revalidate();
#endif
	}
}
