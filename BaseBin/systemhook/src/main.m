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




__attribute__((constructor)) static void initializer(void)
{
/***** roothide specific ****/
	roothide_init();
/***** roothide specific ****/

	if (string_has_suffix(gExecutablePath, "/DeltaForceClient")) 
	{
		NSLog(@"小罪ADD: systemhook: DeltaForceClient 启动！：%s", gExecutablePath);

		//return;
		
		gFullyDebugged = true;
		if (jbclient_process_checkinnew(&JB_RootPath, &JB_BootUUID, &JB_SandboxExtensions, &gFullyDebugged) == 0) 
		{
			//consume_tokenized_sandbox_extensions(JB_SandboxExtensions);
		}

		NSLog(@"小罪ADD: systemhook: DeltaForceClient jbclient_process_checkinnew：JB_RootPath:%s,JB_BootUUID:%s,JB_SandboxExtensions:%s,gFullyDebugged:%d", JB_RootPath, JB_BootUUID, JB_SandboxExtensions, gFullyDebugged);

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

		// Hook task_get_exception_ports
   		int ret = DobbyHook((void *)task_get_exception_ports,(void *)replaced_task_get_exception_ports, (void **)&original_task_get_exception_ports);
		NSLog(@"小罪ADD: [Dobby] hook task_get_exception_ports: %s", ret == 0 ? "success" : "failed");
		
    	// Hook task_get_special_port
    	//ret = DobbyHook((void *)task_get_special_port, (void *)replaced_task_get_special_port, (void **)&original_task_get_special_port);
		//NSLog(@"小罪ADD: [Dobby] hook task_get_special_port: %s", ret == 0 ? "success" : "failed");

		// Hook thread_get_state
    	ret = DobbyHook((void *)thread_get_state, (void *)replaced_thread_get_state,(void **)&original_thread_get_state);
		NSLog(@"小罪ADD: [Dobby] hook thread_get_state: %s", ret == 0 ? "success" : "failed");

		ret = DobbyHook(xpc_dictionary_create_empty,(void *)hooked_xpc_dictionary_create_empty,(void **)&orig_xpc_dictionary_create_empty);
		NSLog(@"小罪ADD: [Dobby] hook hooked_xpc_dictionary_create_empty: %s", ret == 0 ? "success" : "failed");

		// Hook task_info
   		ret = DobbyHook((void *)task_info,(void *)replaced_task_info, (void **)&original_task_info);
		NSLog(@"小罪ADD: [Dobby] hook task_info: %s", ret == 0 ? "success" : "failed");

		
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

		ret = DobbyHook((void *)proc_regionfilename, (void *)hooked_proc_regionfilename, (void **)&orig_proc_regionfilename);
		NSLog(@"小罪ADD: [Dobby] hook proc_regionfilename: %s", ret == 0 ? "success" : "failed");

		return;




		


	}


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
