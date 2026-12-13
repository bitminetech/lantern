#if defined(__linux__)
#define _GNU_SOURCE
#endif
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <sys/mman.h>
#include <unistd.h>
#endif

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
};
CORE_ABI void abi_call(struct abi_ctx *ctx);
static int check_controls(struct abi_ctx *ctx, unsigned variant) {
#if defined(__x86_64__)
    uint32_t mxcsr, before_mxcsr, after_mxcsr;
    uint16_t x87, before_x87, after_x87;
    __asm__ volatile ("stmxcsr %0; fnstcw %1" : "=m"(mxcsr), "=m"(x87));
    before_mxcsr = (mxcsr & ~UINT32_C(0x6000)) | (variant ? 0x4000 : 0x2000);
    before_x87 = (uint16_t)((x87 & ~0x0c00) | (variant ? 0x0800 : 0x0400));
    __asm__ volatile ("ldmxcsr %0; fldcw %1" :: "m"(before_mxcsr), "m"(before_x87) : "memory");
    abi_call(ctx);
    __asm__ volatile ("stmxcsr %0; fnstcw %1" : "=m"(after_mxcsr), "=m"(after_x87));
    __asm__ volatile ("ldmxcsr %0; fldcw %1" :: "m"(mxcsr), "m"(x87) : "memory");
    return after_mxcsr == before_mxcsr && after_x87 == before_x87;
#elif defined(__aarch64__)
    uint64_t fpcr, before_fpcr, after_fpcr, fpsr, before_fpsr, after_fpsr;
    __asm__ volatile ("mrs %0, fpcr\n\tmrs %1, fpsr" : "=r"(fpcr), "=r"(fpsr));
    before_fpcr = (fpcr & ~UINT64_C(0xc00000)) | (variant ? 0x800000 : 0x400000);
    before_fpsr = variant ? 0x19 : 0x12;
    __asm__ volatile ("msr fpcr, %0\n\tmsr fpsr, %1" :: "r"(before_fpcr), "r"(before_fpsr) : "memory");
    abi_call(ctx);
    __asm__ volatile ("mrs %0, fpcr\n\tmrs %1, fpsr" : "=r"(after_fpcr), "=r"(after_fpsr));
    __asm__ volatile ("msr fpcr, %0\n\tmsr fpsr, %1" :: "r"(fpcr), "r"(fpsr) : "memory");
    return after_fpcr == before_fpcr && after_fpsr == before_fpsr;
#elif defined(__riscv)
    unsigned long fcsr, before = variant ? 0x59 : 0x32, after;
    __asm__ volatile ("csrrw %0, fcsr, %1" : "=r"(fcsr) : "r"(before) : "memory");
    abi_call(ctx);
    __asm__ volatile ("csrrw %0, fcsr, %1" : "=r"(after) : "r"(fcsr) : "memory");
    return after == before;
#endif
}

#if defined(_WIN32)
static int writable(uint8_t *data, size_t size) {
    DWORD previous;
    return VirtualProtect(data, size, PAGE_READWRITE, &previous) != 0;
}

static int read_only(uint8_t *data, size_t size) {
    DWORD previous;
    return VirtualProtect(data, size, PAGE_READONLY, &previous) != 0;
}
#else
static int writable(uint8_t *data, size_t size) {
    return mprotect(data, size, PROT_READ | PROT_WRITE) == 0;
}

static int read_only(uint8_t *data, size_t size) {
    return mprotect(data, size, PROT_READ) == 0;
}
#endif


struct zero_case { size_t length; uint8_t seed; };
#include "zero_vectors.h"

static int invoke(void *entry, const uint64_t *length, uint8_t *dst, unsigned position) {
    struct abi_ctx ctx = {
        .fn = (uintptr_t)entry,
        .arg = { (uintptr_t)length, (uintptr_t)dst },
        .paint = 512,
    };
#if defined(__x86_64__)
    const uint64_t limit = 48 + 8;
#else
    const uint64_t limit = 32;
#endif
    int controls = check_controls(&ctx, position);
    if (controls && !ctx.fault && !ctx.status && ctx.stack <= limit) return 1;
    fprintf(stderr, "status=%llu ABI faults=%#llx stack=%llu controls=%d\n",
            (unsigned long long)ctx.status, (unsigned long long)ctx.fault,
            (unsigned long long)ctx.stack, controls);
    return 0;
}

static int mapped_vectors(const char *path) {
    uint8_t bytes[128];
    FILE *fp = fopen(path, "rb");
    if (!fp) return 0;
    size_t size = fread(bytes, 1, sizeof bytes, fp);
    int complete = feof(fp) && !ferror(fp);
    fclose(fp);
    if (!complete || !size) return 0;
#if defined(_WIN32)
    SYSTEM_INFO sys;
    GetSystemInfo(&sys);
    const size_t page = sys.dwPageSize;
    void *code = VirtualAlloc(NULL, page, MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
    uint8_t *data = VirtualAlloc(NULL, 6 * page, MEM_COMMIT | MEM_RESERVE, PAGE_NOACCESS);
    if (!code || !data) return 0;
    memcpy(code, bytes, size);
    DWORD previous;
    if (!VirtualProtect(code, page, PAGE_EXECUTE_READ, &previous) ||
        !FlushInstructionCache(GetCurrentProcess(), code, size)) return 0;
#else
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    void *code = mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *data = mmap(NULL, 6 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED || data == MAP_FAILED) return 0;
    memcpy(code, bytes, size);
    __builtin___clear_cache(code, (char *)code + size);
    if (mprotect(code, page, PROT_READ | PROT_EXEC)) return 0;
#endif

    uint8_t *input = data + page;
    uint8_t *output = data + 4 * page;
    if (page < 4096 || !writable(output, page)) return 0;
    size_t cases = 0;
    for (size_t i = 0; i < sizeof zero_cases / sizeof zero_cases[0]; ++i) {
        const size_t length = zero_cases[i].length;
        const uint8_t seed = zero_cases[i].seed;
        for (unsigned position = 0; position < 2; ++position) {
            size_t start = position ? page - ((length + 7) & ~(size_t)7) : 0;
            uint64_t *length_word = (uint64_t *)(input + (position ? page - 8 : 0));
            if (!writable(input, page)) return 0;
            memset(input, 0xc3, page);
            *length_word = length;
            if (!read_only(input, page)) return 0;
            for (size_t j = 0; j < page; ++j) output[j] = (uint8_t)(seed + 31 * j);
            if (!invoke(code, length_word, output + start, position)) return 0;
            for (size_t j = 0; j < page; ++j) {
                uint8_t expected = j >= start && j - start < length ? 0 : (uint8_t)(seed + 31 * j);
                if (output[j] != expected) {
                    fprintf(stderr, "length=%zu start=%zu seed=%u mismatch at %zu\n",
                            length, start, seed, j);
                    return 0;
                }
            }
            if (*length_word != length) return 0;
            ++cases;
        }
    }
    if (!writable(input, page)) return 0;
    uint64_t *empty = (uint64_t *)(input + page - 8);
    *empty = 0;
    if (!read_only(input, page) || !invoke(code, empty, (uint8_t *)empty, 0) || *empty) return 0;
    ++cases;
#if defined(_WIN32)
    VirtualFree(code, 0, MEM_RELEASE);
    VirtualFree(data, 0, MEM_RELEASE);
#else
    munmap(code, page);
    munmap(data, 6 * page);
#endif
    printf("%zu guarded zero leaf cases passed\n", cases);
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    if (mapped_vectors(argv[1])) return 0;
    fprintf(stderr, "zero leaf vectors failed for %s\n", argv[1]);
    return 1;
}
