#if defined(__linux__)
#define _GNU_SOURCE
#endif
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#endif
#include <inttypes.h>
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
CORE_ABI void abi_call(struct abi_ctx *);

static size_t page_size(void) {
#if defined(_WIN32)
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    return info.dwPageSize;
#else
    return (size_t)sysconf(_SC_PAGESIZE);
#endif
}

static uint8_t *allocate_guarded(size_t page) {
#if defined(_WIN32)
    return VirtualAlloc(NULL, 3 * page, MEM_RESERVE | MEM_COMMIT, PAGE_NOACCESS);
#else
    void *region = mmap(NULL, 3 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return region == MAP_FAILED ? NULL : region;
#endif
}

static int protect(uint8_t *base, size_t page, int writable, int executable) {
#if defined(_WIN32)
    DWORD previous;
    DWORD mode = executable ? PAGE_EXECUTE_READ : writable ? PAGE_READWRITE : PAGE_READONLY;
    if (!VirtualProtect(base, page, mode, &previous)) return 0;
    return !executable || FlushInstructionCache(GetCurrentProcess(), base, page) != 0;
#else
    int mode = PROT_READ | (writable ? PROT_WRITE : 0) | (executable ? PROT_EXEC : 0);
    if (mprotect(base, page, mode) != 0) return 0;
    if (executable) __builtin___clear_cache((char *)base, (char *)base + page);
    return 1;
#endif
}

static void release(uint8_t *base, size_t page) {
#if defined(_WIN32)
    (void)page;
    VirtualFree(base, 0, MEM_RELEASE);
#else
    munmap(base, 3 * page);
#endif
}

static int check_vector(const uint64_t *v, unsigned placement, int minimal, uint8_t *code,
                        uint8_t **regions, size_t page) {
    uint8_t *buf[4];
    const size_t sizes[] = {v[2] + v[3] + 544, 96, 96, 1928};
    for (unsigned i = 0; i < 4; ++i) {
        uint8_t *p = regions[i+1] + page;
        if (!protect(p, page, 1, 0)) return 0;
        memset(p, placement == 0 ? 0xa7 : 0x5c, page);
        buf[i] = p + (placement == 0 ? 0 : placement == 1 ? page - sizes[i] : 88);
    }
    memcpy(buf[0] + 8, v, 8);
    memcpy(buf[0] + 88, v + 2, 8);
    memcpy(buf[0] + v[2] + (minimal ? 392 : 448), v + 3, 8);
    memcpy(buf[0] + v[2] + v[3] + 8, v + 6, 32);
    memcpy(buf[3] + 984, v + 10, 32);
    memcpy(buf[3] + 1016, v + 1, 8);
    memcpy(buf[1], v + 14, 64);
    memcpy(buf[2], v + 22, 32);
    memcpy(buf[1] + 64, v + 26, 32);
    memcpy(buf[2] + 64, v + 30, 32);
    memcpy(buf[3] + 952, v + 34, 32);
    for (unsigned i = 1; i < 5; ++i)
        if (!protect(regions[i] + page, page, 0, 0)) return 0;
#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)code,
        .arg = {(uintptr_t)buf[0], v[4] ? (uintptr_t)buf[1] : 0,
                v[5] ? (uintptr_t)buf[2] : 0, (uintptr_t)buf[3]},
        .paint = 4096,
    };
    abi_call(&ctx);
    return ctx.status == v[38 + minimal] && ctx.fault == 0 && ctx.stack == call_frame;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fputs("usage: validate-merge-block VECTORS LINKED_BODY PRESET\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < 4096) return 2;
    uint8_t *regions[5];
    for (unsigned i = 0; i < 5; ++i) {
        regions[i] = allocate_guarded(page);
        if (!regions[i] || !protect(regions[i] + page, page, 1, 0)) return 2;
    }
    uint8_t *body = regions[0] + page;
    size_t length = fread(body, 1, page, code);
    if (!feof(code) || ferror(code) || length == 0 ||
        !protect(body, page, 0, 1)) return 2;
    fclose(code);

    int minimal = strcmp(argv[3], "minimal") == 0;
    if (!minimal && strcmp(argv[3], "mainnet") != 0) return 2;
    char line[1024];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        uint64_t v[40];
        char *s = line;
        for (int i = 0; i < 40; ++i) {
            int n = 0;
            if (sscanf(s, "%" SCNu64 "%n", &v[i], &n) != 1 || s[n] != (i < 39 ? ',' : '\n'))
                return 2;
            s += n + 1;
        }
        if (*s || v[2] > 232 || v[3] > 648) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(v, placement, minimal, body, regions, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "validate-merge-block", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 848u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 5; ++i) release(regions[i], page);
    printf("%u %s vectors passed with guarded read-only arguments\n", count, "validate-merge-block");
    return 0;
}
