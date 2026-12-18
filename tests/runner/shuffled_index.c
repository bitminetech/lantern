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

enum { CASES = 128, BYTES = 80 };
struct vector { uint8_t data[BYTES]; };

static int load_cases(FILE *csv, struct vector *cases) {
    for (unsigned i = 0; i < CASES; i++) {
        const unsigned n = BYTES;
        for (unsigned j = 0; j < n; j++) {
            unsigned v;
            if (fscanf(csv, "%u", &v) != 1 || v > 255) return 0;
            cases[i].data[j] = (uint8_t)v;
            if (j+1 < n && fgetc(csv) != ',') return 0;
        }
    }
    return fscanf(csv, " %*c") == EOF && !ferror(csv);
}

static int check(const struct vector *cases, uint8_t *body, unsigned expected) {
    const size_t page = page_size();
    uint8_t *src = allocate_guarded(page), *dst = allocate_guarded(page);
    if (!src || !dst || page < 128 || !protect(dst+page, page, 1, 0)) return 0;
    for (unsigned i = 0; i < CASES; i++) {
        const uint8_t *data = cases[i].data;
        uint8_t *index = src+page+((i & 1) ? 0 : page-48);
        uint8_t *work = dst+page+((i & 1) ? 0 : page-8);
        uint8_t *out = dst+page+((i & 1) ? page-8 : 0);
        if (!protect(src+page, page, 1, 0)) return 0;
        memcpy(index, data, 48);
        if (!protect(src+page, page, 0, 0)) return 0;
        const uint8_t paint = (uint8_t)(i * 37 + 1);
        memset(dst+page, paint, page);
        uint64_t capacity = 8, status;
        memcpy(work, &capacity, 8);
        memcpy(&status, data+expected, 8);
        struct abi_ctx ctx = { .fn = (uintptr_t)body, .paint = 4096,
            .arg = {(uintptr_t)index, (uintptr_t)(index+8), (uintptr_t)(index+16),
                    (uintptr_t)work, (uintptr_t)out} };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t bound = 832 + 48;
#elif defined(__aarch64__)
        const uint64_t bound = 736 + 32;
#else
        const uint64_t bound = 800 + 32;
#endif
        if (ctx.status != status || ctx.fault || !ctx.stack || ctx.stack > bound ||
            memcmp(work, &capacity, 8) || (!status && memcmp(out, data+expected+8, 8))) {
            fprintf(stderr, "shuffle %u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64
                    "\n", i, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        for (size_t k = 0; k < page; k++) {
            uint8_t *p = dst+page+k;
            if (p >= work && p < work+8) continue;
            if ((status || p < out || p >= out+8) && *p != paint) return 0;
        }
    }
    release(src, page);
    release(dst, page);
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    unsigned expected = !strcmp(argv[3], "mainnet") ? 48 : !strcmp(argv[3], "minimal") ? 64 : 0;
    if (!expected) return 2;
    static struct vector cases[CASES];
    FILE *vectors = fopen(argv[1], "rb"), *code = fopen(argv[2], "rb");
    if (!vectors || !code || !load_cases(vectors, cases)) return 2;
    const size_t page = page_size();
    for (unsigned fork = 0; fork < 8; fork++) {
        uint64_t info[4];
        if (fread(info, sizeof *info, 4, code) != 4) return 2;
        size_t off = info[0], n = info[1], delta = info[2], m = info[3];
        if (off >= 4096 || !n || n > 1200 || delta < n || delta > (1u<<27) || !m || m > 4096) return 2;
        size_t span = (off+delta+m+page-1)/page*page;
        uint8_t *map = allocate_guarded(span);
        if (!map) return 2;
        uint8_t *body = map + span + off;
        if (!protect(map+span, span, 1, 0) || fread(body, 1, n, code) != n ||
            fread(body+delta, 1, m, code) != m || !protect(map+span, span, 0, 1)) return 2;
#if defined(__riscv)
        const size_t entry = 64;
#elif defined(__aarch64__)
        const size_t entry = 96;
#else
        const size_t entry = 80;
#endif
        if (n <= entry || !check(cases, body+entry, expected)) return 1;
        release(map, span);
    }
    if (fgetc(code) != EOF || ferror(code)) return 2;
    fclose(code);
    fclose(vectors);
    printf("%u guarded shuffle calls passed\n", CASES*8);
    return 0;
}
