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

enum { CASES = 32, BYTES = 5192 };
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

static uint64_t word(const uint8_t *p) {
    uint64_t x;
    memcpy(&x, p, 8);
    return x;
}

static int check(const struct vector *cases, uint8_t *body, unsigned expected) {
    const size_t page = page_size();
    uint8_t *src = allocate_guarded(page), *dst = allocate_guarded(page), *tmp = allocate_guarded(page);
    if (!src || !dst || !tmp || page < 2600 || !protect(dst+page, page, 1, 0) ||
        !protect(tmp+page, page, 1, 0)) return 0;
    for (unsigned i = 0; i < CASES; i++) {
        const uint8_t *data = cases[i].data;
        uint64_t n = word(data), capacity = word(data+40), size = word(data+48), status = word(data+expected);
        if (capacity < 8 || capacity > page || size < 8 || size > page ||
            (!status && (n > 320 || 24+8*n > size || 8+32*((n+255)/256) > capacity))) return 0;
        uint8_t *count = src+page+((i & 1) ? 0 : page-40);
        uint8_t *work = tmp+page+((i & 1) ? 0 : page-capacity);
        uint8_t *out = dst+page+((i & 1) ? page-size : 0);
        if (!protect(src+page, page, 1, 0)) return 0;
        memcpy(count, data, 40);
        if (!protect(src+page, page, 0, 0)) return 0;
        const uint8_t paint = (uint8_t)(i * 37 + 1);
        memset(dst+page, paint, page);
        memset(tmp+page, paint, page);
        memcpy(work, &capacity, 8);
        memcpy(out, &size, 8);
        struct abi_ctx ctx = { .fn = (uintptr_t)body, .paint = 4096,
            .arg = {(uintptr_t)count, (uintptr_t)(count+8), (uintptr_t)work, (uintptr_t)out} };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t bound = 832 + 48;
#elif defined(__aarch64__)
        const uint64_t bound = 736 + 32;
#else
        const uint64_t bound = 800 + 32;
#endif
        if (ctx.status != status || ctx.fault || !ctx.stack || ctx.stack > bound ||
            word(work) != capacity || word(out) != size ||
            (!status && (word(out+8) != 24 || word(out+16) != n || memcmp(out+24, data+expected+8, 8*n)))) {
            fprintf(stderr, "permutation %u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64
                    "\n", i, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        for (size_t k = 0; k < page; k++) {
            uint8_t *p = dst+page+k, *q = tmp+page+k;
            if ((p < out || p >= out+(status ? 8 : 24+8*n)) && *p != paint) return 0;
            if ((q < work || q >= work+(status ? 8 : 8+32*((n+255)/256))) && *q != paint) return 0;
        }
    }
    release(src, page);
    release(dst, page);
    release(tmp, page);
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    unsigned expected = !strcmp(argv[3], "mainnet") ? 56 : !strcmp(argv[3], "minimal") ? 2624 : 0;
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
        const size_t entry = 464;
#elif defined(__aarch64__)
        const size_t entry = 400;
#else
        const size_t entry = 384;
#endif
        if (n <= entry || !check(cases, body+entry, expected)) return 1;
        release(map, span);
    }
    if (fgetc(code) != EOF || ferror(code)) return 2;
    fclose(code);
    fclose(vectors);
    printf("%u guarded permutation calls passed\n", CASES*8);
    return 0;
}
