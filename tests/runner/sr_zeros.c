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

enum { BYTES = 41 * 32, CASES = 16 };

static int check(FILE *csv, FILE *code, uint8_t *body) {
    uint8_t roots[BYTES], table[BYTES];
    for (unsigned i = 0; i < BYTES; i++) {
        unsigned pos, b;
        if (fscanf(csv, "%u,%u ", &pos, &b) != 2 || pos != i || b > 255) return 0;
        roots[i] = (uint8_t)b;
    }
    if (fgetc(csv) != EOF || ferror(csv) || fread(table, 1, BYTES, code) != BYTES ||
        memcmp(roots, table, BYTES)) return 0;
    size_t page = page_size();
    uint8_t *src = allocate_guarded(page), *dst = allocate_guarded(page);
    if (!src || !dst || page < BYTES || !protect(dst+page, page, 1, 0)) return 0;
    for (unsigned index = 0; index < CASES; index++) {
        uint8_t *in = src+page + ((index & 1) ? page-BYTES : 0);
        uint8_t *out = dst+page + ((index & 2) ? page-BYTES : 0);
        uint8_t seed = (uint8_t)(85 * (index >> 2));
        if (!protect(src+page, page, 1, 0)) return 0;
        memset(src+page, seed ^ 0xff, page);
        memcpy(in, table, BYTES);
        if (!protect(src+page, page, 0, 0)) return 0;
        memset(dst+page, seed, page);
        struct abi_ctx ctx = { .fn = (uintptr_t)body,
            .arg = {(uintptr_t)in, (uintptr_t)out}, .paint = 4096 };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t depth = 56;
#else
        const uint64_t depth = 32;
#endif
        if (ctx.status || ctx.fault || ctx.stack != depth || memcmp(out, roots, BYTES)) {
            fprintf(stderr, "zero roots case %u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64 "\n",
                    index, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        for (uint8_t *q = dst+page; q < dst+2*page; q++)
            if ((q < out || q >= out+BYTES) && *q != seed) return 0;
    }
    release(src, page);
    release(dst, page);
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *vectors = fopen(argv[1], "rb"), *code = fopen(argv[2], "rb");
    if (!vectors || !code) return 2;
    size_t page = page_size();
    uint8_t *map = allocate_guarded(page);
    if (!map) return 2;
    uint8_t *body = map + page;
    for (unsigned fork = 0; fork < 7; fork++) {
        rewind(vectors);
        uint64_t size;
        if (fread(&size, sizeof size, 1, code) != 1 ||
            !size || size > page || !protect(body, page, 1, 0)) return 2;
        memset(body, 0, page);
        if (fread(body, 1, size, code) != size || !protect(body, page, 0, 1)) return 2;
        if (!check(vectors, code, body)) return 1;
    }
    if (fgetc(code) != EOF || ferror(code)) return 2;
    release(map, page);
    fclose(code);
    fclose(vectors);
    printf("%u zero-root vectors passed\n", 7 * CASES);
    return 0;
}
