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

enum { CASES = 480 };
static void put(uint8_t *p, uint64_t w) { memcpy(p, &w, sizeof w); }

static int check(FILE *csv, uint8_t *body, unsigned fork) {
    size_t page = page_size();
    uint8_t *mem[4], *expected = malloc(page);
    if (!expected || page < 1280) return 0;
    for (unsigned j = 0; j < 4; j++) {
        mem[j] = allocate_guarded(page);
        if (!mem[j]) return 0;
    }
    char line[128];
    unsigned index = 0;
    rewind(csv);
    while (fgets(line, sizeof line, csv)) {
        unsigned w, n, i, last, cap, status, size;
        if (sscanf(line, "%u,%u,%u,%u,%u,%u,%u", &w, &n, &i, &last, &cap, &status, &size) != 7 ||
            !w || w > 128 || (w != 1 && w % 8) || n > 8 || i > n || last > 1 || cap % 8 ||
            cap > page-64 || cap < w*n || status > 1 || (!status && (i+1)*w > cap)) return 0;
        for (unsigned j = 0; j < 4; j++)
            if (!protect(mem[j]+page, page, 1, 0)) return 0;
        unsigned extent = 48 + cap + (last ? 0 : 16);
        uint8_t *st = mem[0]+page + (index%2 ? page-extent : 0);
        uint8_t *part = mem[1]+page + (index%2 ? 0 : page-24);
        uint8_t *idx = mem[2]+page + (index%2 ? page-8 : 0);
        uint8_t *val = mem[3]+page + (index%2 ? 0 : page-((w+7)&~7u));
        memset(mem[0]+page, (int)(index ^ 0xc1), page);
        put(st, extent);
        put(st+8, 48);
        put(st+16, n);
        if (!last) { put(st+24, 48+cap); put(st+32, 0); }
        put(part, 8);
        put(part+8, last ? 0 : 24);
        put(part+16, w);
        put(idx, i);
        for (unsigned j = 0; j < w; j++) val[j] = (uint8_t)(j*79 + index + fork*3);
        for (unsigned j = 0; j < w*n; j++) st[48+j] = (uint8_t)(j*11 + i);
        for (unsigned j = 1; j < 4; j++)
            if (!protect(mem[j]+page, page, 0, 0)) return 0;
        memcpy(expected, mem[0]+page, page);
        uint8_t *out = expected + (st - (mem[0]+page));
        if (!status) {
            put(out+16, size);
            memcpy(out+48+i*w, val, w);
        }
        struct abi_ctx ctx = { .fn = (uintptr_t)body,
            .arg = {(uintptr_t)st, (uintptr_t)part, (uintptr_t)idx, (uintptr_t)val}, .paint = 4096 };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t depth = 56;
#else
        const uint64_t depth = 32;
#endif
        if (ctx.status != status || ctx.fault || ctx.stack != depth ||
            memcmp(mem[0]+page, expected, page)) {
            fprintf(stderr, "list update fork %u case %u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64 "\n",
                    fork, index, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        index++;
    }
    for (unsigned j = 0; j < 4; j++) release(mem[j], page);
    free(expected);
    return index == CASES && !ferror(csv);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *vectors = fopen(argv[1], "rb"), *code = fopen(argv[2], "rb");
    if (!vectors || !code) return 2;
    size_t page = page_size();
    uint8_t *map = allocate_guarded(page);
    if (!map) return 2;
    uint8_t *body = map + page;
    for (unsigned fork = 0; fork < 8; fork++) {
        uint64_t size;
        if (fread(&size, sizeof size, 1, code) != 1 ||
            !size || size > page || !protect(body, page, 1, 0)) return 2;
        memset(body, 0, page);
        if (fread(body, 1, size, code) != size || !protect(body, page, 0, 1)) return 2;
        if (!check(vectors, body, fork)) return 1;
    }
    if (fgetc(code) != EOF || ferror(code)) return 2;
    release(map, page);
    fclose(code);
    fclose(vectors);
    printf("%u list update vectors passed\n", 8 * CASES);
    return 0;
}
