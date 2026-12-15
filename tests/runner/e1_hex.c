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


struct vector {
    uint8_t value[256], encoded[512];
    unsigned length;
};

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

static int check_vector(const struct vector *v, unsigned placement, uint8_t *body,
                        uint8_t *state, uint8_t *output, size_t page) {
    size_t input = (v->length + 7U) & ~7U;
    size_t span = (2 * v->length + 7U) & ~7U;
    uint8_t *src = state + (placement == 0 ? 0 : placement == 1 ? page - input : 128);
    uint8_t *size = state + (placement == 0 ? page - 8 : 0);
    size_t offset = placement == 0 ? 0 : placement == 1 ? page - span : 64;
    memset(state, 0x6d, page);
    memset(output, placement == 0 ? 0 : placement == 1 ? 0xff : 0xa7, page);
    uint64_t count = v->length;
    memcpy(size, &count, 8);
    if (count) memcpy(src, v->value, count);
    if (!protect(state, page, 0, 0)) return 0;
    uint8_t *expected = malloc(page * 2);
    if (!expected) return 0;
    memcpy(expected, state, page);
    memcpy(expected + page, output, page);
    if (count) memcpy(expected + page + offset, v->encoded, 2 * count);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)size, (uintptr_t)src, (uintptr_t)(output + offset)},
        .paint = 4096,
    };
    abi_call(&ctx);
    int ok = ctx.status == 0 && ctx.fault == 0 && ctx.stack == call_frame &&
             memcmp(state, expected, page) == 0 && memcmp(output, expected + page, page) == 0;
    free(expected);
    return ok && protect(state, page, 1, 0);
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: e1-hex VECTORS LINKED_BODY\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < 4096) return 2;
    uint8_t *regions[3];
    for (unsigned i = 0; i < 3; ++i) {
        regions[i] = allocate_guarded(page);
        if (!regions[i] || !protect(regions[i] + page, page, 1, 0)) return 2;
    }
    uint8_t *body = regions[0] + page;
    size_t length = fread(body, 1, page, code);
    if (!feof(code) || ferror(code) || length == 0 ||
        !protect(body, page, 0, 1)) return 2;
    fclose(code);

    char line[4096];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        char *s = line;
        char *end;
        unsigned long length = strtoul(s, &end, 10);
        if (end == s || length > 256) return 2;
        v.length = (unsigned)length;
        for (unsigned n = 0; n < 3 * v.length; ++n) {
            if (*end != ',') return 2;
            s = end + 1;
            unsigned long byte = strtoul(s, &end, 10);
            if (end == s || byte > 255) return 2;
            if (n < v.length) v.value[n] = (uint8_t)byte;
            else v.encoded[n - v.length] = (uint8_t)byte;
        }
        if (*end != '\n' || end[1]) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", argv[2], count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 2305u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, argv[2]);
    return 0;
}
