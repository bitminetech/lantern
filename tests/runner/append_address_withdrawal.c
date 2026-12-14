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
    uint64_t pattern, count, number, validator, amount, status;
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
                        uint8_t *input, uint8_t *output, size_t page) {
    const size_t width = 20;
    uint64_t extent = 24 + (v->count + 1) * 48;
    uint8_t *list = output + (placement == 0 ? 0 : placement == 1 ? page - extent : 32);
    uint8_t *row = input + (placement == 0 ? 0 : placement == 1 ? page - 24 : 168);
    uint8_t *words = input + (placement == 0 ? page - 24 : 0);
    if (!protect(input, page, 1, 0)) return 0;
    memcpy(words, &v->number, 8);
    memcpy(words + 8, &v->validator, 8);
    memcpy(words + 16, &v->amount, 8);
    for (unsigned j = 0; j < width; ++j)
        row[j] = v->pattern < 1024 ?
            (v->pattern / 8 == j ? 1u << (v->pattern % 8) : 0) :
            (uint8_t)((v->pattern - 1024) * 17 + j * 53);
    if (!protect(input, page, 0, 0)) return 0;
    memset(output, 0xa7, page);
    memcpy(list + 16, &v->count, 8);
    uint8_t *expected = malloc(page);
    if (!expected) return 0;
    memcpy(expected, output, page);
    if (v->status == 0) {
        uint64_t next = v->count + 1;
        uint8_t *dest = expected + (list - output) + extent - 48;
        memcpy(expected + (list - output) + 16, &next, 8);
        memcpy(dest, words, 16);
        memcpy(dest + 16, row + 0, 20);
        memset(dest + 36, 0, 4);
        memcpy(dest + 40, words + 16, 8);
    }

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)list, (uintptr_t)words, (uintptr_t)(words + 8),
                (uintptr_t)row, (uintptr_t)(words + 16)},
        .paint = 4096,
    };
    abi_call(&ctx);
    int ok = ctx.status == v->status && ctx.fault == 0 && ctx.stack == call_frame &&
             memcmp(output, expected, page) == 0;
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: append-address-withdrawal VECTORS LINKED_BODY\n", stderr);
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

    char line[256];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                            ",%" SCNu64 ",%" SCNu64 "%n", &v.pattern, &v.count, &v.number,
                            &v.validator, &v.amount, &v.status, &consumed);
        if (fields != 6 || v.count >= 4 || v.pattern != count ||
            v.status != (v.number == UINT64_MAX ? 4u : 0u) || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "append-address-withdrawal", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 1120u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "append-address-withdrawal");
    return 0;
}
