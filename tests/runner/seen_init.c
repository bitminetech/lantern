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
    uint64_t keys, bits, blocks, headers, roots, extent, status, need;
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
    if (v->extent < 8 || v->extent > 4096 || v->extent > page) return 0;
    size_t left = (page - v->extent) & ~(size_t)7;
    uint8_t *seen = output + (placement == 0 ? 0 : placement == 1 ? left : (left / 2 & ~(size_t)7));
    uint8_t *cursor = input + (placement == 0 ? 0 : placement == 1 ? page - 40 : 168);
    if (!protect(input, page, 1, 0)) return 0;
    const uint64_t words[] = {v->keys, v->bits, v->blocks, v->headers, v->roots};
    memcpy(cursor, words, sizeof words);
    if (!protect(input, page, 0, 0)) return 0;
    uint8_t *expected = malloc(page);
    if (!expected) return 0;
    memset(output, placement == 0 ? 0xa7 : 0x5c, page);
    memcpy(seen, &v->extent, 8);
    memcpy(expected, output, page);
    if (v->status == 0) {
        if (v->need > v->extent || v->need < 120 || v->keys >= (UINT64_C(1) << 31)) {
            free(expected);
            return 0;
        }
        uint64_t slots = 1;
        while (slots < 2*v->keys) slots *= 2;
        uint64_t keys = 112 + (4*slots + 7)/8*8, bits = keys + 32*v->keys;
        uint64_t blocks = bits + 320*v->bits, roots = blocks + 48*v->blocks;
        uint64_t headers = roots + 128*v->roots;
        uint64_t header[] = {v->extent, keys, 0, bits, 0, blocks, 0, headers, 0, 0, 112, slots, roots, 0};
        uint8_t *dest = expected + (seen-output);
        memcpy(dest, header, sizeof header);
        memset(dest + 112, 0, v->extent - 112);
    }
#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)cursor, (uintptr_t)seen},
        .paint = 4096,
    };
    abi_call(&ctx);
    int ok = ctx.status == v->status && ctx.fault == 0 && ctx.stack == call_frame &&
             !memcmp(output, expected, page);
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: seen-init VECTORS LINKED_BODY\n", stderr);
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
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.keys, &v.bits, &v.blocks, &v.headers, &v.roots, &v.extent, &v.status, &v.need, &consumed);
        if (fields != 8 || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "seen-init", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 2775u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u %s vectors passed with guarded arguments and full-page comparisons\n", count, "seen-init");
    return 0;
}
