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
    uint64_t word[112];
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
    const uint64_t *w = v->word;
    if (w[20] < 8 || w[20] > page) return 0;
    size_t left = (page - w[20]) & ~(size_t)7;
    uint8_t *node = output + (placement == 0 ? 0 : placement == 1 ? left : (left / 2 & ~(size_t)7));
    uint8_t *cursor = input + (placement == 0 ? 0 : placement == 1 ? page - 160 : 168);
    if (!protect(input, page, 1, 0)) return 0;
    memcpy(cursor, w, 160);
    if (!protect(input, page, 0, 0)) return 0;
    uint8_t *expected = malloc(page);
    if (!expected) return 0;
    memset(output, placement == 0 ? 0xa7 : 0x5c, page);
    memcpy(node, w + 20, 8);
    memcpy(expected, output, page);
    if (w[21] == 0) {
        uint8_t *dest = expected + (node-output);
        for (unsigned j = 22; j < 112; j += 2) {
            if (w[j] > w[20]-8) { free(expected); return 0; }
            memcpy(dest + w[j], w+j+1, 8);
        }
        for (uint64_t j = 0; j < w[17]; ++j) {
            uint64_t off = w[109] + j*w[107];
            if (w[20] < 32 || off > w[20]-32) { free(expected); return 0; }
            memset(dest+off, 0, 32);
        }
    }
#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)cursor, (uintptr_t)(cursor+152), (uintptr_t)node},
        .paint = 4096,
    };
    abi_call(&ctx);
    int ok = ctx.status == w[21] && ctx.fault == 0 && ctx.stack == call_frame &&
             !memcmp(output, expected, page);
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: node-layout VECTORS LINKED_BODY\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!page || 65536 % page) return 2;
    page = 65536;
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
        char *p = line;
        for (unsigned i = 0; i < 112; ++i) {
            char *end;
            v.word[i] = strtoull(p, &end, 10);
            if (p == end || *end != (i == 111 ? '\n' : ',')) return 2;
            p = end+1;
        }
        if (*p) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "node-layout", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 896u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u %s vectors passed with guarded arguments and full-page comparisons\n", count, "node-layout");
    return 0;
}
