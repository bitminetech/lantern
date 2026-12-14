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

enum { WORD_BYTES = 8, FINALIZED_EPOCH = 64, STORE_FIXED = 2224 };

struct vector {
    uint64_t epoch, paint, output;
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
    uint8_t *view = placement == 0 ? input : input + page - WORD_BYTES;
    uint8_t *word = placement == 0 ? output + page - WORD_BYTES : output;
    const uint8_t canary = 0xa7;
    if (!protect(input, page, 1, 0)) return 0;
    if (placement == 2) {
        /* Poison every unrelated Store field and pass just the epoch word. */
        uint64_t extent = STORE_FIXED;
        view = input + FINALIZED_EPOCH;
        memset(input, 0xb9, STORE_FIXED);
        memcpy(input, &extent, sizeof extent);
        word = output + page / 2;
    }
    memcpy(view, &v->epoch, WORD_BYTES);
    if (!protect(input, page, 0, 0)) return 0;
    memset(output, canary, page);
    memcpy(word, &v->paint, WORD_BYTES);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)view, (uintptr_t)word},
        .paint = 4096,
    };
    abi_call(&ctx);
    uint64_t actual;
    memcpy(&actual, word, WORD_BYTES);
    if (ctx.status != 0 || ctx.fault != 0 || ctx.stack != call_frame || actual != v->output ||
        memcmp(view, &v->epoch, WORD_BYTES) != 0) {
        fprintf(stderr, "status=%llu output=%llu abi=%llx stack=%llu\n",
                (unsigned long long)ctx.status, (unsigned long long)actual,
                (unsigned long long)ctx.fault, (unsigned long long)ctx.stack);
        return 0;
    }
    for (uint8_t *p = output; p < output + page; ++p)
        if ((p < word || p >= word + WORD_BYTES) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: finalized-slot VECTORS LINKED_BODY\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < STORE_FIXED) return 2;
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
        unsigned fork, overflow, strict, payload, prune;
        uint64_t wire;
        int consumed = 0;
        int fields = sscanf(line, "%u,%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%u,%" SCNu64 ",%u,%u,%u%n",
                            &fork, &v.epoch, &v.paint, &wire, &overflow, &v.output,
                            &strict, &payload, &prune, &consumed);
        if (fields != 9 || line[consumed] != '\n' || fork >= 8 || overflow > 1) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "Finalized-slot vector %u at placement %u\n", count, placement);
                return 1;
            }
        ++count;
    }
    if (!count || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u finalized-slot vectors passed at both page edges and in the Store layout\n", count);
    return 0;
}
