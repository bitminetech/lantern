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

enum { OUTPUT_BYTES = 8 };

struct vector {
    uint64_t n, node, answer, links, initial, verdict, final;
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

static void put(uint8_t *dst, uint64_t v) {
    memcpy(dst, &v, sizeof v);
}

static int check_vector(const struct vector *v, unsigned placement, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *state, uint8_t *expected,
                        size_t page, size_t stride) {
    const size_t extent = 2224 + v->n * stride;
    const int canary = placement == 2 ? 0x55 : 0xa7;
    uint8_t *store = state + (placement == 0 ? 0 : placement == 1 ? page - extent : 64);
    uint8_t *word = output + (placement == 0 ? 0 : placement == 1 ? page - 8 : 16);
    uint8_t *node = input + (placement == 0 ? 0 : placement == 1 ? page - 8 : 168);
    uint8_t *answer = input + (placement == 0 ? page - 8 : placement == 1 ? 0 : 72);
    if (!protect(input, page, 1, 0)) return 0;
    put(node, v->node);
    put(answer, v->answer);
    if (!protect(input, page, 0, 0)) return 0;
    memset(state, canary, page);
    memset(output, canary, page);
    put(store, extent);
    put(store + 264, 2224);
    put(store + 272, v->n);
    for (size_t j = 0; j < v->n; j++) {
        uint8_t *row = store + 2224 + j * stride;
        uint64_t parent = (v->links >> (8 * j)) & 255;
        if (parent > j) return 0;
        put(row + 264, parent - 1);
        put(row + 208, (v->initial >> (8 * j)) & 255);
    }
    memcpy(expected, state, page);
    for (size_t j = 0; j < v->n; j++) {
        put(expected + (store - state) + 2224 + j * stride + 208, (v->final >> (8 * j)) & 255);
    }
#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)store, (uintptr_t)node, (uintptr_t)answer, (uintptr_t)word},
        .paint = 4096,
    };
    abi_call(&ctx);
    uint64_t actual;
    memcpy(&actual, word, OUTPUT_BYTES);
    if (ctx.status != 0 || ctx.fault != 0 || ctx.stack != call_frame ||
        actual != v->verdict || memcmp(state, expected, page) != 0) {
        return 0;
    }
    for (uint8_t *p = output; p < output + page; ++p)
        if ((p < word || p >= word + OUTPUT_BYTES) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fputs("usage: store-payload-status VECTORS LINKED_BODY PRESET\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < 4096) return 2;
    size_t stride = strcmp(argv[3], "mainnet") == 0 ? 576 : 328;
    if (stride == 328 && strcmp(argv[3], "minimal") != 0) return 2;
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

    char line[256];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                            ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n", &v.n, &v.node, &v.answer,
                            &v.links, &v.initial, &v.verdict, &v.final, &consumed);
        if (fields != 7 || v.n > 3 || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page,
                              regions[3] + page, regions[4] + page, page, stride)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "store-payload-status", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 1062u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 5; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "store-payload-status");
    return 0;
}
