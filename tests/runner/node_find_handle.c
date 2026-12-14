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

enum { WORD_BYTES = 8 };

struct vector {
    uint64_t kind, rows, first, status, output;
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
    uint8_t *word = output + (placement == 0 ? 0 : placement == 1 ? page - WORD_BYTES : 16);
    const uint8_t canary = 0xa7;
    memset(output, canary, page);
    const size_t stride = v->kind == 5 ? 16 + 8 * v->rows : v->kind == 0 ? 240 : v->kind == 1 ? 96 : (v->kind == 2 || v->kind == 4) ? 88 + 8 * v->rows : 24;
    const size_t extent = v->rows * stride;
    if (page < extent + 192) return 0;
    uint8_t *table = input + (placement == 0 ? 0 : placement == 1 ? page - extent : 168);
    uint8_t *query = input + (placement == 0 ? page - 24 : 0);
    const uint64_t key = v->rows % 3 == 0 ? UINT64_MAX : v->rows % 3 == 1 ? 0 : UINT64_C(1) << 63;
    const uint64_t fields[] = {v->kind == 5 ? 128 : key, v->rows, stride};
    if (!protect(input, page, 1, 0)) return 0;
    memcpy(query, fields, sizeof fields);
    memset(table, 0x5a, extent);
    for (size_t i = 0; i < v->rows; ++i) {
        if (v->kind == 5) {
            const int free_row = (i + v->rows / 2) % v->rows < v->first;
            const uint64_t used = free_row ? 0 : UINT64_C(1) << ((i * 17 + 63) % 64);
            memcpy(table + i * stride, &used, sizeof used);
            continue;
        }
        const int wrong_state = v->kind == 4 && i < v->first && i % 2 == 0;
        if (v->kind == 4) {
            const uint64_t state = wrong_state ? 5 ^ (UINT64_C(1) << ((i * 17 + 63) % 64)) : 5;
            memcpy(table + i * stride + 32, &state, sizeof state);
        }
        const uint64_t value = i < v->first && !wrong_state ? key ^ (UINT64_C(1) << ((i * 17) % 64)) : key;
        memcpy(table + i * stride, &value, sizeof value);
    }
    if (!protect(input, page, 0, 0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)table, (uintptr_t)query, (uintptr_t)word},
        .paint = 4096,
    };
    abi_call(&ctx);
    uint64_t actual;
    memcpy(&actual, word, WORD_BYTES);
    if (ctx.status != v->status || ctx.fault != 0 || ctx.stack != call_frame || actual != v->output) {
        return 0;
    }
    for (uint8_t *p = output; p < output + page; ++p)
        if ((p < word || p >= word + WORD_BYTES) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4 || (strcmp(argv[3], "node-find-peer") && strcmp(argv[3], "node-find-message") &&
                      strcmp(argv[3], "node-find-stream") && strcmp(argv[3], "app-buf-find") &&
                      strcmp(argv[3], "node-find-opening") && strcmp(argv[3], "node-free-responses"))) {
        fputs("usage: node-find-handle VECTORS LINKED_BODY node-find-peer|node-find-message|node-find-stream|app-buf-find|node-find-opening|node-free-responses\n", stderr);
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
    const unsigned kind = !strcmp(argv[3], "node-free-responses") ? 5u :
                          !strcmp(argv[3], "node-find-opening") ? 4u :
                          !strcmp(argv[3], "app-buf-find") ? 3u :
                          !strcmp(argv[3], "node-find-stream") ? 2u : !strcmp(argv[3], "node-find-message");
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.kind, &v.rows, &v.first, &v.status, &v.output, &consumed);
        if (fields != 5 || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        if (v.kind > 5 || v.status || v.rows > 16 || v.first > v.rows) return 2;
        if (v.kind != kind) continue;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", argv[3], count, placement);
                return 1;
            }
        ++count;
    }
    if (count != (153u) || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, argv[3]);
    return 0;
}
