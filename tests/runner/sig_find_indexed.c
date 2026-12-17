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
    uint64_t keys, rows, first, bit, status, output;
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
                        uint8_t *input, uint8_t *output, uint8_t *ix, uint8_t *bank, size_t page) {
    uint8_t *word = output + (placement == 0 ? 0 : placement == 1 ? page - WORD_BYTES : 16);
    const uint8_t canary = 0xa7;
    memset(output, canary, page);
    size_t data = 128 + 48 * v->keys;
    size_t used = v->rows * (40 + data);
    if (v->bit == 2561) used += v->first * 48;
    size_t extent = used + 16;
    if (page < extent + data + 8) return 0;
    uint8_t *table = input + (placement == 0 ? 0 : placement == 1 ? page - extent : 32);
    uint8_t *query = input + (placement == 1 ? 0 : page - 136);
    uint8_t *indices = ix + (placement == 0 ? 0 : placement == 1 ? page - 8*v->keys : 32);
    uint8_t *validators = bank + (placement == 0 ? 0 : placement == 1 ? page - 7*128 : 80);
    if (!protect(input, page, 1, 0) || !protect(ix, page, 1, 0) || !protect(bank, page, 1, 0)) return 0;
    uint8_t expected[320];
    for (size_t j = 0; j < data; ++j)
        expected[j] = (uint8_t)(j * 71 + v->rows * 37 + v->bit);
    memcpy(query, &v->keys, 8);
    memcpy(query + 8, expected, 128);
    memset(validators, 0x54, 7*128);
    for (size_t j = 0; j < v->keys; ++j) {
        const uint64_t index = (6 + 3*j) % 7;
        memcpy(indices + j*8, &index, 8);
        memcpy(validators + index*128, expected + 128 + 48*j, 48);
    }
    if (!protect(ix, page, 0, 0) || !protect(bank, page, 0, 0)) return 0;
    memcpy(table, &used, 8);
    memcpy(table + 8, &used, 8);
    uint8_t *row = table + 16;
    for (size_t i = 0; i < v->rows; ++i) {
        uint64_t valid = i % 2, keys = v->keys;
        if (i < v->first) {
            if (v->bit == 2560) valid = 2;
            if (v->bit == 2561) ++keys;
            if (v->bit == 2562) valid = UINT64_MAX;
        }
        memcpy(row, &valid, 8);
        memcpy(row + 8, &keys, 8);
        memset(row + 16, 0x59, 24);
        memcpy(row + 40, expected, data);
        if (keys > v->keys) memset(row + 40 + data, 0, 48);
        if (i < v->first && v->bit < 2560)
            row[40 + v->bit/8] ^= (uint8_t)(1u << (v->bit % 8));
        row += 168 + 48 * keys;
    }
    if (!protect(input, page, 0, 0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)table, (uintptr_t)query, (uintptr_t)indices, (uintptr_t)validators, (uintptr_t)word},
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
    if (argc != 4 || strcmp(argv[3], "sig-find-indexed")) {
        fputs("usage: sig-find-indexed VECTORS LINKED_BODY sig-find-indexed\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < 4096) return 2;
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
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.keys, &v.rows, &v.first, &v.bit, &v.status, &v.output, &consumed);
        if (fields != 6 || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        if (v.keys > 4 || v.bit > 2562 || (v.bit < 2560 && v.bit >= 1024 + 384*v.keys) ||
            v.status || v.rows > 8 || v.first > v.rows) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, regions[3] + page, regions[4] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", argv[3], count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 3142u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 5; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, argv[3]);
    return 0;
}
