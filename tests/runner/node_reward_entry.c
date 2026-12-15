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

enum { WORD_BYTES = 16 };

struct vector {
    uint64_t rows, index, length, fill, dup, count, status, ordinal;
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
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page) {
    uint8_t *word = output + (placement == 0 ? 0 : placement == 1 ? page - WORD_BYTES : 16);
    const uint8_t canary = 0xa7;
    memset(output, canary, page);
    if (v->rows > 513 || v->length > 514 || v->fill > 255 || v->dup > 1) return 0;
    const size_t extent = (v->rows <= 33 ? 34 : 514) * 24;
    uint8_t *table = input + (placement == 0 ? 0 : placement == 1 ? page - extent : 24);
    uint8_t *query = data + (placement == 0 ? page - 24 : 0);
    uint8_t *balances = data + (placement == 0 ? 0 : page - 8 * v->length);
    if (!protect(data, page, 1, 0)) return 0;
    uint64_t request[] = {v->index, v->length, v->rows};
    memcpy(query, request, sizeof request);
    for (uint64_t i = 0; i < v->length; ++i) {
        uint64_t value = UINT64_MAX - i;
        memcpy(balances + 8*i, &value, 8);
    }
    if (!protect(data, page, 0, 0)) return 0;
    memset(input, canary, page);
    memset(table, (int)v->fill, extent);
    for (uint64_t i = 0; i < v->rows; ++i) {
        uint64_t key = v->dup ? 0 : i;
        memcpy(table + i*24, &key, 8);
    }
    uint8_t *expected = malloc(page);
    if (!expected) return 0;
    memcpy(expected, input, page);
    if (!v->status && v->ordinal == v->rows) {
        uint64_t entry[] = {v->index, UINT64_MAX - v->index, 0};
        memcpy(expected + (table - input) + 24*v->rows, entry, sizeof entry);
    }

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)table, (uintptr_t)query, (uintptr_t)balances, (uintptr_t)word},
        .paint = 4096,
    };
    abi_call(&ctx);
    int changed = memcmp(input, expected, page);
    free(expected);
    if (changed || ctx.status != v->status || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    uint64_t answer[] = {v->ordinal, v->count};
    if (v->status) memset(answer, canary, WORD_BYTES);
    if (memcmp(word, answer, WORD_BYTES)) return 0;
    for (uint8_t *p = output; p < output + page; ++p)
        if ((p < word || p >= word + WORD_BYTES) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: node-reward-entry VECTORS LINKED_BODY\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 4 * page_size();
    if (!vectors || !code || page < 4096) return 2;
    uint8_t *regions[4];
    for (unsigned i = 0; i < 4; ++i) {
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
                            &v.rows, &v.index, &v.length, &v.fill, &v.dup, &v.count, &v.status, &v.ordinal, &consumed);
        if (fields != 8 || (v.status && v.status != 56) || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "node-reward-entry", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 3083u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "node-reward-entry");
    return 0;
}
