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
    uint64_t kind, rows, split, first, bit, status, output;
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
    const uint64_t stride = v->kind < 2 ? 576 : 328;
    const uint64_t stride2 = v->kind % 2 ? stride : 48;
    const size_t n2 = v->rows - v->split;
    size_t left = v->split ? (v->split - 1) * stride + 32 : 0;
    size_t right = n2 ? (n2 - 1) * stride2 + 32 : 0;
    if (left + right + 160 > page) return 0;
    uint8_t *table = input + (placement == 0 ? 0 : placement == 1 ? page - left : 80);
    uint8_t *other = input + (placement == 0 ? page - right : placement == 1 ? 0 : left + 104);
    uint8_t *query = input + (placement == 0 ? left : placement == 1 ? right : 0);
    if (!v->split) table = other;
    else table += (v->split - 1) * stride;
    if (!protect(input, page, 1, 0)) return 0;
    memset(input, 0x5a, page);
    for (unsigned j = 0; j < 32; ++j)
        query[j] = (uint8_t)(j * 71 + v->rows * 37 + v->bit);
    memcpy(query + 32, &v->rows, 8);
    const uint64_t delta = 0 - stride;
    memcpy(query + 40, &delta, 8);
    memcpy(query + 48, &v->split, 8);
    memcpy(query + 56, &stride2, 8);
    for (size_t i = 0; i < v->rows; ++i) {
        uint8_t *row = i < v->split ? table - i * stride : other + (i - v->split) * stride2;
        memcpy(row, query, 32);
        if (i < v->first) {
            unsigned bit = (unsigned)((v->bit + i * 19) % 256);
            row[bit / 8] ^= (uint8_t)(1u << (bit % 8));
        }
    }
    if (!protect(input, page, 0, 0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)table, (uintptr_t)query, (uintptr_t)other, (uintptr_t)word},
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
    if (argc != 3) {
        fputs("usage: block-lookup VECTORS LINKED_BODY\n", stderr);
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
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.kind, &v.rows, &v.split, &v.first, &v.bit, &v.status, &v.output, &consumed);
        if (fields != 7 || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        if (v.kind > 3 || v.bit > 255 || v.status || v.rows > 6 || v.split > v.rows || v.first > v.rows) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "block-lookup", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 1584u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "block-lookup");
    return 0;
}
