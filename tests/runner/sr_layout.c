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
    uint64_t words[6 + 6*164];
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

static size_t offset(size_t page, size_t length, unsigned placement) {
    return placement == 0 ? 0 : placement == 1 ? page-length : 24;
}

static int check_vector(const struct vector *v, unsigned place, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page,
                        const uint8_t *table) {
    const uint64_t *w = v->words;
    const size_t n = (size_t)w[5], head = 48*n, bytes = (size_t)w[4]-24;
    const size_t pos = offset(page, 8, place);
    uint8_t *result = output + pos, *count = input + pos;
    uint8_t *rows = data + offset(page, head+24, place);
    if (!protect(input, page, 1, 0) || !protect(data, page, 1, 0)) return 0;
    memset(output, 0xa7, page);
    memcpy(count, w+2, 8);
    memcpy(rows, table, head+24);
    if (!protect(input, page, 0, 0) || !protect(data, page, 0, 0)) return 0;
    uint8_t *region = NULL, *trees = NULL;
    size_t span = 0;
    if (w[3]) {
        if (bytes < head || bytes > (1u << 28)) return 0;
        span = (bytes+24+page-1)/page*page;
        region = allocate_guarded(span);
        if (!region || !protect(region+span, span, 1, 0)) return 0;
        trees = region + span + offset(span, bytes, place);
        memset(region+span, 0x5a, span);
    }
#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 56;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)count, (uintptr_t)rows, (uintptr_t)result, (uintptr_t)trees},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status || ctx.fault || ctx.stack != call_frame) {
        fprintf(stderr, "status=%" PRIu64 " fault=%" PRIu64 " stack=%" PRIu64 "\n",
                ctx.status, ctx.fault, ctx.stack);
        return 0;
    }
    if (memcmp(result, w+4, 8)) return 0;
    for (size_t j = 0; j < page; ++j)
        if ((j < pos || j >= pos+8) && output[j] != 0xa7) return 0;
    if (trees) {
        if (memcmp(trees, w+6, head)) return 0;
        memset(trees, 0x5a, head);
        for (size_t j = 0; j < n; ++j) {
            const uint64_t *row = w + 6 + 6*j;
            size_t begin = row[3]-24;
            size_t end = row[5] ? row[4]-24 : j+1 == n ? bytes : row[8]-24;
            if (begin < head || begin > end || end > bytes) return 0;
            for (size_t k = begin; k < end; ++k)
                if (trees[k]) return 0;
            memset(trees+begin, 0x5a, end-begin);
        }
        /* After undoing just the specified writes all bytes must match the paint. */
        if (region[span] != 0x5a || memcmp(region+span, region+span+1, span-1)) return 0;
        release(region, span);
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fputs("usage: sr-layout VECTORS LINKED_BODY PRESET\n", stderr);
        return 2;
    }
    if (strcmp(argv[3], "minimal") && strcmp(argv[3], "mainnet")) return 2;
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
    uint64_t length;
    uint8_t tables[792+7896];
    if (fread(&length, 8, 1, code) != 1 || !length || length > page ||
        fread(body, 1, length, code) != length || fread(tables, sizeof tables, 1, code) != 1 ||
        fgetc(code) != EOF || ferror(code) || !protect(body, page, 0, 1)) return 2;
    fclose(code);
    char line[32768];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        size_t fields = 0;
        const char *p = line;
        while (1) {
            int consumed = 0;
            if (fields >= sizeof v.words / sizeof *v.words ||
                sscanf(p, "%" SCNu64 "%n", &v.words[fields++], &consumed) != 1) return 2;
            p += consumed;
            if (*p == '\n' && !p[1]) break;
            if (*p++ != ',') return 2;
        }
        if (fields < 6 || v.words[0] > 1 || v.words[1] > 1 || v.words[2] > (1ULL << 40) ||
            v.words[3] > 1 || v.words[5] != (v.words[1] ? 164u : 16u) ||
            fields != 6+6*v.words[5]) return 2;
        if (v.words[0] != (uint64_t)!strcmp(argv[3], "mainnet")) continue;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1]+page, regions[2]+page,
                              regions[3]+page, page, tables+(v.words[1] ? 792 : 0))) {
                fprintf(stderr, "sr-layout vector %u at placement %u\n", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 244u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "sr-layout");
    return 0;
}
