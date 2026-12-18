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

/* Preserve the relative addresses of the linked code and constants, including
 * the 4 KiB PC page offset for ADRP. No relocation is reapplied in the runner. */
struct image {
    uint8_t *region, *entry;
    size_t extent;
};

static int load_image(FILE *file, struct image *image, unsigned fork) {
    uint64_t h[5];
    if (fread(h, sizeof h, 1, file) != 1) return 0;
    const uint64_t leaf = h[0], caller = h[1], table = h[2];
#if defined(__x86_64__)
    const size_t gap = 304, n = 102, m = 261;
#elif defined(__aarch64__)
    const size_t gap = 288, n = 104, m = 240;
#else
    const size_t gap = 288, n = 90, m = 244;
#endif
    size_t page = page_size(), bytes = fork == 7 ? 7896 : 792;
    if (h[3] != m || h[4] != bytes || leaf > UINT64_MAX - 65536 ||
        table > UINT64_MAX - 65536 || caller != leaf + gap) return 0;
    uint64_t start = (leaf < table ? leaf : table) / page * page;
    uint64_t end = leaf < table ? table + bytes : caller + n;
    if (end <= start || end-start > (1u<<26)) return 0;
    size_t span = (end-start+page-1)/page*page;
    size_t c0 = (leaf-start)/page*page, c1 = (caller+n-start+page-1)/page*page;
    size_t d0 = (table-start)/page*page, d1 = (table+bytes-start+page-1)/page*page;
    if (!(c1 <= d0 || d1 <= c0)) return 0;
    uint8_t *region = allocate_guarded(span);
    if (!region) return 0;
    uint8_t *base = region + span;
    if (!protect(base+c0, c1-c0, 1, 0) || !protect(base+d0, d1-d0, 1, 0) ||
        fread(base+(leaf-start), m, 1, file) != 1 ||
        fread(base+(caller-start), n, 1, file) != 1 ||
        fread(base+(table-start), bytes, 1, file) != 1 ||
        !protect(base+d0, d1-d0, 0, 0) || !protect(base+c0, c1-c0, 0, 1)) return 0;
    *image = (struct image){region, base+(caller-start), span};
    return 1;
}

static int check_vector(const struct vector *v, unsigned place, uint8_t *body,
                        uint8_t *input, uint8_t *output, size_t page) {
    const uint64_t *w = v->words;
    const size_t pos = offset(page, 8, place);
    uint8_t *count = input + pos;
    if (!protect(input, page, 1, 0)) return 0;
    memcpy(count, w+2, 8);
    if (!protect(input, page, 0, 0)) return 0;
    const size_t n = (size_t)w[5], head = 48*n;
    const uint64_t room = !w[3] ? 8 : place == 0 ? w[4]-8 : place == 1 ? w[4] : w[4]+16;
    if (w[4] < head + 24 || room > (1u << 28)) return 0;
    const size_t span = w[3] ? (room+24+page-1)/page*page : page;
    uint8_t *region = w[3] ? allocate_guarded(span) : output - page;
    if (!region || (w[3] && !protect(region+span, span, 1, 0))) return 0;
    uint8_t *result = region + span + offset(span, room, place);
    memset(region+span, 0x5a, span);
    memcpy(result, &room, 8);
#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 48 + 56;
#else
    const uint64_t call_frame = 32 + 48;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)count, (uintptr_t)result},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != (room < w[4]) || ctx.fault || ctx.stack != call_frame) {
        fprintf(stderr, "status=%" PRIu64 " fault=%" PRIu64 " stack=%" PRIu64 "\n",
                ctx.status, ctx.fault, ctx.stack);
        return 0;
    }
    if (memcmp(result, &room, 8)) return 0;
    memset(result, 0x5a, 8);
    if (room >= w[4]) {
        const uint64_t zero = 0;
        if (memcmp(result+8, w+2, 8) || memcmp(result+16, &zero, 8)) return 0;
        memset(result+8, 0x5a, 16);
        uint8_t *trees = result + 24;
        const size_t bytes = w[4]-24;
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
    }
    /* Check the entire allocation for writes outside the specified fields. */
    if (region[span] != 0x5a || memcmp(region+span, region+span+1, span-1)) return 0;
    if (w[3]) release(region, span);
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fputs("usage: state-cache-init VECTORS LINKED_BODY PRESET\n", stderr);
        return 2;
    }
    if (strcmp(argv[3], "minimal") && strcmp(argv[3], "mainnet")) return 2;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 4 * page_size();
    if (!vectors || !code || page < 4096) return 2;
    uint8_t *regions[2];
    for (unsigned i = 0; i < 2; ++i) {
        regions[i] = allocate_guarded(page);
        if (!regions[i] || !protect(regions[i] + page, page, 1, 0)) return 2;
    }
    struct image images[8];
    for (unsigned k = 0; k < 8; ++k)
        if (!load_image(code, &images[k], k)) return 2;
    if (fgetc(code) != EOF || ferror(code)) return 2;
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
        for (unsigned k = v.words[1] ? 7 : 0; k < (v.words[1] ? 8 : 7); ++k)
            for (unsigned placement = 0; placement < 3; ++placement)
                if (!check_vector(&v, placement, images[k].entry, regions[0]+page, regions[1]+page, page)) {
                    fprintf(stderr, "state-cache-init vector %u fork %u placement %u\n", count, k, placement);
                    return 1;
                }
        ++count;
    }
    if (count != 244u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 2; ++i) release(regions[i], page);
    for (unsigned i = 0; i < 8; ++i) release(images[i].region, images[i].extent);
    printf("%u initialization vectors passed across eight forks at three placements\n", count);
    return 0;
}
