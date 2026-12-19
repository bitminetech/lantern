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

/* Preserve the relative addresses of the linked code and constants, including
 * the 4 KiB PC page offset for ADRP. No relocation is reapplied in the runner. */
struct image {
    uint8_t *region, *entry;
    size_t extent;
};

static int load_image(FILE *file, struct image *image, uint64_t *rows, uint64_t *fixed) {
    uint64_t h[4];
    if (fread(h, sizeof h, 1, file) != 1) return 0;
    const uint64_t leaf = h[0], table = h[1], m = h[2], bytes = h[3];
    size_t page = page_size();
    if ((m < 240 || m > 512) || bytes < 16 || bytes > 16+48*16 || (bytes-16)%48 ||
        leaf > UINT64_MAX-65536 || table > UINT64_MAX-65536) return 0;
    uint64_t start = (leaf < table ? leaf : table) / page * page;
    uint64_t end = leaf < table ? table + bytes : leaf + m;
    if (end <= start || end-start > (1u<<26)) return 0;
    size_t span = (end-start+page-1)/page*page;
    size_t c0 = (leaf-start)/page*page, c1 = (leaf+m-start+page-1)/page*page;
    size_t d0 = (table-start)/page*page, d1 = (table+bytes-start+page-1)/page*page;
    if (!(c1 <= d0 || d1 <= c0)) return 0;
    uint8_t *region = allocate_guarded(span);
    if (!region) return 0;
    uint8_t *base = region + span;
    if (!protect(base+c0, c1-c0, 1, 0) || !protect(base+d0, d1-d0, 1, 0) ||
        fread(base+(leaf-start), m, 1, file) != 1 ||
        fread(base+(table-start), bytes, 1, file) != 1 ||
        !protect(base+d0, d1-d0, 0, 0) || !protect(base+c0, c1-c0, 0, 1)) return 0;
    *image = (struct image){region, base+(leaf-start), span};
    *rows = (bytes-16)/48;
    memcpy(fixed, base+(table-start), 8);
    return 1;
}

static int run(const struct image *image, uint64_t *w, unsigned place) {
    const size_t page = page_size();
    const size_t fixed = w[3], n = w[4];
    uint64_t pos = fixed;
    for (size_t i = 0; i < n; i++) {
        const uint64_t *row = w+15+10*i;
        if (row[0] > fixed-16 || row[0]%8 || row[1] > 256 || row[6] > 64 ||
            row[7] > 200000 || row[8] > 200000 || row[9] > 200000 || (!row[1] && row[6] > 3)) return 0;
        uint64_t used = row[1] ? row[1]*row[6] : row[7]+row[8]+row[9];
        pos += (used+7) & ~UINT64_C(7);
    }
    size_t capacity = w[17+10*n];
    if (capacity < 8 || capacity > (8u << 20)) return 0;
    size_t destspan = (capacity+page-1)/page*page;
    size_t span = (pos+page-1)/page*page;
    uint8_t *src = allocate_guarded(span), *room = allocate_guarded(page), *dst = allocate_guarded(destspan);
    if (!src || !room || !dst || !protect(src+span, span, 1, 0) ||
        !protect(room+page, page, 1, 0) || !protect(dst+destspan, destspan, 1, 0)) return 0;
    uint8_t *state = src+span+(place ? span-pos : 0);
    uint8_t *plan = room+page+(place ? 0 : page-80);
    const size_t where = place ? (destspan-capacity) & ~(size_t)7 : 0;
    uint8_t *result = dst+destspan+where;
    const uint8_t fill = place ? 0xa5 : 0x5a;
    memset(dst+destspan, fill, destspan);
    memcpy(result, &capacity, 8);
    memset(state, 0x37, pos);
    for (size_t i = 8; i < pos; i += 251) state[i] = (uint8_t)(i + 37*w[2]);
    for (size_t i = fixed; i < pos; ++i) state[i] = (uint8_t)(i*113 + w[1]*11 + w[2]);
    memcpy(plan, w+5, 80);
    memcpy(state, &pos, 8);
    uint64_t offset = fixed;
    for (size_t i = 0; i < n; i++) {
        const uint64_t *row = w+15+10*i;
        memcpy(state+row[0], &offset, 8);
        memcpy(state+row[0]+8, row+6, 8);
        if (row[1]) offset += (row[1]*row[6]+7) & ~UINT64_C(7);
        else for (size_t j = 0; j < row[6]; j++) {
            if (row[7+j] < 8 || row[7+j]%8 || offset+row[7+j] > pos) return 0;
            memcpy(state+offset, row+7+j, 8);
            offset += row[7+j];
        }
    }
    if (offset != pos || !protect(src+span, span, 0, 0) || !protect(room+page, page, 0, 0)) return 0;
    uint64_t status = w[18+10*n];
    uint8_t *expected = NULL;
    if (!status) {
        if (capacity < fixed || w[15+10*n] || w[16+10*n] > capacity) return 0;
        expected = malloc(capacity);
        if (!expected) return 0;
        memset(expected, fill, capacity);
        memcpy(expected, &capacity, 8);
        memcpy(expected+8, state+8, fixed-8);
        for (size_t i = 0; i < n; ++i) {
            const uint64_t *row = w+15+10*i;
            uint64_t start, target = w[19+10*n+i];
            memcpy(&start, state+row[0], 8);
            uint64_t used = row[1] ? row[1]*row[6] : row[7]+row[8]+row[9];
            if (target > capacity || used > capacity-target || start > pos || used > pos-start) return 0;
            memcpy(expected+row[0], &target, 8);
            memcpy(expected+target, state+start, used);
        }
    }
    struct abi_ctx ctx = {.fn = (uintptr_t)image->entry,
        .arg = {(uintptr_t)state, (uintptr_t)plan, (uintptr_t)result}, .paint = 4096};
    abi_call(&ctx);
#if defined(__x86_64__)
    const uint64_t stack = 56;
#else
    const uint64_t stack = 32;
#endif
    if (ctx.fault || ctx.stack != stack || ctx.status != status || memcmp(result, &capacity, 8) ||
        (expected && memcmp(result, expected, capacity))) {
        fprintf(stderr, "fork %" PRIu64 " case %" PRIu64 " status %" PRIu64
                " fault %" PRIu64 " stack %" PRIu64 "\n", w[1], w[2], ctx.status, ctx.fault, ctx.stack);
        return 0;
    }
    free(expected);
    for (size_t i = 0; i < where; ++i)
        if (dst[destspan+i] != fill) return 0;
    for (size_t i = where+capacity; i < destspan; ++i)
        if (dst[destspan+i] != fill) return 0;
    release(src, span);
    release(room, page);
    release(dst, destspan);
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    FILE *csv = fopen(argv[1], "r"), *file = fopen(argv[2], "rb");
    if (!csv || !file) return 2;
    unsigned preset = !strcmp(argv[3], "minimal");
    unsigned passed = 0;
    for (unsigned p = 0; p < 2; p++) {
        for (unsigned f = 0; f < 8; f++) {
            struct image image = {0};
            uint64_t rows = 0, fixed = 0;
            if (p == preset && !load_image(file, &image, &rows, &fixed)) return 1;
            for (unsigned k = 0; k < 48; k++) {
                uint64_t words[19+11*16] = {0};
                for (size_t j = 0; j < 19+11*words[4]; j++) {
                    int sep;
                    if (fscanf(csv, "%" SCNu64, &words[j]) != 1 || words[4] > 16) return 1;
                    sep = fgetc(csv);
                    if (sep != (j == 18+11*words[4] ? '\n' : ',')) return 1;
                }
                if (words[0] != p || words[1] != f || words[2] != k) return 1;
                if (p != preset) continue;
                if (words[4] != rows || words[3] != fixed || fixed < 16 || fixed > 4000000) return 1;
                for (unsigned place = 0; place < 2; place++) {
                    if (!run(&image, words, place)) return 1;
                    passed++;
                }
            }
            if (p == preset) release(image.region, image.extent);
        }
    }
    if (fgetc(csv) != EOF || fgetc(file) != EOF || ferror(csv) || ferror(file)) return 1;
    fclose(csv);
    fclose(file);
    printf("%u guarded state copy calls passed\n", passed);
    return passed == 768 ? 0 : 1;
}
