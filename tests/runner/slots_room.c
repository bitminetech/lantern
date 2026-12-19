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

static int load_image(FILE *file, struct image *image) {
    uint64_t h[4];
    if (fread(h, sizeof h, 1, file) != 1) return 0;
    const uint64_t leaf = h[0], table = h[1], m = h[2], bytes = h[3];
    size_t page = page_size();
    if ((m != 265 && m != 300 && m != 288) || bytes < 104 || bytes > 344 || (bytes-64)%40 ||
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
    return 1;
}

static int run(const struct image *image, const uint64_t *w, unsigned place) {
    size_t page = page_size();
    uint64_t size = w[7], n = w[8], length = w[5];
    if (size < 56 || size > 5000000 || (size & 7) || length < 8 || length > 2000000 ||
        n > 16 || w[10] > 3 || w[9] > size) return 0;
    size_t span = (size+page-1)/page*page, capacity = (length+page-1)/page*page;
    uint8_t *src = allocate_guarded(span), *cap = allocate_guarded(capacity);
    uint8_t *input = allocate_guarded(page), *dst = allocate_guarded(page);
    if (!src || !input || !dst || !cap || !protect(src+span, span, 1, 0) ||
        !protect(cap+capacity, capacity, 1, 0) || !protect(input+page, page, 1, 0) ||
        !protect(dst+page, page, 1, 0)) return 0;
    uint8_t *state = src+span+(place ? span-size : 0);
    uint8_t *scratch = cap+capacity+(place ? 0 : (capacity-length)/8*8);
    uint8_t *slot = input+page+(place ? 0 : page-8);
    uint8_t *extra = input+page+(place ? page-8 : 0);
    size_t where = place ? page-8 : 0;
    uint8_t *result = dst+page+where;
    memset(dst+page, place ? 0xa5 : 0x5a, page);
    memcpy(slot, w+4, 8);
    memcpy(scratch, &length, 8);
    memcpy(extra, w+6, 8);
    memcpy(state, &size, 8);
    memcpy(state+48, w+3, 8);
    for (size_t i = 0; i < n; i++) {
        const uint64_t *z = w+11+3*i;
        if (z[0] > size-16 || z[0]%8 || z[1] > size || z[1]%8 || z[2] > 1024) return 0;
        memcpy(state+z[0], z+1, 16);
    }
    uint64_t offset = w[9];
    for (size_t i = 0; i < w[10]; i++) {
        uint64_t width = 176+32*i;
        if (offset+width > size) return 0;
        memcpy(state+offset, &width, 8);
        offset += width;
    }
    if (!protect(src+span, span, 0, 0) || !protect(input+page, page, 0, 0) ||
        !protect(cap+capacity, capacity, 0, 0)) return 0;
    uint64_t expected, status = w[11+3*n];
    memcpy(&expected, status ? result : (const uint8_t *)(w+12+3*n), 8);
    struct abi_ctx ctx = {.fn = (uintptr_t)image->entry,
        .arg = {(uintptr_t)state, (uintptr_t)slot, (uintptr_t)scratch, (uintptr_t)extra,
                (uintptr_t)result}, .paint = 4096};
    abi_call(&ctx);
#if defined(__x86_64__)
    const uint64_t stack = 56;
#else
    const uint64_t stack = 32;
#endif
    if (ctx.fault || ctx.stack != stack || ctx.status != status || memcmp(result, &expected, 8)) {
        fprintf(stderr, "fork %" PRIu64 " case %" PRIu64 " status %" PRIu64
                " fault %" PRIu64 " stack %" PRIu64 "\n", w[1], w[2], ctx.status, ctx.fault, ctx.stack);
        return 0;
    }
    for (size_t i = 0; i < page; i++)
        if ((i < where || i >= where+8) && dst[page+i] != (place ? 0xa5 : 0x5a)) return 0;
    release(src, span);
    release(input, page);
    release(cap, capacity);
    release(dst, page);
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
            if (p == preset && !load_image(file, &image)) return 1;
            for (unsigned k = 0; k < 32; k++) {
                uint64_t words[13+3*16] = {0};
                for (size_t j = 0; j < 13+3*words[8]; j++) {
                    int sep;
                    if (fscanf(csv, "%" SCNu64, &words[j]) != 1 || words[8] > 16) return 1;
                    sep = fgetc(csv);
                    if (sep != (j == 12+3*words[8] ? '\n' : ',')) return 1;
                }
                if (words[0] != p || words[1] != f || words[2] != k) return 1;
                if (p != preset) continue;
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
    printf("%u guarded slot capacity calls passed\n", passed);
    return passed == 512 ? 0 : 1;
}
