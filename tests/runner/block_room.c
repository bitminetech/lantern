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
    if ((m != 868 && m != 932 && m != 872) || bytes != 136 ||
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

static void store(uint8_t *ptr, uint64_t n) {
    memcpy(ptr, &n, 8);
}

/* The fixture supplies the public projection read by the capacity check.
 * Guard both inputs, including the nested lists and request/bid headers. */
static int run(const struct image *image, const uint64_t *w, unsigned place) {
    size_t page = page_size();
    uint64_t size = w[3], n = w[4], fork = w[1], bid = w[11];
    if (size < 56 || size > 5000000 || (size & 7) || n > 16 ||
        bid > 248+48*4096 || bid < 248 || (bid & 7)) return 0;
    size_t length = fork == 7 ? 1152+bid : fork >= 5 ? 584 : 288;
    size_t span = (size+page-1)/page*page, capacity = (length+page-1)/page*page;
    uint8_t *src = allocate_guarded(span), *dst = allocate_guarded(capacity);
    if (!src || !dst || !protect(src+span, span, 1, 0) ||
        !protect(dst+capacity, capacity, 1, 0)) return 0;
    uint8_t *state = src+span+(place ? span-size : 0);
    uint8_t *body = dst+capacity+(place ? 0 : capacity-length);
    memset(state, place ? 0xa5 : 0x5a, size);
    memset(body, place ? 0x5a : 0xa5, length);
    store(state, size);
    store(body, length);
    store(body+264, w[5]);
    store(body+248, w[6]);
    if (fork >= 5) {
        store(body+(w[0] ? 440 : 496), 512);
        for (unsigned j = 0; j < (fork == 7 ? 4u : 3u); j++)
            store(body+512+16+j*16, w[7+j]);
    }
    if (fork == 7) {
        store(body+(w[0] ? 408 : 464), 1024);
        store(body+1032, 128);
        store(body+1152, bid);
    }
    for (size_t i = 0; i < n; i++) {
        const uint64_t *z = w+12+3*i;
        if (z[0] > size-16 || z[0]%8 || z[1] > size || z[1]%8 || z[2] > 1024) return 0;
        memcpy(state+z[0], z+1, 16);
        if (!fork && (i == 4 || i == 5)) {
            uint64_t pos = z[1];
            for (uint64_t j = 0; j < z[2]; j++) {
                uint64_t width = 176+32*j;
                if (pos+width > size) return 0;
                store(state+pos, width);
                pos += width;
            }
        }
    }
    if (!protect(src+span, span, 0, 0) || !protect(dst+capacity, capacity, 0, 0)) return 0;
    const uint64_t status = w[12+3*n];
    struct abi_ctx ctx = {.fn = (uintptr_t)image->entry,
        .arg = {(uintptr_t)state, (uintptr_t)body}, .paint = 4096};
    abi_call(&ctx);
#if defined(__x86_64__)
    const uint64_t stack = 56;
#else
    const uint64_t stack = 32;
#endif
    if (ctx.fault || ctx.stack != stack || ctx.status != status) {
        fprintf(stderr, "fork %" PRIu64 " case %" PRIu64 " status %" PRIu64
                " fault %" PRIu64 " stack %" PRIu64 "\n", w[1], w[2], ctx.status, ctx.fault, ctx.stack);
        return 0;
    }
    release(src, span);
    release(dst, capacity);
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
                for (size_t j = 0; j < 13+3*words[4]; j++) {
                    int sep;
                    if (fscanf(csv, "%" SCNu64, &words[j]) != 1 || words[4] > 16) return 1;
                    sep = fgetc(csv);
                    if (sep != (j == 12+3*words[4] ? '\n' : ',')) return 1;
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
    printf("%u guarded block capacity calls passed\n", passed);
    return passed == 512 ? 0 : 1;
}
