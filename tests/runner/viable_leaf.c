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
    uint64_t words[14 + 3 * 24];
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

static int check_vector(const struct vector *v, unsigned placement, unsigned level, size_t stride, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page) {
    const uint64_t *w = v->words;
    size_t n = (size_t)w[0], extent = 2224 + n * stride;
    size_t pos = placement == 0 ? 0 : placement == 1 ? page - 8 : 24;
    uint8_t *result = output + pos;
    uint8_t *node = input + (placement == 0 ? 0 : placement == 1 ? page - 8 : 24);
    uint8_t *epoch = input + (placement == 0 ? page - 8 : placement == 1 ? 0 : 56);
    uint8_t *store = data + (placement == 0 ? 0 : placement == 1 ? page - extent : 24);
    uint8_t *slot = store + 64;
    size_t z = 8 + 3*n + (stride == 328 ? 3 : 0);
    uint64_t s = w[z], expected = w[z+2];
    const int canary = placement ? 0xa7 : 0x39;
    if (s) memset(&expected, canary, sizeof expected);
    if (w[2] > 32 || w[z+1] >= n) return 0;
    if (!protect(data, page, 1, 0) || !protect(input, page, 1, 0)) return 0;
    memset(output, canary, page);
    memset(store, 0, extent);
    memcpy(node, w + 1, 8);
    const uint64_t *extra = w + 4 + 3*n;
    memcpy(epoch, extra, 8);
    memcpy(store + 24, extra + 1, 8);
    memcpy(store + 2224 + stride*w[1] + 88, extra + 2, 8);
    memcpy(store + 2224 + stride*w[1] + 128, extra + 3, 8);
    memcpy(slot, w + 3, 8);
    const uint64_t header[] = {2224, n, extent, 0};
    memcpy(store, &extent, 8);
    memcpy(store + 264, header, sizeof header);
    for (size_t j = 0; j < n; ++j) {
        uint8_t *b = store + 2224 + stride*j;
        for (size_t r = 0; r < 32; ++r) {
            b[r] = (uint8_t)(j + 1 + r * 37);
            if (w[5 + 3*j] < n) b[32+r] = (uint8_t)(w[5 + 3*j] + 1 + r * 37);
        }
        memcpy(b + 64, w + 4 + 3*j, 8);
        memcpy(b + 80, w + 5 + 3*j, 8);
        if (level == 7) memcpy(b + 256, w + 6 + 3*j, 8);
    }
    memcpy(slot + 8, store + 2224 + stride*w[z+1], 32);
    if (w[2] < 32) slot[8+w[2]] ^= 128;
    if (!protect(data, page, 0, 0) || !protect(input, page, 0, 0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)store, (uintptr_t)node, (uintptr_t)epoch, (uintptr_t)result},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != s || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    if (memcmp(result, &expected, sizeof expected)) return 0;
    for (size_t j = 0; j < page; ++j)
        if ((j < pos || j >= pos + sizeof expected) && output[j] != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fputs("usage: viable_leaf VECTORS LINKED_BODY LEVEL PRESET\n", stderr);
        return 2;
    }
    if (strcmp(argv[3], "7") != 0) return 2;
    unsigned level = (unsigned)(argv[3][0] - '0');
    size_t stride = strcmp(argv[4], "minimal") == 0 ? 328u : 576u;
    if (stride == 576u && strcmp(argv[4], "mainnet") != 0) return 2;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 4 * page_size();
    if (!vectors || !code || page < 16384) return 2;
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

    char line[2048];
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
        if (fields < 17 || v.words[0] > 24 || fields != 14 + 3 * v.words[0] || v.words[1] >= v.words[0]) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, level, stride, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "viable_leaf", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 977u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "viable_leaf");
    return 0;
}
