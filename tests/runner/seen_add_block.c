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

struct vector {
    uint64_t words[8];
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
    const uint64_t *w = v->words;
    const size_t count = w[0], first = w[1], bit = w[2], blocks = w[3], extent = w[4];
    if (count > 16 || first > count || bit > 255 || blocks < 112 || blocks > 136 ||
        extent < blocks + 48 * count || extent > 1024 || (extent | blocks) % 8) return 0;
    const size_t pos = placement == 0 ? 0 : placement == 1 ? page - extent : 24;
    uint8_t *seen = output + pos;
    uint8_t *key = input + (placement == 0 ? 0 : placement == 1 ? page - 32 : 24);
    uint8_t *pair = data + (placement == 0 ? 0 : page - 16);
    if (!protect(data, page, 1, 0) || !protect(input, page, 1, 0)) return 0;
    for (size_t j = 0; j < 32; ++j) key[j] = (uint8_t)(j * 71 + count * 37 + bit);
    memcpy(pair, w + 5, 16);
    if (!protect(data, page, 0, 0) || !protect(input, page, 0, 0)) return 0;
    memset(output, 0xa7, page);
    memcpy(seen + 40, w + 3, 8);
    memcpy(seen + 48, w, 8);
    memcpy(seen + 96, w + 4, 8);
    for (size_t j = 0; j < count; ++j) {
        uint8_t *row = seen + blocks + 48 * j;
        memcpy(row, key, 32);
        memset(row + 32, 0x5a, 16);
        size_t delta = (bit + j * 19) % 256;
        if (j < first) row[delta / 8] ^= 1u << (delta % 8);
    }
    uint8_t expected[1024];
    memcpy(expected, seen, extent);
    int full = first == count && (extent - blocks) / 48 == count;
    if (w[7] != (uint64_t)full) return 0;
    if (!full) {
        uint64_t updated = count + (first == count);
        memcpy(expected + 48, &updated, 8);
        memcpy(expected + blocks + 48 * first, key, 32);
        memcpy(expected + blocks + 48 * first + 32, pair, 16);
    }
#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 120;
#else
    const uint64_t call_frame = 32 + 112;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)seen, (uintptr_t)key, (uintptr_t)pair, (uintptr_t)(pair + 8)},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != w[7] || ctx.fault != 0 || ctx.stack != call_frame) {
        fprintf(stderr, "status=%" PRIu64 " fault=%" PRIu64 " stack=%" PRIu64 "\n",
                ctx.status, ctx.fault, ctx.stack);
        return 0;
    }
    if (memcmp(expected, seen, extent)) return 0;
    for (size_t j = 0; j < page; ++j)
        if ((j < pos || j >= pos + extent) && output[j] != 0xa7) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: seen-add-block VECTORS LINKED_BODY\n", stderr);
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
    uint64_t entry;
    if (fread(&entry, sizeof entry, 1, code) != 1) return 2;
    size_t length = fread(body, 1, page, code);
    if (!feof(code) || ferror(code) || entry >= length ||
        !protect(body, page, 0, 1)) return 2;
    fclose(code);

    char line[16384];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        char *cur = line;
        size_t fields = 0;
        for (;;) {
            if (fields >= sizeof v.words / sizeof v.words[0] || *cur < '0' || *cur > '9') return 2;
            char *end;
            v.words[fields++] = strtoull(cur, &end, 10);
            if (*end == '\n' && !end[1]) break;
            if (*end != ',') return 2;
            cur = end + 1;
        }
        if (fields != 8) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body + entry, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "seen-add-block", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 1636u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "seen-add-block");
    return 0;
}
