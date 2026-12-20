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
    uint64_t words[60];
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

static void store(uint8_t *p, size_t off, uint64_t value) { memcpy(p + off, &value, 8); }

static int check_vector(const struct vector *v, unsigned placement, size_t part, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page, size_t span) {
    const uint64_t *w = v->words;
    size_t n = w[1], count = w[2], capacity = w[3];
    if (n > 10 || count > 12 || capacity < 8 || capacity > span-32 || w[7] > n) return 0;
    size_t vals = 2224 + n*part, extent = vals + count*32;
    size_t start = placement == 0 ? 0 : placement == 1 ? page-extent : 32;
    size_t offset = placement == 0 ? 0 : placement == 1 ? (span-capacity)&~(size_t)7 : 16;
    uint8_t *src = input+start, *expected = output+start, *work = data+offset;
    const uint64_t *keys = w+8, *parent = w+18, *payload = w+28, *votes = w+38, *map = w+50;
    memset(input, 0x87, page);
    for (size_t i = 0; i < extent; ++i) src[i] = (uint8_t)(i*37 + i/7 + count);
    store(src, 0, extent);
    memset(src+72, 0, 32);
    store(src, 72+8*(count%4), w[4]);
    store(src, 264, 2224);
    store(src, 272, n);
    store(src, 280, vals);
    store(src, 288, count);
    for (size_t i = 0; i < n; ++i) {
        uint8_t *row = src+2224+i*part;
        if ((parent[i] != UINT64_MAX && parent[i] >= i) ||
            (payload[i] != UINT64_MAX && payload[i] >= n) ||
            (map[i] != UINT64_MAX && map[i] >= w[7])) return 0;
        memset(row, 0, 32);
        store(row, 8*(count%4), keys[i]);
        store(row, 80, parent[i]);
        store(row, 264, payload[i]);
    }
    for (size_t i = 0; i < count; ++i) store(src, vals+32*i+8, votes[i]);
    memcpy(output, input, page);
    if (w[5] == 0) {
        store(expected, 272, w[7]);
        for (size_t i = 0; i < n; ++i) {
            if (map[i] == UINT64_MAX) continue;
            uint8_t *row = expected+2224+map[i]*part;
            memcpy(row, src+2224+i*part, part);
            if (i != w[6] && parent[i] >= n) return 0;
            store(row, 80, i == w[6] ? UINT64_MAX : map[parent[i]]);
            store(row, 264, payload[i] >= n ? UINT64_MAX : map[payload[i]]);
        }
        for (size_t i = 0; i < count; ++i)
            store(expected, vals+32*i+8, votes[i] < n ? map[votes[i]] : votes[i]);
    }
    const uint8_t paint = 0x57 + placement;
    memset(data, paint, span);
    store(work, 0, capacity);
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)src, (uintptr_t)work},
        .paint = 4096,
    };
    abi_call(&ctx);
#if defined(__x86_64__)
    const size_t limit = 48 + 96;
#else
    const size_t limit = 32 + 96;
#endif
    if (ctx.status != w[5] || ctx.fault || ctx.stack > limit || memcmp(input, output, page)) {
        fprintf(stderr, "status=%llu fault=%llu stack=%llu\n", (unsigned long long)ctx.status,
                (unsigned long long)ctx.fault, (unsigned long long)ctx.stack);
        return 0;
    }
    uint64_t len;
    memcpy(&len, work, 8);
    if (len != capacity) return 0;
    size_t end = offset + (capacity & ~(size_t)7);
    size_t begin = end - (w[5] ? 0 : n*8);
    memset(work, paint, 8);
    for (size_t j = 0; j < span; ++j)
        if ((j < begin || j >= end) && data[j] != paint) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4 || (strcmp(argv[3], "0") && strcmp(argv[3], "1"))) return 2;
    size_t preset = (size_t)(argv[3][0] - '0'), part = preset ? 328 : 576;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 4 * page_size();
    if (!vectors || !code || page < 16384) return 2;
    size_t span = (1048576 / page + 2) * page;
    uint8_t *regions[4];
    for (unsigned i = 0; i < 4; ++i) {
        size_t len = i == 3 ? span : page;
        regions[i] = allocate_guarded(len);
        if (!regions[i] || !protect(regions[i] + len, len, 1, 0)) return 2;
    }
    uint8_t *body = regions[0] + page;
    size_t length = fread(body, 1, page, code);
    if (!feof(code) || ferror(code) || length == 0 ||
        !protect(body, page, 0, 1)) return 2;
    fclose(code);

    char line[2048];
    unsigned count = 0;
    for (unsigned placement = 0; placement < 3; ++placement) {
        rewind(vectors);
        count = 0;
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
            if (fields != 60) return 2;
            if (v.words[0] != preset) continue;
            if (!check_vector(&v, placement, part, body, regions[1] + page, regions[2] + page, regions[3] + span, page, span)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "store_prune", count, placement);
                return 1;
            }
            ++count;
        }
        if (count != 512u || ferror(vectors)) return 2;
    }
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], i == 3 ? span : page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "store_prune");
    return 0;
}
