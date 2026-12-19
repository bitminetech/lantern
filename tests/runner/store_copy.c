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
    uint64_t words[9];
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
    size_t blocks = w[1], count = w[2], capacity = w[5];
    uint64_t nodes = w[3], validators = w[4];
    if (w[0] > 1 || blocks > 8 || count > 13 || w[6] > 4 || w[7] > 6 ||
        capacity < 8 || capacity > 12288 || w[8] > 1) return 0;
    size_t first = 2224 + w[6]*8, second = first + blocks*part + w[7]*8;
    size_t extent = second + count*32;
    size_t pos = placement == 0 ? 0 : placement == 1 ? (page-capacity)&~(size_t)7 : 24;
    uint8_t *room = input + (placement == 0 ? 0 : placement == 1 ? page-16 : 56);
    uint8_t *src = data + (placement == 0 ? 0 : placement == 1 ? span-extent : 24);
    uint8_t *result = output + pos;
    const int canary = placement ? 0xa7 : 0x39;
    if (!protect(data, span, 1, 0) || !protect(input, page, 1, 0)) return 0;
    memset(output, canary, page);
    store(result, 0, capacity);
    for (size_t j = 0; j < extent; ++j) src[j] = (uint8_t)(113*j + (j>>8) + count);
    store(src, 0, extent);
    store(src, 264, first);
    store(src, 272, blocks);
    store(src, 280, second);
    store(src, 288, count);
    store(room, 0, nodes);
    store(room, 8, validators);
    if (!protect(data, span, 0, 0) || !protect(input, page, 0, 0)) return 0;
    uint8_t expected[12288];
    memset(expected, canary, sizeof expected);
    store(expected, 0, capacity);
    if (!w[8]) {
        if (nodes > 10 || validators > 17 || nodes < blocks || validators < count) return 0;
        size_t start = 2224 + nodes*part;
        if (start + validators*32 > capacity) return 0;
        memcpy(expected+8, src+8, 2216);
        store(expected, 264, 2224);
        store(expected, 280, start);
        store(expected, 288, validators);
        memcpy(expected+2224, src+first, blocks*part);
        memcpy(expected+start, src+second, count*32);
        for (size_t j = count; j < validators; ++j) {
            memset(expected+start+j*32, 0, 32);
            store(expected, start+j*32+8, UINT64_MAX);
        }
    }

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)src, (uintptr_t)room, (uintptr_t)result},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != w[8] || ctx.fault || ctx.stack != call_frame) return 0;
    for (size_t j = 0; j < page; ++j)
        if (output[j] != (j >= pos && j < pos + capacity ? expected[j-pos] : canary)) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4 || (strcmp(argv[3], "0") && strcmp(argv[3], "1"))) return 2;
    size_t preset = (size_t)(argv[3][0] - '0'), part = preset ? 328 : 576;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 4 * page_size();
    if (!vectors || !code || page < 16384) return 2;
    size_t span = page;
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
            if (fields != 9) return 2;
            if (v.words[0] != preset) continue;
            if (!check_vector(&v, placement, part, body, regions[1] + page, regions[2] + page, regions[3] + span, page, span)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "store_copy", count, placement);
                return 1;
            }
            ++count;
        }
        if (count != 480u || ferror(vectors)) return 2;
    }
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], i == 3 ? span : page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "store_copy");
    return 0;
}
