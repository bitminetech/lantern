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
    uint64_t words[3];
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

static int check_vector(const struct vector *v, unsigned placement, int level, int minimal, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page) {
    const uint64_t count = v->words[0], drop = v->words[1], seed = v->words[2];
    if (count > 256) return 0;
    const size_t width = 24;
    const size_t offset = (minimal ? 0x28c8 : 0x29c2c8) + (level == 7 ? 16 : 0);
    const size_t relative = offset + 0x2000 + 8 * (seed % 37);
    const size_t extent = relative + count * width;
    const size_t pos = placement == 0 ? 0 : placement == 1 ? page - extent : 24;
    uint8_t *state = data + pos;
    uint8_t *header = state + offset;
    uint8_t *entries = state + relative;
    uint8_t *request = input + (placement == 0 ? page - 8 : placement == 1 ? 0 : 24);
    const size_t before = placement == 0 ? 0 : 8;
    const size_t after = placement == 1 ? 0 : 8;
    size_t bytes = extent + before + after;
    uint8_t *start = state - before;
    if (!protect(input, page, 1, 0)) return 0;
    memcpy(request, &drop, 8);
    if (!protect(input, page, 0, 0)) return 0;
    memset(start, 0xa7, bytes);
    memcpy(state, &extent, 8);
    memcpy(header, &relative, 8);
    memcpy(header + 8, &count, 8);
    for (size_t i = 0; i < count * width; ++i)
        entries[i] = (uint8_t)((seed >> (8 * (i % 8))) ^ (i * 37 + i / 17));
    memcpy(output, start, bytes);
    uint64_t remaining = drop < count ? count - drop : 0;
    memcpy(output + before + offset + 8, &remaining, 8);
    if (remaining) memmove(output + before + relative, entries + drop * width, remaining * width);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)state, (uintptr_t)request},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != 0 || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    if (memcmp(start, output, bytes) || memcmp(request, &drop, 8)) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fputs("usage: update-pending-partial-withdrawals VECTORS LINKED_BODY LEVEL PRESET\n", stderr);
        return 2;
    }
    if (argv[3][0] < '0' || argv[3][0] > '7' || argv[3][1]) return 2;
    int minimal = strcmp(argv[4], "minimal") == 0;
    if (!minimal && strcmp(argv[4], "mainnet") != 0) return 2;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = (0x300000 / page_size()) * page_size();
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

    if (!protect(regions[1] + page, page, 0, 0)) return 2;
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
        if (fields != 3) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, argv[3][0] - '0', minimal, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "update-pending-partial-withdrawals", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 128u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "update-pending-partial-withdrawals");
    return 0;
}
