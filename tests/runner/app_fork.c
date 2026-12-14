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

enum { SCHEDULE_BYTES = 120, SCHEDULE_WORDS = 15, WORD_BYTES = 8, INPUT_REGIONS = 4 };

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

static int check(const uint8_t *body, const uint64_t *slot, const uint64_t *schedule,
                 uint8_t *out, size_t page, unsigned edge, uint64_t expected) {
    uint8_t *word = edge ? out + page - WORD_BYTES : out;
    const uint8_t canary = 0xa7;
    memset(out, canary, page);
    uint64_t paint = UINT64_MAX - expected;
    memcpy(word, &paint, WORD_BYTES);
#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)slot, (uintptr_t)schedule, (uintptr_t)word},
        .paint = 4096,
    };
    abi_call(&ctx);
    uint64_t actual;
    memcpy(&actual, word, WORD_BYTES);
    if (ctx.status || ctx.fault || ctx.stack != call_frame || actual != expected) {
        fprintf(stderr, "expected=%" PRIu64 " status=%" PRIu64 " fork=%" PRIu64
                " abi=%" PRIx64 " stack=%" PRIu64 "\n",
                expected, ctx.status, actual, ctx.fault, ctx.stack);
        return 0;
    }
    for (uint8_t *p = out; p < out + page; ++p)
        if ((p < word || p >= word + WORD_BYTES) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4 || (strcmp(argv[2], "mainnet") && strcmp(argv[2], "minimal"))) {
        fputs("usage: app-fork VECTORS PRESET LINKED_BODY\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "r");
    FILE *code = fopen(argv[3], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < SCHEDULE_BYTES) return 2;
    uint8_t *regions[INPUT_REGIONS];
    for (unsigned i = 0; i < INPUT_REGIONS; ++i) {
        regions[i] = allocate_guarded(page);
        if (!regions[i] || !protect(regions[i] + page, page, 1, 0)) return 2;
    }
    uint8_t *body = regions[0] + page;
    uint8_t *slot_page = regions[1] + page;
    uint8_t *cfg_page = regions[2] + page;
    uint8_t *out_page = regions[3] + page;
    size_t length = fread(body, 1, page, code);
    if (!feof(code) || ferror(code) || !length || !protect(body, page, 0, 1)) return 2;
    fclose(code);

    char line[512], preset[8], trailing;
    unsigned count = 0, coverage = 0;
    while (fgets(line, sizeof line, vectors)) {
        uint64_t slot, cfg[SCHEDULE_WORDS], fork;
        memset(cfg, 0xa7, sizeof cfg);
        if (sscanf(line, "%7s %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                   " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %c",
                   preset, &slot, &cfg[2], &cfg[4], &cfg[6], &cfg[8], &cfg[10], &cfg[12],
                   &cfg[14], &fork, &trailing) != 10 || fork >= 8) return 2;
        if (strcmp(preset, "mainnet") && strcmp(preset, "minimal")) return 2;
        if (strcmp(preset, argv[2])) continue;
        ++count;
        coverage |= 1u << fork;
        for (unsigned placement = 0; placement < 8; ++placement) {
            uint64_t *slot_ptr = (uint64_t *)(slot_page + ((placement & 1) ? page - WORD_BYTES : 0));
            uint64_t *cfg_ptr = (uint64_t *)(cfg_page + ((placement & 2) ? page - SCHEDULE_BYTES : 0));
            if (!protect(slot_page, page, 1, 0) || !protect(cfg_page, page, 1, 0)) return 2;
            memcpy(slot_ptr, &slot, sizeof slot);
            memcpy(cfg_ptr, cfg, sizeof cfg);
            // The genesis-version word can also hold the public slot. Its bytes
            // are inside the portable schedule, and are unused by the scan.
            cfg[0] = slot;
            cfg_ptr[0] = slot;
            if (!protect(slot_page, page, 0, 0) || !protect(cfg_page, page, 0, 0)) return 2;
            if (!check(body, slot_ptr, cfg_ptr, out_page, page, placement & 4, fork) ||
                !check(body, cfg_ptr, cfg_ptr, out_page, page, placement & 4, fork) ||
                memcmp(slot_ptr, &slot, sizeof slot) || memcmp(cfg_ptr, cfg, sizeof cfg)) {
                fprintf(stderr, "%s row %u placement %u\n", preset, count, placement);
                return 1;
            }
        }
    }
    if (ferror(vectors) || !count || coverage != 255) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < INPUT_REGIONS; ++i) release(regions[i], page);
    printf("%u %s fork vectors passed at every page edge with disjoint and overlapping read-only inputs\n",
           count, argv[2]);
    return 0;
}
