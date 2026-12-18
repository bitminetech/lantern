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

enum { CASES = 640 };
struct vector { uint8_t inputs[88], pair[64], digest[32]; };

static int load_cases(FILE *csv, struct vector *cases) {
    for (unsigned i = 0; i < CASES; i++) {
        for (unsigned j = 0; j < 184; j++) {
            unsigned value;
            if (fscanf(csv, "%u", &value) != 1 || value > 255) return 0;
            if (j < 88) cases[i].inputs[j] = (uint8_t)value;
            else if (j < 152) cases[i].pair[j-88] = (uint8_t)value;
            else cases[i].digest[j-152] = (uint8_t)value;
            if (j != 183 && fgetc(csv) != ',') return 0;
        }
    }
    return fscanf(csv, " %*c") == EOF && !ferror(csv);
}

static int check(const struct vector *cases, uint8_t *body) {
    size_t page = page_size();
    const size_t span = 2u << 20;
    uint8_t *src = allocate_guarded(page), *dst = allocate_guarded(page), *area = allocate_guarded(span);
    if (!src || !dst || !area || page < 128 || page > span || span % page ||
        !protect(dst+page, page, 1, 0) || !protect(src+page, page, 1, 0) ||
        !protect(area+span, span, 1, 0)) return 0;
    uint8_t *work = area+span;
    const uint64_t caps[] = {8, (1u<<20)-8, 1u<<20, span};
    const uint64_t header[] = {88,24,64};
    for (unsigned i = 0; i < CASES; i++) {
        uint8_t *state = src+page + ((i & 1) ? page-72 : 0);
        uint8_t *epoch = src+page + ((i & 2) ? 72 : page-80);
        uint8_t *kind = src+page + ((i & 8) ? 84 : 80);
        uint8_t *out = dst+page + ((i & 4) ? page-32 : 0);
        memcpy(kind, cases[i].inputs, 4);
        memcpy(epoch, cases[i].inputs+8, 8);
        memcpy(state, cases[i].inputs+16, 72);
        if (!protect(src+page, page, 0, 0)) return 0;
        for (unsigned j = 0; j < 4; j++) {
            const uint64_t cap = caps[j], short_buffer = j < 2;
            uint8_t seed = (uint8_t)(i * 37 + j);
            memset(dst+page, seed, page);
            memset(work, seed, page);
            memcpy(work, &cap, 8);
            struct abi_ctx ctx = { .fn = (uintptr_t)body, .paint = 4096,
                .arg = {(uintptr_t)state, (uintptr_t)kind, (uintptr_t)epoch, (uintptr_t)work, (uintptr_t)out} };
            abi_call(&ctx);
#if defined(__x86_64__)
            const uint64_t bound = 592 + 48;
#elif defined(__aarch64__)
            const uint64_t bound = 496 + 32;
#else
            const uint64_t bound = 560 + 32;
#endif
            if (ctx.status != short_buffer || ctx.fault || ctx.stack > bound ||
                memcmp(work, &cap, 8) || (!short_buffer && (!ctx.stack ||
                memcmp(work+8, header, 24) || memcmp(work+32, cases[i].pair, 64) ||
                memcmp(work+96, header+2, 8) || memcmp(out, cases[i].digest, 32)))) {
                fprintf(stderr, "get_domain case %u/%u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64 "\n",
                        i, j, ctx.status, ctx.fault, ctx.stack);
                return 0;
            }
            for (size_t k = 0; k < page; k++) {
                const uint8_t *p = dst+page+k;
                if (k >= (short_buffer ? 8 : 104) && work[k] != seed) return 0;
                if ((short_buffer || p < out || p >= out+32) && *p != seed) return 0;
            }
        }
        if (!protect(src+page, page, 1, 0)) return 0;
    }
    for (size_t k = page; k < span; k++) if (work[k]) return 0;
    release(src, page);
    release(dst, page);
    release(area, span);
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    static struct vector cases[CASES];
    FILE *vectors = fopen(argv[1], "rb"), *code = fopen(argv[2], "rb");
    if (!vectors || !code || !load_cases(vectors, cases)) return 2;
    const size_t page = page_size();
    for (unsigned fork = 0; fork < 8; fork++) {
        uint64_t info[4];
        if (fread(info, sizeof *info, 4, code) != 4) return 2;
        size_t off = info[0], n = info[1], delta = info[2], m = info[3];
        if (off >= 4096 || !n || n > 400 || delta < n || delta > (1u<<27) || !m || m > 4096) return 2;
        size_t span = (off+delta+m+page-1)/page*page;
        uint8_t *map = allocate_guarded(span);
        if (!map) return 2;
        uint8_t *body = map + span + off;
        if (!protect(map+span, span, 1, 0) || fread(body, 1, n, code) != n ||
            fread(body+delta, 1, m, code) != m || !protect(map+span, span, 0, 1)) return 2;
#if defined(__riscv)
        const size_t entry = 336;
#else
        const size_t entry = 272;
#endif
        if (n <= entry || !check(cases, body+entry)) return 1;
        release(map, span);
    }
    if (fgetc(code) != EOF || ferror(code)) return 2;
    fclose(code);
    fclose(vectors);
    printf("%u guarded state domain calls passed\n", 32 * CASES);
    return 0;
}
