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

enum { WORD_BYTES = 16 };

struct vector {
    uint64_t first, second, seed, alias;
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

static size_t position(unsigned placement, size_t page, size_t bytes) {
    return placement == 0 ? 0 : placement == 1 ? page - bytes : 24;
}

static void make_list(uint8_t *list, uint64_t n, uint64_t seed) {
    uint64_t header[] = {24 + 48*n, 24, n};
    memcpy(list, header, 24);
    for (size_t i = 0; i < 48*n; ++i)
        list[24+i] = (uint8_t)((seed >> (8*(i%8))) ^ (37*i + i/17));
}

static int check_vector(const struct vector *v, unsigned placement, int minimal, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page) {
    uint64_t limit = minimal ? 4 : 16;
    if (v->first > 16 || v->second > 16 - v->first || v->alias > 1 ||
        (v->alias && v->first != v->second)) return 0;
    uint64_t n = v->first % (v->alias ? limit/2 + 1 : limit + 1);
    uint64_t m = v->alias ? n : v->second % (limit - n + 1);
    uint64_t header[] = {24 + 48*limit, 24, n+m};
    uint8_t *prior = input + position(placement, page, 24+48*n);
    uint8_t *extra = v->alias ? prior : data + position(placement, page, 24+48*m);
    uint8_t *out = output + position(placement, page, header[0]);
    if (!protect(input, page, 1, 0) || !protect(data, page, 1, 0)) return 0;
    make_list(prior, n, v->seed);
    if (!v->alias) make_list(extra, m, ~v->seed);
    if (!protect(input, page, 0, 0) || !protect(data, page, 0, 0)) return 0;
    memset(output, 0xa7, page);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)prior, (uintptr_t)extra, (uintptr_t)out},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != 0 || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    if (memcmp(out, header, 24) || memcmp(out+24, prior+24, 48*n) ||
        memcmp(out+24+48*n, extra+24, 48*m)) return 0;
    for (uint8_t *p = output; p < out; ++p) if (*p != 0xa7) return 0;
    for (uint8_t *p = out+24+48*(n+m); p < output+page; ++p) if (*p != 0xa7) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fputs("usage: concat-withdrawals VECTORS LINKED_BODY PRESET\n", stderr);
        return 2;
    }
    int minimal = strcmp(argv[3], "minimal") == 0;
    if (!minimal && strcmp(argv[3], "mainnet") != 0) return 2;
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
    size_t length = fread(body, 1, page, code);
    if (!feof(code) || ferror(code) || length == 0 ||
        !protect(body, page, 0, 1)) return 2;
    fclose(code);

    char line[256];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.first, &v.second, &v.seed, &v.alias, &consumed);
        if (fields != 4 || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, minimal, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "concat-withdrawals", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 162u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "concat-withdrawals");
    return 0;
}
