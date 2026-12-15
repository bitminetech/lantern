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

static int check_vector(const struct vector *v, unsigned placement, int minimal, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page) {
    const size_t pos = placement == 0 ? 0 : placement == 1 ? page - 8 : 24;
    uint8_t *result = output + pos;
    const size_t extent = minimal ? 0x1be8 : 0x2901e8;
    uint8_t *state = data + (placement == 0 ? 0 : placement == 1 ? page - extent : 24);
    uint64_t index = v->words[minimal ? 2 : 1];
    const size_t stride = page_size();
    const size_t ring = minimal ? 64 : 65536;
    const size_t base = minimal ? 0x1148 : 0x80148;
    const size_t offset = base + index * 32;
    const size_t src = base + (index + ring - 1) % ring * 32;
    if (index >= ring || offset + 32 > extent) return 0;
    const size_t first = (size_t)(state - data) / stride * stride;
    const size_t block = (size_t)(state + offset - data) / stride * stride;
    const size_t end = ((size_t)(state + offset + 31 - data) / stride + 1) * stride;
    const size_t from = (size_t)(state + src - data) / stride * stride;
    const size_t stop = ((size_t)(state + src + 31 - data) / stride + 1) * stride;
    if (!protect(data + first, stride * 2, 1, 0) ||
        !protect(data + block, end - block, 1, 0) ||
        !protect(data + from, stop - from, 1, 0)) return 0;
    memset(data + block, 0x96, end - block);
    memcpy(state + 48, &v->words[0], 8);
    uint8_t digest[32];
    for (size_t j = 0; j < 32; ++j) digest[j] = (uint8_t)(v->words[0] + j * 73);
    memcpy(state + src, digest, 32);
    memset(result - (pos ? 8 : 0), 0xa7, pos ? 16 : 8);
    if (pos + 8 < page) memset(result + 8, 0xa7, 8);
    if (!protect(data, page, 0, 0) || !protect(data + block, end - block, 1, 0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)state, (uintptr_t)input, (uintptr_t)(input + 4096), (uintptr_t)result},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != 0 || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    uint64_t zero = 0;
    if (memcmp(result, &zero, 8) || memcmp(state + 48, &v->words[0], 8)) return 0;
    for (size_t i = 0; i < 8; ++i) {
        if (pos && result[-8 + (int)i] != 0xa7) return 0;
        if (pos + 8 < page && result[8+i] != 0xa7) return 0;
    }
    if (memcmp(state + src, digest, 32) || memcmp(state + offset, digest, 32)) return 0;
    for (uint8_t *p = data + block; p < data + end; ++p) {
        if (p >= state + 48 && p < state + 56) continue;
        if (p >= state + src && p < state + src + 32) continue;
        if (p >= state + offset && p < state + offset + 32) continue;
        if (*p != 0x96) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fputs("usage: process-randao-mixes-reset VECTORS LINKED_BODY LEVEL PRESET\n", stderr);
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
            if (!check_vector(&v, placement, minimal, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "process-randao-mixes-reset", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 128u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "process-randao-mixes-reset");
    return 0;
}
