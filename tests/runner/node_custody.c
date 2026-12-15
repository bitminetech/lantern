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
    uint64_t words[8 + 5 + 2 * 8];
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

static uint8_t canary[0x90000];

static int check_vector(const struct vector *v, unsigned placement, int minimal, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page) {
    const uint64_t *w = v->words;
    size_t vo = minimal ? 0x1128 : 0x80128;
    size_t validators = (size_t)w[4], proposers = (size_t)w[5];
    size_t state_bytes = vo + 16 + 128 * validators;
    size_t node_bytes = 4256 + 136 * proposers;
    size_t pos = placement == 0 ? 0 : placement == 1 ? page - 8 : 24;
    uint8_t *result = output + pos;
    uint8_t *state = input + (placement == 0 ? 0 : placement == 1 ? page - state_bytes : 24);
    uint8_t *node = data + (placement == 0 ? 0 : placement == 1 ? page - node_bytes : 24);
    uint8_t *epoch = data + (placement == 0 ? page - 8 : 0);
    uint64_t status = w[6 + validators + 2 * proposers];
    uint64_t expected = w[7 + validators + 2 * proposers];
    if (!protect(data, page, 1, 0) || !protect(input, page, 1, 0)) return 0;
    memcpy(epoch, w, 8);
    uint64_t refs[] = {vo + 16, validators, 4256, proposers};
    memcpy(state + vo, refs, 16);
    memcpy(node + 4240, refs + 2, 16);
    memcpy(node + 1112, w + 1, 8);
    memcpy(node + 1104, w + 2, 8);
    memcpy(node + 1024, w + 3, 8);
    for (size_t i = 0; i < validators; ++i)
        memcpy(state + vo + 16 + i * 128 + 80, w + 6 + i, 8);
    for (size_t i = 0; i < proposers; ++i)
        memcpy(node + 4256 + i * 136, w + 6 + validators + 2 * i, 16);
    if (!protect(data, page, 0, 0) || !protect(input, page, 0, 0)) return 0;
    memset(output + pos, 0xa7, 8);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)state, (uintptr_t)node, (uintptr_t)epoch, (uintptr_t)result},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != status || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    if (status) expected = UINT64_C(0xa7a7a7a7a7a7a7a7);
    if (memcmp(result, &expected, WORD_BYTES)) return 0;
    memset(result, 0xa7, WORD_BYTES);
    if (memcmp(output, canary, page)) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fputs("usage: node-custody VECTORS LINKED_BODY PRESET\n", stderr);
        return 2;
    }
    int minimal = !strcmp(argv[3], "minimal");
    if (!minimal && strcmp(argv[3], "mainnet")) return 2;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = (0x81000 / page_size() + 1) * page_size();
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

    if (page > sizeof canary) return 2;
    memset(canary, 0xa7, page);
    memset(regions[2] + page, 0xa7, page);
    char line[1024];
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
        if (fields < 8 || v.words[4] > 5 || v.words[5] > 8 ||
            fields != 8 + v.words[4] + 2 * v.words[5]) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, minimal, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "node-custody", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 1280u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "node-custody");
    return 0;
}
