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
    uint64_t words[4 + 48];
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
    uint32_t offsets[] = {8, (uint32_t)(236 + w[1]*8)}, fixed = 228;
    uint64_t length = offsets[1] + fixed + w[2]*8;
    size_t pos = placement == 0 ? 0 : placement == 1 ? page - 8 : 24;
    uint8_t *result = output + pos;
    uint8_t *index = input + pos;
    uint8_t *record = data + (placement == 0 ? 0 : placement == 1 ? page - 16 - length : 40);
    uint8_t *ssz = record + 16;
    uint64_t expected = w[3 + w[1] + w[2]];
    if (!protect(data, page, 1, 0) || !protect(input, page, 1, 0)) return 0;
    memset(output, 0xa7, page);
    memset(record, 0x96, 16 + length);
    memcpy(index, w, 8);
    memcpy(record + 8, &length, 8);
    memcpy(ssz, offsets, 8);
    for (size_t i = 0; i < 2; ++i) {
        memcpy(ssz + offsets[i], &fixed, 4);
        memcpy(ssz + offsets[i] + fixed, w + 3 + (i ? w[1] : 0), w[1+i]*8);
    }
    if (!protect(data, page, 0, 0) || !protect(input, page, 0, 0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)index, (uintptr_t)record, (uintptr_t)result},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != 0 || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    if (memcmp(result, &expected, WORD_BYTES)) return 0;
    for (size_t j = 0; j < page; ++j)
        if ((j < pos || j >= pos + WORD_BYTES) && output[j] != 0xa7) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fputs("usage: produce-in-slashing VECTORS LINKED_BODY PRESET\n", stderr);
        return 2;
    }
    if (strcmp(argv[3], "minimal") && strcmp(argv[3], "mainnet")) return 2;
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

    char line[1280];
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
        if (fields < 4 || v.words[1] > 24 || v.words[2] > 24 || fields != 4 + v.words[1] + v.words[2]) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "produce-in-slashing", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 512u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "produce-in-slashing");
    return 0;
}
