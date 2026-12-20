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

enum { OUTPUT_BYTES = 8 };

enum { FIELDS = 37 };

static void word_at(uint8_t *p, uint64_t x) {
    memcpy(p, &x, sizeof x);
}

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

static int check_vector(const uint64_t *v, unsigned placement, uint8_t *body,
                        uint8_t *input, uint8_t *query, uint8_t *output, size_t page, int minimal) {
    uint8_t *word = output + (placement == 0 ? 0 : placement == 1 ? page - OUTPUT_BYTES : 16);
    const uint8_t canary = 0xa7;
    memset(output, canary, page);
    size_t stride = minimal ? 328 : 576;
    size_t offset = 2224 + stride * v[2];
    size_t extent = offset + 32 * v[3];
    if (extent + 8 > page) return 0;
    uint8_t *store = input + (placement == 0 ? 0 : placement == 1 ? page - extent : 8);
    uint8_t *scores = query + (placement == 0 ? 0 : placement == 1 ? page - 16 : 24);
    if (!protect(input, page, 1, 0) || !protect(query, page, 1, 0)) return 0;
    memset(input, 0x5d, page);
    memset(query, 0x9a, page);
    word_at(scores, stride * v[0]);
    word_at(scores + 8, v[1]);
    word_at(store, extent);
    word_at(store + 264, 2224);
    word_at(store + 272, v[2]);
    word_at(store + 280, offset);
    word_at(store + 288, v[3]);
    for (size_t i = 0; i < v[2]; ++i) {
        uint8_t *node = store + 2224 + i * stride;
        word_at(node + 64, v[6 + 5*i]);
        word_at(node + 80, v[7 + 5*i]);
        word_at(node + 208, v[8 + 5*i]);
        word_at(node + 256, v[9 + 5*i]);
        word_at(node + 264, v[10 + 5*i]);
    }
    memcpy(store + offset, v + 21, 32 * v[3]);
    if (!protect(input, page, 0, 0) || !protect(query, page, 0, 0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)store, (uintptr_t)scores, (uintptr_t)word},
        .paint = 4096,
    };
    abi_call(&ctx);
    uint64_t actual;
    memcpy(&actual, word, OUTPUT_BYTES);
    if (ctx.status != v[4] || ctx.fault != 0 || ctx.stack != call_frame ||
        (!ctx.status && actual != v[5])) {
        return 0;
    }
    for (uint8_t *p = output; p < output + page; ++p)
        if ((ctx.status || p < word || p >= word + OUTPUT_BYTES) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4 || (strcmp(argv[3], "minimal") && strcmp(argv[3], "mainnet"))) {
        fputs("usage: attestation-score VECTORS LINKED_BODY PRESET\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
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

    char line[1024];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        uint64_t v[FIELDS];
        char *cursor = line;
        for (int i = 0; i < FIELDS; ++i) {
            int consumed = 0;
            if (sscanf(cursor, "%" SCNu64 "%n", &v[i], &consumed) != 1 ||
                cursor[consumed] != (i == FIELDS-1 ? '\n' : ',')) return 2;
            cursor += consumed + 1;
        }
        if (*cursor || !v[2] || v[2] > 3 || v[0] >= v[2] || v[1] > 3 || v[3] > 4 ||
            (v[4] && v[4] != 4 && v[4] != 33)) return 2;
        for (size_t j = 0; j < v[2]; ++j)
            if ((v[7+5*j] != UINT64_MAX && v[7+5*j] >= j) ||
                (v[10+5*j] != UINT64_MAX && v[10+5*j] >= v[2])) return 2;
        for (size_t j = 0; j < v[3]; ++j)
            if (v[22+4*j] != UINT64_MAX && v[22+4*j] >= v[2]) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(v, placement, body, regions[1] + page, regions[2] + page, regions[3] + page, page, !strcmp(argv[3], "minimal"))) {
                fprintf(stderr, "%s vector %u at placement %u\n", "attestation-score", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 2048u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "attestation-score");
    return 0;
}
