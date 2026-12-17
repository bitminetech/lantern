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


struct vector {
    uint64_t pos, count, seed, after, replacement[30];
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
                        uint8_t *state, uint8_t *cache, uint8_t *length, size_t page) {
    if (!v->count || v->count > 17 || v->pos >= v->count) return 0;
    size_t off = placement == 0 ? 0 : placement == 1 ? page - 8 : 168;
    size_t rows = placement == 0 ? 0 : placement == 1 ? page - 240 * v->count : 8;
    memset(state, 0x6d, page);
    memset(length, 0x5b, page);
    memset(cache, 0xc9, page);
    uint64_t offset = 240 * v->pos;
    memcpy(state + off, &offset, 8);
    memcpy(length + off, &v->count, 8);
    for (size_t j = 0; j < v->count; ++j) {
        for (size_t k = 0; k < 30; ++k) {
            uint64_t word = v->seed ^ (j * 32 + k);
            memcpy(cache + rows + 240 * j + 8 * k, &word, 8);
        }
    }
    if (!protect(state, page, 0, 0)) return 0;
    uint8_t *expected = malloc(2 * page);
    if (!expected) return 0;
    memcpy(expected, cache, page);
    memcpy(expected + page, length, page);
    memcpy(expected + rows + offset, v->replacement, 240);
    memcpy(expected + page + off, &v->after, 8);
    uint64_t status = 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)(state + off), (uintptr_t)(length + off),
                (uintptr_t)(cache + rows)},
        .paint = 4096,
    };
    abi_call(&ctx);
    int ok = ctx.status == status && ctx.fault == 0 && ctx.stack == call_frame &&
             memcmp(cache, expected, page) == 0 &&
             memcmp(length, expected + page, page) == 0 && protect(state, page, 1, 0);
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: node-drop-peer VECTORS LINKED_BODY\n", stderr);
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
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.pos, &v.count, &v.seed, &v.after, &consumed);
        if (fields != 4) return 2;
        for (size_t k = 0; k < 30; ++k) {
            int n = 0;
            if (sscanf(line + consumed, ",%" SCNu64 "%n", &v.replacement[k], &n) != 1) return 2;
            consumed += n;
        }
        if (line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page,
                              regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "node-drop-peer", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 612u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "node-drop-peer");
    return 0;
}
