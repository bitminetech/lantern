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
    uint64_t entry[8], child[4], fill, kind;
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
                        uint8_t *state, uint8_t *output, uint8_t *child, size_t page) {
    size_t start = placement == 0 ? 0 : placement == 1 ? page - 248 : 168;
    size_t out = placement == 0 ? 0 : placement == 1 ? page - 32 : 168;
    memset(state, 0x6d, page);
    memset(output, (int)v->fill, page);
    memset(child, 255 - (int)v->fill, page);
    memcpy(state + start + 176, v->entry, 32);
    memcpy(state + start + 224, &v->entry[4], 8);
    memcpy(state + start + 216, &v->entry[5], 8);
    memcpy(state + start + 232, &v->entry[6], 8);
    memcpy(state + start + 64, &v->entry[7], 8);
    memcpy(child + start + 144, v->child, 32);
    uint8_t *expected = malloc(page * 3);
    if (!expected) return 0;
    memcpy(expected, state, page);
    memcpy(expected + page, output, page);
    memcpy(expected + page + out, &v->kind, 8);
    memcpy(expected + page + out + 8, &v->entry[5], 24);
    memcpy(expected + page * 2, child, page);
    uint64_t status = 0;
    if (!protect(state, page, 0, 0) || !protect(child, page, 0, 0)) { free(expected); return 0; }

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)(state + start), (uintptr_t)(child + start), (uintptr_t)(output + out)},
        .paint = 4096,
    };
    abi_call(&ctx);
    int ok = protect(state, page, 1, 0) && protect(child, page, 1, 0) && ctx.status == status && ctx.fault == 0 && ctx.stack == call_frame &&
             memcmp(state, expected, page) == 0 && memcmp(output, expected + page, page) == 0 &&
             memcmp(child, expected + page * 2, page) == 0;
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: node-db-envelope-put VECTORS LINKED_BODY\n", stderr);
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

    char line[512];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                            ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                            ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                            ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.entry[0], &v.entry[1], &v.entry[2], &v.entry[3],
                            &v.entry[4], &v.entry[5], &v.entry[6], &v.entry[7],
                            &v.child[0], &v.child[1], &v.child[2], &v.child[3],
                            &v.fill, &v.kind, &consumed);
        if (fields != 14 || v.fill > 255 ||
            line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "node-db-envelope-put", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 6168u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "node-db-envelope-put");
    return 0;
}
