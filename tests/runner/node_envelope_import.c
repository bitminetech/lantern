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
    uint64_t status, state, envelope, old, marker, payload, importing, a, data;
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
                        uint8_t *state, uint8_t *cache, uint8_t *output, size_t page) {
    size_t off = placement == 0 ? 0 : placement == 1 ? page - 16 : 168;
    size_t event = placement == 0 ? 0 : placement == 1 ? page - 8 : 256;
    size_t rows = placement == 0 ? 0 : placement == 1 ? page - 152 : 232;
    memset(state, 0x6d, page);
    memset(cache, 0xc9, page);
    memset(output, 0xaa, page);
    memcpy(state + event, &v->status, 8);
    memcpy(cache + rows, &v->state, 8);
    memcpy(cache + rows + 40, &v->old, 8);
    memcpy(cache + rows + 136, &v->envelope, 8);
    memcpy(cache + rows + 144, &v->marker, 8);
    if (!protect(state, page, 0, 0)) return 0;
    uint8_t *expected = malloc(2 * page);
    if (!expected) return 0;
    memcpy(expected, cache, page);
    memcpy(expected + page, output, page);
    memcpy(expected + rows + 40, &v->payload, 8);
    memcpy(expected + rows + 144, &v->importing, 8);
    memcpy(expected + page + off, &v->a, 8);
    memcpy(expected + page + off + 8, &v->data, 8);
    uint64_t status = 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)(state + event), (uintptr_t)(cache + rows), (uintptr_t)(output + off)},
        .paint = 4096,
    };
    abi_call(&ctx);
    int ok = ctx.status == status && ctx.fault == 0 && ctx.stack == call_frame &&
             memcmp(cache, expected, page) == 0 && memcmp(output, expected + page, page) == 0 &&
             protect(state, page, 1, 0);
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: node-envelope-import VECTORS LINKED_BODY\n", stderr);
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

    char line[256];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                            ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.status, &v.state, &v.envelope, &v.old, &v.marker,
                            &v.payload, &v.importing, &v.a, &v.data, &consumed);
        if (fields != 9 ||
            line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page,
                              regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "node-envelope-import", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 5184u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "node-envelope-import");
    return 0;
}
