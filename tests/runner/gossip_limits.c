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
    uint64_t kind, view[7], status;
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
                        uint8_t *input, int minimal, size_t page) {
    const size_t block_offsets[] = {216, 232, 248, 264, 280, minimal ? 400 : 456, minimal ? 432 : 488};
    const size_t extent = v->kind ? (minimal ? 456 : 512) : 88;
    uint8_t *record = input + (placement == 0 ? page - extent : placement == 1 ? 0 : 168);
    if (!protect(input, page, 1, 0)) return 0;
    memset(input, 0xa7, page);
    for (unsigned i = 0; i < (v->kind ? 7u : 4u); ++i)
        memcpy(record + (v->kind ? block_offsets[i] : 32 + 16 * i), &v->view[i], WORD_BYTES);
    if (!protect(input, page, 0, 0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)record},
        .paint = 4096,
    };
    abi_call(&ctx);
    return ctx.status == v->status && !ctx.fault && ctx.stack == call_frame;
}

int main(int argc, char **argv) {
    if (argc != 5 || (strcmp(argv[4], "mainnet") && strcmp(argv[4], "minimal")) ||
        (strcmp(argv[3], "request-limits") && strcmp(argv[3], "block-limits"))) {
        fputs("usage: gossip-limits VECTORS LINKED_BODY request-limits|block-limits mainnet|minimal\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < 680) return 2;
    uint8_t *regions[2];
    for (unsigned i = 0; i < 2; ++i) {
        regions[i] = allocate_guarded(page);
        if (!regions[i] || !protect(regions[i] + page, page, 1, 0)) return 2;
    }
    uint8_t *body = regions[0] + page;
    size_t length = fread(body, 1, page, code);
    if (!feof(code) || ferror(code) || length == 0 ||
        !protect(body, page, 0, 1)) return 2;
    fclose(code);

    char line[256];
    const unsigned block = !strcmp(argv[3], "block-limits");
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                            ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n", &v.kind,
                            &v.view[0], &v.view[1], &v.view[2], &v.view[3], &v.view[4],
                            &v.view[5], &v.view[6], &v.status, &consumed);
        if (fields != 9 || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        if (v.kind > 1 || (v.status && v.status != 45)) return 2;
        if (v.kind != block) continue;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, !strcmp(argv[4], "minimal"), page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", argv[3], count, placement);
                return 1;
            }
        ++count;
    }
    if (count != (block ? 177u : 44u) || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 2; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, argv[3]);
    return 0;
}
