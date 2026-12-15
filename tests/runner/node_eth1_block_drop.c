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
    uint64_t seed, request, size, status, output;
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
                        uint8_t *input, uint8_t *output, size_t page) {
    const uint8_t canary = 0xa7;
    const size_t extent = v->size;
    uint8_t *list = output + (placement == 0 ? 0 : placement == 1 ? page - extent : 24);
    uint8_t *query = input + (placement == 0 ? page - 8 : placement == 1 ? 0 : 56);
    if (extent + 24 > page || v->output != (v->request ? v->request - 1 : 0)) return 0;
    memset(input, canary, page);
    memset(output, canary, page);
    memcpy(query, &v->request, 8);
    for (size_t i = 0; i < v->size; ++i)
        list[i] = (uint8_t)(v->seed * 3 + 37*i + (i / 88) * v->seed);
    uint8_t expected[4048];
    if (extent) memcpy(expected, list, extent);
    if (v->output) memmove(expected, expected + 88, 88*v->output);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)list, (uintptr_t)query},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != v->status || ctx.fault != 0 || ctx.stack != call_frame ||
        (extent && memcmp(expected, list, extent)) || memcmp(query, &v->output, 8)) return 0;
    for (uint8_t *p = input; p < input + page; ++p)
        if ((p < query || p >= query + 8) && *p != canary) return 0;
    for (uint8_t *p = output; p < output + page; ++p)
        if ((p < list || p >= list + extent) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4 || strcmp(argv[3], "node-eth1-block-drop")) {
        fputs("usage: node-eth1-block-drop VECTORS LINKED_BODY node-eth1-block-drop\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < 4096) return 2;
    uint8_t *regions[3];
    for (unsigned i = 0; i < 3; ++i) {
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
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.seed, &v.request, &v.size, &v.status, &v.output, &consumed);
        if (fields != 5 || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        if (v.seed > 15 || v.status || v.size > 4048 || v.request > 46 || v.request * 88 != v.size) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", argv[3], count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 752u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, argv[3]);
    return 0;
}
