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
    uint64_t start, count, msg, body, field, begin, end, offsets[4], index, status, answer[3];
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
                        uint8_t *state, uint8_t *output, uint8_t *query, size_t page) {
    uint64_t extent = v->start + ((v->count + 7) & ~UINT64_C(7));
    if (extent > page - 128 || v->start < 24 || v->start > 128 || v->count > 2048) return 0;
    uint8_t *src = state + (placement == 0 ? 0 : placement == 1 ? page - extent : 128);
    size_t offset = placement == 0 ? 0 : placement == 1 ? page - 24 : 64;
    memset(state, 0x6d, page);
    memset(output, 0xa7, page);
    memcpy(src, &extent, 8);
    memcpy(src + 8, &v->start, 8);
    memcpy(src + 16, &v->count, 8);
    uint8_t *ask = query + (placement == 0 ? 0 : placement == 1 ? page - 16 : 72);
    memset(query, 0xa5, page);
    memcpy(ask, &v->field, 8);
    memcpy(ask + 8, &v->index, 8);
    uint64_t dir = v->msg + v->body + 204 + v->field;
    uint64_t base = v->msg + v->body + v->begin;
    if (v->count >= 4) memcpy(src + v->start, &v->msg, 4);
    if (v->msg + 84 <= v->count) memcpy(src + v->start + v->msg + 80, &v->body, 4);
    if (dir + 8 <= v->count) {
        memcpy(src + v->start + dir, &v->begin, 4);
        memcpy(src + v->start + dir + 4, &v->end, 4);
    }
    for (unsigned k = 0; k < 4; ++k)
        if (base + k * 4 + 4 <= v->count) memcpy(src + v->start + base + k * 4, &v->offsets[k], 4);
    uint8_t *expected = malloc(page * 3);
    if (!expected) return 0;
    memcpy(expected, state, page);
    memcpy(expected + page, output, page);
    memcpy(expected + 2 * page, query, page);
    if (!v->status) memcpy(expected + page + offset, v->answer, 24);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)src, (uintptr_t)ask, (uintptr_t)(output + offset)},
        .paint = 4096,
    };
    abi_call(&ctx);
    int ok = ctx.status == v->status && ctx.fault == 0 && ctx.stack == call_frame &&
             memcmp(query, expected + 2 * page, page) == 0 &&
             memcmp(state, expected, page) == 0 && memcmp(output, expected + page, page) == 0;
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: node-body-item VECTORS LINKED_BODY\n", stderr);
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
                            ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.start, &v.count, &v.msg, &v.body, &v.field, &v.begin, &v.end,
                            &v.offsets[0], &v.offsets[1], &v.offsets[2], &v.offsets[3],
                            &v.index, &v.status, &v.answer[0], &v.answer[1], &v.answer[2], &consumed);
        if (fields != 16 ||
            line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "node-body-item", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 16384u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "node-body-item");
    return 0;
}
