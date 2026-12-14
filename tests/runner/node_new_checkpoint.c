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
    uint64_t rows, count, stop, first, next;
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
                        uint8_t *state, uint8_t *output, size_t page) {
    uint8_t *node = state + (placement == 0 ? 0 : placement == 1 ? page - v->stop : 32);
    uint8_t *index = output + (placement == 0 ? 0 : placement == 1 ? page - 8 : 168);
    memset(state, 0x6d, page);
    memset(output, 0xa7, page);
    memcpy(node, &v->stop, 8);
    memcpy(node + 80, &v->rows, 8);
    memcpy(node + 88, &v->count, 8);
    memcpy(node + 96, &v->stop, 8);
    for (uint64_t j = 0; j < v->count; ++j) {
        uint8_t *row = node + v->rows + j * 48;
        if (j == v->first || (v->first < j && j % 2 == 0)) {
            memset(row, 0xff, 40);
            memset(row + 40, 0, 8);
        } else {
            uint64_t epoch = j % 3 == 0 ? UINT64_MAX - 1 : j % 3 == 1 ? 0 : j + 1;
            memcpy(row, &epoch, 8);
        }
    }
    uint8_t *expected = malloc(page * 2);
    if (!expected) return 0;
    memcpy(expected, state, page);
    memcpy(expected + page, output, page);
    uint8_t *updated = expected + (node - state);
    memcpy(updated + 88, &v->next, 8);
    memset(updated + v->rows + v->first * 48, 0, 48);
    memcpy(expected + page + (index - output), &v->first, 8);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)node, (uintptr_t)index},
        .paint = 4096,
    };
    abi_call(&ctx);
    int ok = ctx.status == 0 && ctx.fault == 0 && ctx.stack == call_frame &&
             memcmp(state, expected, page) == 0 && memcmp(output, expected + page, page) == 0;
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: node-new-checkpoint VECTORS LINKED_BODY\n", stderr);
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
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                            ",%" SCNu64 "%n", &v.rows, &v.count, &v.stop, &v.first,
                            &v.next, &consumed);
        if (fields != 5 || v.rows < 104 || v.rows > 768 || v.rows % 8 ||
            v.count >= 48 || v.first > v.count || v.stop > 3072 || v.stop % 8 ||
            v.rows + v.count * 48 > v.stop || v.rows + (v.first + 1) * 48 > v.stop ||
            line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "node-new-checkpoint", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 1176u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "node-new-checkpoint");
    return 0;
}
