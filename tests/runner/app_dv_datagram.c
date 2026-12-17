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
    uint64_t kind, socket, size, used, free_bytes, outcome;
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
    uint64_t padded = (v->size + 7) & ~UINT64_C(7);
    uint64_t extent = v->kind == 24 ? 64 + padded : 16, record = 56 + padded;
    uint64_t capacity = 24 + v->used + v->free_bytes;
    if (extent + 168 > page || capacity + 168 > page) return 0;
    size_t start = placement == 0 ? 0 : placement == 1 ? page - extent : 168;
    size_t out = placement == 0 ? 0 : placement == 1 ? page - capacity : 168;
    size_t flag = out ? 0 : page - 8;
    uint8_t *events = state + start;
    uint8_t *query = state + (start ? 0 : page - 8);
    memset(state, 0x6d, page);
    memset(output, 0xa7, page);
    uint64_t port = 65521, family = 6, dv = 42, base = 24, tag = 1;
    memcpy(query, &dv, 8);
    memcpy(events, &extent, 8);
    memcpy(events + 8, &v->kind, 8);
    if (v->kind == 24) {
        memcpy(events + 16, &v->socket, 8);
        memcpy(events + 24, &family, 8);
        memcpy(events + 32, &port, 8);
        for (uint64_t i = 40; i < extent; ++i)
            events[i] = (uint8_t)(i * 83 + v->size);
        memcpy(events + 56, &v->size, 8);
    }
    memcpy(output + out, &capacity, 8);
    memcpy(output + out + 8, &base, 8);
    memcpy(output + out + 16, &v->used, 8);
    uint8_t *expected = malloc(page * 2);
    if (!expected) return 0;
    memcpy(expected, state, page);
    memcpy(expected + page, output, page);
    uint64_t status = v->outcome == 2;
    if (!status) memcpy(expected + page + flag, &v->outcome, 8);
    if (v->outcome == 1 && v->size <= 1280) {
        uint64_t used = v->used + record;
        if (record > v->free_bytes || extent < 64) { free(expected); return 0; }
        uint8_t *entry = expected + page + out + 24 + v->used;
        memcpy(entry, &record, 8);
        memcpy(entry + 8, &tag, 8);
        memcpy(entry + 16, &port, 8);
        memcpy(entry + 24, &family, 8);
        memcpy(entry + 32, events + 40, 16);
        memcpy(entry + 48, &v->size, 8);
        memcpy(entry + 56, events + 64, padded);
        memcpy(expected + page + out + 16, &used, 8);
    }
    if (!protect(state, page, 0, 0)) { free(expected); return 0; }

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)events, (uintptr_t)query, (uintptr_t)(output + out), (uintptr_t)(output + flag)},
        .paint = 4096,
    };
    abi_call(&ctx);
    int ok = protect(state, page, 1, 0) && ctx.status == status && ctx.fault == 0 && ctx.stack == call_frame &&
             memcmp(state, expected, page) == 0 && memcmp(output, expected + page, page) == 0;
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: app-dv-datagram VECTORS LINKED_BODY\n", stderr);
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
                            ",%" SCNu64 ",%" SCNu64 "%n", &v.kind, &v.socket, &v.size,
                            &v.used, &v.free_bytes, &v.outcome, &consumed);
        if (fields != 6 || v.size > 1500 || v.outcome > 2 || v.used > 136 || v.free_bytes > 2048 ||
            line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "app-dv-datagram", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 5760u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 3; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "app-dv-datagram");
    return 0;
}
