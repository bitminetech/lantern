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
    uint64_t pairs, pos, width, variant, kind, length, expected;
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
    if (v->pairs > 128 || v->pos > v->pairs || v->width > 8 || v->variant >= 5 ||
        v->length > 8 || (v->kind != 1 && v->kind != 2)) return 0;
    size_t offset = placement == 0 ? 0 : placement == 1 ? page-8 : 24;
    uint8_t *enr = data + (placement == 0 ? 0 : placement == 1 ? page-3208 : 512);
    uint8_t *bytes = data + (placement == 0 ? page-304 : 0);
    uint8_t *query = data + (placement == 0 ? 3208 : placement == 1 ? 304 : page-16);
    if (!protect(data, page, 1, 0)) return 0;
    memset(data, 0xa5, page);
    memcpy(enr+128, &v->pairs, 8);
    memcpy(query, &v->width, 8);
    for (unsigned j = 0; j < 8; ++j)
        bytes[11+j] = query[8+j] = (uint8_t)(j*193);
    if (v->width && v->variant >= 2) {
        size_t j = v->variant == 2 ? 0 : v->variant == 3 ? v->width/2 : v->width-1;
        bytes[11+j] ^= 1;
    }
    for (unsigned i = 0; i < v->pairs; ++i) {
        uint32_t fields[] = {11, i == v->pos ? (uint32_t)v->width : 9,
                             300-(uint32_t)v->length, (uint32_t)v->length, (uint32_t)v->kind};
        memcpy(enr+136+24*i, fields, sizeof fields);
    }
    if (!protect(data, page, 0, 0)) return 0;
    memset(input, 0x73, page);
    memcpy(output, input, page);
    memcpy(output+offset, &v->expected, 8);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)enr, (uintptr_t)bytes, (uintptr_t)query, (uintptr_t)(input + offset)},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != 0 || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    if (memcmp(input, output, page)) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: node-enr-pair VECTORS LINKED_BODY\n", stderr);
        return 2;
    }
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

    char line[256];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                            ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.pairs, &v.pos, &v.width, &v.variant, &v.kind, &v.length, &v.expected, &consumed);
        if (fields != 7 || line[consumed] != '\n' || line[consumed+1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "node-enr-pair", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 1080u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "node-enr-pair");
    return 0;
}
