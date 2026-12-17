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

enum { KEY_BYTES = 96 };

struct vector {
    uint64_t kind, epoch, slot, hit, status, offset;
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

static uint8_t pattern(size_t off) {
    return (uint8_t)(11 + 73 * off + 19 * (off >> 8) + 137 * (off >> 16));
}

static int check_vector(const struct vector *v, unsigned placement, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *arg, size_t page, size_t room) {
    size_t extent = 184 + 32 * (v->kind ? 64 : 8192);
    uint8_t *state = input + (placement == 0 ? 0 : placement == 1 ? room - extent : 32);
    uint8_t *epoch = arg + (placement == 0 ? 0 : placement == 1 ? page - 8 : 56);
    uint8_t *key = output + (placement == 0 ? 0 : placement == 1 ? page - KEY_BYTES : 136);
    if (!protect(input, room, 1, 0) || !protect(arg, page, 1, 0)) return 0;
    memcpy(epoch, &v->epoch, 8);
    memcpy(state + 48, &v->slot, 8);
    for (size_t j = 0; j < 32; ++j) {
        state[16+j] = pattern(16+j);
        if (v->hit) state[v->offset+j] = pattern(v->offset+j);
    }
    if (!protect(input, room, 0, 0) || !protect(arg, page, 0, 0)) return 0;
    memset(output, 0xa7, page);
    for (size_t j = 0; j < KEY_BYTES; ++j) key[j] = (uint8_t)(j + 53 * placement);
#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)state, (uintptr_t)epoch, (uintptr_t)key},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != v->status || ctx.fault || ctx.stack != call_frame) return 0;
    for (size_t j = 0; j < 32; ++j) {
        if (key[j] != (uint8_t)(j + 53 * placement) || key[64+j] != pattern(16+j) ||
            key[32+j] != (v->hit ? pattern(v->offset+j) : 0)) return 0;
    }
    for (uint8_t *p = output; p < output + page; ++p)
        if ((p < key || p >= key + KEY_BYTES) && *p != 0xa7) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4 || (strcmp(argv[3], "minimal") && strcmp(argv[3], "mainnet"))) {
        fputs("usage: committee-key VECTORS LINKED_BODY PRESET\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < 4096) return 2;
    size_t room = ((184 + 8192 * 32 + page - 1) / page) * page;
    uint8_t *regions[4];
    for (unsigned i = 0; i < 4; ++i) {
        size_t n = i == 1 ? room : page;
        regions[i] = allocate_guarded(n);
        if (!regions[i] || !protect(regions[i] + n, n, 1, 0)) return 2;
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
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.kind, &v.epoch, &v.slot, &v.hit, &v.status, &v.offset, &consumed);
        if (fields != 6 || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        if (v.kind > 1 || v.hit > 1 || v.status || (v.hit && (v.offset < 184 ||
            v.offset > 184 + 32 * (v.kind ? 63 : 8191))) || (!v.hit && v.offset)) return 2;
        if (v.kind != (uint64_t)(strcmp(argv[3], "minimal") == 0)) continue;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + room, regions[2] + page, regions[3] + page, page, room)) {
                fprintf(stderr, "%s vector %u at placement %u\n", argv[3], count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 420u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], i == 1 ? room : page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, argv[3]);
    return 0;
}
