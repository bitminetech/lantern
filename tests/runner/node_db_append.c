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

enum { FIELDS = 35, MAX_SIZE = 1024 };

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

static int check_vector(const uint64_t *v, unsigned placement, uint8_t *body,
                        uint8_t **regions, uint8_t *output, size_t page) {
    size_t extent = v[0], start = v[1], used = v[2];
    if (extent > MAX_SIZE || start < 24 || start > extent || used > extent ||
        (start | used) % 8 || start + used + 128 > extent) return 0;
    uint8_t *actions = output + (placement == 0 ? 0 : placement == 1 ? page - extent : 16);
    uint8_t expected[MAX_SIZE];
    const uint8_t canary = placement == 0 ? 0 : placement == 1 ? 0xff : 0xa7;
    memset(output, canary, page);
    memcpy(actions, v, 24);
    memcpy(expected, actions, extent);
    memcpy(expected + 16, v + 18, 8);
    memcpy(expected + start + used, v + 19, 128);
    uint8_t *args[5];
    for (unsigned i = 0; i < 5; ++i) {
        uint8_t *base = regions[i + 1] + page;
        size_t size = i == 4 ? 80 : 8;
        args[i] = base + (placement == 0 ? page - size : placement == 1 ? 0 : 24);
        if (!protect(base, page, 1, 0)) return 0;
        memcpy(args[i], v + 3 + i, size);
        if (!protect(base, page, 0, 0)) return 0;
    }

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)actions, (uintptr_t)args[0], (uintptr_t)args[1],
                (uintptr_t)args[2], (uintptr_t)args[3]},
        .arg5 = (uintptr_t)args[4],
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != v[17] || ctx.fault != 0 || ctx.stack != call_frame ||
        memcmp(actions, expected, extent) != 0) {
        fprintf(stderr, "status=%llu abi=%llx stack=%llu\n", (unsigned long long)ctx.status,
                (unsigned long long)ctx.fault, (unsigned long long)ctx.stack);
        return 0;
    }
    for (uint8_t *p = output; p < output + page; ++p)
        if ((p < actions || p >= actions + extent) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: node-db-append VECTORS LINKED_BODY\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = page_size();
    if (!vectors || !code || page < MAX_SIZE + 16) return 2;
    uint8_t *regions[7];
    for (unsigned i = 0; i < 7; ++i) {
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
        uint64_t v[FIELDS];
        char *p = line;
        for (unsigned i = 0; i < FIELDS; ++i) {
            int n = 0;
            if (sscanf(p, "%" SCNu64 "%n", &v[i], &n) != 1 ||
                p[n] != (i + 1 == FIELDS ? '\n' : ',')) return 2;
            p += n + 1;
        }
        if (*p) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(v, placement, body, regions, regions[6] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", argv[2], count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 2048 || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 7; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, argv[2]);
    return 0;
}
