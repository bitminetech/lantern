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
    uint64_t fork, fill, status, before[74], tail[4], after[80];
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

static uint8_t *placed(uint8_t *p, size_t page, size_t n, unsigned placement) {
    return p + (placement == 0 ? 0 : placement == 1 ? page - n : 16);
}

static int check_vector(const struct vector *v, unsigned placement, uint8_t **regions,
                        size_t page) {
    size_t fixed = v->fork ? 592 : 560, room = v->fork ? 640 : 624;
    uint8_t *body = regions[0] + page, *output = regions[1] + page;
    uint8_t *word = placed(output, page, room, placement);
    uint8_t *pre = placed(regions[2] + page, page, fixed, placement);
    uint8_t *extra = placed(regions[3] + page, page, 32, placement);
    const uint8_t canary = 0xa7;
    memset(output, canary, page);
    memset(word, (int)v->fill, room);
    memcpy(pre, v->before, fixed);
    memcpy(extra, v->tail, 32);
    for (unsigned j = 2; j < 4; ++j)
        if (!protect(regions[j] + page, page, 0, 0)) return 0;
#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)pre, (uintptr_t)extra, (uintptr_t)word},
        .paint = 4096,
    };
    abi_call(&ctx);
    for (unsigned j = 2; j < 4; ++j)
        if (!protect(regions[j] + page, page, 1, 0)) return 0;
    if (ctx.status != v->status || ctx.fault != 0 || ctx.stack != call_frame ||
        memcmp(word, v->after, room) != 0) return 0;
    for (uint8_t *p = output; p < output + page; ++p)
        if ((p < word || p >= word + room) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fputs("usage: upgrade-header VECTORS LINKED_BODY FORK\n", stderr);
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

    int deneb = strcmp(argv[3], "deneb") == 0;
    if (!deneb && strcmp(argv[3], "capella")) return 2;
    char line[4096];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        if (sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                   &v.fork, &v.fill, &v.status, &consumed) != 3 || v.fork > 1 || v.status) return 2;
        if (v.fork != (unsigned)deneb) continue;
        uint64_t *fields[] = {v.before, v.tail, v.after};
        unsigned lengths[] = {deneb ? 74 : 70, 4, deneb ? 80 : 78};
        for (unsigned k = 0; k < 3; ++k)
            for (unsigned j = 0; j < lengths[k]; ++j) {
                int more = 0;
                if (sscanf(line + consumed, ",%" SCNu64 "%n", &fields[k][j], &more) != 1) return 2;
                consumed += more;
            }
        if (line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, regions, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "upgrade-header", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 528u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "upgrade-header");
    return 0;
}
