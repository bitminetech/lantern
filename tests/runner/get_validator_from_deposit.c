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

enum { CASES = 352 };

static void put(uint8_t *p, uint64_t w) {
    memcpy(p, &w, sizeof w);
}

static int check(FILE *csv, uint8_t *body, unsigned fork) {
    size_t page = page_size();
    uint8_t *mem[4];
    for (unsigned j = 0; j < 4; j++) {
        mem[j] = allocate_guarded(page);
        if (!mem[j]) return 0;
    }
    char line[256];
    unsigned index = 0;
    rewind(csv);
    while (fgets(line, sizeof line, csv)) {
        uint64_t amount, standard, modern;
        unsigned prefix, seed;
        if (sscanf(line, "%" SCNu64 ",%u,%u,%" SCNu64 ",%" SCNu64,
                   &amount, &prefix, &seed, &standard, &modern) != 5 ||
            prefix > 255 || seed > 255 || index >= CASES) return 0;
        for (unsigned j = 0; j < 4; j++)
            if (!protect(mem[j]+page, page, 1, 0)) return 0;
        size_t offset = (index % 4 == 0) ? page : 2*page;
        uint8_t *key = mem[0] + offset - (offset == page ? 0 : 48);
        uint8_t *cred = mem[1] + offset - (offset == page ? 0 : 32);
        uint8_t *value = mem[2] + offset - (offset == page ? 0 : 8);
        uint8_t *out = mem[3] + offset - (offset == page ? 0 : 128);
        memset(mem[3]+page, seed, page);
        for (unsigned j = 0; j < 48; j++) key[j] = (uint8_t)(seed + 31*j);
        for (unsigned j = 0; j < 32; j++) cred[j] = (uint8_t)(seed + 17*j);
        cred[0] = (uint8_t)prefix;
        put(value, amount);
        uint8_t expected[128];
        memcpy(expected, key, 48);
        memcpy(expected+48, cred, 32);
        put(expected+80, fork < 5 ? standard : modern);
        put(expected+88, 0);
        memset(expected+96, 255, 32);
        for (unsigned j = 0; j < 3; j++)
            if (!protect(mem[j]+page, page, 0, 0)) return 0;
        struct abi_ctx ctx = { .fn = (uintptr_t)body,
            .arg = {(uintptr_t)key, (uintptr_t)cred, (uintptr_t)value, (uintptr_t)out}, .paint = 4096 };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t depth = 56;
#else
        const uint64_t depth = 32;
#endif
        if (ctx.status || ctx.fault || ctx.stack != depth || memcmp(out, expected, 128)) {
            fprintf(stderr, "validator fork %u case %u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64 "\n",
                    fork, index, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        for (uint8_t *q = mem[3] + page; q < mem[3] + 2*page; q++)
            if ((q < out || q >= out+128) && *q != seed) return 0;
        index++;
    }
    for (unsigned j = 0; j < 4; j++) release(mem[j], page);
    return index == CASES && !ferror(csv);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *vectors = fopen(argv[1], "rb"), *code = fopen(argv[2], "rb");
    if (!vectors || !code) return 2;
    size_t page = page_size();
    uint8_t *map = allocate_guarded(page);
    if (!map) return 2;
    uint8_t *body = map + page;
    for (unsigned fork = 0; fork < 8; fork++) {
        uint64_t size;
        if (fread(&size, sizeof size, 1, code) != 1 ||
            !size || size > page || !protect(body, page, 1, 0)) return 2;
        memset(body, 0, page);
        if (fread(body, 1, size, code) != size || !protect(body, page, 0, 1)) return 2;
        if (!check(vectors, body, fork)) return 1;
    }
    if (fgetc(code) != EOF || ferror(code)) return 2;
    release(map, page);
    fclose(code);
    fclose(vectors);
    printf("%u validator deposit vectors passed\n", 8 * CASES);
    return 0;
}
