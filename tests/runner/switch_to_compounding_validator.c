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

enum { STATE = 4 * 1024 * 1024, RECORD = 192, CASES = 810 };

static void put(uint8_t *p, uint64_t w) {
    memcpy(p, &w, sizeof w);
}

static int check(FILE *csv, uint8_t *body, size_t fixed, size_t field, unsigned fork) {
    (void)fork;
    size_t page = page_size();
    uint8_t *arena = allocate_guarded(STATE);
    uint8_t *src = allocate_guarded(page);
    if (!arena || !src || !protect(arena + STATE, STATE, 1, 0)) return 0;
    uint8_t *end = arena + 2 * STATE;
    uint8_t *expected = malloc(STATE);
    if (!expected) return 0;
    memset(arena + STATE, 0xa7, STATE);
    memset(expected, 0xa7, STATE);
    char line[256];
    unsigned index = 0;
    rewind(csv);
    while (fgets(line, sizeof line, csv)) {
        unsigned count, pos, space, seed, status;
        uint64_t balance;
        if (sscanf(line, "%u,%u,%u,%u,%" SCNu64 ",%u", &count, &pos, &space, &seed, &balance, &status) != 6 ||
            count > 31 || pos >= 8 || space > 384 || space % 8 || seed > 255 || status > 1)
            return 0;
        size_t bal = fixed > 0x10000 ? 0x80138 : 0x1138;
        size_t vals = fixed + 8*(seed % 32), bals = vals + 8*128;
        size_t start = bals + 8*8;
        size_t tail = start + RECORD * count + space;
        size_t size = tail + (index % 2 ? 0 : 64);
        if (size > STATE || field + 32 > fixed || bal + 16 >= fixed) return 0;
        uint8_t *state = end - size;
        uint8_t *want = expected + STATE - size;
        uint8_t *idx = src + page + (index % 2 ? 0 : page - 8);
        if (!protect(src + page, page, 1, 0)) return 0;
        put(idx, pos);
        if (!protect(src + page, page, 0, 0)) return 0;
        size_t high = (size_t)(state + field - (arena + STATE)) / page * page;
        uint8_t *mutable = arena + STATE + high;
        memset(mutable, seed ^ 0x5c, STATE - high);
        put(state, size);
        put(state + bal - 16, vals);
        put(state + bal - 8, 8);
        put(state + bal, bals);
        put(state + bal + 8, 8);
        put(state + bals + 8*pos, balance);
        uint8_t *key = state + vals + pos*128;
        for (size_t j = 0; j < 80; j++)
            key[j] = seed == 0 || seed == 255 ? seed : (uint8_t)(seed + j * 43);
        put(state + field, start);
        put(state + field + 8, count);
        put(state + field + 16, tail);
        put(state + field + 24, 0);
        memcpy(expected + high, mutable, STATE - high);
        int changed = !status && balance > UINT64_C(32000000000);
        if (!status) want[vals + pos*128 + 48] = 2;
        if (changed) {
            put(want + bals + 8*pos, UINT64_C(32000000000));
            put(want + field + 8, count + 1);
            uint8_t *slot = want + start + RECORD * count;
            memcpy(slot, want + vals + pos*128, 80);
            put(slot + 80, balance - UINT64_C(32000000000));
            memset(slot + 88, 0, 104);
            slot[88] = 0xc0;
        }
        if (high && !protect(arena + STATE, high, 0, 0)) return 0;
        if (!protect(mutable, STATE - high, !status, 0)) return 0;
        struct abi_ctx ctx = { .fn = (uintptr_t)body,
            .arg = {(uintptr_t)state, (uintptr_t)idx}, .paint = 4096 };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t depth = 56;
#else
        const uint64_t depth = 32;
#endif
        if (ctx.status != status || ctx.fault || ctx.stack != depth ||
            memcmp(mutable, expected + high, STATE - high)) {
            fprintf(stderr, "compounding case %u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64 "\n",
                    index, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        if (!protect(arena + STATE, STATE, 1, 0)) return 0;
        index++;
    }
    free(expected);
    release(arena, STATE);
    release(src, page);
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
    for (unsigned fork = 0; fork < 3; fork++) {
        uint64_t hdr[3];
        if (fread(hdr, sizeof hdr, 1, code) != 1 || hdr[0] > STATE || hdr[1] > hdr[0] ||
            !hdr[2] || hdr[2] > page || !protect(body, page, 1, 0)) return 2;
        memset(body, 0, page);
        if (fread(body, 1, hdr[2], code) != hdr[2] || !protect(body, page, 0, 1)) return 2;
        if (!check(vectors, body, hdr[0], hdr[1], fork)) return 1;
    }
    if (fgetc(code) != EOF || ferror(code)) return 2;
    release(map, page);
    fclose(code);
    fclose(vectors);
    printf("%u compounding vectors passed\n", 3 * CASES);
    return 0;
}
