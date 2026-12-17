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

enum { STATE = 4 * 1024 * 1024, CASES = 128 };

static void put(uint8_t *p, uint64_t w) {
    memcpy(p, &w, sizeof w);
}

static int check(FILE *csv, uint8_t *body, size_t fixed, size_t field, unsigned fork) {
    size_t page = page_size();
    uint8_t *arena = allocate_guarded(STATE);
    uint8_t *config = allocate_guarded(page);
    uint8_t *scratch = allocate_guarded(page);
    uint8_t *out = allocate_guarded(page);
    if (!arena || !config || !scratch || !out || !protect(out + page, page, 1, 0) ||
        !protect(config + page, page, 1, 0) || !protect(scratch + page, page, 1, 0) ||
        !protect(arena + STATE, STATE, 1, 0)) return 0;
    memset(config + page, 0xad, page);
    memset(scratch + page, 0x54, page);
    put(scratch + 2*page - 8, 8);
    if (!protect(config + page, page, 0, 0) || !protect(scratch + page, page, 0, 0)) return 0;
    uint8_t *end = arena + 2 * STATE;
    char line[256];
    unsigned index = 0;
    rewind(csv);
    while (fgets(line, sizeof line, csv)) {
        unsigned count, pos, cred, err;
        uint64_t b, e, early, late;
        if (sscanf(line, "%u,%u,%" SCNu64 ",%" SCNu64 ",%u,%u,%" SCNu64 ",%" SCNu64,
                   &count, &pos, &b, &e, &cred, &err, &early, &late) != 8 ||
            count > 16 || (count && pos >= count) || cred > 255 || (err != 0 && err != 4)) return 0;
        size_t vals = fixed + 8 * (index % 32);
        size_t bals = vals + 128*count + 8*(index % 4);
        size_t size = bals + 8*count;
        if (size > STATE || field + 32 > fixed || size - fixed > page) return 0;
        uint8_t *state = end - size;
        uint8_t *dst = out + page + (index % 2 ? page - 8 : 0);
        if (!protect(arena + STATE, STATE, 1, 0)) return 0;
        memset(end - page, 0x6c ^ index, page);
        put(state, size);
        put(state + field, vals);
        put(state + field + 8, count);
        put(state + field + 16, bals);
        put(state + field + 24, count);
        for (unsigned i = 0; i < count; i++) {
            uint8_t *v = state + vals + 128*i;
            v[48] = i == pos ? cred : 1;
            memset(v+49, 0, 31);
            put(v + 80, i == pos ? e : 0);
            put(state + bals + 8*i, i == pos ? b : UINT64_C(40000000000));
        }
        if (!protect(arena + STATE, STATE-page, 0, 0)) return 0;
        uint8_t want[8];
        put(want, err);
        uint8_t *expected = malloc(page);
        if (!expected) return 0;
        memcpy(expected, end-page, page);
        if (!err) {
            for (unsigned i = 0; i < count; i++) {
                put(expected + (page - (size - vals)) + 128*i + 80,
                    i == pos ? (fork >= 5 ? late : early) : UINT64_C(32000000000));
            }
        }
        unsigned seed = index & 255;
        memset(out + page, seed ^ 0x5c, page);
        put(dst, UINT64_MAX);
        struct abi_ctx ctx = { .fn = (uintptr_t)body,
            .arg = {(uintptr_t)state, (uintptr_t)(config + 2*page - 1928),
                    (uintptr_t)(scratch + 2*page - 8), (uintptr_t)dst}, .paint = 4096 };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t depth = 48 + 8; /* ABI probe's six stack arguments and return address. */
#else
        const uint64_t depth = 32; /* ABI probe's four stack arguments. */
#endif
        if (ctx.status || ctx.fault || ctx.stack != depth || memcmp(dst, want, 8) ||
            memcmp(expected, end-page, page)) {
            fprintf(stderr, "effective balance %u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64 "\n",
                    index, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        free(expected);
        memset(dst, seed ^ 0x5c, 8);
        for (size_t j = 0; j < page; j++)
            if (out[page+j] != (uint8_t)(seed ^ 0x5c)) return 0;
        index++;
    }
    release(out, page);
    release(arena, STATE);
    release(config, page);
    release(scratch, page);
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
    printf("%u effective balance vectors passed\n", 8 * CASES);
    return 0;
}
