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

enum { STATE = 4 * 1024 * 1024, RECORD = 72, CASES = 93, WORK = 1048576 };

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
    uint8_t *work = allocate_guarded(WORK);
    uint8_t *out = allocate_guarded(page);
    if (!work || !out || !protect(out + page, page, 1, 0)) return 0;
    char line[256];
    unsigned index = 0;
    rewind(csv);
    while (fgets(line, sizeof line, csv)) {
        unsigned period, count, hits, word, seed, space, scratch, status, adopted;
        if (sscanf(line, "%u,%u,%u,%u,%u,%u,%u,%u,%u", &period, &count, &hits, &word,
                   &seed, &space, &scratch, &status, &adopted) != 9 ||
            count > period || hits > count || word >= 9 || seed > 255 || space > 144 ||
            space % 8 || scratch < 8 || scratch > WORK || scratch % 8 || status > 1 || adopted > 1)
            return 0;
        if (period != (fixed < 0x10000 ? 32u : 2048u)) continue;
        size_t start = fixed + (index % 4) * 8;
        size_t tail = start + RECORD * count + space;
        size_t size = tail + (index % 2 ? 0 : 64);
        if (size > STATE || field + 32 > fixed || field < 72) return 0;
        uint8_t *state = end - size;
        uint8_t *want = expected + STATE - size;
        uint8_t *input = src + 2*page - 512;
        uint8_t *tmp = work + 2*WORK - scratch;
        uint8_t *result = out + 2*page - 8;
        if (!protect(src + page, page, 1, 0) || !protect(work + WORK, WORK, 1, 0)) return 0;
        put(tmp, scratch);
        put(input, 512);
        put(result, UINT64_MAX);
        uint8_t *vote = input + 104;
        for (size_t j = 0; j < RECORD; j++) vote[j] = (uint8_t)(seed + 43*j);
        if (!protect(src + page, page, 0, 0) || !protect(work + WORK, WORK, 0, 0)) return 0;
        put(state, size);
        put(state + field, start);
        put(state + field + 8, count);
        put(state + field + 24, tail);
        memset(state + field - RECORD, 0, RECORD);
        memset(state + start, 0x5c, size - start);
        for (unsigned j = 0; j < count; j++) {
            uint8_t *row = state + start + RECORD*j;
            memcpy(row, vote, RECORD);
            if (j >= hits) row[8*word+7]++;
        }
        size_t lo = ((state + field - RECORD - (arena + STATE)) / page) * page;
        size_t hi = ((state + field + 32 - (arena + STATE) + page - 1) / page) * page;
        size_t last = ((state + start - (arena + STATE)) / page) * page;
        if (last < hi) last = hi;
        uint8_t *base = arena + STATE;
        memcpy(expected + lo, base + lo, hi-lo);
        memcpy(expected + last, base + last, STATE-last);
        if (!status) {
            put(want + field + 8, count + 1);
            memcpy(want + start + RECORD*count, vote, RECORD);
            if (adopted) memcpy(want + field - RECORD, vote, RECORD);
        }
        if (!protect(base, STATE, 0, 0)) return 0;
        if (!status && (!protect(base + lo, hi-lo, 1, 0) ||
            (last < STATE && !protect(base + last, STATE-last, 1, 0)))) return 0;
        struct abi_ctx ctx = { .fn = (uintptr_t)body,
            .arg = {(uintptr_t)state, (uintptr_t)input, (uintptr_t)(src + page),
                    (uintptr_t)tmp, (uintptr_t)result}, .paint = 4096 };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t depth = 56;
#else
        const uint64_t depth = 32;
#endif
        if (ctx.status != status || ctx.fault || ctx.stack != depth ||
            memcmp(base + lo, expected + lo, hi-lo) || memcmp(base + last, expected + last, STATE-last) ||
            memcmp(result, &(uint64_t){status ? UINT64_MAX : 0}, 8)) {
            fprintf(stderr, "Eth1 vote case %u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64 "\n",
                    index, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        if (!protect(arena + STATE, STATE, 1, 0)) return 0;
        index++;
    }
    release(work, WORK);
    release(out, page);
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
    printf("%u Eth1 vote vectors passed\n", 8 * CASES);
    return 0;
}
