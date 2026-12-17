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

enum { STATE = 4 * 1024 * 1024, MAX_RECORD = 424 };

static void put(uint8_t *p, uint64_t w) {
    memcpy(p, &w, sizeof w);
}

static int check(FILE *csv, uint8_t *body, size_t fixed, size_t field, unsigned fork) {
    size_t page = page_size();
    unsigned slots = fixed < 0x10000 ? 8 : 32;
    uint8_t *arena = allocate_guarded(STATE);
    uint8_t *src = allocate_guarded(page);
    uint8_t *want = malloc(page);
    uint8_t *query = allocate_guarded(page);
    if (!query || !arena || !src || !want || fixed + 32*MAX_RECORD > STATE || field+16 > fixed) return 0;
    uint8_t *end = arena + 2*STATE;
    char line[2300];
    unsigned index = 0;
    rewind(csv);
    while (fgets(line, sizeof line, csv)) {
        char *q = line;
        uint64_t w[152];
        size_t used = 0;
        for (;;) {
            char *next;
            if (used == 152 || *q < '0' || *q > '9') return 0;
            w[used++] = strtoull(q, &next, 10);
            if (*next == '\n' || *next == '\r' || !*next) break;
            if (*next != ',') return 0;
            q = next + 1;
        }
        if (used < 8 || w[3] > 16 || w[4] > 16 || w[7] > 16 || used != 8+4*(w[3]+w[4])+w[7]) return 0;
        if (w[0] != slots) continue;
        size_t old = w[3], cur = w[4], room = w[5], count = w[7], size = fixed;
        if (room < 8 || room > page || field < 16) return 0;
        for (size_t j = 0; j < old+cur; j++) {
            if (w[8+j] > 2048) return 0;
            size += 168 + 8*((w[8+j]+63)/64);
        }
        size_t start = page - ((room+7) & ~(size_t)7);
        uint8_t *out = src + page + start;
        uint8_t *state = end - size;
        uint8_t *epoch = query + 2*page - 8;
        if (!protect(arena+STATE, STATE, 1, 0) || !protect(src+page, page, 1, 0) ||
            !protect(query+page, page, 1, 0)) return 0;
        put(epoch, w[2]);
        if (!protect(query+page, page, 0, 0)) return 0;
        memset(state, 0, size);
        put(state, size);
        put(state+48, w[1]);
        size_t root = (w[2]*slots) % (slots == 8 ? 64 : 8192);
        for (size_t k = 0; k < 32; k++) state[184+32*root+k] = (uint8_t)(k+1);
        put(state+field-16, fixed);
        put(state+field-8, old);
        put(state+field+8, cur);
        size_t pos = fixed;
        for (size_t j = 0; j <= old+cur; j++) {
            if (j == old) put(state+field, pos);
            if (j == old+cur) break;
            size_t bits = w[8+j], len = 168 + 8*((bits+63)/64);
            uint8_t *v = state + pos;
            put(v, len);
            put(v+8, 168);
            put(v+16, bits);
            size_t miss = w[8+old+cur+j];
            if (miss > 4) return 0;
            memcpy(v+120, state+184+32*root, 32);
            if (miss) v[119+8*miss] = 0;
            uint64_t when = w[8+2*(old+cur)+j];
            size_t wrong = w[8+3*(old+cur)+j];
            if (wrong > 4) return 0;
            put(v+24, when);
            memcpy(v+40, state+184+32*(when % (slots == 8 ? 64 : 8192)), 32);
            if (wrong) v[39+8*wrong] = 255;
            put(v+152, 1);
            put(v+160, pos);
            pos += len;
        }
        memset(src+page, 0xc7, page);
        put(out, room);
        memcpy(want, src+page, page);
        if (count && 24+8*count > room) return 0;
        if (!w[6]) {
            put(want+start+8, 24);
            put(want+start+16, count);
        }
        for (size_t j = 0; j < count; j++) put(want+start+24+8*j, w[8+4*(old+cur)+j]);
        if (!protect(arena+STATE, STATE, 0, 0)) return 0;
        if (w[6] && !count && !protect(src+page, page, 0, 0)) return 0;
        struct abi_ctx ctx = { .fn = (uintptr_t)body,
            .arg = {(uintptr_t)state, (uintptr_t)epoch, (uintptr_t)out}, .paint = 4096 };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t depth = 56;
#else
        const uint64_t depth = 32;
#endif
        if (ctx.status != w[6] || ctx.fault || ctx.stack != depth || memcmp(src+page,want,page)) {
            fprintf(stderr, "fork %u case %u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64 "\n",
                    fork, index, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        index++;
    }
    free(want);
    release(arena, STATE);
    release(src, page);
    release(query, page);
    return index == 768u && !ferror(csv);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *vectors = fopen(argv[1], "rb"), *code = fopen(argv[2], "rb");
    if (!vectors || !code) return 2;
    size_t page = page_size();
    uint8_t *map = allocate_guarded(page);
    if (!map) return 2;
    uint8_t *body = map + page;
    unsigned cases = 0;
    for (unsigned fork = 0; fork < 1; fork++) {
        uint64_t hdr[3];
        if (fread(hdr, sizeof hdr, 1, code) != 1 || hdr[0] > STATE || hdr[1] > hdr[0] ||
            !hdr[2] || hdr[2] > page || !protect(body, page, 1, 0)) return 2;
        memset(body, 0, page);
        if (fread(body, 1, hdr[2], code) != hdr[2] || !protect(body, page, 0, 1)) return 2;
        cases += 768;
        if (!check(vectors, body, hdr[0], hdr[1], fork)) return 1;
    }
    if (fgetc(code) != EOF || ferror(code)) return 2;
    release(map, page);
    fclose(code);
    fclose(vectors);
    printf("%u matching head vectors passed\n", cases);
    return 0;
}
