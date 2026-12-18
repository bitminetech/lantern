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
    uint8_t *arena = allocate_guarded(STATE);
    const size_t page = page_size();
    uint8_t *buf = allocate_guarded(page);
    uint8_t *want = malloc(page);
    if (!arena || !buf || !want || !protect(buf + page, page, 1, 0)) return 0;
    rewind(csv);
    char line[2048];
    unsigned k = 0;
    while (fgets(line, sizeof line, csv)) {
        uint64_t w[64];
        unsigned used = 0;
        char *p = line;
        for (;;) {
            int n = 0;
            if (used == 64 || sscanf(p, "%" SCNu64 "%n", &w[used++], &n) != 1) return 0;
            p += n;
            if (*p == '\n' && !p[1]) break;
            if (*p++ != ',') return 0;
        }
        if (used < 5 || w[1] > 8 || w[2] > 8) return 0;
        size_t size = w[1], count = w[2];
        if (used != 5 + 4*size + count + (w[3] ? 0 : 2*count)) return 0;
        size_t vals = fixed + 8*(k%5), bytes = vals + 128*size;
        size_t start = 2224 + (k%7)*8, room = start + 32*count;
        if (bytes > STATE || field + 16 > fixed || room > page) return 0;
        uint8_t *state = arena + 2*STATE - bytes;
        uint8_t *store = buf + page + (k%2 ? 0 : page-room);
        if (!protect(arena + STATE, STATE, 1, 0)) return 0;
        memset(buf+page, 0xa5 ^ k, page);
        put(state, bytes);
        put(state+48, (w[0]+1)*(field == 0x1128 ? 8 : 32)-1);
        put(state+field, vals);
        put(state+field+8, size);
        for (size_t i = 0; i < size; ++i) {
            uint8_t *v = state + vals + 128*i;
            memset(v, 0x72 ^ k, 128);
            put(v+80, w[5+4*i]);
            v[88] = (uint8_t)w[8+4*i];
            put(v+104, w[6+4*i]);
            put(v+112, w[7+4*i]);
        }
        if (!protect(arena + STATE, STATE, 0, 0)) return 0;
        put(store, room);
        put(store+280, start);
        put(store+288, count);
        for (size_t j = 0; j < 40; ++j) store[24+j] = (uint8_t)(k+j+fork);
        for (size_t i = 0; i < count; ++i)
            put(store+start+32*i+24, w[5+4*size+i]);
        memcpy(want,buf+page,page);
        if (!w[3]) {
            uint8_t *result = want+(store-(buf+page));
            memcpy(result+216,store+24,40);
            put(result+256,w[4]);
            for (size_t i = 0; i < count; ++i) {
                size_t off = 5+4*size+count+2*i;
                put(result+start+32*i+16, w[off]);
                put(result+start+32*i+24, w[off+1]);
            }
        }
        struct abi_ctx ctx = { .fn = (uintptr_t)body,
            .arg = {(uintptr_t)store, (uintptr_t)state}, .paint = 4096 };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t depth = 48 + 8 + 6*8; /* Low water mark of the six pushes. */
#else
        const uint64_t depth = 32;
#endif
        if (ctx.status != w[3] || ctx.fault || ctx.stack != depth || memcmp(want,buf+page,page)) {
            fprintf(stderr, "checkpoint %u fork %u status %" PRIu64 " fault %" PRIu64 " stack %" PRIu64 "\n",
                    k, fork, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        ++k;
    }
    release(arena,STATE);
    release(buf,page);
    free(want);
    return k == CASES && !ferror(csv);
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
    printf("%u justified checkpoint vectors passed\n", 8 * CASES);
    return 0;
}
