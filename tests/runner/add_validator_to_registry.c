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

enum { CASES = 128 };

static void put(uint8_t *p, uint64_t w) {
    memcpy(p, &w, sizeof w);
}

static int check(FILE *csv, uint8_t *body, unsigned fork, int minimal) {
    const size_t fixed[][8] = {
        {0x2901e8,0x29c258,0x29c268,0x29c288,0x29c288,0x29c2e8,0x29c4e8,0x2fd740},
        {0x1be8,0x2858,0x2868,0x2888,0x2888,0x28e8,0x2968,0x3948}
    };
    size_t val = minimal ? 0x1128 : 0x80128, prev = minimal ? 0x1b48 : 0x290148;
    size_t last = (minimal ? 0x2858 : 0x29c258) + (fork == 7 ? 48 : 0);
    size_t refs[] = {val,val+16,prev,prev+16,prev+160,fork == 1 ? 0 : last};
    size_t stride[] = {128,8,1,1,8};
    size_t page = page_size(), fields = fork ? 5 : 2;
    size_t room = (fixed[minimal][fork]+8192+page-1)/page*page;
    uint8_t *state_mem = allocate_guarded(room), *expected = malloc(room);
    if (!state_mem || !expected || !protect(state_mem+room, room, 1, 0)) return 0;
    uint8_t *mem[3];
    for (unsigned j = 0; j < 3; j++) {
        mem[j] = allocate_guarded(page);
        if (!mem[j]) return 0;
    }
    char line[256];
    unsigned index = 0;
    rewind(csv);
    while (fgets(line, sizeof line, csv)) {
        uint64_t amount, standard, modern;
        unsigned prefix, seed, n, mode;
        if (sscanf(line, "%u,%u,%" SCNu64 ",%u,%u,%" SCNu64 ",%" SCNu64,
                   &n,&mode,&amount,&prefix,&seed,&standard,&modern) != 7 || n > 31 ||
            mode > 7 || prefix > 255 || seed > 255 || index >= CASES) return 0;
        for (unsigned j = 0; j < 3; j++)
            if (!protect(mem[j]+page, page, 1, 0)) return 0;
        uint8_t *key = mem[0] + page + (index%2 ? page-48 : 0);
        uint8_t *cred = mem[1] + page + (index%2 ? page-32 : 0);
        uint8_t *value = mem[2] + page + (index%2 ? page-8 : 0);
        for (unsigned j = 0; j < 48; j++) key[j] = (uint8_t)(seed + 31*j);
        for (unsigned j = 0; j < 32; j++) cred[j] = (uint8_t)(seed + 17*j);
        cred[0] = (uint8_t)prefix;
        put(value, amount);
        for (unsigned j = 0; j < 3; j++)
            if (!protect(mem[j]+page, page, 0, 0)) return 0;
        size_t offsets[6] = {fixed[minimal][fork]};
        for (size_t j = 0; j < fields; j++) {
            size_t extra = mode == j+1 ? 0 : mode == 6 ? 4 : 1;
            size_t bytes = (n+extra)*stride[j];
            if (mode == 7 && j == 0) bytes -= 8;
            offsets[j+1] = offsets[j] + ((bytes+7)/8)*8;
        }
        size_t size = offsets[fields];
        unsigned shortfall = (mode && mode <= fields) || mode == 7;
        for (unsigned fill = 0; fill < 2; fill++) {
            uint8_t *state = state_mem + room + (fill ? room-size : 0);
            uint8_t *want = expected + (fill ? room-size : 0);
            memset(state_mem+room, fill ? 0xa5 : 0x5a, room);
            put(state, size);
            for (size_t j = 0; j <= fields; j++) {
                put(state+refs[j], offsets[j]);
                if (j != fields) put(state+refs[j]+8, n);
            }
            memcpy(expected, state_mem+room, room);
            if (!shortfall) {
                uint8_t *at = want+offsets[0]+128*n;
                memcpy(at, key, 48);
                memcpy(at+48, cred, 32);
                put(at+80, fork < 5 ? standard : modern);
                put(at+88, 0);
                memset(at+96, 255, 32);
                put(want+offsets[1]+8*n, amount);
                for (size_t j = 2; j < fields; j++)
                    memset(want+offsets[j]+stride[j]*n, 0, stride[j]);
                for (size_t j = 0; j < fields; j++) put(want+refs[j]+8, n+1);
            }
            struct abi_ctx ctx = { .fn = (uintptr_t)body,
                .arg = {(uintptr_t)state,(uintptr_t)key,(uintptr_t)cred,(uintptr_t)value}, .paint = 4096 };
            abi_call(&ctx);
#if defined(__x86_64__)
            const uint64_t depth = 56;
#else
            const uint64_t depth = 32;
#endif
            if (ctx.status != shortfall || ctx.fault || ctx.stack != depth || memcmp(state_mem+room, expected, room)) {
                fprintf(stderr, "registry fork %u case %u status %" PRIu64 " fault %" PRIu64 " stack %" PRIu64 "\n",
                        fork,index,ctx.status,ctx.fault,ctx.stack);
                return 0;
            }
        }
        index++;
    }
    for (unsigned j = 0; j < 3; j++) release(mem[j], page);
    free(expected);
    release(state_mem, room);
    return index == CASES && !ferror(csv);
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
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
        if (!check(vectors, body, fork, !strcmp(argv[3], "minimal"))) return 1;
    }
    if (fgetc(code) != EOF || ferror(code)) return 2;
    release(map, page);
    fclose(code);
    fclose(vectors);
    printf("%u registry appends passed with both fills\n", 8 * CASES);
    return 0;
}
