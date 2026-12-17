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

enum { CASES = 144 };
static void put(uint8_t *p, uint64_t w) { memcpy(p, &w, sizeof w); }

static int check(FILE *csv, uint8_t *body, unsigned limit) {
    const size_t page = page_size();
    const size_t payments = limit == 64 ? 0x29c910 : 0x2998;
    const size_t header = payments + 56 * limit;
    const size_t start = limit == 64 ? 0x2fd740 : 0x3948;
    const size_t cap = (start + 200 + page - 1) / page * page;
    uint8_t *mem = allocate_guarded(cap), *entry = allocate_guarded(page);
    uint8_t *expected = malloc(cap);
    if (!expected || !mem || !entry || !protect(mem+cap, cap, 1, 0)) return 0;
    char line[160];
    unsigned index = 0;
    while (fgets(line, sizeof line, csv)) {
        unsigned slots, count, room, status;
        uint64_t i, amount;
        if (sscanf(line, "%u,%" SCNu64 ",%" SCNu64 ",%u,%u,%u", &slots, &i,
                   &amount, &count, &room, &status) != 6) return 0;
        if (slots != limit) continue;
        if (count > 3 || room > 40) return 0;
        size_t end = start + 40 * count + room;
        uint8_t *st = mem + 2*cap - end;
        uint8_t *idx = entry + 2*page - 8;
        memset(mem+cap, (int)(0x55 + index), cap);
        if (!protect(entry+page, page, 1, 0)) return 0;
        put(idx, i);
        if (!protect(entry+page, page, 0, 0)) return 0;
        put(st, end);
        put(st+header, start);
        put(st+header+8, count);
        put(st+header+16, end);
        if (i < limit) {
            uint8_t *record = st + payments + 56*i;
            for (int k = 0; k < 56; k++) record[k] = (uint8_t)(index + 37*k);
            memset(record+28, 0, 4);
            put(record+32, amount);
        }
        memcpy(expected, mem+cap, cap);
        if (!status) {
            if (i >= limit || (amount && room < 40)) return 0;
            uint8_t *out = expected + cap - end;
            uint8_t *record = out + payments + 56*i;
            if (amount) {
                memcpy(out+start+40*count, record+8, 40);
                put(out+header+8, count+1);
            }
            memset(record, 0, 56);
        }
        struct abi_ctx ctx = { .fn = (uintptr_t)body,
            .arg = {(uintptr_t)st, (uintptr_t)idx}, .paint = 4096 };
        abi_call(&ctx);
#if defined(__x86_64__)
        const uint64_t depth = 56;
#else
        const uint64_t depth = 32;
#endif
        if (ctx.status != status || ctx.fault || ctx.stack != depth ||
            memcmp(mem+cap, expected, cap)) {
            fprintf(stderr, "settlement case %u, status %" PRIu64 ", fault %" PRIu64 ", stack %" PRIu64 "\n",
                    index, ctx.status, ctx.fault, ctx.stack);
            return 0;
        }
        index++;
    }
    release(mem, cap);
    release(entry, page);
    free(expected);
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
    {
        uint64_t size, limit;
        if (fread(&limit, sizeof limit, 1, code) != 1 || (limit != 16 && limit != 64)) return 2;
        if (fread(&size, sizeof size, 1, code) != 1 ||
            !size || size > page || !protect(body, page, 1, 0)) return 2;
        memset(body, 0, page);
        if (fread(body, 1, size, code) != size || !protect(body, page, 0, 1)) return 2;
        if (!check(vectors, body, (unsigned)limit)) return 1;
    }
    if (fgetc(code) != EOF || ferror(code)) return 2;
    release(map, page);
    fclose(code);
    fclose(vectors);
    printf("%u settlement vectors passed\n", CASES);
    return 0;
}
