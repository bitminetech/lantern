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


static void word(uint8_t *p, uint64_t x) { memcpy(p, &x, 8); }

static size_t span[3];

static int check(const uint64_t *r, unsigned minimal, uint8_t *entry,
                 uint8_t *area[3], size_t row, uint8_t fill) {
    const size_t descriptor = minimal ? 10328 : 2736728;
    const size_t offset = (minimal ? 10600 : 2737384) + 8 * (row % 33);
    const size_t extent = offset + 608;
    const size_t room = 248 + 48 * 4096;
    size_t start = fill == 0xa5 ? span[0] - extent : 0;
    size_t scratch_at = fill == 0xa5 ? span[1] - 8 : 0;
    size_t bid_at = fill == 0xa5 ? span[2] - room : 0;
    uint8_t *pre = area[0] + start, *scratch = area[1] + scratch_at;
    uint8_t *bid = area[2] + bid_at, *header = pre + offset;
    if (!protect(area[0],span[0],1,0) || !protect(area[1],span[1],1,0)) return 0;
    for (unsigned i = 0; i < 3; ++i) memset(area[i],fill,span[i]);
    word(pre,extent);
    word(pre+descriptor,offset);
    word(pre+descriptor+8,1);
    word(header,608);
    word(header+448,608);
    word(header+456,0);
    memcpy(header+8,r,32);
    memcpy(pre+88,r+4,32);
    memcpy(header+496,r+8,32);
    memcpy(header+380,r+12,32);
    word(header+424,r[16]);
    word(pre+72,r[17]);
    word(scratch,8);
    if (!protect(area[0],span[0],0,0) || !protect(area[1],span[1],0,0)) return 0;
    uint8_t *expected = malloc(span[2]);
    if (!expected) return 0;
    memset(expected,fill,span[2]);
    memcpy(expected+bid_at,r+18,248);
    struct abi_ctx ctx = {
        .fn = (uintptr_t)entry,
        .arg = {(uintptr_t)pre,(uintptr_t)scratch,(uintptr_t)bid},
        .paint = 256,
    };
    abi_call(&ctx);
#if defined(__x86_64__)
    const uint64_t stack_limit = 48 + 8; /* outgoing ABI test arguments and return address */
#else
    const uint64_t stack_limit = 32; /* outgoing ABI test arguments */
#endif
    int ok = ctx.status == 0 && !ctx.fault && ctx.stack == stack_limit &&
             !memcmp(expected,area[2],span[2]);
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    unsigned minimal = !strcmp(argv[2],"minimal");
    FILE *image = fopen(argv[3],"rb"), *input = fopen(argv[1],"r");
    size_t page = page_size();
    uint8_t *code = allocate_guarded(page), *area[3];
    if (!image || !input || !code || !protect(code+page,page,1,0)) return 2;
    size_t bytes = fread(code+page,1,page,image);
    if (!bytes || bytes == page || ferror(image) || fclose(image) || !protect(code+page,page,0,1)) return 2;
    const size_t sizes[] = {(minimal ? 10600 : 2737384) + 256 + 608, 8, 248 + 48 * 4096};
    for (unsigned i = 0; i < 3; ++i) {
        span[i] = (sizes[i]+page-1)/page*page;
        uint8_t *base = allocate_guarded(span[i]);
        if (!base || !protect(base+span[i],span[i],1,0)) return 2;
        area[i] = base+span[i];
    }
    char line[1536];
    size_t rows = 0;
    while (fgets(line,sizeof line,input)) {
        uint64_t row[49];
        char *p = line;
        for (unsigned i = 0; i < 49; ++i) {
            char *end;
            row[i] = strtoull(p,&end,10);
            if (p == end || *end != (i == 48 ? '\n' : ',')) return 2;
            p = end + 1;
        }
        ++rows;
        if (!check(row,minimal,code+page,area,rows-1,0xa5) ||
            !check(row,minimal,code+page,area,rows-1,0x5a)) {
            fprintf(stderr,"bid vector failure at row %zu\n",rows);
            return 1;
        }
    }
    if (ferror(input) || fclose(input) || rows != 128) return 2;
    for (unsigned i = 0; i < 3; ++i) release(area[i]-span[i],span[i]);
    release(code,page);
    puts("128 bid vectors passed with both fills");
    return 0;
}
