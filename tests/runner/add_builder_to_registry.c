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

static size_t span[6];

static int check(const uint64_t *r, unsigned minimal, uint8_t *entry,
                 uint8_t *area[6], size_t row, uint8_t fill) {
    const size_t offset = (minimal ? 14664 : 3135296) + 8*(row%7);
    const size_t field = minimal ? 0x2978 : 0x29c4f8;
    const size_t stop = field + 24 + (minimal ? 8 + 16*56 : 1024 + 64*56);
    const unsigned shift = minimal ? 3 : 5;
    const size_t count = r[4], extent = offset + 96*count + r[5];
    const size_t sizes[] = {extent,48,1,20,8,8};
    uint8_t *p[6];
    if (count > 63 || r[17] > count || r[5] > 104 || extent > span[0] ||
        (!r[18] && offset + 96*(r[17]+1) > extent)) return 0;
    for (unsigned i=0; i<6; ++i) {
        if (i && !protect(area[i],span[i],1,0)) return 0;
        memset(area[i],fill,span[i]);
        p[i] = area[i] + (fill == 0xa5 ? span[i]-sizes[i] : 0);
    }
    word(p[0],extent);
    word(p[0]+48,r[0]);
    word(p[0]+field,offset);
    word(p[0]+field+8,count);
    word(p[0]+stop,extent);
    for (size_t j=0;j<count;++j) {
        uint8_t *old = p[0]+offset+j*96;
        word(old+72,1-((r[7]>>j)&1));
        word(old+88,(r[0]>>shift)+1-((r[6]>>j)&1));
    }
    memcpy(p[1],r+8,48);
    *p[2]=(uint8_t)r[3];
    memcpy(p[3],r+14,20);
    word(p[4],r[2]);
    word(p[5],r[1]);
    for (unsigned i=1;i<6;++i)
        if (!protect(area[i],span[i],0,0)) return 0;
    uint8_t *expected = malloc(span[0]);
    if (!expected) return 0;
    memcpy(expected,area[0],span[0]);
    if (!r[18]) {
        uint8_t *state = expected + (p[0]-area[0]);
        uint8_t *record = state + offset + 96*r[17];
        word(state+field+8,r[19]);
        memcpy(record,r+8,48);
        record[48]=(uint8_t)r[3];
        memcpy(record+49,r+14,20);
        memset(record+69,0,3);
        word(record+72,r[2]);
        word(record+80,r[20+minimal]);
        word(record+88,UINT64_MAX);
    }
    struct abi_ctx ctx = {
        .fn = (uintptr_t)entry,
        .arg = {(uintptr_t)p[0],(uintptr_t)p[1],(uintptr_t)p[2],(uintptr_t)p[3],(uintptr_t)p[4]},
        .arg5 = (uintptr_t)p[5],
        .paint = 256,
    };
    abi_call(&ctx);
#if defined(__x86_64__)
    const uint64_t stack_limit = 48 + 8; /* outgoing ABI test arguments and return address */
#else
    const uint64_t stack_limit = 32; /* outgoing ABI test arguments */
#endif
    int ok = ctx.status == r[18] && !ctx.fault && ctx.stack == stack_limit &&
             !memcmp(expected,area[0],span[0]);
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    unsigned minimal = !strcmp(argv[2],"minimal");
    FILE *image = fopen(argv[3],"rb"), *input = fopen(argv[1],"r");
    size_t page = page_size();
    uint8_t *code = allocate_guarded(page), *area[6];
    if (!image || !input || !code || !protect(code+page,page,1,0)) return 2;
    size_t bytes = fread(code+page,1,page,image);
    if (!bytes || bytes == page || ferror(image) || fclose(image) || !protect(code+page,page,0,1)) return 2;
    const size_t sizes[] = {(minimal ? 14664 : 3135296) + 48 + 63*96 + 104, 48, 1, 20, 8, 8};
    for (unsigned i = 0; i < 6; ++i) {
        span[i] = (sizes[i]+page-1)/page*page;
        uint8_t *base = allocate_guarded(span[i]);
        if (!base || !protect(base+span[i],span[i],1,0)) return 2;
        area[i] = base+span[i];
    }
    char line[1536];
    size_t rows = 0;
    while (fgets(line,sizeof line,input)) {
        uint64_t row[22];
        char *p = line;
        for (unsigned i = 0; i < 22; ++i) {
            char *end;
            row[i] = strtoull(p,&end,10);
            if (p == end || *end != (i == 21 ? '\n' : ',')) return 2;
            p = end + 1;
        }
        ++rows;
        if (!check(row,minimal,code+page,area,rows-1,0xa5) ||
            !check(row,minimal,code+page,area,rows-1,0x5a)) {
            fprintf(stderr,"registry vector failure at row %zu\n",rows);
            return 1;
        }
    }
    if (ferror(input) || fclose(input) || rows != 128) return 2;
    for (unsigned i = 0; i < 6; ++i) release(area[i]-span[i],span[i]);
    release(code,page);
    puts("128 registry vectors passed with both fills");
    return 0;
}
