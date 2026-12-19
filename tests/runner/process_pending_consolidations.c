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

static size_t span[4];

static int check(const uint64_t *r, unsigned minimal, unsigned gloas, uint8_t *entry,
                 uint8_t *area[4], size_t row, uint8_t fill) {
    if (r[0] > 16 || r[2] > 16) return 0;
    const size_t offset = (minimal ? 14664 : 3135296) + 8*(row%7);
    const size_t field = minimal ? 0x1128 : 0x80128;
    const size_t refs = (minimal ? 0x28d8 : 0x29c2d8) + 16*gloas;
    const size_t pos = minimal ? 117 : 99;
    const size_t balances = offset + r[0]*128;
    const size_t queue = balances + r[0]*8;
    const size_t sizes[] = {queue + 16*r[2], 1928, 1048576, 8};
    uint8_t *p[4];
    for (unsigned i=0; i<4; ++i) {
        if (sizes[i] > span[i] || !protect(area[i],span[i],1,0)) return 0;
        p[i] = area[i] + (fill == 0xa5 ? span[i]-sizes[i] : 0);
        if (i) memset(area[i],fill,span[i]);
    }
    word(p[0],sizes[0]);
    word(p[0]+48,r[1]);
    word(p[0]+field,offset);
    word(p[0]+field+8,r[0]);
    word(p[0]+field+16,balances);
    word(p[0]+field+24,r[0]);
    word(p[0]+refs,queue);
    word(p[0]+refs+8,r[2]);
    for (size_t j=0; j<r[0]; ++j) {
        const uint64_t *v = r+3+4*j;
        uint8_t *b = p[0]+offset+128*j;
        word(b+80,v[0]);
        b[88] = (uint8_t)v[1];
        word(b+120,v[2]);
        word(p[0]+balances+8*j,v[3]);
    }
    for (size_t j=0; j<2*r[2]; ++j)
        word(p[0]+queue+8*j,r[67+j]);
    word(p[2],sizes[2]);
    size_t front = ((p[0]-area[0])+refs)/page_size()*page_size();
    if ((front && !protect(area[0],front,0,0)) ||
        !protect(area[1],span[1],0,0) || !protect(area[2],span[2],0,0)) return 0;
    size_t tail = span[0]-front;
    uint8_t *expected = malloc(tail+span[3]);
    if (!expected) return 0;
    memcpy(expected,area[0]+front,tail);
    memcpy(expected+tail,area[3],span[3]);
    word(expected+tail+(p[3]-area[3]),r[pos]);
    size_t done = r[pos+1];
    if (done > r[2]) return 0;
    word(expected+(p[0]-area[0]+refs+8-front),r[2]-done);
    for (size_t j=0; j<r[0]; ++j)
        word(expected+(p[0]-area[0]+balances-front)+8*j,r[pos+2+j]);
    for (size_t j=0; j<2*(r[2]-done); ++j)
        word(expected+(p[0]-area[0]+queue-front)+8*j,r[67+2*done+j]);
    struct abi_ctx ctx = {
        .fn = (uintptr_t)entry,
        .arg = {(uintptr_t)p[0],(uintptr_t)p[1],(uintptr_t)p[2],(uintptr_t)p[3]},
        .paint = 256,
    };
    abi_call(&ctx);
#if defined(__x86_64__)
    const uint64_t stack_limit = 48 + 8;
#else
    const uint64_t stack_limit = 32;
#endif
    int ok = ctx.status == 0 && !ctx.fault && ctx.stack == stack_limit &&
             !memcmp(expected+tail,area[3],span[3]) && !memcmp(expected,area[0]+front,tail);
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    unsigned minimal = !strcmp(argv[2],"minimal");
    FILE *image = fopen(argv[3],"rb"), *input = fopen(argv[1],"r");
    size_t page = page_size();
    uint8_t *code = allocate_guarded(page), *area[4];
    if (!image || !input || !code || !protect(code+page,page,1,0)) return 2;
    size_t bytes = fread(code+page,1,page,image);
    if (!bytes || bytes == page || ferror(image) || fclose(image) || !protect(code+page,page,0,1)) return 2;
    const size_t sizes[] = {(minimal ? 14664 : 3135296) + 48 + 16*(128+8+16), 1928, 1048576, 8};
    for (unsigned i = 0; i < 4; ++i) {
        span[i] = (sizes[i]+page-1)/page*page;
        uint8_t *base = allocate_guarded(span[i]);
        if (!base || !protect(base+span[i],span[i],1,0)) return 2;
        area[i] = base+span[i];
    }
    char line[4096];
    size_t rows = 0;
    while (fgets(line,sizeof line,input)) {
        uint64_t row[135];
        char *p = line;
        for (unsigned i = 0; i < 135; ++i) {
            char *end;
            row[i] = strtoull(p,&end,10);
            if (p == end || *end != (i == 134 ? '\n' : ',')) return 2;
            p = end + 1;
        }
        ++rows;
        if (!check(row,minimal,!strcmp(argv[4],"gloas"),code+page,area,rows-1,0xa5) ||
            !check(row,minimal,!strcmp(argv[4],"gloas"),code+page,area,rows-1,0x5a)) {
            fprintf(stderr,"pending consolidation vector failure at row %zu\n",rows);
            return 1;
        }
    }
    if (ferror(input) || fclose(input) || rows != 128) return 2;
    for (unsigned i = 0; i < 4; ++i) release(area[i]-span[i],span[i]);
    release(code,page);
    puts("128 pending consolidation vectors passed with both fills");
    return 0;
}
