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

static size_t span[5];

static int check(const uint64_t *r, unsigned minimal, unsigned gloas, uint8_t *entry,
                 uint8_t *area[5], size_t row, uint8_t fill) {
    if (!gloas || r[0] > 7 || r[1] >= (r[0] ? r[0] : 1) || r[10] > 4) return 0;
    const size_t offset = (minimal ? 14664 : 3135296) + 8*(row%7);
    const size_t field = minimal ? 0x2978 : 0x29c4f8;
    const size_t payments = minimal ? 0x2998 : 0x29c910;
    const size_t slots = minimal ? 8 : 32;
    const size_t refs = payments + 112*slots;
    const size_t pos = minimal ? 18 : 16;
    const size_t queue = offset + r[0]*96 + 8*(row%3);
    const size_t end = queue + 40*r[10];
    const size_t sizes[] = {end+248, 68, 1928, 8, 8};
    uint8_t *p[5];
    for (unsigned i=0; i<5; ++i) {
        if (sizes[i] > span[i] || !protect(area[i],span[i],1,0)) return 0;
        p[i] = area[i] + (fill == 0xa5 ? span[i]-sizes[i] : 0);
        if (i) memset(area[i],fill,span[i]);
    }
    word(p[0],sizes[0]);
    word(p[0]+48,r[2]);
    word(p[0]+(minimal ? 0x1bc0 : 0x2901c0),r[4]);
    word(p[0]+field,offset);
    word(p[0]+field+8,r[0]);
    word(p[0]+refs,queue);
    word(p[0]+refs+8,r[10]);
    word(p[0]+refs+16,end);
    word(p[2]+1312,r[3]);
    word(p[3],sizes[3]);
    for (size_t b=0; b<20; ++b) p[1][b]=(uint8_t)(row+13*b+(b==r[8]));
    for (size_t b=0; b<48; ++b) p[1][20+b]=(uint8_t)(row+7*b+(b==r[7]));
    for (size_t j=0; j<r[0]; ++j) {
        uint8_t *b = p[0]+offset+96*j;
        unsigned diff = (j==r[1] || (r[9] && j==r[1]+1)) ? 0 : (unsigned)j+1;
        for (size_t k=0; k<48; ++k) b[k]=(uint8_t)(row+k*7+diff);
        b[48]=0;
        for (size_t k=0; k<20; ++k) b[49+k]=(uint8_t)(row+k*13);
        word(b+72,33);
        word(b+80,r[5]);
        word(b+88,r[6]);
    }
    for (size_t j=0; j<2*slots; ++j) {
        uint8_t *b=p[0]+payments+56*j;
        word(b+32,j==r[13] ? r[14] : j==1 ? r[15] : UINT64_MAX);
        word(b+40,r[1]+(j!=r[13] && j!=1));
    }
    for (size_t j=0; j<r[10]; ++j) {
        uint8_t *b=p[0]+queue+40*j;
        word(b+24,j==0 ? r[11] : j==3 ? r[12] : UINT64_MAX);
        word(b+32,r[1]+(j!=0 && j!=3));
    }
    size_t front = ((p[0]-area[0])+offset)/page_size()*page_size();
    if ((front && !protect(area[0],front,0,0)) ||
        !protect(area[1],span[1],0,0) || !protect(area[2],span[2],0,0) ||
        !protect(area[3],span[3],0,0)) return 0;
    size_t tail = span[0]-front;
    uint8_t *expected = malloc(tail+span[4]);
    if (!expected) return 0;
    memcpy(expected,area[0]+front,tail);
    memcpy(expected+tail,area[4],span[4]);
    word(expected+tail+(p[4]-area[4]),r[pos]);
    if (r[0]) word(expected+((p[0]-area[0])+offset+96*r[1]+88-front),r[pos+1]);
    struct abi_ctx ctx = {
        .fn = (uintptr_t)entry,
        .arg = {(uintptr_t)p[0],(uintptr_t)p[1],(uintptr_t)p[2],(uintptr_t)p[3],(uintptr_t)p[4]},
        .paint = 256,
    };
    abi_call(&ctx);
    /* The ABI test shim places 48 or 32 bytes of stack arguments before the call. */
#if defined(__x86_64__)
    const uint64_t stack_limit = 48 + 8;
#else
    const uint64_t stack_limit = 32;
#endif
    int ok = ctx.status == 0 && !ctx.fault && ctx.stack == stack_limit &&
             !memcmp(expected+tail,area[4],span[4]) && !memcmp(expected,area[0]+front,tail);
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    unsigned minimal = !strcmp(argv[2],"minimal");
    FILE *image = fopen(argv[3],"rb"), *input = fopen(argv[1],"r");
    size_t page = page_size();
    uint8_t *code = allocate_guarded(page), *area[5];
    if (!image || !input || !code || !protect(code+page,page,1,0)) return 2;
    size_t bytes = fread(code+page,1,page,image);
    if (!bytes || bytes == page || ferror(image) || fclose(image) || !protect(code+page,page,0,1)) return 2;
    const size_t sizes[] = {(minimal ? 14664 : 3135296) + 48 + 7*96 + 16 + 40*4 + 248, 68, 1928, 8, 8};
    for (unsigned i = 0; i < 5; ++i) {
        span[i] = (sizes[i]+page-1)/page*page;
        uint8_t *base = allocate_guarded(span[i]);
        if (!base || !protect(base+span[i],span[i],1,0)) return 2;
        area[i] = base+span[i];
    }
    char line[4096];
    size_t rows = 0;
    while (fgets(line,sizeof line,input)) {
        uint64_t row[20];
        char *p = line;
        for (unsigned i = 0; i < 20; ++i) {
            char *end;
            row[i] = strtoull(p,&end,10);
            if (p == end || *end != (i == 19 ? '\n' : ',')) return 2;
            p = end + 1;
        }
        ++rows;
        if (!check(row,minimal,!strcmp(argv[4],"gloas"),code+page,area,rows-1,0xa5) ||
            !check(row,minimal,!strcmp(argv[4],"gloas"),code+page,area,rows-1,0x5a)) {
            fprintf(stderr,"builder exit vector failure at row %zu\n",rows);
            return 1;
        }
    }
    if (ferror(input) || fclose(input) || rows != 192) return 2;
    for (unsigned i = 0; i < 5; ++i) release(area[i]-span[i],span[i]);
    release(code,page);
    puts("192 builder exit vectors passed with both fills");
    return 0;
}
