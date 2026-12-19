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
    const size_t offset = (minimal ? 14664 : 3135296) + 8*(row%7);
    const size_t field = minimal ? 0x1128 : 0x80128;
    const size_t max = minimal ? 4 : 16;
    const size_t pos = minimal ? 32 : 13;
    const size_t status = r[10] ? 1 : r[pos], taken = r[pos+2];
    if (r[0] > 63 || r[2] > 16 || taken >= max || taken > r[11] || r[11] > 63 || r[10]>1) return 0;
    const size_t sizes[] = {offset + r[0]*136 + r[11]*24,8,24+48*r[2],32+48*max-8*r[10],40+48*max};
    uint8_t *p[5];
    for (unsigned i=0; i<5; ++i) {
        if (sizes[i] > span[i] || !protect(area[i],span[i],1,0)) return 0;
        p[i] = area[i] + (fill == 0xa5 ? span[i]-sizes[i] : 0);
        if (i) memset(area[i],fill,span[i]);
    }
    word(p[0],sizes[0]);
    word(p[0]+48,r[4]);
    word(p[0]+field,offset);
    word(p[0]+field+8,r[0]);
    const size_t funds = offset + r[0]*128;
    word(p[0]+field+16,funds);
    word(p[0]+field+24,r[0]);
    const size_t pending = (minimal ? 0x28c8 : 0x29c2c8) + (gloas ? 16 : 0);
    const size_t queue = funds + r[0]*8;
    word(p[0]+pending,queue);
    word(p[0]+pending+8,r[11]);
    for (size_t j=0; j<r[11]; ++j) {
        uint8_t *q = p[0]+queue+24*j;
        word(q,r[1]+(r[9]?0:j));
        word(q+8,r[12]+j);
        word(q+16,r[6]+j%4);
    }
    for (size_t j=0; j<r[0]; ++j) {
        uint8_t *b = p[0]+offset+j*128;
        b[48] = (uint8_t)((r[7]+j)%4);
        memset(b+49,0,11);
        for (size_t k=0; k<20; ++k) b[60+k] = (uint8_t)(r[7]+17*j+k);
        word(b+80,j%5 ? (b[48]==2 ? UINT64_C(2048000000000) : UINT64_C(32000000000)) : 0);
        word(b+112,j%7 ? UINT64_MAX : 0);
        word(b+120,0);
        word(p[0]+funds+j*8,r[5]+3*j);
    }
    word(p[1],r[3]);
    word(p[2],sizes[2]);
    word(p[2]+8,24);
    word(p[2]+16,r[2]);
    for (size_t j=0; j<r[2]; ++j) {
        word(p[2]+32+j*48,(r[1]+(r[9]?0:j)));
        word(p[2]+64+j*48,r[8]);
    }
    word(p[3],sizes[3]);
    for (unsigned i=0; i<4; ++i)
        if (!protect(area[i],span[i],0,0)) return 0;
    uint8_t *expected = malloc(span[4]);
    if (!expected) return 0;
    memcpy(expected,area[4],span[4]);
    uint8_t *out = expected+(p[4]-area[4]);
    if (!status) {
        word(out,r[3]+taken);
        word(out+8,r[pos+1]);
        word(out+16,24+48*max);
        word(out+24,24);
        word(out+32,taken);
        for (size_t j=0; j<taken; ++j) {
            uint8_t *w = out+40+j*48;
            size_t index = r[pos+3+2*j];
            word(w,r[3]+j);
            word(w+8,index);
            memset(w+16,0,24);
            for (size_t k=0; k<20; ++k) w[16+k] = (uint8_t)(r[7]+17*index+k);
            word(w+40,r[pos+4+2*j]);
        }
    }
    struct abi_ctx ctx = {
        .fn = (uintptr_t)entry,
        .arg = {(uintptr_t)p[0],(uintptr_t)p[1],(uintptr_t)p[2],(uintptr_t)p[3],(uintptr_t)p[4]},
        .paint = 256,
    };
    abi_call(&ctx);
#if defined(__x86_64__)
    const uint64_t stack_limit = 48 + 8;
#else
    const uint64_t stack_limit = 32;
#endif
    /* Index and arithmetic failures can leave an incomplete output. Check both red zones. */
    size_t start = (size_t)(p[4]-area[4]), end = start+sizes[4];
    int untouched = !memcmp(expected,area[4],start) &&
                    !memcmp(expected+end,area[4]+end,span[4]-end);
    int valid = status == 4 || status == 31 || !memcmp(out,p[4],sizes[4]);
    int ok = ctx.status == status && !ctx.fault && ctx.stack == stack_limit &&
             untouched && valid;
    free(expected);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    unsigned minimal = !strcmp(argv[2],"minimal");
    unsigned gloas = !strcmp(argv[4],"gloas");
    FILE *image = fopen(argv[3],"rb"), *input = fopen(argv[1],"r");
    size_t page = page_size();
    uint8_t *code = allocate_guarded(page), *area[5];
    if (!image || !input || !code || !protect(code+page,page,1,0)) return 2;
    size_t bytes = fread(code+page,1,page,image);
    if (!bytes || bytes == page || ferror(image) || fclose(image) || !protect(code+page,page,0,1)) return 2;
    const size_t sizes[] = {(minimal ? 14664 : 3135296) + 48 + 63*160, 8, 24+16*48, 32+16*48, 40+16*48};
    for (unsigned i = 0; i < 5; ++i) {
        span[i] = (sizes[i]+page-1)/page*page;
        uint8_t *base = allocate_guarded(span[i]);
        if (!base || !protect(base+span[i],span[i],1,0)) return 2;
        area[i] = base+span[i];
    }
    char line[4096];
    size_t rows = 0;
    while (fgets(line,sizeof line,input)) {
        uint64_t row[51];
        char *p = line;
        for (unsigned i = 0; i < 51; ++i) {
            char *end;
            row[i] = strtoull(p,&end,10);
            if (p == end || *end != (i == 50 ? '\n' : ',')) return 2;
            p = end + 1;
        }
        ++rows;
        if (!check(row,minimal,gloas,code+page,area,rows-1,0xa5) ||
            !check(row,minimal,gloas,code+page,area,rows-1,0x5a)) {
            fprintf(stderr,"pending partial withdrawal vector failure at row %zu\n",rows);
            return 1;
        }
    }
    if (ferror(input) || fclose(input) || rows != 128) return 2;
    for (unsigned i = 0; i < 5; ++i) release(area[i]-span[i],span[i]);
    release(code,page);
    puts("128 pending partial withdrawal vectors passed with both fills");
    return 0;
}
