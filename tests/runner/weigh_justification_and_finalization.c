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

static void root(uint8_t *p, uint64_t n) {
    for (unsigned j = 0; j < 32; ++j)
        p[j] = (uint8_t)((n >> (8*(j%8))) + j);
}

static int check(const uint64_t *r, unsigned minimal, uint8_t *entry,
                 uint8_t *area[5], uint8_t fill) {
    size_t field = minimal ? 0x1b68 : 0x290168;
    size_t slots = minimal ? 8 : 32, history = minimal ? 64 : 8192;
    size_t pos = minimal ? 11 : 7;
    const size_t sizes[] = {field+128, 8, 8, 8, 8};
    uint8_t *p[5];
    for (unsigned i = 0; i < 5; ++i) {
        if (sizes[i] > span[i] || !protect(area[i],span[i],1,0)) return 0;
        p[i] = area[i] + (fill == 0xa5 ? span[i]-sizes[i] : 0);
        if (i) memset(area[i],fill,span[i]);
    }
    word(p[0],sizes[0]);
    word(p[0]+48,r[0]);
    for (unsigned j = 1; j <= 3; ++j) {
        word(p[j],r[j]);
        if (!protect(area[j],span[j],0,0)) return 0;
    }
    uint8_t *bits = p[0]+field;
    memset(bits,fill,8);
    *bits = (uint8_t)r[4];
    word(bits+8,r[5]);
    word(bits+48,r[6]);
    word(bits+88,42);
    for (size_t j = 0; j < 3; ++j) root(bits+16+40*j,9000+j);
    for (size_t j = 0; j < history; ++j) root(p[0]+184+32*j,j);
    size_t front = (bits-area[0])/page_size()*page_size();
    if (front && !protect(area[0],front,0,0)) return 0;
    size_t tail = span[0]-front;
    uint8_t *expected = malloc(tail+span[4]);
    if (!expected) return 0;
    memcpy(expected,area[0]+front,tail);
    memcpy(expected+tail,area[4],span[4]);
    word(expected+tail+(p[4]-area[4]),r[pos]);
    if (!r[pos]) {
        uint8_t *b = expected + (bits-area[0]-front);
        word(b,r[pos+1]);
        memcpy(b+8,bits+48,40);
        if (r[pos+2]) {
            uint64_t e = r[pos+2]-1;
            word(b+48,e);
            root(b+56,e*slots%history);
        }
        if (r[pos+3] == 1 || r[pos+3] == 2)
            memcpy(b+88,bits+8+40*(r[pos+3]-1),40);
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
    const size_t sizes[] = {(minimal ? 0x1b68 : 0x290168) + 128, 8, 8, 8, 8};
    for (unsigned i = 0; i < 5; ++i) {
        span[i] = (sizes[i]+page-1)/page*page;
        uint8_t *base = allocate_guarded(span[i]);
        if (!base || !protect(base+span[i],span[i],1,0)) return 2;
        area[i] = base+span[i];
    }
    char line[4096];
    size_t rows = 0;
    while (fgets(line,sizeof line,input)) {
        uint64_t row[15];
        char *p = line;
        for (unsigned i = 0; i < 15; ++i) {
            char *end;
            row[i] = strtoull(p,&end,10);
            if (p == end || *end != (i == 14 ? '\n' : ',')) return 2;
            p = end + 1;
        }
        ++rows;
        if (!check(row,minimal,code+page,area,0xa5) ||
            !check(row,minimal,code+page,area,0x5a)) {
            fprintf(stderr,"justification vector failure at row %zu\n",rows);
            return 1;
        }
    }
    if (ferror(input) || fclose(input) || rows != 128) return 2;
    for (unsigned i = 0; i < 5; ++i) release(area[i]-span[i],span[i]);
    release(code,page);
    puts("128 justification vectors passed with both fills");
    return 0;
}
