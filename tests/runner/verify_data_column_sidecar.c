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



static void word(unsigned char *p, uint64_t v) { memcpy(p, &v, sizeof v); }

static int check(const uint64_t *r, unsigned minimal, unsigned gloas, uint8_t *entry, uint8_t fill) {
    _Alignas(8) uint8_t sc[512], source[1928], output[136];
    uint8_t prev[sizeof sc], saved[sizeof source], result[sizeof output];
    memset(sc, fill, sizeof sc);
    memset(source, fill, sizeof source);
    memset(output, fill, sizeof output);
    memcpy(result, output, sizeof output);
    if (r[5] > 32) return 0;
    word(sc+8,r[0]);
    word(sc+24,r[1]);
    if (gloas) {
        word(source+208,r[2]);
        word(sc+40,r[3]);
    } else {
        word(sc+40,r[2]);
        word(sc+56,r[3]);
        word(sc+64,r[4]);
        word(source+80,0);
        word(source+208,2);
        word(source+400,r[5]);
        for (uint64_t j = 0; j < r[5]; ++j) {
            word(source+408+16*j,2+j);
            word(source+416+16*j,3+j);
        }
    }
    word(result+64, r[gloas ? 8 : 6+minimal]);
    memcpy(prev,sc,sizeof sc);
    memcpy(saved,source,sizeof source);
    struct abi_ctx ctx = {
        .fn = (uintptr_t)entry,
        .arg = {(uintptr_t)sc,(uintptr_t)source,(uintptr_t)(output+64)},
        .paint = 512,
    };
    abi_call(&ctx);
#if defined(__x86_64__)
    const uint64_t stack_limit = (gloas ? 8 : 72) + 48;
#else
    const uint64_t stack_limit = (gloas ? 0 : 128) + 32;
#endif
    return !ctx.status && !ctx.fault && ctx.stack <= stack_limit &&
           !memcmp(sc,prev,sizeof sc) && !memcmp(source,saved,sizeof source) &&
           !memcmp(output,result,sizeof result);
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    unsigned minimal = !strcmp(argv[2],"minimal");
    if (strcmp(argv[3],"sidecar")) return 2;
    FILE *image = fopen(argv[4],"rb");
    uint64_t size, offsets[2];
    if (!image || fread(&size,8,1,image) != 1 || !size || size > 0x10000000 ||
        fread(offsets,8,2u,image) != 2u) return 2;
    size_t page = page_size();
    size_t span = (size + page - 1) / page * page;
    uint8_t *base = allocate_guarded(span);
    if (!base || !protect(base+span,span,1,0) || fread(base+span,1,size,image) != size ||
        fgetc(image) != EOF || fclose(image) || !protect(base+span,span,0,1)) return 2;
    for (unsigned f = 0; f < 2; ++f) {
        if (offsets[f] >= size) return 2;
        FILE *input = fopen(argv[1],"r");
        if (!input) return 2;
        size_t rows = 0;
        char line[512];
        while (fgets(line,sizeof line,input)) {
            uint64_t row[9];
            char *p = line;
            for (unsigned i = 0; i < 9; ++i) {
                char *end;
                row[i] = strtoull(p,&end,10);
                if (p == end || *end != (i == 8 ? '\n' : ',')) return 2;
                p = end + 1;
            }
            rows++;
            if (!check(row,minimal,f,base+span+offsets[f],0xa5) ||
                !check(row,minimal,f,base+span+offsets[f],0x5a)) {
                fprintf(stderr,"sidecar vector failure at fork %u row %zu\n",1+f,rows);
                return 1;
            }
        }
        if (ferror(input) || fclose(input) || rows != 1680) return 2;
    }
    release(base,span);
    printf("1680 %s vectors passed with both fills on %u forks\n",argv[3],2u);
    return 0;
}
