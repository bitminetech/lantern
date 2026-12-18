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

static int check(const uint64_t *r, unsigned minimal, uint8_t *entry,
                 uint8_t *area[3], size_t page, uint8_t fill) {
    const uint64_t *answer = r + 8 + 4 * minimal;
    size_t offset = fill == 0xa5 ? page - 2224 : 0;
    size_t scalar = fill == 0xa5 ? page - 8 : 0;
    uint8_t *store = area[0] + offset, *time_ms = area[1] + scalar, *verdict = area[2] + scalar;
    if (!protect(area[1],page,1,0)) return 0;
    for (unsigned i = 0; i < 3; ++i) memset(area[i],fill,page);
    for (size_t i = 0; i < 2224; ++i) store[i] = (uint8_t)(fill ^ i);
    word(store,2224);
    word(store+8,r[1]);
    word(store+16,r[0]);
    word(store+416,r[3]);
    for (size_t i = 0; i < 4; ++i) word(store+24+40*i,r[4+i]);
    word(time_ms,r[2]);
    if (!protect(area[1],page,0,0)) return 0;
    uint8_t *expected = malloc(2 * page);
    if (!expected) return 0;
    memcpy(expected,area[0],page);
    memcpy(expected+page,area[2],page);
    word(expected+page+scalar,answer[0]);
    if (!answer[0]) {
        word(expected+offset+8,r[2]);
        if (answer[1]) memset(expected+offset+184,0,32);
        if (answer[2]) memcpy(expected+offset+24,store+104,40);
        if (answer[3]) memcpy(expected+offset+64,store+144,40);
    }
    struct abi_ctx ctx = {
        .fn = (uintptr_t)entry,
        .arg = {(uintptr_t)store,(uintptr_t)time_ms,(uintptr_t)verdict},
        .paint = 256,
    };
    abi_call(&ctx);
#if defined(__x86_64__)
    const uint64_t stack_limit = 48 + 8; /* outgoing ABI test arguments and return address */
#else
    const uint64_t stack_limit = 32; /* outgoing ABI test arguments */
#endif
    int ok = ctx.status == 0 && !ctx.fault && ctx.stack == stack_limit &&
             !memcmp(expected,area[0],page) && !memcmp(expected+page,area[2],page);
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
    for (unsigned i = 0; i < 3; ++i) {
        uint8_t *base = allocate_guarded(page);
        if (!base || !protect(base+page,page,1,0)) return 2;
        area[i] = base+page;
    }
    char line[512];
    size_t rows = 0;
    while (fgets(line,sizeof line,input)) {
        uint64_t row[16];
        char *p = line;
        for (unsigned i = 0; i < 16; ++i) {
            char *end;
            row[i] = strtoull(p,&end,10);
            if (p == end || *end != (i == 15 ? '\n' : ',')) return 2;
            p = end + 1;
        }
        ++rows;
        if (!check(row,minimal,code+page,area,page,0xa5) ||
            !check(row,minimal,code+page,area,page,0x5a)) {
            fprintf(stderr,"clock vector failure at row %zu\n",rows);
            return 1;
        }
    }
    if (ferror(input) || fclose(input) || rows != 128) return 2;
    for (unsigned i = 0; i < 3; ++i) release(area[i]-page,page);
    release(code,page);
    puts("128 clock vectors passed with both fills");
    return 0;
}
