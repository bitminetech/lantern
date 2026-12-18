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


/* Only the fields traversed by get_total_active_balance are nonzero.
   The validators PartRef and balances offset depend on preset and fork. */
_Alignas(8) static unsigned char state[0x300000], snapshot[0x300000];

static void word(unsigned char *p, uint64_t v) { memcpy(p, &v, sizeof v); }

static int check(const uint64_t *r, unsigned minimal, size_t fixed, unsigned fork, uint8_t *entry, uint8_t fill) {
    size_t off = minimal ? 0x1128 : 0x80128;
    if (r[0] > 2 || r[7] < 8 || r[7] > 80 || !r[5] || !r[6]) return 0;
    size_t bytes = fixed + 136*r[0];
    word(snapshot, bytes);
    word(snapshot + 48, r[3] * (minimal ? 8 : 32));
    word(snapshot + off, fixed);
    word(snapshot + off + 8, r[0]);
    word(snapshot + off + 16, fixed + 128*r[0]);
    word(snapshot + off + 24, r[0]);
    memset(snapshot + fixed, 0, 272);
    for (size_t i = 0; i < r[0]; i++) {
        uint8_t *v = snapshot + fixed + i*128;
        word(v+80,r[1+i]);
        word(v+104,i ? 2 : 0);
        word(v+112,i ? 3 : UINT64_MAX);
    }
    size_t queue = 16 + (minimal ? 0x2898 : 0x29c298) + 16*(fork == 2);
    word(snapshot+queue,r[10]);
    word(snapshot+queue+8,r[9]);
    memcpy(state,snapshot,bytes);
    _Alignas(8) uint8_t config[1928], expected[1928], scratch[144], saved[144], output[136], result[136];
    memset(expected,fill,sizeof expected);
    word(expected+160,r[5]);
    word(expected+176,r[4]);
    word(expected+1368,r[6]);
    word(expected+184,r[8]);
    word(expected+1376,r[6]);
    memcpy(config,expected,sizeof expected);
    memset(saved,fill ^ 0xff,sizeof saved);
    word(saved,r[7]);
    memcpy(scratch,saved,sizeof saved);
    memset(output,fill,sizeof output);
    memcpy(result,output,sizeof output);
    const uint64_t *answer = r + (fork == 2 ? 16 : 12);
    _Alignas(8) uint8_t verdict[136], final[136];
    uint64_t amount = r[11];
    memset(verdict,fill,sizeof verdict);
    memcpy(final,verdict,sizeof final);
    if (!answer[0]) {
        word(final+64,answer[1]);
        if (!answer[1]) {
            word(result+64,answer[2]);
            word(snapshot+queue,answer[3]);
            word(snapshot+queue+8,answer[2]);
        }
    }
    struct abi_ctx ctx = {
        .fn = (uintptr_t)entry,
        .arg = {(uintptr_t)state,(uintptr_t)&amount,(uintptr_t)config,
                (uintptr_t)scratch,(uintptr_t)(output+64)},
        .arg5 = (uintptr_t)(verdict+64),
        .paint = 512,
    };
    abi_call(&ctx);
#if defined(__x86_64__)
    const uint64_t stack_limit = 160 + 120 + 48;
#elif defined(__aarch64__)
    const uint64_t stack_limit = 160 + 64 + 32;
#else
    const uint64_t stack_limit = 160 + 128 + 32;
#endif
    return ctx.status == answer[0] && amount == r[11] && !memcmp(verdict,final,sizeof verdict)
           && !ctx.fault && ctx.stack <= stack_limit &&
           !memcmp(state,snapshot,bytes) && !memcmp(config,expected,sizeof expected) &&
           !memcmp(scratch,saved,sizeof saved) && !memcmp(output,result,sizeof result);
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    unsigned minimal = !strcmp(argv[2],"minimal");
    unsigned first = 0;
    const size_t extents[2][3] = {{0x29c2e8,0x29c4e8,0x2fd740},{0x28e8,0x2968,0x3948}};
    FILE *image = fopen(argv[4],"rb");
    uint64_t size, offsets[3];
    if (!image || fread(&size,8,1,image) != 1 || !size || size > 0x10000000 ||
        fread(offsets+first,8,3-first,image) != 3-first) return 2;
    size_t page = page_size();
    size_t span = (size + page - 1) / page * page;
    uint8_t *base = allocate_guarded(span);
    if (!base || !protect(base+span,span,1,0) || fread(base+span,1,size,image) != size ||
        fgetc(image) != EOF || fclose(image) || !protect(base+span,span,0,1)) return 2;
    for (unsigned f = first; f < 3; ++f) {
        if (offsets[f] >= size) return 2;
        FILE *input = fopen(argv[1],"r");
        if (!input) return 2;
        memset(snapshot,0,sizeof snapshot);
        size_t rows = 0;
        char line[512];
        while (fgets(line,sizeof line,input)) {
            uint64_t row[20];
            char *p = line;
            for (unsigned i = 0; i < 20; ++i) {
                char *end;
                row[i] = strtoull(p,&end,10);
                if (p == end || *end != (i == 19 ? '\n' : ',')) return 2;
                p = end + 1;
            }
            rows++;
            if (!check(row,minimal,extents[minimal][f],f,base+span+offsets[f],0xa5) ||
                !check(row,minimal,extents[minimal][f],f,base+span+offsets[f],0x5a)) {
                fprintf(stderr,"churn vector failure at fork %u row %zu\n",5+f,rows);
                return 1;
            }
        }
        if (ferror(input) || fclose(input) || rows != 128) return 2;
    }
    release(base,span);
    printf("128 %s queue vectors passed with both fills on %u forks\n",argv[3],3-first);
    return 0;
}
