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

static size_t rounded(size_t n, size_t page) {
    return (n+page-1)/page*page;
}

static void put(uint8_t *p, uint64_t n) {
    memcpy(p,&n,8);
}

static int check(FILE *vectors, uint8_t *base, uint64_t pc[8], int mini) {
    size_t page = page_size(), vh = mini ? 0x1128 : 0x80128;
    size_t fixed = mini ? 0x3948 : 0x2fd740;
    size_t cap = mini ? 132 : 262148, stride = 152 + 8*cap;
    size_t stateRoom = rounded(fixed+128*cap,page);
    size_t cacheSize = 24 + 4*stride + 4*(mini ? 8*4 : 32*64)*152;
    size_t cacheRoom = rounded(cacheSize,page);
    size_t scratchRoom = rounded(1048600+8*cap+32,page);
    uint8_t *sm = allocate_guarded(stateRoom), *cm = allocate_guarded(cacheRoom);
    uint8_t *wm = allocate_guarded(scratchRoom), *om = allocate_guarded(page);
    uint8_t *em = allocate_guarded(page);
    if (!sm || !cm || !wm || !om || !em || !protect(om+page,page,1,0)) return 0;
    uint8_t *state = sm+stateRoom, *cache = cm+cacheRoom;
    uint8_t *ep = em+2*page-8;
    /* Epoch 23 uses the last slot of epoch 18 for the decision root. */
    size_t slot = 19u * (mini ? 8u : 32u);
    size_t decision = 184 + 32*((slot-1) % (mini ? 64 : 8192));
    size_t prevN = SIZE_MAX;
    char line[384];
    unsigned rows = 0;
    while (fgets(line,sizeof line,vectors)) {
        char *p = line;
        uint64_t v[40];
        for (unsigned j=0; j<40; ++j) {
            char *end;
            v[j] = strtoull(p,&end,10);
            if (end == p || (j < 39 && *end != ',')) return 0;
            p = end + 1;
        }
        if (v[0] != (uint64_t)mini) continue;
        size_t n = v[1], active = v[2], mode = v[4], room = v[5];
        if (n > cap || active > n || mode > 7 || room < 8 || room > scratchRoom) return 0;
        if (prevN != n) {
            if (!protect(state,stateRoom,1,0)) return 0;
            put(state,fixed+128*n);
            put(state+48,slot);
            for (unsigned k=0; k<32; ++k) {
                state[decision+k] = (uint8_t)(k+1);
                state[16+k] = (uint8_t)(k+33);
            }
            put(state+vh,fixed);
            put(state+vh+8,n);
            for (size_t j=0; j<n; ++j) {
                put(state+fixed+128*j+104, j == active ? 24 : 23);
                put(state+fixed+128*j+112, j < active ? UINT64_MAX : 23);
            }
            if (!protect(state,stateRoom,0,0)) return 0;
            prevN = n;
        }
        if (!protect(cache,cacheRoom,1,0) || !protect(em+page,page,1,0) ||
            !protect(wm+scratchRoom,scratchRoom,1,0)) return 0;
        put(ep,v[3]);
        put(cache,cacheSize);
        put(cache+8,cap);
        for (unsigned j=0; j<4; ++j) {
            uint8_t *entry = cache+24+j*stride;
            int live = (mode == 4 && j == 0) || (mode == 5 && j == 3) || mode == 6;
            put(entry,live);
            put(entry+8,v[3]);
            put(entry+16,active);
            for (unsigned k=0; k<32; ++k) entry[24+k] = (uint8_t)v[8+k];
            memcpy(entry+56,state+decision,32);
            memcpy(entry+88,state+16,32);
            if (mode == 6) {
                /* Miss once on each of epoch, seed, decision and genesis. */
                const size_t differs[] = {8,24,56,88};
                entry[differs[j]+7] ^= 1;
            }
            put(entry+128,24+8*cap);
            put(entry+136,24);
            put(entry+144,active);
            if (live) for (size_t k=0; k<active; ++k) put(entry+152+8*k,k);
        }
        /* The accessible extent may end on an odd byte. Keep the base aligned. */
        uint8_t *scratch = wm+2*scratchRoom-rounded(room,8);
        put(scratch,room);
        if (!protect(cache,cacheRoom,0,0) || !protect(em+page,page,0,0) ||
            !protect(wm+scratchRoom,scratchRoom,0,0)) return 0;
        for (unsigned f=0; f<8; ++f) {
            for (unsigned fill=0; fill<2; ++fill) {
                uint64_t old = fill ? 0x5555555555555555ULL : 0xaaaaaaaaaaaaaaaaULL;
                uint64_t *out = (uint64_t *)(om+page+(fill ? page-8 : 0));
                *out = old;
                struct abi_ctx ctx = { .fn = (uintptr_t)(base+pc[f]), .paint = 4096,
                    .arg = {(uintptr_t)state,(uintptr_t)ep,mode==2 ? 0 : (uintptr_t)cache,
                            (uintptr_t)scratch,(uintptr_t)out} };
                abi_call(&ctx);
#if defined(__x86_64__)
                const uint64_t depth = 48+336+736;
#elif defined(__aarch64__)
                const uint64_t depth = 32+336+640;
#else
                const uint64_t depth = 32+336+736;
#endif
                if (ctx.fault || ctx.status != v[6] || ctx.stack > depth || *out != (v[6] ? old : v[7])) {
                    fprintf(stderr,"row %u fork %u status %" PRIu64 " out %" PRIu64
                            " fault %" PRIu64 " stack %" PRIu64 "\n",
                            rows,f,ctx.status,*out,ctx.fault,ctx.stack);
                    return 0;
                }
            }
        }
        ++rows;
    }
    release(sm,stateRoom);
    release(cm,cacheRoom);
    release(wm,scratchRoom);
    release(om,page);
    release(em,page);
    return !ferror(vectors) && rows == 96;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    FILE *vectors = fopen(argv[1],"rb"), *code = fopen(argv[2],"rb");
    uint64_t n, pc[8];
    if (!vectors || !code || fread(&n,8,1,code)!=1 || fread(pc,8,8,code)!=8 ||
        !n || n > (32u<<20)) return 2;
    for (unsigned i=0; i<8; ++i) if (pc[i]>=n) return 2;
    size_t span = rounded(n,page_size());
    uint8_t *map = allocate_guarded(span);
    if (!map || !protect(map+span,span,1,0) || fread(map+span,1,n,code)!=n ||
        fgetc(code)!=EOF || ferror(code) || !protect(map+span,span,0,1)) return 2;
    int ok = check(vectors,map+span,pc,!strcmp(argv[3],"minimal"));
    release(map,span);
    fclose(vectors);
    fclose(code);
    if (!ok) return 1;
    puts("768 committee count cases passed with both fills");
    return 0;
}
