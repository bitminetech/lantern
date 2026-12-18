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

enum { WORD_BYTES = 8 };

struct vector {
    uint64_t words[5 + 48 + 3*10];
};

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

static int check_vector(const struct vector *v, unsigned placement, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page) {
    const uint64_t *w = v->words;
    const uint64_t *r = w+4+w[1]+w[2];
    uint64_t expected = r[3*w[3]];
    uint32_t offsets[] = {8, (uint32_t)(236+8*w[1])}, fixed = 228;
    uint64_t sizes[] = {offsets[1]+228+8*w[2],0};
    size_t pos = placement == 0 ? 0 : placement == 1 ? page-8 : 24;
    uint8_t *result = output + pos;
    for (size_t i=0; i<w[3]; ++i) {
        if (r[3*i+1] > 416 || (r[3*i] == 5 && r[3*i+1] < 16)) return 0;
        sizes[1] += (r[3*i+1]+23) & ~UINT64_C(7);
    }
    if (sizes[1]+16 > page) return 0;
    if (!protect(data,page,1,0) || !protect(input,page,1,0)) return 0;
    memset(output,0xa7,page);
    memset(input,0,page);
    memset(data,0x96,page);
    uint8_t *records = input + (placement == 0 ? 0 : placement == 1 ? page-sizes[1] : 48);
    uint8_t *lengths = input + (placement == 0 ? page-16 : 0);
    uint8_t *ptr = records;
    for (size_t i=0; i<w[3]; ++i) {
        memcpy(ptr,r+3*i,16);
        if (r[3*i] == 5) memcpy(ptr+24,r+3*i+2,8);
        ptr += (r[3*i+1]+23) & ~UINT64_C(7);
    }
    if (w[0] == 1) sizes[0] = 0;
    if (w[0] == 2) sizes[0] = 456;
    if (w[0] == 3) sizes[0] = 465;
    uint8_t *ssz = data + (placement == 0 ? 0 : placement == 1 ? page-((sizes[0]+7)&~UINT64_C(7)) : 40);
    if (w[0] == 0 || w[0] >= 4) {
        for (size_t i=0; i<2; ++i) {
            uint32_t inner = w[0] == i+7 ? 232 : fixed;
            memcpy(ssz+offsets[i],&inner,4);
            memcpy(ssz+offsets[i]+fixed,w+4+(i ? w[1] : 0),w[1+i]*8);
        }
        if (w[0] == 4) offsets[0] = 4;
        if (w[0] == 5) offsets[1] = 228;
        if (w[0] == 6) offsets[1] = w[1] % 2 ? 237 : 0xfffffffcU;
        memcpy(ssz,offsets,8);
    }
    memcpy(lengths,sizes,16);
    if (!protect(data,page,0,0) || !protect(input,page,0,0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)ssz, (uintptr_t)lengths, (uintptr_t)records, (uintptr_t)result},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != 0 || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    if (memcmp(result, &expected, WORD_BYTES)) return 0;
    for (size_t j = 0; j < page; ++j)
        if ((j < pos || j >= pos + WORD_BYTES) && output[j] != 0xa7) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        fputs("usage: produce-takes-slashing VECTORS LINKED_BODY PRESET\n", stderr);
        return 2;
    }
    if (strcmp(argv[3], "minimal") && strcmp(argv[3], "mainnet")) return 2;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 4 * page_size();
    if (!vectors || !code || page < 4096) return 2;
    uint8_t *regions[4];
    for (unsigned i = 0; i < 4; ++i) {
        regions[i] = allocate_guarded(page);
        if (!regions[i] || !protect(regions[i] + page, page, 1, 0)) return 2;
    }
    uint8_t *body = regions[0] + page;
    size_t length = fread(body, 1, page, code);
    if (!feof(code) || ferror(code) || length == 0 ||
        !protect(body, page, 0, 1)) return 2;
    fclose(code);

    char line[2048];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        size_t fields = 0;
        const char *p = line;
        while (1) {
            int consumed = 0;
            if (fields >= sizeof v.words / sizeof *v.words ||
                sscanf(p, "%" SCNu64 "%n", &v.words[fields++], &consumed) != 1) return 2;
            p += consumed;
            if (*p == '\n' && !p[1]) break;
            if (*p++ != ',') return 2;
        }
        if (fields < 5 || v.words[0] > 8 || v.words[1] > 24 || v.words[2] > 24 || v.words[3] > 10 ||
            fields != 5 + v.words[1] + v.words[2] + 3*v.words[3]) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "produce-takes-slashing", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 1024u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "produce-takes-slashing");
    return 0;
}
