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
    uint64_t pos, size, src, step, fill, inc, status, output;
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
    if (v->pos > 131128 || v->size > 2048 || v->output != v->pos + v->size ||
        v->output > 131128 || v->src > 255 || v->step > 255 || v->fill > 255 || v->inc > 255) return 0;
    uint8_t *word = data + (placement == 0 ? 0 : placement == 1 ? page - WORD_BYTES : 16);
    uint8_t *row = input + (placement == 0 ? 0 : placement == 1 ? page - 504 : 24);
    size_t span = (size_t)((v->output + 7) / 8);
    size_t extent = (span + 7) & ~(size_t)7;
    uint8_t *bits = output + (placement == 0 ? 0 : placement == 1 ? page - extent : 32);
    const uint8_t canary = 0xa7;
    if (!protect(input, page, 1, 0)) return 0;
    memset(row, 0x35, 504);
    memcpy(row + 136, &v->size, 8);
    for (size_t i = 0; i < 256; ++i) row[152+i] = (uint8_t)(v->src + i*v->step);
    if (!protect(input, page, 0, 0)) return 0;
    memset(data, canary, page);
    memset(output, canary, page);
    memcpy(word, &v->pos, 8);
    uint8_t expected[16391];
    for (size_t i = 0; i < span; ++i)
        expected[i] = bits[i] = (uint8_t)(v->fill + i*v->inc);
    for (size_t i = 0; i < v->size; ++i) {
        size_t j = (size_t)v->pos + i;
        if ((row[152+i/8] >> (i%8)) & 1) expected[j/8] |= (uint8_t)(1u << (j%8));
    }

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)row, (uintptr_t)bits, (uintptr_t)word},
        .paint = 4096,
    };
    abi_call(&ctx);
    uint64_t actual;
    memcpy(&actual, word, WORD_BYTES);
    if (ctx.status != v->status || ctx.fault != 0 || ctx.stack != call_frame || actual != v->output) {
        return 0;
    }
    if (span && memcmp(bits, expected, span)) return 0;
    for (uint8_t *p = output; p < output + page; ++p)
        if ((p < bits || p >= bits + span) && *p != canary) return 0;
    for (uint8_t *p = data; p < data + page; ++p)
        if ((p < word || p >= word + WORD_BYTES) && *p != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("usage: produce-copy-bits VECTORS LINKED_BODY\n", stderr);
        return 2;
    }
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 5 * page_size();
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

    char line[256];
    unsigned count = 0;
    while (fgets(line, sizeof line, vectors)) {
        struct vector v;
        int consumed = 0;
        int fields = sscanf(line, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 "%n",
                            &v.pos, &v.size, &v.src, &v.step, &v.fill, &v.inc, &v.status, &v.output, &consumed);
        if (fields != 8 || v.status || line[consumed] != '\n' || line[consumed + 1] != 0) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, body, regions[1] + page, regions[2] + page, regions[3] + page, page)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "produce-copy-bits", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 516u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "produce-copy-bits");
    return 0;
}
