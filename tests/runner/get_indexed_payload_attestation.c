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
    uint64_t words[7];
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

static void store(uint8_t *p, size_t off, uint64_t value) { memcpy(p + off, &value, 8); }

static int compare(const void *x, const void *y) {
    uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y;
    return (a > b) - (a < b);
}

static int vote(unsigned mode, size_t i, size_t n) {
    switch (mode) {
        case 0: return 0;
        case 1: return 1;
        case 2: return !i;
        case 3: return i+1 == n;
        case 4: return i%64 == 0 || i%64 == 63;
        case 5: return i%2 == 0;
        case 6: return i%7 < 3;
        default: return (i*37+3)%101 < 61;
    }
}

static int check_vector(const struct vector *v, unsigned placement, size_t part, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page, size_t span) {
    const uint64_t *w = v->words;
    const int small = part == 0x2d48;
    size_t width = small ? 128 : 4096, rows = small ? 24 : 96;
    size_t extent = part + width * rows;
    size_t n = width/8, skip = small ? 8 : 64;
    size_t required = 168+width;
    size_t capacity = w[6] == 0 ? 8 : w[6] == 1 ? required-1 : required+(w[6]%2)*16;
    size_t pos = placement == 0 ? 0 : placement == 1 ? (page-capacity)&~(size_t)7 : 24;
    uint8_t *result = output + pos;
    uint8_t *state = data + (placement == 0 ? 0 : placement == 1 ? span - extent : 24);
    uint8_t *slot = input + (placement == 0 ? 0 : placement == 1 ? page - skip - 144 : 24);
    uint8_t *config = input + (placement == 0 ? page - 1928 : placement == 1 ? 0 : 256);
    uint64_t index = w[small ? 4 : 3];
    if (index != 999 && index >= rows) return 0;
    const int canary = placement ? 0xa7 : 0x39;
    if (!protect(data, span, 1, 0) || !protect(input, page, 1, 0)) return 0;
    memset(output, canary, page);
    store(state, 48, w[0]);
    store(result, 0, capacity);
    uint8_t expected[168 + 4096];
    memset(expected, canary, sizeof expected);
    store(expected, 0, capacity);
    uint64_t chosen[512];
    size_t count = 0;
    memset(slot, 0, skip);
    for (size_t j = 0; j < n; ++j) {
        if (!vote((unsigned)w[5], j, n)) continue;
        slot[j/8] |= 1u << (j%8);
        if (index != 999) memcpy(&chosen[count++], state + part + width*index + 8*j, 8);
    }
    for (size_t j = 0; j < 144; ++j) slot[skip+j] = (uint8_t)(j + w[5]);
    store(slot, skip+32, w[1]);
    store(slot, skip+40, 1);
    uint64_t status = capacity < required ? 1 : index == 999 ? 71 : 0;
    if (!status) {
        qsort(chosen, count, 8, compare);
        store(expected, 8, 168);
        store(expected, 16, count);
        memcpy(expected+24, slot+skip, 144);
        memcpy(expected+168, chosen, count*8);
    }
    store(config, 112, w[2]);
    if (!protect(data, span, 0, 0) || !protect(input, page, 0, 0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)state, (uintptr_t)slot, (uintptr_t)config, (uintptr_t)result},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != status || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    for (size_t j = 0; j < page; ++j)
        if (output[j] != (j >= pos && j < pos + required ? expected[j-pos] : canary)) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fputs("usage: get_indexed_payload_attestation VECTORS LINKED_BODY LEVEL PRESET\n", stderr);
        return 2;
    }
    if (strcmp(argv[3], "7") != 0) return 2;
    size_t part = strcmp(argv[4], "minimal") == 0 ? 0x2d48u : 0x29d740u;
    if (part == 0x29d740 && strcmp(argv[4], "mainnet") != 0) return 2;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 8 * page_size();
    if (!vectors || !code || page < 16384) return 2;
    size_t span = ((part + 96*4096 + 24) / page + 1) * page;
    uint8_t *regions[4];
    for (unsigned i = 0; i < 4; ++i) {
        size_t len = i == 3 ? span : page;
        regions[i] = allocate_guarded(len);
        if (!regions[i] || !protect(regions[i] + len, len, 1, 0)) return 2;
    }
    uint8_t *body = regions[0] + page;
    uint64_t entry;
    if (fread(&entry, 8, 1, code) != 1) return 2;
    size_t length = fread(body, 1, page, code);
    if (!feof(code) || ferror(code) || entry >= length ||
        !protect(body, page, 0, 1)) return 2;
    fclose(code);
    body += entry;

    char line[2048];
    unsigned count = 0;
    for (unsigned placement = 0; placement < 3; ++placement) {
        size_t width = part == 0x2d48 ? 128 : 4096, rows = part == 0x2d48 ? 24 : 96;
        uint8_t *data = regions[3] + span;
        if (!protect(data, span, 1, 0)) return 2;
        uint8_t *window = data + (placement == 0 ? part : placement == 1 ? span - rows*width : part+24);
        for (size_t row = 0; row < rows; ++row)
            for (size_t i = 0; i < width/8; ++i)
                store(window, row*width + 8*i, (i%3 ? UINT64_C(1)<<63 : 0) + row*1024 + (73*i+5)%97);
        rewind(vectors);
        count = 0;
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
            if (fields != 7) return 2;
            if (!check_vector(&v, placement, part, body, regions[1] + page, regions[2] + page, regions[3] + span, page, span)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "get_indexed_payload_attestation", count, placement);
                return 1;
            }
            ++count;
        }
        if (count != 480u || ferror(vectors)) return 2;
    }
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], i == 3 ? span : page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "get_indexed_payload_attestation");
    return 0;
}
