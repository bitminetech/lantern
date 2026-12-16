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

static int check_vector(const struct vector *v, unsigned placement, size_t part, uint8_t *body,
                        uint8_t *input, uint8_t *output, uint8_t *data, size_t page, size_t span) {
    const uint64_t *w = v->words;
    if (w[0] >= 560 || w[1] >= 528 || w[2] > 32 || w[3] > 32 || w[4] > 4 || w[5] > 24 || w[5]%8) return 0;
    size_t location = part == 0x2858 ? 392 : 448;
    size_t header_off = part + 16 + w[5], payload_off = location + 16 + w[5];
    size_t header_bytes = 560 + w[2], payload_bytes = 544 + ((w[3]+7)&~7ull) + 16*w[4];
    size_t extent = header_off + header_bytes, body_extent = payload_off + payload_bytes;
    size_t pos = placement == 0 ? 0 : placement == 1 ? page - 8 : 24;
    uint8_t *result = output + pos;
    uint8_t *block = input + (placement == 0 ? 0 : placement == 1 ? page - ((body_extent+7)&~7ull) : 56);
    uint8_t *state = data + (placement == 0 ? 0 : placement == 1 ? span - ((extent+7)&~7ull) : 24);
    uint8_t *header = state + header_off, *payload = block + payload_off;
    uint64_t expected = w[6];
    const int canary = placement ? 0xa7 : 0x39;
    if (!protect(data, span, 1, 0) || !protect(input, page, 1, 0)) return 0;
    memset(output, canary, page);
    memset(header, 0, header_bytes);
    memset(block, 0, body_extent);
    store(state, 0, extent);
    store(state, part, header_off);
    store(state, part + 8, 1);
    store(block, 0, body_extent);
    store(block, location, payload_off);
    store(block, location + 8, 1);
    store(header, 0, header_bytes);
    store(header, 448, 560);
    store(header, 456, w[2]);
    store(payload, 0, payload_bytes);
    store(payload, 448, 544);
    store(payload, 456, w[3]);
    store(payload, 528, 544 + ((w[3]+7)&~7ull));
    store(payload, 536, w[4]);
    if (w[0]) header[w[0]] = 0x80;
    if (w[1]) payload[w[1]] = 0x80;
    if (!protect(data, span, 0, 0) || !protect(input, page, 0, 0)) return 0;

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)state, (uintptr_t)block, (uintptr_t)result},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != 0 || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    if (memcmp(result, &expected, sizeof expected)) return 0;
    for (size_t j = 0; j < page; ++j)
        if ((j < pos || j >= pos + sizeof expected) && output[j] != canary) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fputs("usage: is_merge_transition_block VECTORS LINKED_BODY LEVEL PRESET\n", stderr);
        return 2;
    }
    if (strcmp(argv[3], "2") != 0) return 2;
    size_t part = strcmp(argv[4], "minimal") == 0 ? 0x2858u : 0x29c258u;
    if (part == 0x29c258 && strcmp(argv[4], "mainnet") != 0) return 2;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 4 * page_size();
    if (!vectors || !code || page < 16384) return 2;
    size_t span = ((part + 680) / page + 1) * page;
    uint8_t *regions[4];
    for (unsigned i = 0; i < 4; ++i) {
        size_t len = i == 3 ? span : page;
        regions[i] = allocate_guarded(len);
        if (!regions[i] || !protect(regions[i] + len, len, 1, 0)) return 2;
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
        if (fields != 7) return 2;
        for (unsigned placement = 0; placement < 3; ++placement)
            if (!check_vector(&v, placement, part, body, regions[1] + page, regions[2] + page, regions[3] + span, page, span)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "is_merge_transition_block", count, placement);
                return 1;
            }
        ++count;
    }
    if (count != 1472u || ferror(vectors)) return 2;
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], i == 3 ? span : page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "is_merge_transition_block");
    return 0;
}
