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
    uint64_t words[5];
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
    const size_t nc = w[0], seed = w[1], rp = w[2], rc = w[3];
    if (nc > 16 || seed > 7 || rp > 3240 || rc > 3240 || (rp | rc) % 8) return 0;
    const size_t pos = placement == 0 ? 0 : placement == 1 ? page - 8 : 24;
    uint8_t *result = output + pos;
    uint8_t *state = data + (placement == 2 ? 24 : 0);
    uint8_t *prev = placement == 1 ? data + span - rp - rc : state + part + 8192;
    uint8_t *curr = prev + rp;
    uint8_t *config = input;
    uint8_t *scratch = input + 2048;
    const int canary = placement ? 0xa7 : 0x39;
    memset(output, canary, page);
    memset(prev - 8, canary, rp + rc + 8);
    size_t used = 0;
    for (size_t i = 0; i < nc; ++i) {
        size_t len = 176 + 8 * ((seed + i) % 4);
        if (len > rc - used) return 0;
        uint8_t *p = curr + used;
        memset(p, 0, len);
        store(p, 0, len);
        store(p, 8, 168);
        store(p, 16, 8 * (len - 168));
        store(p, 24, seed + i);
        store(p, 152, 1);
        store(p, 160, i);
        memset(p + 168, 0xff, len - 168);
        used += len;
    }
    if (used != rc || w[4] != (used > rp)) return 0;
    store(state, part, prev - state);
    store(state, part + 8, 0);
    store(state, part + 16, curr - state);
    store(state, part + 24, nc);
    uint8_t before[6488], header[160];
    memcpy(before, prev - 8, rp + rc + 8);
    memcpy(header, state + part, sizeof header);

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)state, (uintptr_t)config, (uintptr_t)scratch, (uintptr_t)result},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != w[4] || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    if (!w[4]) {
        store(header, 8, nc);
        store(header, 24, 0);
        memcpy(before + 8, before + 8 + rp, used);
    }
    if (memcmp(header, state + part, sizeof header) ||
        memcmp(before, prev - 8, rp + rc + 8)) return 0;
    for (size_t j = 0; j < page; ++j)
        if (output[j] != ((!w[4] && j >= pos && j < pos + 8) ? 0 : canary)) return 0;
    return 1;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fputs("usage: process_participation_record_updates VECTORS LINKED_BODY LEVEL PRESET\n", stderr);
        return 2;
    }
    if (strlen(argv[3]) != 1 || !strchr("0", argv[3][0])) return 2;
    size_t part = strcmp(argv[4], "minimal") == 0 ? 0x1b48u : 0x290148u;
    if (part == 0x290148 && strcmp(argv[4], "mainnet") != 0) return 2;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 4 * page_size();
    if (!vectors || !code || page < 16384) return 2;
    size_t span = ((part + 16384) / page + 1) * page;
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
    for (unsigned placement = 0; placement < 3; ++placement) {
        uint8_t *input = regions[1] + page;
        if (!protect(input, page, 1, 0)) return 2;
        store(input, 2048, page - 2048);
        if (!protect(input, page, 0, 0)) return 2;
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
            if (fields != 5) return 2;
            if (!check_vector(&v, placement, part, body, regions[1] + page, regions[2] + page, regions[3] + span, page, span)) {
                fprintf(stderr, "%s vector %u at placement %u\n", "process_participation_record_updates", count, placement);
                return 1;
            }
            ++count;
        }
        if (count != 680u || ferror(vectors)) return 2;
    }
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], i == 3 ? span : page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", count, "process_participation_record_updates");
    return 0;
}
