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
    const size_t limit = w[0], count = w[1], seed = w[2], room = w[3];
    if (limit != (part == 0x2d38 ? 4 : 16)) return 1;
    if (count > limit || seed > 7 || room > 776 || room % 8 || w[4] != (room < count * 48)) return 0;
    const size_t used = count * 48;
    uint8_t *list = input + (placement == 1 ? page - 24 - used : placement * 8);
    uint8_t *state = data + (placement == 2 ? 24 : 0);
    uint8_t *dest = placement == 1 ? data + span - room : state + part + 409600;
    if (!protect(input, page, 1, 0)) return 0;
    memset(list, 0xa5, 24 + used);
    store(list, 0, 24 + used);
    store(list, 8, 24);
    store(list, 16, count);
    for (size_t i = 0; i < count; ++i) {
        uint8_t *row = list + 24 + 48 * i;
        store(row, 0, UINT64_MAX - 17*i - seed);
        store(row, 8, 131*i + seed);
        for (size_t j = 0; j < 20; ++j) row[16+j] = (uint8_t)(3*i + 17*j + seed);
        store(row, 40, (UINT64_C(1) << 63) + 37*i + seed);
    }
    if (!protect(input, page, 0, 0)) return 0;
    size_t examined = 8 + room + (placement == 1 ? 0 : 8);
    memset(dest - 8, placement ? 0x72 : 0xc3, examined);
    store(state, 0, dest - state + room);
    store(state, part, dest - state);
    store(state, part + 8, room / 48 > limit ? limit : room / 48);
    uint8_t header[32];
    memcpy(header, state + part - 8, sizeof header);
    memcpy(output, dest - 8, examined);
    if (!w[4]) {
        store(header, 16, count);
        memcpy(output + 8, list + 24, used);
    }

#if defined(__x86_64__)
    const uint64_t call_frame = 48 + 8;
#else
    const uint64_t call_frame = 32;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)body,
        .arg = {(uintptr_t)state, (uintptr_t)list},
        .paint = 4096,
    };
    abi_call(&ctx);
    if (ctx.status != w[4] || ctx.fault != 0 || ctx.stack != call_frame) return 0;
    uint64_t size;
    memcpy(&size, state, 8);
    return size == (uint64_t)(dest - state + room) &&
           !memcmp(header, state + part - 8, sizeof header) && !memcmp(output, dest - 8, examined);
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fputs("usage: update_payload_expected_withdrawals VECTORS LINKED_BODY LEVEL PRESET\n", stderr);
        return 2;
    }
    if (strlen(argv[3]) != 1 || !strchr("7", argv[3][0])) return 2;
    size_t part = strcmp(argv[4], "minimal") == 0 ? 0x2d38u : 0x29d730u;
    if (part == 0x29d730 && strcmp(argv[4], "mainnet") != 0) return 2;
    FILE *vectors = fopen(argv[1], "rb");
    FILE *code = fopen(argv[2], "rb");
    size_t page = 4 * page_size();
    if (!vectors || !code || page < 16384) return 2;
    size_t span = ((part + 425984) / page + 1) * page;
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
    unsigned count = 0, tested = 0;
    for (unsigned placement = 0; placement < 3; ++placement) {
        rewind(vectors);
        count = 0;
        tested = 0;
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
                fprintf(stderr, "%s vector %u at placement %u\n", "update_payload_expected_withdrawals", count, placement);
                return 1;
            }
            ++count;
            if (v.words[0] == (part == 0x2d38 ? 4u : 16u)) ++tested;
        }
        if (count != 880u || tested != (part == 0x2d38 ? 200u : 680u) || ferror(vectors)) return 2;
    }
    fclose(vectors);
    for (unsigned i = 0; i < 4; ++i) release(regions[i], i == 3 ? span : page);
    printf("%u %s vectors passed at both page edges and an interior offset\n", tested, "update_payload_expected_withdrawals");
    return 0;
}
