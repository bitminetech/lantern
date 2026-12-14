#if defined(__linux__)
#define _GNU_SOURCE
#endif
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE
#endif

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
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
CORE_ABI void abi_call(struct abi_ctx *ctx);

enum { FIXED_HEADER = 560, EXTRA_OFFSET = 448, EXTRA_COUNT = 456, GUARD = 32 };

struct state_layout {
    size_t part[8], fixed;
};

static const struct state_layout layouts[] = {
    {{0x800b8, 0x80110, 0x80128, 0x80138, 0x290148, 0x290158, 0x2901e8, 0x29c258}, 0x29c268},
    {{0x10b8, 0x1110, 0x1128, 0x1138, 0x1b48, 0x1b58, 0x1be8, 0x2858}, 0x2868},
};

struct vector {
    size_t header_shift, extra_shift, extra_count, nested_room, state_room, accessible_room;
    size_t change_at, change_byte, flag;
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

static uint8_t *reserve(size_t n) {
#if defined(_WIN32)
    return VirtualAlloc(NULL, n, MEM_RESERVE | MEM_COMMIT, PAGE_NOACCESS);
#else
    void *p = mmap(NULL, n, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return p == MAP_FAILED ? NULL : p;
#endif
}

static int grant(uint8_t *p, size_t n, int write, int execute) {
#if defined(_WIN32)
    DWORD old;
    DWORD mode = execute ? PAGE_EXECUTE_READ : write ? PAGE_READWRITE : PAGE_READONLY;
    return VirtualProtect(p, n, mode, &old) != 0 &&
        (!execute || FlushInstructionCache(GetCurrentProcess(), p, n));
#else
    if (execute) __builtin___clear_cache((char *)p, (char *)p + n);
    return mprotect(p, n, PROT_READ | (write ? PROT_WRITE : 0) | (execute ? PROT_EXEC : 0)) == 0;
#endif
}

static void release(uint8_t *p, size_t n) {
#if defined(_WIN32)
    (void)n;
    VirtualFree(p, 0, MEM_RELEASE);
#else
    munmap(p, n);
#endif
}

static void put_word(uint8_t *p, uint64_t v) {
    memcpy(p, &v, sizeof v);
}

static uint64_t get_word(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, sizeof v);
    return v;
}

static int run_vector(uintptr_t fn, const struct state_layout *l, const struct vector *v,
                      size_t page, size_t index) {
    const size_t header = l->fixed + v->header_shift;
    const size_t extra = FIXED_HEADER + v->extra_shift;
    const size_t nested = extra + ((v->extra_count + 7) & ~(size_t)7) + v->nested_room;
    const size_t logical = header + nested + v->state_room;
    const size_t extent = logical + v->accessible_room;
    const size_t mapped = (extent + page - 1) / page * page;
    if (v->extra_count > 32 || (extent & 7) || (extra & 7) || (header & 7) ||
        (v->change_byte && header + v->change_at >= extent)) return 0;

    uint8_t *map = reserve(mapped + 2 * page);
    if (!map || !grant(map + page, mapped, 1, 0)) return 0;
    /* The independently supplied extent ends at the high guard page. */
    uint8_t *state = map + page + mapped - extent;
    memset(state, 0, extent);
    put_word(state, logical);
    for (size_t i = 0; i < 7; ++i) put_word(state + l->part[i], l->fixed);
    put_word(state + l->part[7], header);
    put_word(state + l->part[7] + 8, 1);
    put_word(state + header, nested);
    put_word(state + header + EXTRA_OFFSET, extra);
    put_word(state + header + EXTRA_COUNT, v->extra_count);
    if (v->change_byte) state[header + v->change_at] = (uint8_t)v->change_byte;
    if (!grant(map + page, mapped, 0, 0)) return 0;

    _Alignas(8) uint8_t out[2 * GUARD + 8], expected[sizeof out];
    memset(out, (int)(0xA5 ^ index), sizeof out);
    memcpy(expected, out, sizeof out);
    put_word(expected + GUARD, v->flag);
    struct abi_ctx ctx = {
        .fn = fn,
        .arg = {(uintptr_t)state, (uintptr_t)(out + GUARD)},
        .paint = 512,
    };
    abi_call(&ctx);
#if defined(__x86_64__)
    const size_t bound = 136 + 48;
#else
    const size_t bound = 128 + 32;
#endif
    const int ok = !ctx.status && !ctx.fault && ctx.stack <= bound && !memcmp(out, expected, sizeof out);
    if (!ok) {
        fprintf(stderr, "vector %zu status=%" PRIu64 " result=%" PRIu64 " expected=%zu "
                "abi_fault=%" PRIx64 " stack=%" PRIu64 "\n", index, ctx.status,
                get_word(out + GUARD), v->flag, ctx.fault, ctx.stack);
    }
    release(map, mapped + 2 * page);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 4 || (strcmp(argv[1], "mainnet") && strcmp(argv[1], "minimal"))) return 2;
    const struct state_layout *layout = &layouts[!strcmp(argv[1], "minimal")];
    const size_t page = page_size();
    uint8_t *code = reserve(page);
    FILE *binary = fopen(argv[3], "rb"), *vectors = fopen(argv[2], "r");
    if (!code || !binary || !vectors || !grant(code, page, 1, 0)) return 2;
    const size_t n = fread(code, 1, page, binary);
    if (!feof(binary) || ferror(binary) || !grant(code, page, 0, 1)) return 2;
    fclose(binary);

#if defined(__x86_64__)
    const size_t off = 32, expected_size = off + 225;
#elif defined(__aarch64__)
    const size_t off = 64, expected_size = off + (layout == layouts ? 232 : 224);
#elif defined(__riscv) && __riscv_xlen == 64
    const size_t off = 64, expected_size = off + 192;
#else
#error Unsupported ISA
#endif
    if (n != expected_size) return 2;
    size_t cases = 0;
    struct vector v;
    int fields;
    while ((fields = fscanf(vectors, "%zu %zu %zu %zu %zu %zu %zu %zu %zu",
                  &v.header_shift, &v.extra_shift, &v.extra_count, &v.nested_room, &v.state_room,
                  &v.accessible_room, &v.change_at, &v.change_byte, &v.flag)) == 9) {
        if (!run_vector((uintptr_t)(code + off), layout, &v, page, cases++)) return 1;
    }
    if (fields != EOF || ferror(vectors) || !cases) return 2;
    fclose(vectors);
    release(code, page);
    printf("%s: %zu guarded Bellatrix merge-complete cases passed\n", argv[1], cases);
    return 0;
}
