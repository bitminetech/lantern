/* Compare the exact linked layout body and the linked Db constructors with shared vectors. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#include <windows.h>
#else
#include <sys/mman.h>
#include <unistd.h>
#endif

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#define HARNESS_FRAME 48
#define LEAF_STACK 8
#else
#define CORE_ABI
#define HARNESS_FRAME 32
#define LEAF_STACK 0
#endif

typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
} abi_ctx;

CORE_ABI void abi_call(abi_ctx *ctx);

#if defined(LANTERN_DB_NATIVE)
#if defined(LANTERN_DB_LX)
#define DB_INIT lx_lantern_db_init
#define DB_COPY lx_lantern_db_copy
#define DB_ADD lx_lantern_db_add
#else
#define DB_INIT lantern_db_init
#define DB_COPY lantern_db_copy
#define DB_ADD lantern_db_add
#endif
CORE_ABI uint64_t DB_INIT(const void *, const uint64_t *, void *);
CORE_ABI uint64_t DB_COPY(const void *, const void *, void *);
CORE_ABI uint64_t DB_ADD(void *, const void *, const uint64_t *);
#endif

enum { GUARD = 32, BOUND = 65536 };

typedef struct {
    uint64_t slots, roots, extent, status, slots_offset, roots_offset, required;
} Vector;

static void require(int ok, const char *message, const Vector *v) {
    if (ok) return;
    if (v) {
        fprintf(stderr, "%s (room %" PRIu64 ",%" PRIu64 "; extent %" PRIu64 ")\n",
                message, v->slots, v->roots, v->extent);
    } else {
        fprintf(stderr, "%s\n", message);
    }
    exit(1);
}

static void write_word(void *buf, size_t index, uint64_t value) {
    unsigned char *dst = (unsigned char *)buf + index;
    for (unsigned int i = 0; i < 8; ++i)
        dst[i] = (unsigned char)(value >> (i * 8));
}

static void write_layout(void *db, const Vector *v) {
    write_word(db, 24, v->slots_offset);
    write_word(db, 32, v->slots);
    write_word(db, 40, v->roots_offset);
    write_word(db, 48, v->roots);
}

static void *map_body(const char *path) {
    enum { PAGE_LIMIT = 4096 };
    FILE *file = fopen(path, "rb");
    require(file != NULL, "open linked body", NULL);
#if defined(_WIN32)
    void *base = VirtualAlloc(NULL, PAGE_LIMIT, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    require(base != NULL, "allocate mapping", NULL);
#else
    void *base = mmap(NULL, PAGE_LIMIT, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    require(base != MAP_FAILED, "allocate mapping", NULL);
#endif
    size_t count = fread(base, 1, PAGE_LIMIT, file);
    require(count > 0 && count < PAGE_LIMIT && !ferror(file), "unexpected body size", NULL);
    fclose(file);
#if defined(_WIN32)
    DWORD old;
    require(VirtualProtect(base, PAGE_LIMIT, PAGE_EXECUTE_READ, &old) &&
            FlushInstructionCache(GetCurrentProcess(), base, count), "map body RX", NULL);
#else
    __builtin___clear_cache(base, (char *)base + count);
    require(mprotect(base, PAGE_LIMIT, PROT_READ | PROT_EXEC) == 0, "map body RX", NULL);
#endif
    printf("%s: RX body at %p (%zu bytes)\n", path, base, count);
    return base;
}

static void paint(unsigned char *dst, const Vector *v, unsigned int seed) {
    for (size_t i = 0; i < v->extent + 2 * GUARD; ++i)
        dst[i] = (unsigned char)(seed + i * 37u + (i >> 4));
    write_word(dst + GUARD, 0, v->extent);
}

static void check_leaf(void *body, const Vector *v, unsigned int seed) {
    _Alignas(8) unsigned char actual[BOUND + 2 * GUARD], expected[BOUND + 2 * GUARD];
    uint64_t room[] = {~(uint64_t)seed, v->slots, v->roots, (uint64_t)seed};
    uint64_t room_before[4];
    memcpy(room_before, room, sizeof(room));
    paint(actual, v, seed);
    memcpy(expected, actual, v->extent + 2 * GUARD);
    write_layout(expected + GUARD, v);
    abi_ctx ctx = { .fn = (uintptr_t)body, .arg = {
        (uintptr_t)&room[1], (uintptr_t)(actual + GUARD + 24)}, .paint = 256 };
    abi_call(&ctx);
    require(ctx.status == 0, "layout status", v);
    require(ctx.fault == 0 && ctx.stack <= HARNESS_FRAME + LEAF_STACK, "layout ABI or stack", v);
    require(memcmp(room, room_before, sizeof(room)) == 0, "layout room changed", v);
    require(memcmp(actual, expected, v->extent + 2 * GUARD) == 0, "layout result, frame or guards", v);
}

#if defined(LANTERN_DB_NATIVE)
static void check_callers(const Vector *v, unsigned int seed, const uint64_t *source) {
    _Alignas(8) unsigned char actual[BOUND + 2 * GUARD], expected[BOUND + 2 * GUARD];
    uint64_t room[] = {~(uint64_t)seed, v->slots, v->roots, (uint64_t)seed};
    uint64_t room_before[4];
    memcpy(room_before, room, sizeof(room));
    const uint64_t first = UINT64_MAX - 516;
    paint(expected, v, seed);
    memcpy(actual, expected, v->extent + 2 * GUARD);
    if (v->status == 0) {
        unsigned char *db = expected + GUARD;
        memset(db + 8, 0, v->required - 8);
        write_word(db, 8, first);
        write_word(db, 16, first);
        write_layout(db, v);
    }
    require(DB_INIT(&room[1], &first, actual + GUARD) == v->status, "db_init status", v);
    require(memcmp(actual, expected, v->extent + 2 * GUARD) == 0, "db_init value or rollback", v);
    paint(actual, v, seed);
    require(DB_COPY(source, &room[1], actual + GUARD) == v->status, "db_copy status", v);
    require(memcmp(actual, expected, v->extent + 2 * GUARD) == 0, "db_copy value or rollback", v);
    require(memcmp(room, room_before, sizeof(room)) == 0, "caller room changed", v);
}

static void check_live_copy(void) {
    enum { SOURCE = 64 + 104 * 3 + 8 * 8, OUT_BYTES = 64 + 104 * 5 + 8 * 8 };
    uint64_t source[SOURCE / 8], before[SOURCE / 8], out[OUT_BYTES / 8 + 4];
    uint64_t room[] = {3, 8}, dest[] = {5, 8}, short_slots[] = {2, 8}, short_roots[] = {5, 2};
    const uint64_t first = 41;
    source[0] = SOURCE;
    require(DB_INIT(room, &first, source) == 0, "live source init", NULL);
    for (uint64_t i = 1; i <= 2; ++i) {
        uint64_t record[] = {1, first + i, 0, i * 8 + 5, i * 3, 0, 0, 24, 24, 0};
        uint64_t offset = 32 + i * 32;
        require(DB_ADD(source, record, &offset) == 0, "add a record with a colliding root", NULL);
    }
    memcpy(before, source, sizeof(source));
    memset(out, 0xF3, sizeof(out));
    out[0] = sizeof(out);
    require(DB_COPY(source, dest, out) == 0, "copy nonempty index", NULL);
    require(out[1] == first && out[2] == first + 3 && out[3] == 64 && out[4] == 5 &&
            out[5] == 64 + 104 * 5 && out[6] == 8 && out[7] == 2, "copy nonempty header", NULL);
    require(memcmp(source + 8, out + 8, 3 * 104) == 0, "copy live slots", NULL);
    for (int i = 0; i < 8; ++i)
        require(out[out[5] / 8 + i] == (i == 5 ? 2u : i == 6 ? 3u : 0u), "rebuilt root table", NULL);
    for (size_t i = OUT_BYTES / 8; i < sizeof(out) / 8; ++i)
        require(out[i] == UINT64_C(0xF3F3F3F3F3F3F3F3), "extra root room untouched", NULL);
    unsigned char old_out[sizeof(out)];
    memcpy(old_out, out, sizeof(out));
    require(DB_COPY(source, short_slots, out) == 1 && memcmp(old_out, out, sizeof(out)) == 0,
            "copy with too few reserved slots", NULL);
    require(DB_COPY(source, short_roots, out) == 1 && memcmp(old_out, out, sizeof(out)) == 0,
            "copy with insufficient root-table room", NULL);
    require(memcmp(source, before, sizeof(source)) == 0, "copy source preserved", NULL);
}
#endif

int main(int argc, char **argv) {
#if defined(LANTERN_DB_NATIVE)
    if (argc < 2 || argc > 3) return 2;
    uint64_t source[9] = {72}, before[9], small_room[] = {0, 1}, first = UINT64_MAX - 516;
    require(DB_INIT(small_room, &first, source) == 0, "empty source init", NULL);
    memcpy(before, source, sizeof(source));
    check_live_copy();
#else
    if (argc != 3) return 2;
#endif
    void *body = argc == 3 ? map_body(argv[2]) : NULL;
    FILE *input = fopen(argv[1], "r");
    require(input != NULL, "open layout corpus", NULL);
    size_t all = 0, leaf = 0, callers = 0;
    Vector v;
    while (fscanf(input, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64,
                  &v.slots, &v.roots, &v.extent, &v.status, &v.slots_offset, &v.roots_offset, &v.required) == 7) {
        ++all;
        if (v.extent > BOUND) continue;
        for (unsigned int seed = 0x29; seed <= 0xC7; seed += 0x9E) {
            if (body && v.status == 0) {
                check_leaf(body, &v, seed);
                ++leaf;
            }
#if defined(LANTERN_DB_NATIVE)
            check_callers(&v, seed, source);
            callers += 2;
#endif
        }
    }
#if defined(LANTERN_DB_NATIVE)
    require(memcmp(source, before, sizeof(source)) == 0, "empty copy source preserved", NULL);
#endif
    require(all && feof(input) && (!body || leaf), "missing or malformed layout vectors", NULL);
    fclose(input);
    printf("%zu rows, %zu layout calls, %zu native caller calls passed\n", all, leaf, callers);
    return 0;
}
