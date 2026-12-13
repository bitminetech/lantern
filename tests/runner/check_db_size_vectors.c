/* Direct calls using a linked entry or an independently checked executable byte span. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(LANTERN_DB_NATIVE)
#include <sys/mman.h>
#include <unistd.h>
#endif

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

typedef uint64_t (*db_size_fn)(const void *, void *) CORE_ABI;

typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
} abi_ctx;

CORE_ABI void abi_call(abi_ctx *ctx);

#if defined(LANTERN_DB_NATIVE)
#if defined(LANTERN_DB_LX)
#define DB_SIZE lx_lantern_db_size
#define DB_INIT lx_lantern_db_init
#define DB_COPY lx_lantern_db_copy
#else
#define DB_SIZE lantern_db_size
#define DB_INIT lantern_db_init
#define DB_COPY lantern_db_copy
#endif
CORE_ABI uint64_t DB_SIZE(const void *, void *);
CORE_ABI uint64_t DB_INIT(const void *, const uint64_t *, void *);
CORE_ABI uint64_t DB_COPY(const void *, const void *, void *);

static void require_caller(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "%s\n", message);
        exit(1);
    }
}

static void assert_callers(void) {
    const uint64_t room[] = {1, 2}, larger[] = {3, 8}, invalid[] = {1, 3};
    const uint64_t overflows[] = {UINT64_MAX, 2};
    const uint64_t slot = 101;
    const uint64_t db_bytes = 64 + 104 + 16, out_bytes = 64 + 3 * 104 + 64;
    uint64_t db[25], out[57], before[57], old_db[25];
    memset(db, 0xD5, sizeof db);
    memset(out, 0xAB, sizeof out);
    db[1] = db_bytes;
    out[1] = out_bytes;
    require_caller(DB_INIT(room, &slot, &db[1]) == 0 &&
        db[1] == db_bytes && db[2] == slot && db[3] == slot && db[4] == 64 &&
        db[5] == 1 && db[6] == 168 && db[7] == 2 && db[8] == 0 &&
        db[0] == UINT64_C(0xd5d5d5d5d5d5d5d5) && db[24] == db[0], "db_init exact capacity");
    memcpy(old_db, db, sizeof db);
    require_caller(DB_COPY(&db[1], larger, &out[1]) == 0 &&
        out[1] == out_bytes && out[2] == slot && out[3] == slot && out[4] == 64 &&
        out[5] == 3 && out[6] == 376 && out[7] == 8 && out[8] == 0 &&
        out[0] == UINT64_C(0xabababababababab) && out[56] == out[0] &&
        memcmp(db, old_db, sizeof db) == 0, "db_copy exact capacity");
    memcpy(before, out, sizeof out);
    require_caller(DB_INIT(invalid, &slot, &out[1]) == 4 &&
        memcmp(out, before, sizeof out) == 0, "db_init invalid room status and rollback");
    require_caller(DB_COPY(&db[1], overflows, &out[1]) == 4 &&
        memcmp(out, before, sizeof out) == 0, "db_copy overflow status and rollback");
    out[1] = before[1] = db_bytes - 1;
    require_caller(DB_INIT(room, &slot, &out[1]) == 1 &&
        memcmp(out, before, sizeof out) == 0, "db_init short capacity");
    require_caller(DB_COPY(&db[1], room, &out[1]) == 1 &&
        memcmp(out, before, sizeof out) == 0, "db_copy short capacity");
}
#else
static void *map_body(const char *name, size_t *mapping_size) {
    FILE *file = fopen(name, "rb");
    long page = sysconf(_SC_PAGESIZE);
    if (!file || page < 4096) {
        perror(name);
        exit(2);
    }
    *mapping_size = (size_t)page;
    void *base = mmap(NULL, *mapping_size, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        perror("mmap");
        exit(2);
    }
    size_t bytes = fread(base, 1, *mapping_size, file);
    if (bytes == 0 || bytes == *mapping_size || ferror(file)) {
        fprintf(stderr, "%s: unexpected body size\n", name);
        exit(2);
    }
    fclose(file);
    __builtin___clear_cache((char *)base, (char *)base + bytes);
    if (mprotect(base, *mapping_size, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect");
        exit(2);
    }
    printf("%s: RX body at %p (%zu bytes)\n", name, base, bytes);
    return base;
}
#endif

/* The shared harness adds outgoing stack arguments before entering the callee. */
#if defined(__x86_64__)
#define HARNESS_STACK_ARGS 48
#define LEAF_STACK 8
#else
#define HARNESS_STACK_ARGS 32
#define LEAF_STACK 0
#endif

static void assert_case(db_size_fn fn, uint64_t slots, uint64_t roots, uint64_t status,
                        uint64_t size, uint64_t fill) {
    uint64_t input[] = {~fill, slots, roots, ~fill};
    uint64_t output[] = {~fill, fill, ~fill};
    abi_ctx ctx = {
        .fn = (uintptr_t)fn, .arg = {(uintptr_t)&input[1], (uintptr_t)&output[1]}, .paint = 256,
    };
    abi_call(&ctx);
    const uint64_t expected = status ? fill : size;
    if (ctx.status != status || output[1] != expected || input[1] != slots || input[2] != roots ||
        output[0] != ~fill || output[2] != ~fill || input[0] != ~fill || input[3] != ~fill ||
        ctx.fault != 0 || ctx.stack > HARNESS_STACK_ARGS + LEAF_STACK) {
        fprintf(stderr, "slots=%" PRIu64 " roots=%" PRIu64 " status=%" PRIu64 "/%" PRIu64
                " size=%" PRIu64 "/%" PRIu64 " ABI=%#" PRIx64 " stack=%" PRIu64 "\n",
                slots, roots, ctx.status, status, output[1], expected, ctx.fault, ctx.stack);
        exit(1);
    }
}

int main(int argc, char **argv) {
#if defined(LANTERN_DB_NATIVE)
    if (argc != 2) return 2;
    const char *vectors = argv[1];
    db_size_fn fn = DB_SIZE;
    assert_callers();
#else
    if (argc != 3) return 2;
    const char *vectors = argv[2];
    size_t mapping_size;
    void *body = map_body(argv[1], &mapping_size);
    db_size_fn fn = (db_size_fn)body;
#endif
    FILE *input = fopen(vectors, "r");
    if (!input) {
        perror(vectors);
        return 2;
    }
    uint64_t slots, roots, status, expected;
    int count = 0;
    while (fscanf(input, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64,
                  &slots, &roots, &status, &expected) == 4) {
        assert_case(fn, slots, roots, status, expected, UINT64_C(0xABA79F5BE204D139));
        assert_case(fn, slots, roots, status, expected, UINT64_C(0xD57610F47E0C69B3));
        count += 2;
    }
    if (!count || !feof(input)) {
        fprintf(stderr, "%s: missing or malformed vectors\n", vectors);
        return 2;
    }
    fclose(input);
#if !defined(LANTERN_DB_NATIVE)
    if (munmap(body, mapping_size) != 0) {
        perror("munmap");
        return 2;
    }
#endif
    printf("%d database sizing calls passed\n", count);
    return 0;
}
