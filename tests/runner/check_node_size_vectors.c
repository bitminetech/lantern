/* Exercise the sizing leaf through the core ABI and check its native constructors. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(LANTERN_NODE_NATIVE)
#include <sys/mman.h>
#include <unistd.h>
#endif

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#define HARNESS_STACK_ARGS 48
#define LEAF_STACK 8
#else
#define CORE_ABI
#define HARNESS_STACK_ARGS 32
#define LEAF_STACK 0
#endif

typedef uint64_t (*size_fn)(const void *, void *) CORE_ABI;
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
} abi_ctx;

CORE_ABI void abi_call(abi_ctx *ctx);

enum {
    ROOM_FIELDS = 19, DB_SLOTS = 10, DB_ROOTS = 11,
    NODE_FIXED = 6272, CONFIG_FIELDS = 1928 / 8, ANCHOR_FIELDS = 312 / 8,
    NODE_BLOCKS = 64 / 8, NODE_CHECKPOINTS = 80 / 8, NODE_P2P = 152 / 8,
    NODE_STREAM_STRIDE = 168 / 8, NODE_ENGINE = 408 / 8, NODE_DB = 464 / 8,
    NODE_RESPONSES = (728 + 1928 + 936 + 1808 + 8 * (4 + 64)) / 8,
    NODE_RESPONSE_STRIDE = NODE_RESPONSES + 2,
};

#if defined(LANTERN_NODE_NATIVE)
#if defined(LANTERN_NODE_LX)
#define NODE_SIZE lx_lantern_node_size
#define NODE_INIT lx_lantern_node_init
#define NODE_COPY lx_lantern_node_copy
#define DB_SIZE lx_lantern_db_size
#else
#define NODE_SIZE lantern_node_size
#define NODE_INIT lantern_node_init
#define NODE_COPY lantern_node_copy
#define DB_SIZE lantern_db_size
#endif
CORE_ABI uint64_t NODE_SIZE(const void *, void *);
CORE_ABI uint64_t NODE_INIT(const void *, const void *, const void *, const void *, void *);
CORE_ABI uint64_t NODE_COPY(const void *, const void *, void *);
CORE_ABI uint64_t DB_SIZE(const void *, void *);

static void require(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "%s\n", message);
        exit(1);
    }
}

static void assert_layout(const uint64_t *node, uint64_t bytes, uint64_t block_room,
                          uint64_t db_bytes, uint64_t response_count, uint64_t response_stride) {
    require(node[0] == bytes && node[NODE_BLOCKS] == NODE_FIXED && node[NODE_BLOCKS + 1] == 1 &&
        node[NODE_CHECKPOINTS] == NODE_FIXED + block_room * 248 && node[NODE_CHECKPOINTS + 1] == 1,
        "node anchor layout");
    uint64_t p2p = node[NODE_P2P] / 8, engine = node[NODE_ENGINE] / 8, db = node[NODE_DB] / 8;
    require(p2p < engine && engine < db && db < bytes / 8, "node nested parts");
    require(node[p2p] == 32 && node[p2p + 1] == 24 && node[p2p + 2] == 0 &&
        node[engine] == 40 && node[engine + 1] == 24 && node[engine + 2] == 0 &&
        node[db] == db_bytes && node[NODE_STREAM_STRIDE] == 96 &&
        node[NODE_RESPONSES + 1] == response_count && node[NODE_RESPONSE_STRIDE] == response_stride &&
        node[NODE_RESPONSES] + response_count * response_stride == bytes,
        "node nested spans and final response extent");
}

static void assert_callers(void) {
    const uint64_t room[ROOM_FIELDS] = {1, 1, 1, 1, 2, 7, 7, 1, 1, 9, 3, 4, 1, 1, 1, 1, 1, 2, 9};
    uint64_t larger[ROOM_FIELDS], invalid[ROOM_FIELDS];
    memcpy(larger, room, sizeof larger);
    larger[0] = 3;
    larger[DB_SLOTS] = 5;
    larger[DB_ROOTS] = 8;
    larger[17] = 4;
    larger[18] = 17;
    memcpy(invalid, room, sizeof invalid);
    invalid[5] = UINT64_C(1) << 32;

    const uint64_t cfg[CONFIG_FIELDS] = {[288 / 8] = 1, [296 / 8] = 1};
    const uint64_t anchor[ANCHOR_FIELDS] = {0};
    const uint64_t flags = 0;
    uint64_t need = 0, larger_need = 0, db_bytes = 0, larger_db_bytes = 0;
    require(NODE_SIZE(room, &need) == 0 && NODE_SIZE(larger, &larger_need) == 0 &&
        DB_SIZE(&room[DB_SLOTS], &db_bytes) == 0 && DB_SIZE(&larger[DB_SLOTS], &larger_db_bytes) == 0 &&
        need == 9160 && larger_need == 10024 && db_bytes == 408 && larger_db_bytes == 648,
        "independent node and DB sizes");
    uint64_t *node = malloc((size_t)need + 16);
    uint64_t *other = malloc((size_t)larger_need + 16);
    uint64_t *original = malloc((size_t)need + 16);
    uint64_t *before = malloc((size_t)larger_need + 16);
    require(node && other && original && before, "allocation for small caller fixtures");
    memset(node, 0xAB, (size_t)need + 16);
    memset(other, 0xC5, (size_t)larger_need + 16);
    node[1] = need;
    other[1] = larger_need;
    require(NODE_INIT(room, cfg, anchor, &flags, &node[1]) == 0, "node_init exact output");
    assert_layout(&node[1], need, 1, db_bytes, 2, 48);
    memcpy(original, node, (size_t)need + 16);
    require(NODE_COPY(&node[1], larger, &other[1]) == 0, "node_copy exact output");
    assert_layout(&other[1], larger_need, 3, larger_db_bytes, 4, 56);
    require(memcmp(original, node, (size_t)need + 16) == 0 &&
        node[0] == UINT64_C(0xABABABABABABABAB) && node[need / 8 + 1] == node[0] &&
        other[0] == UINT64_C(0xC5C5C5C5C5C5C5C5) && other[larger_need / 8 + 1] == other[0],
        "node constructors preserve input and guards");
    memcpy(before, other, (size_t)larger_need + 16);
    require(NODE_INIT(invalid, cfg, anchor, &flags, &other[1]) == 4 &&
        NODE_COPY(&node[1], invalid, &other[1]) == 4 &&
        memcmp(before, other, (size_t)larger_need + 16) == 0,
        "node constructors reject the sizing error before writing");
    other[1] = before[1] = need - 8;
    require(NODE_INIT(room, cfg, anchor, &flags, &other[1]) == 1 &&
        NODE_COPY(&node[1], room, &other[1]) == 1 &&
        memcmp(before, other, (size_t)larger_need + 16) == 0,
        "node constructors reject a short output before writing");

    free(before);
    free(original);
    free(other);
    free(node);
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

static void assert_case(size_fn fn, const uint64_t room[ROOM_FIELDS], uint64_t status,
                        uint64_t size, uint64_t fill, size_t line) {
    uint64_t input[ROOM_FIELDS + 2] = {[0] = ~fill, [ROOM_FIELDS + 1] = ~fill};
    uint64_t output[] = {~fill, fill, ~fill};
    memcpy(&input[1], room, ROOM_FIELDS * sizeof(uint64_t));
    abi_ctx ctx = {.fn = (uintptr_t)fn, .arg = {(uintptr_t)&input[1], (uintptr_t)&output[1]}, .paint = 256};
    abi_call(&ctx);
    const uint64_t expected = status ? fill : size;
    if (ctx.status != status || output[1] != expected ||
        memcmp(&input[1], room, ROOM_FIELDS * sizeof(uint64_t)) ||
        output[0] != ~fill || output[2] != ~fill || input[0] != ~fill || input[ROOM_FIELDS + 1] != ~fill ||
        ctx.fault != 0 || ctx.stack > HARNESS_STACK_ARGS + LEAF_STACK) {
        fprintf(stderr, "line %zu status=%" PRIu64 "/%" PRIu64 " size=%" PRIu64 "/%" PRIu64
                " ABI=%#" PRIx64 " stack=%" PRIu64 "\n",
                line, ctx.status, status, output[1], expected, ctx.fault, ctx.stack);
        exit(1);
    }
}

int main(int argc, char **argv) {
#if defined(LANTERN_NODE_NATIVE)
    if (argc != 2) return 2;
    const char *vectors = argv[1];
    size_fn fn = NODE_SIZE;
    assert_callers();
#else
    if (argc != 3) return 2;
    const char *vectors = argv[2];
    size_t mapping_size;
    void *body = map_body(argv[1], &mapping_size);
    size_fn fn = (size_fn)body;
#endif
    FILE *input = fopen(vectors, "r");
    if (!input) {
        perror(vectors);
        return 2;
    }
    size_t line = 0;
    uint64_t row[ROOM_FIELDS + 4];
    int field;
    while ((field = fscanf(input, " %" SCNu64, &row[0])) == 1) {
        for (size_t i = 1; i < ROOM_FIELDS + 4; ++i) {
            if (fscanf(input, ",%" SCNu64, &row[i]) != 1) {
                fprintf(stderr, "%s:%zu: missing column %zu\n", vectors, line + 1, i + 1);
                return 2;
            }
        }
        ++line;
        assert_case(fn, row, row[ROOM_FIELDS], row[ROOM_FIELDS + 1], UINT64_C(0xABA79F5BE204D139), line);
        assert_case(fn, row, row[ROOM_FIELDS], row[ROOM_FIELDS + 1], UINT64_C(0xD57610F47E0C69B3), line);
#if defined(LANTERN_NODE_NATIVE)
        uint64_t db_size = UINT64_MAX;
        uint64_t db_status = DB_SIZE(&row[DB_SLOTS], &db_size);
        require(db_status == row[ROOM_FIELDS + 2] &&
            db_size == (db_status ? UINT64_MAX : row[ROOM_FIELDS + 3]), "db sizing agreement");
#endif
    }
    if (!line || field != EOF || ferror(input)) {
        fprintf(stderr, "%s: missing or malformed vectors\n", vectors);
        return 2;
    }
    fclose(input);
#if !defined(LANTERN_NODE_NATIVE)
    if (munmap(body, mapping_size) != 0) {
        perror("munmap");
        return 2;
    }
#endif
    printf("%zu node sizing calls passed\n", line * 2);
    return 0;
}
