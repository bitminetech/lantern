/* Direct calls using a linked entry or an independently checked executable byte span. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(LANTERN_SEEN_NATIVE)
#include <sys/mman.h>
#include <unistd.h>
#endif

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

typedef uint64_t (*seen_size_fn)(const void *, void *) CORE_ABI;

typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
} abi_ctx;

CORE_ABI void abi_call(abi_ctx *ctx);

#if defined(LANTERN_SEEN_NATIVE)
#if defined(LANTERN_SEEN_LX)
#define SEEN_SIZE lx_lantern_seen_size
#define SEEN_INIT lx_lantern_seen_init
#else
#define SEEN_SIZE lantern_seen_size
#define SEEN_INIT lantern_seen_init
#endif
CORE_ABI uint64_t SEEN_SIZE(const void *, void *);
CORE_ABI uint64_t SEEN_INIT(const void *, void *);

static void require_caller(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "%s\n", message);
        exit(1);
    }
}

static void assert_init(void) {
    const uint64_t room[] = {2, 1, 1, 5, 1};
    const uint64_t bad_keys[] = {UINT64_C(1) << 31, 0, 0, 0, 0};
    const uint64_t overflow[] = {0, 0, 0, UINT64_MAX, 0};
    const uint64_t bytes = 693;
    const uint64_t header[] = {693, 128, 0, 192, 0, 512, 0, 688, 0, 0, 112, 4, 560, 0};
    uint64_t buffer[90], before[90];
    unsigned char *storage = (unsigned char *)&buffer[1];
    memset(buffer, 0xA9, sizeof buffer);
    buffer[1] = bytes;
    require_caller(SEEN_INIT(room, storage) == 0 && memcmp(storage, header, sizeof header) == 0,
                   "seen_init exact byte extent and part offsets");
    for (uint64_t i = sizeof header; i < bytes; ++i)
        require_caller(storage[i] == 0, "seen_init clears the initialized part bytes");
    for (uint64_t i = bytes; i < sizeof buffer - sizeof buffer[0]; ++i)
        require_caller(storage[i] == 0xA9, "seen_init trailing guard");
    require_caller(buffer[0] == UINT64_C(0xA9A9A9A9A9A9A9A9), "seen_init leading guard");
    memcpy(before, buffer, sizeof buffer);
    require_caller(SEEN_INIT(bad_keys, storage) == 1 &&
        memcmp(before, buffer, sizeof buffer) == 0, "seen_init rejects key limit before writes");
    require_caller(SEEN_INIT(overflow, storage) == 1 &&
        memcmp(before, buffer, sizeof buffer) == 0, "seen_init rejects sizing overflow before writes");
    buffer[1] = before[1] = bytes - 1;
    require_caller(SEEN_INIT(room, storage) == 1 &&
        memcmp(before, buffer, sizeof buffer) == 0, "seen_init rejects short extent before writes");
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

static void assert_case(seen_size_fn fn, const uint64_t room[5], uint64_t status,
                        uint64_t size, uint64_t fill) {
    uint64_t input[] = {~fill, room[0], room[1], room[2], room[3], room[4], ~fill};
    uint64_t output[] = {~fill, fill, ~fill};
    abi_ctx ctx = {
        .fn = (uintptr_t)fn, .arg = {(uintptr_t)&input[1], (uintptr_t)&output[1]}, .paint = 256,
    };
    abi_call(&ctx);
    const uint64_t expected = status ? fill : size;
    if (ctx.status != status || output[1] != expected ||
        memcmp(&input[1], room, 5 * sizeof(uint64_t)) != 0 ||
        output[0] != ~fill || output[2] != ~fill || input[0] != ~fill || input[6] != ~fill ||
        ctx.fault != 0 || ctx.stack > HARNESS_STACK_ARGS + LEAF_STACK) {
        fprintf(stderr, "room={%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64
                "} status=%" PRIu64 "/%" PRIu64 " size=%" PRIu64 "/%" PRIu64
                " ABI=%#" PRIx64 " stack=%" PRIu64 "\n",
                room[0], room[1], room[2], room[3], room[4], ctx.status, status,
                output[1], expected, ctx.fault, ctx.stack);
        exit(1);
    }
}

int main(int argc, char **argv) {
#if defined(LANTERN_SEEN_NATIVE)
    if (argc != 2) return 2;
    const char *vectors = argv[1];
    seen_size_fn fn = SEEN_SIZE;
    assert_init();
#else
    if (argc != 3) return 2;
    const char *vectors = argv[2];
    size_t mapping_size;
    void *body = map_body(argv[1], &mapping_size);
    seen_size_fn fn = (seen_size_fn)body;
#endif
    FILE *input = fopen(vectors, "r");
    if (!input) {
        perror(vectors);
        return 2;
    }
    uint64_t room[5], status, expected;
    int count = 0;
    while (fscanf(input, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64
                         ",%" SCNu64 ",%" SCNu64,
                  &room[0], &room[1], &room[2], &room[3], &room[4], &status, &expected) == 7) {
        assert_case(fn, room, status, expected, UINT64_C(0xABA79F5BE204D139));
        assert_case(fn, room, status, expected, UINT64_C(0xD57610F47E0C69B3));
        count += 2;
    }
    if (!count || !feof(input)) {
        fprintf(stderr, "%s: missing or malformed vectors\n", vectors);
        return 2;
    }
    fclose(input);
#if !defined(LANTERN_SEEN_NATIVE)
    if (munmap(body, mapping_size) != 0) {
        perror("munmap");
        return 2;
    }
#endif
    printf("%d Seen sizing calls passed\n", count);
    return 0;
}
