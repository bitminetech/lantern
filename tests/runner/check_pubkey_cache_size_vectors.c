/* Direct calls using a linked entry or an independently checked executable byte span. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(LANTERN_PUBKEY_FORK)
#include <sys/mman.h>
#include <unistd.h>
#endif

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

typedef uint64_t (*cache_size_fn)(const void *, void *) CORE_ABI;

typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
} abi_ctx;

CORE_ABI void abi_call(abi_ctx *ctx);

#if defined(LANTERN_PUBKEY_FORK)
#if defined(LANTERN_PUBKEY_LX)
#define JOIN_FORK_(fork) lx_lantern_##fork##_pubkey_cache_size
#else
#define JOIN_FORK_(fork) lantern_##fork##_pubkey_cache_size
#endif
#define JOIN_FORK(fork) JOIN_FORK_(fork)
CORE_ABI uint64_t JOIN_FORK(LANTERN_PUBKEY_FORK)(const void *, void *);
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
    return base;
}
#endif

/* The shared harness adds outgoing stack arguments before entering the callee. */
#if defined(__x86_64__)
#define HARNESS_STACK_ARGS 48
#else
#define HARNESS_STACK_ARGS 32
#endif

static void assert_case(cache_size_fn fn, uint64_t n, uint64_t status, uint64_t size, uint64_t fill) {
    uint64_t input[] = {~fill, n, ~fill};
    uint64_t output[] = {~fill, fill, ~fill};
    abi_ctx ctx = {
        .fn = (uintptr_t)fn, .arg = {(uintptr_t)&input[1], (uintptr_t)&output[1]}, .paint = 256,
    };
    abi_call(&ctx);
    const uint64_t expected = status ? fill : size;
    if (ctx.status != status || output[1] != expected || input[1] != n ||
        output[0] != ~fill || output[2] != ~fill || input[0] != ~fill || input[2] != ~fill ||
        ctx.fault != 0 || ctx.stack > HARNESS_STACK_ARGS + 32) {
        fprintf(stderr, "validators=%" PRIu64 " status=%" PRIu64 "/%" PRIu64
                " size=%" PRIu64 "/%" PRIu64 " ABI=%#" PRIx64 " stack=%" PRIu64 "\n",
                n, ctx.status, status, output[1], expected, ctx.fault, ctx.stack);
        exit(1);
    }
}

int main(int argc, char **argv) {
#if defined(LANTERN_PUBKEY_FORK)
    if (argc != 2) return 2;
    const char *vectors = argv[1];
    cache_size_fn fn = JOIN_FORK(LANTERN_PUBKEY_FORK);
#else
    if (argc != 3) return 2;
    const char *vectors = argv[2];
    size_t mapping_size;
    void *body = map_body(argv[1], &mapping_size);
    cache_size_fn fn = (cache_size_fn)body;
#endif
    FILE *input = fopen(vectors, "r");
    if (!input) {
        perror(vectors);
        return 2;
    }
    uint64_t n, status, expected;
    int count = 0;
    while (fscanf(input, "%" SCNu64 ",%" SCNu64 ",%" SCNu64, &n, &status, &expected) == 3) {
        assert_case(fn, n, status, expected, UINT64_C(0xABA79F5BE204D139));
        assert_case(fn, n, status, expected, UINT64_C(0xD57610F47E0C69B3));
        count += 2;
    }
    if (!count || !feof(input)) {
        fprintf(stderr, "%s: missing or malformed vectors\n", vectors);
        return 2;
    }
    fclose(input);
#if !defined(LANTERN_PUBKEY_FORK)
    if (munmap(body, mapping_size) != 0) {
        perror("munmap");
        return 2;
    }
#endif
    printf("%d cache-size calls passed\n", count);
    return 0;
}
