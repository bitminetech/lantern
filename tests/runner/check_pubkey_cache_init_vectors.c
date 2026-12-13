/* Exercise the core ABI through a linked entry or a checked executable span. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(LANTERN_PUBINIT_FORK)
#include <sys/mman.h>
#include <unistd.h>
#endif

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#define HARNESS_STACK_ARGS 48
#define CACHE_STACK 8
#else
#define CORE_ABI
#define HARNESS_STACK_ARGS 32
#define CACHE_STACK 0
#endif

typedef uint64_t (*cache_init_fn)(const void *, void *) CORE_ABI;
typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
} abi_ctx;
CORE_ABI void abi_call(abi_ctx *ctx);

#if defined(LANTERN_PUBINIT_FORK)
#if defined(LANTERN_PUBINIT_LX)
#define JOIN_FORK_(fork) lx_lantern_##fork##_pubkey_cache_init
#else
#define JOIN_FORK_(fork) lantern_##fork##_pubkey_cache_init
#endif
#define JOIN_FORK(fork) JOIN_FORK_(fork)
CORE_ABI uint64_t JOIN_FORK(LANTERN_PUBINIT_FORK)(const void *, void *);
#else
static void *map_body(const char *path, uintptr_t entry, size_t *mapping_size) {
    FILE *file = fopen(path, "rb");
    long page = sysconf(_SC_PAGESIZE);
    if (!file || page < 4096) {
        perror(path);
        exit(2);
    }
    size_t offset = entry % (size_t)page;
    *mapping_size = 2 * (size_t)page;
    void *wanted = (void *)(entry - offset);
    void *base = mmap(wanted, *mapping_size, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) {
        perror("mmap");
        exit(2);
    }
    if (base != wanted) {
        fprintf(stderr, "%s: linked entry %#" PRIxPTR " is unavailable\n", path, entry);
        exit(2);
    }
    unsigned char *dst = (unsigned char *)base + offset;
    size_t bytes = fread(dst, 1, *mapping_size - offset, file);
    if (!bytes || !feof(file) || ferror(file)) {
        fprintf(stderr, "%s: unexpected body size\n", path);
        exit(2);
    }
    fclose(file);
    __builtin___clear_cache((char *)dst, (char *)dst + bytes);
    if (mprotect(base, *mapping_size, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect");
        exit(2);
    }
    return base;
}
#endif

typedef struct {
    uint64_t offset;
    uint64_t value;
} word;

static int bytes_are(const unsigned char *base, size_t length, const unsigned char *fill, size_t block) {
    while (length >= block) {
        if (memcmp(base, fill, block) != 0) return 0;
        length -= block;
        base += block;
    }
    return memcmp(base, fill, length) == 0;
}

static int gap(const unsigned char *base, size_t length, unsigned char fill) {
    unsigned char chunk[8192];
    memset(chunk, fill, sizeof chunk);
    return bytes_are(base, length, chunk, sizeof chunk);
}

static uint64_t read_word(const unsigned char *p) {
    uint64_t value;
    memcpy(&value, p, sizeof value);
    return value;
}

static void assert_case(cache_init_fn fn, uint64_t n, uint64_t extent, uint64_t status,
                        const word *writes, size_t write_count, unsigned char fill) {
    const uint64_t sentinel = UINT64_C(0xABA79F5BE204D139);
    uint64_t input[] = {sentinel, n, sentinel};
    unsigned char *buffer = malloc(extent + 16);
    if (!buffer) {
        perror("malloc");
        exit(2);
    }
    memset(buffer, fill, extent + 16);
    unsigned char *cache = buffer + 8;
    memcpy(cache, &extent, sizeof extent);
    abi_ctx ctx = {
        .fn = (uintptr_t)fn,
        .arg = {(uintptr_t)&input[1], (uintptr_t)cache},
        .paint = 256,
    };
    abi_call(&ctx);
    if (ctx.status != status || ctx.fault || ctx.stack > HARNESS_STACK_ARGS + CACHE_STACK ||
        input[0] != sentinel || input[1] != n || input[2] != sentinel ||
        read_word(cache) != extent || !gap(buffer, 8, fill) || !gap(cache + extent, 8, fill)) {
        fprintf(stderr, "validators=%" PRIu64 " extent=%" PRIu64 " status=%" PRIu64 "/%" PRIu64
                " retained extent=%" PRIu64 " ABI=%#" PRIx64 " stack=%" PRIu64 "\n",
                n, extent, ctx.status, status, read_word(cache), ctx.fault, ctx.stack);
        exit(1);
    }
    size_t cursor = 8;
    for (size_t i = 0; i < write_count; i++) {
        if (writes[i].offset < cursor || writes[i].offset > extent - 8) {
            fprintf(stderr, "invalid vector offset\n");
            exit(2);
        }
        if (!gap(cache + cursor, writes[i].offset - cursor, fill) ||
            read_word(cache + writes[i].offset) != writes[i].value) {
            fprintf(stderr, "validators=%" PRIu64 " extent=%" PRIu64 " bad cache span before offset %" PRIu64 "\n",
                    n, extent, writes[i].offset);
            exit(1);
        }
        cursor = writes[i].offset + 8;
    }
    if (!gap(cache + cursor, extent - cursor, fill)) {
        fprintf(stderr, "validators=%" PRIu64 " extent=%" PRIu64 " changed reserved cache bytes\n", n, extent);
        exit(1);
    }
    free(buffer);
}

int main(int argc, char **argv) {
#if defined(LANTERN_PUBINIT_FORK)
    if (argc != 2) return 2;
    const char *vectors = argv[1];
    cache_init_fn fn = JOIN_FORK(LANTERN_PUBINIT_FORK);
#else
    if (argc != 4) return 2;
    char *end;
    uintmax_t entry = strtoumax(argv[2], &end, 16);
    if (end == argv[2] || *end || !entry || entry > UINTPTR_MAX) return 2;
    const char *vectors = argv[3];
    size_t mapping_size;
    void *body = map_body(argv[1], (uintptr_t)entry, &mapping_size);
    cache_init_fn fn = (cache_init_fn)(uintptr_t)entry;
#endif
    FILE *input = fopen(vectors, "r");
    if (!input) {
        perror(vectors);
        return 2;
    }
    uint64_t n, extent, status, write_count;
    unsigned count = 0;
    while (fscanf(input, "%" SCNu64 ",%" SCNu64 ",%" SCNu64 ",%" SCNu64,
                  &n, &extent, &status, &write_count) == 4) {
        word writes[520];
        if (extent < 8 || extent > SIZE_MAX - 16 || write_count > sizeof writes / sizeof writes[0])
            return 2;
        for (size_t i = 0; i < write_count; i++) {
            if (fscanf(input, ",%" SCNu64 ",%" SCNu64, &writes[i].offset, &writes[i].value) != 2)
                return 2;
        }
        if (fgetc(input) != '\n') return 2;
        assert_case(fn, n, extent, status, writes, write_count, 0x39);
        assert_case(fn, n, extent, status, writes, write_count, 0xa6);
        count += 2;
    }
    if (!count || !feof(input)) {
        fprintf(stderr, "%s: missing or malformed vectors\n", vectors);
        return 2;
    }
    fclose(input);
#if !defined(LANTERN_PUBINIT_FORK)
    if (munmap(body, mapping_size) != 0) {
        perror("munmap");
        return 2;
    }
#endif
    printf("%u cache-initialization calls passed\n", count);
    return 0;
}
