/* Direct calls using a linked entry or an independently checked executable byte span. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(LANTERN_COMMITTEE_FORK)
#include <sys/mman.h>
#include <unistd.h>
#if defined(__riscv)
#include <pthread.h>
#endif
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

#if defined(LANTERN_COMMITTEE_FORK)
#if defined(LANTERN_COMMITTEE_LX)
#define JOIN_FORK_(fork) lx_lantern_##fork##_committee_cache_size
#else
#define JOIN_FORK_(fork) lantern_##fork##_committee_cache_size
#endif
#define JOIN_FORK(fork) JOIN_FORK_(fork)
CORE_ABI uint64_t JOIN_FORK(LANTERN_COMMITTEE_FORK)(const void *, void *);
#else
static void *map_body(const char *name, size_t *mapping_size, void **mapping) {
    FILE *file = fopen(name, "rb");
    long page = sysconf(_SC_PAGESIZE);
    if (!file || page < 4096) {
        perror(name);
        exit(2);
    }
    *mapping_size = (size_t)page;
    void *requested = NULL;
    size_t offset = 0;
    int flags = MAP_PRIVATE | MAP_ANONYMOUS;
#if defined(__riscv)
    /* Match the minimal phase0 production entry plus the Sail RAM base. */
    uintptr_t entry = UINT64_C(0x80000000) + UINT64_C(0x172360);
    offset = entry % *mapping_size;
    requested = (void *)(entry - offset);
    flags |= MAP_FIXED_NOREPLACE;
#endif
    void *base = mmap(requested, *mapping_size, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (base == MAP_FAILED) {
        perror("mmap");
        exit(2);
    }
    char *entry_bytes = (char *)base + offset;
    size_t room = *mapping_size - offset;
    size_t bytes = fread(entry_bytes, 1, room, file);
    if (bytes == 0 || bytes == room || ferror(file)) {
        fprintf(stderr, "%s: unexpected body size\n", name);
        exit(2);
    }
    fclose(file);
    if (requested && base != requested) {
        fprintf(stderr, "body mapped at %p, expected %p\n", base, requested);
        exit(2);
    }
    __builtin___clear_cache(entry_bytes, entry_bytes + bytes);
    if (mprotect(base, *mapping_size, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect");
        exit(2);
    }
    *mapping = base;
    printf("mapped %zu bytes at %p\n", bytes, (void *)entry_bytes);
    return entry_bytes;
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

static int run_vectors(int argc, char **argv) {
#if defined(LANTERN_COMMITTEE_FORK)
    if (argc != 2) return 2;
    const char *vectors = argv[1];
    cache_size_fn fn = JOIN_FORK(LANTERN_COMMITTEE_FORK);
#else
    if (argc != 3) return 2;
    const char *vectors = argv[2];
    size_t mapping_size;
    void *mapping;
    void *body = map_body(argv[1], &mapping_size, &mapping);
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
#if !defined(LANTERN_COMMITTEE_FORK)
    if (munmap(mapping, mapping_size) != 0) {
        perror("munmap");
        return 2;
    }
#endif
    printf("%d cache-size calls passed\n", count);
    return 0;
}

#if defined(__riscv) && !defined(LANTERN_COMMITTEE_FORK)
struct arguments {
    int argc;
    char **argv;
    int result;
};

static void *on_mapped_stack(void *input) {
    struct arguments *args = input;
    args->result = run_vectors(args->argc, args->argv);
    return NULL;
}
#endif

int main(int argc, char **argv) {
#if defined(__riscv) && !defined(LANTERN_COMMITTEE_FORK)
    /* Keep the leaf's independent argument buffers and stack in the same RAM window. */
    const size_t stack_size = 1024 * 1024;
    void *requested = (void *)(uintptr_t)UINT64_C(0x81000000);
    void *stack = mmap(requested, stack_size, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (stack != requested) {
        fprintf(stderr, "stack mapping failed at %p\n", requested);
        return 2;
    }
    printf("mapped test stack at %p through %p\n", stack, (char *)stack + stack_size);
    pthread_attr_t attr;
    pthread_t thread;
    struct arguments args = {.argc = argc, .argv = argv, .result = 2};
    int status = pthread_attr_init(&attr);
    if (!status) status = pthread_attr_setstack(&attr, stack, stack_size);
    if (!status) status = pthread_create(&thread, &attr, on_mapped_stack, &args);
    if (!status) status = pthread_join(thread, NULL);
    if (status) {
        fprintf(stderr, "mapped stack thread: %s\n", strerror(status));
        return 2;
    }
    pthread_attr_destroy(&attr);
    if (munmap(stack, stack_size) != 0) {
        perror("munmap stack");
        return 2;
    }
    return args.result;
#else
    return run_vectors(argc, argv);
#endif
}
