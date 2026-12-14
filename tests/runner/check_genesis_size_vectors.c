/* Phase 0 sizing calls, either linked against the core or mapped from linked bytes. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if !defined(LANTERN_GENESIS_NATIVE)
#include <sys/mman.h>
#include <unistd.h>
#if defined(__riscv)
#include <pthread.h>
#endif
#endif
#if defined(LANTERN_GENESIS_LX)
#include "sha_variant.h"
#endif

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#define HARNESS_STACK_ARGS 48
#else
#define CORE_ABI
#define HARNESS_STACK_ARGS 32
#endif

typedef uint64_t (*genesis_size_fn)(const void *, const void *, void *) CORE_ABI;

typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
} abi_ctx;

CORE_ABI void abi_call(abi_ctx *ctx);

static void require(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "%s\n", message);
        exit(1);
    }
}

#if defined(LANTERN_GENESIS_NATIVE)
#if defined(LANTERN_GENESIS_LX)
#define GENESIS_SIZE lx_lantern_phase0_initialize_beacon_state_from_eth1_size
#define GENESIS_INIT lx_lantern_phase0_initialize_beacon_state_from_eth1
#else
#define GENESIS_SIZE lantern_phase0_initialize_beacon_state_from_eth1_size
#define GENESIS_INIT lantern_phase0_initialize_beacon_state_from_eth1
#endif
CORE_ABI uint64_t GENESIS_SIZE(const void *, const void *, void *);
CORE_ABI uint64_t GENESIS_INIT(const void *, const void *, const void *, const void *,
                             const void *, const void *, void *, void *);

static int caller_profile_supported(void) {
#if defined(LANTERN_GENESIS_LX)
    return sha_variant_supported();
#else
    return 1;
#endif
}

static void assert_caller(int mainnet) {
    const uint64_t marker = UINT64_C(0xFEEDFACECAFEF00D);
    const uint64_t deposits = 0, timestamp = 0, dummy_deposit = 0;
    const uint64_t hash[4] = {0};
    const uint64_t config[256] = {0};
    const uint64_t room[10] = {1, 2, 0, 0, 0, 0, 3, 4, 0, 0};
    const uint64_t bad_room[10] = {UINT64_MAX, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    uint64_t short_scratch[] = {8, marker};
    uint64_t short_output[] = {8, marker};
    uint64_t size = 0;
    const uint64_t fixed = mainnet ? 2687464 : 7144;
    const uint64_t capacity = fixed + 3 * 32 + 2 * 72 + 128 + 8 + 2 * 4 * 424;
    require(GENESIS_SIZE(&deposits, room, &size) == 0 && size == capacity,
            "sizer: exact six-part capacity");

    require(GENESIS_INIT(hash, &timestamp, &dummy_deposit, &deposits, bad_room, config,
                         short_scratch, short_output) == 4,
            "initializer: sizing overflow must be propagated");
    require(GENESIS_INIT(hash, &timestamp, &dummy_deposit, &deposits, room, config,
                         short_scratch, short_output) == 1,
            "initializer: insufficient accessible capacity");
    require(short_scratch[0] == 8 && short_scratch[1] == marker &&
            short_output[0] == 8 && short_output[1] == marker,
            "initializer: failed sizing and capacity checks preserve buffers");

    const uint64_t scratch_size = 4u << 20;
    uint64_t *scratch = calloc(1, scratch_size + 8);
    uint64_t *output = calloc(1, size + 8);
    require(scratch && output, "initializer: allocating exact output and scratch");
    scratch[0] = scratch_size;
    output[0] = size;
    scratch[scratch_size / 8] = marker;
    output[size / 8] = marker;
    require(GENESIS_INIT(hash, &timestamp, &dummy_deposit, &deposits, room, config,
                         scratch, output) == 0,
            "initializer: exact sizing succeeds");
    require(output[0] == size && scratch[0] == scratch_size &&
            output[size / 8] == marker && scratch[scratch_size / 8] == marker,
            "initializer: accessible extents and guards");
    const uint64_t historical_roots = mainnet ? 0x800b8 : 0x10b8;
    const uint64_t offsets[] = {
        historical_roots, historical_roots + 88, historical_roots + 112,
        historical_roots + 128, fixed - 160, fixed - 144,
    };
    const uint64_t parts[] = {96, 144, 128, 8, 1696, 1696};
    uint64_t cursor = fixed;
    for (size_t i = 0; i < sizeof parts / sizeof parts[0]; ++i) {
        const uint64_t *ref = output + offsets[i] / 8;
        require(ref[0] == cursor && ref[1] == 0, "initializer: empty PartRef placement");
        cursor += parts[i];
    }
    require(cursor == size, "initializer: all six parts fill the exact required extent");
    free(scratch);
    free(output);
}
#else
static void *map_body(const char *path, const char *linked_entry, size_t *mapping_size,
                      void **mapping) {
    FILE *file = fopen(path, "rb");
    long page = sysconf(_SC_PAGESIZE);
    require(file && page >= 4096, "cannot open code or determine page size");
    *mapping_size = 2 * (size_t)page;
    void *requested = NULL;
    size_t offset = 0;
    int flags = MAP_PRIVATE | MAP_ANONYMOUS;
#if defined(__riscv)
    char *end;
    uintptr_t entry = strtoull(linked_entry, &end, 16);
    require(*end == '\0' && entry < UINT64_C(0x80000000), "invalid RV64 ELF entry");
    entry += UINT64_C(0x80000000);
    offset = entry % (size_t)page;
    requested = (void *)(entry - offset);
    flags |= MAP_FIXED_NOREPLACE;
#else
    (void)linked_entry;
#endif
    void *base = mmap(requested, *mapping_size, PROT_READ | PROT_WRITE, flags, -1, 0);
    require(base != MAP_FAILED && (!requested || base == requested), "mmap failed");
    char *code = (char *)base + offset;
    size_t space = *mapping_size - offset;
    size_t bytes = fread(code, 1, space, file);
    require(bytes != 0 && bytes < space && !ferror(file), "unexpected code size");
    fclose(file);
    __builtin___clear_cache(code, code + bytes);
    require(mprotect(base, *mapping_size, PROT_READ | PROT_EXEC) == 0, "mprotect failed");
    *mapping = base;
    printf("%s: RX body at %p (%zu bytes)\n", path, (void *)code, bytes);
    return code;
}
#endif

static void assert_case(genesis_size_fn fn, const uint64_t *values, uint64_t status,
                        uint64_t size, uint64_t fill, int overlap) {
    uint64_t deposits[] = {~fill, values[0], ~fill};
    uint64_t input[] = {~fill, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ~fill};
    memcpy(input + 1, values + 1, 10 * sizeof(uint64_t));
    uint64_t output[] = {~fill, fill, ~fill};
    const uint64_t *count = overlap ? input + 1 : deposits + 1;
    abi_ctx ctx = {
        .fn = (uintptr_t)fn,
        .arg = {(uintptr_t)count, (uintptr_t)(input + 1), (uintptr_t)(output + 1)},
        .paint = 256,
    };
    abi_call(&ctx);
    const uint64_t expected = status ? fill : size;
    if (ctx.status != status || output[1] != expected || ctx.fault != 0 ||
        ctx.stack > HARNESS_STACK_ARGS + 112 || input[0] != ~fill || input[11] != ~fill ||
        deposits[0] != ~fill || deposits[1] != values[0] || deposits[2] != ~fill ||
        output[0] != ~fill || output[2] != ~fill ||
        memcmp(input + 1, values + 1, 10 * sizeof(uint64_t)) != 0) {
        fprintf(stderr, "deposits=%" PRIu64 " status=%" PRIu64 "/%" PRIu64
                " size=%" PRIu64 "/%" PRIu64 " ABI=%#" PRIx64 " stack=%" PRIu64 "\n",
                values[0], ctx.status, status, output[1], expected, ctx.fault, ctx.stack);
        exit(1);
    }
}

static int run_vectors(int argc, char **argv) {
#if defined(LANTERN_GENESIS_NATIVE)
    if (argc != 3) return 2;
    const char *vectors = argv[2];
    genesis_size_fn fn = GENESIS_SIZE;
    if (caller_profile_supported()) {
        assert_caller(strcmp(argv[1], "mainnet") == 0);
    } else {
        puts("SKIP initializer on a CPU without the accelerator features");
    }
#else
    if (argc != 4) return 2;
    const char *vectors = argv[2];
    size_t mapping_size;
    void *mapping;
    void *body = map_body(argv[1], argv[3], &mapping_size, &mapping);
    genesis_size_fn fn = (genesis_size_fn)body;
#endif
    FILE *input = fopen(vectors, "r");
    require(input != NULL, "could not open sizing vectors");
    char line[512];
    int count = 0;
    while (fgets(line, sizeof line, input)) {
        uint64_t values[13];
        char *field = line;
        for (size_t i = 0; i < 13; ++i) {
            char *end;
            values[i] = strtoull(field, &end, 10);
            require(end != field && *end == (i == 12 ? '\n' : ','), "malformed sizing vector");
            field = end + 1;
        }
        assert_case(fn, values, values[11], values[12], UINT64_C(0xABA79F5BE204D139), 0);
        assert_case(fn, values, values[11], values[12], UINT64_C(0xD57610F47E0C69B3), 0);
        count += 2;
        if (values[0] == values[1]) {
            assert_case(fn, values, values[11], values[12], UINT64_MAX, 1);
            ++count;
        }
    }
    require(count != 0 && !ferror(input), "missing or unreadable sizing vectors");
    fclose(input);
#if !defined(LANTERN_GENESIS_NATIVE)
    require(munmap(mapping, mapping_size) == 0, "munmap failed");
#endif
    printf("%d Phase 0 genesis sizing calls passed\n", count);
    return 0;
}


#if defined(__riscv) && !defined(LANTERN_GENESIS_NATIVE)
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
#if defined(__riscv) && !defined(LANTERN_GENESIS_NATIVE)
    /* The stack and all three buffers are in the Sail scalar RAM window. */
    const size_t stack_size = 1024 * 1024;
    void *requested = (void *)(uintptr_t)UINT64_C(0x81000000);
    void *stack = mmap(requested, stack_size, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    require(stack == requested, "cannot map RV64 scalar stack");
    printf("mapped test stack at %p through %p\n", stack, (void *)((char *)stack + stack_size));
    pthread_attr_t attr;
    pthread_t thread;
    struct arguments args = {.argc = argc, .argv = argv, .result = 2};
    require(pthread_attr_init(&attr) == 0, "pthread_attr_init failed");
    require(pthread_attr_setstack(&attr, stack, stack_size) == 0, "pthread_attr_setstack failed");
    require(pthread_create(&thread, &attr, on_mapped_stack, &args) == 0, "pthread_create failed");
    require(pthread_join(thread, NULL) == 0, "pthread_join failed");
    pthread_attr_destroy(&attr);
    require(munmap(stack, stack_size) == 0, "cannot release RV64 scalar stack");
    return args.result;
#else
    return run_vectors(argc, argv);
#endif
}
