/* Focused get_total_active_balance vectors for both presets and every fork. */
#ifdef TOTAL_ACTIVE_MAPPED
#define _GNU_SOURCE
#include <stdio.h>
#include <sys/mman.h>
#endif

#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

typedef CORE_ABI uint64_t (*accessor)(const void *, const void *, void *);

#define EACH_FORK(X) X(phase0), X(altair), X(bellatrix), X(capella), X(deneb), X(electra), X(fulu), X(gloas)
#define SYMBOL(fork) lantern_##fork##_get_total_active_balance
#define TYPES(fork) lantern_##fork##_types
#define DECLARE(fork)                                      \
    CORE_ABI uint64_t SYMBOL(fork)(const void *, const void *, void *); \
    extern const uint8_t TYPES(fork)[];
DECLARE(phase0)
DECLARE(altair)
DECLARE(bellatrix)
DECLARE(capella)
DECLARE(deneb)
DECLARE(electra)
DECLARE(fulu)
DECLARE(gloas)
#ifndef TOTAL_ACTIVE_MAPPED
static const accessor accessors[] = { EACH_FORK(SYMBOL) };
#endif
static const uint8_t *const type_tables[] = { EACH_FORK(TYPES) };

enum {
    MAX_VALIDATORS = 4,
    MAX_STATE_FIXED = 0x400000,
    VALIDATOR_BYTES = 128,
    SCRATCH_MAX = 80,
    GUARD = 64,
    STATE_BYTES = MAX_STATE_FIXED + MAX_VALIDATORS * (VALIDATOR_BYTES + 8)
};

struct balance_vector {
    const char *name;
    uint64_t slot;
    size_t capacity, count, status;
    uint64_t balance;
    uint64_t validators[MAX_VALIDATORS][3];
};
#include "total_active_balance_vectors.h"

struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
};
CORE_ABI void abi_call(struct abi_ctx *ctx);

_Alignas(8) static uint8_t state[STATE_BYTES], expected_state[STATE_BYTES];

static void put_u64(uint8_t *bytes, uint64_t value) {
    for (size_t i = 0; i < 8; ++i) bytes[i] = (uint8_t)(value >> (i * 8));
}

static uint64_t get_u64(const uint8_t *bytes) {
    uint64_t value = 0;
    for (size_t i = 0; i < 8; ++i) value |= (uint64_t)bytes[i] << (i * 8);
    return value;
}

/* Descriptor offsets from asm-ssz/include/ssz.inc. */
enum {
    DESC_NODES = 8, DESC_FIELDS = 24, DESC_ROOT = 40,
    NODE_LENGTH = 8, NODE_ELEMENT = 16, NODE_FIXED = 48, NODE_BYTES = 72,
    FIELD_MEM = 8, FIELD_FLAGS = 24, FIELD_BYTES = 32,
    BYTE_LIST = 4, BIT_LIST = 6, LIST = 8, CONTAINER = 9, VARIABLE = 1
};

static const uint8_t *beacon_state_descriptor(const uint8_t *types) {
    for (size_t i = 0; i < get_u64(types); ++i) {
        const uint8_t *entry = types + 8 + 16 * i;
        const char *name = (const char *)(types - get_u64(entry + 8));
        const char *expected = "BeaconState";
        while (*name && *name == *expected) { ++name; ++expected; }
        if (*name == *expected) return types - get_u64(entry);
    }
    return NULL;
}

static size_t init_container(uint8_t *value, size_t capacity, const uint8_t *desc,
                             size_t node_index, const struct balance_vector *vector) {
    const uint8_t *nodes = desc + get_u64(desc + DESC_NODES);
    const uint8_t *node = nodes + NODE_BYTES * node_index;
    const uint8_t *fields = desc + get_u64(desc + DESC_FIELDS);
    size_t size = get_u64(node + NODE_FIXED);
    if (get_u64(node) != CONTAINER || size > capacity) return 0;
    for (size_t i = 0; i < size; ++i) value[i] = 0;
    for (size_t i = 0; i < get_u64(node + NODE_LENGTH); ++i) {
        const uint8_t *field = fields + FIELD_BYTES * (get_u64(node + NODE_ELEMENT) + i);
        if (!(get_u64(field + FIELD_FLAGS) & VARIABLE)) continue;
        size_t field_offset = get_u64(field + FIELD_MEM);
        size_t child = get_u64(field);
        size_t kind = get_u64(nodes + NODE_BYTES * child);
        size_t count = 0, bytes = 0;
        if (vector && i == 11) {
            count = vector->count;
            bytes = count * VALIDATOR_BYTES;
            if (bytes > capacity - size) return 0;
            for (size_t b = 0; b < bytes; ++b) value[size + b] = 0;
            for (size_t v = 0; v < count; ++v) {
                uint8_t *validator = value + size + v * VALIDATOR_BYTES;
                put_u64(validator + 80, vector->validators[v][0]);
                put_u64(validator + 104, vector->validators[v][1]);
                put_u64(validator + 112, vector->validators[v][2]);
            }
        } else if (vector && i == 12) {
            count = vector->count;
            bytes = count * 8;
            if (bytes > capacity - size) return 0;
            for (size_t b = 0; b < bytes; ++b) value[size + b] = 0;
        } else if (kind == CONTAINER) {
            count = 1;
            bytes = init_container(value + size, capacity - size, desc, child, NULL);
            if (!bytes) return 0;
        } else if (kind != BYTE_LIST && kind != BIT_LIST && kind != LIST) {
            return 0;
        }
        put_u64(value + field_offset, size);
        put_u64(value + field_offset + 8, count);
        size += bytes;
    }
    put_u64(value, size);
    return size;
}

static int run_vector(accessor call, const uint8_t *types, const struct balance_vector *vector, uint8_t fill) {
    const uint8_t *desc = beacon_state_descriptor(types);
    if (!desc) return 0;
    size_t state_size = init_container(expected_state, sizeof expected_state, desc,
                                       get_u64(desc + DESC_ROOT), vector);
    if (!state_size) return 0;
    _Alignas(8) uint8_t scratch[SCRATCH_MAX + GUARD], expected_scratch[SCRATCH_MAX + GUARD];
    _Alignas(8) uint8_t output[8 + GUARD], expected_output[8 + GUARD];
    put_u64(expected_state + 0x30, vector->slot);
    for (size_t i = 0; i < state_size; ++i) state[i] = expected_state[i];
    for (size_t i = 0; i < sizeof scratch; ++i) scratch[i] = expected_scratch[i] = fill ^ 0xff;
    for (size_t i = 0; i < sizeof output; ++i) output[i] = expected_output[i] = fill;
    put_u64(scratch, vector->capacity);
    put_u64(expected_scratch, vector->capacity);
    if (!vector->status) put_u64(expected_output, vector->balance);
    struct abi_ctx ctx;
    for (size_t i = 0; i < sizeof ctx; ++i) ((uint8_t *)&ctx)[i] = 0;
    ctx.fn = (uintptr_t)call;
    ctx.arg[0] = (uintptr_t)state;
    ctx.arg[1] = (uintptr_t)scratch;
    ctx.arg[2] = (uintptr_t)output;
    ctx.paint = 512;
    abi_call(&ctx);
/* abi_call's stack paint includes its outgoing stack argument area. */
#if defined(__x86_64__)
    const uint64_t stack_limit = 120 + 48;
#elif defined(__aarch64__)
    const uint64_t stack_limit = 64 + 32;
#else
    const uint64_t stack_limit = 128 + 32;
#endif
    if (ctx.status != vector->status || ctx.fault || ctx.stack > stack_limit) return 0;
    for (size_t i = 0; i < sizeof scratch; ++i)
        if (scratch[i] != expected_scratch[i]) return 0;
    for (size_t i = 0; i < sizeof output; ++i)
        if (output[i] != expected_output[i]) return 0;
    for (size_t i = 0; i < state_size; ++i)
        if (state[i] != expected_state[i]) return 0;
    return 1;
}

static int run_vectors(const accessor *entries) {
    for (size_t fork = 0; fork < sizeof type_tables / sizeof type_tables[0]; ++fork)
        for (size_t i = 0; i < sizeof vectors / sizeof vectors[0]; ++i)
            if (!run_vector(entries[fork], type_tables[fork], &vectors[i], 0xa5) ||
                !run_vector(entries[fork], type_tables[fork], &vectors[i], 0x5a))
                return (int)(1 + fork * (sizeof vectors / sizeof vectors[0]) + i);
    return 0;
}

#ifdef TOTAL_ACTIVE_MAPPED
int main(int argc, char **argv) {
    if (argc != 2) return 255;
    FILE *image = fopen(argv[1], "rb");
    if (!image) return 255;
    uint8_t header[16 + 8 * (sizeof type_tables / sizeof type_tables[0])];
    if (fread(header, 1, sizeof header, image) != sizeof header) return 255;
    uint64_t map_size = get_u64(header);
    uint64_t preferred = get_u64(header + 8);
    if (!map_size || map_size > 0x10000000) return 255;
    int flags = MAP_PRIVATE | MAP_ANONYMOUS;
    if (preferred) flags |= MAP_FIXED_NOREPLACE;
    uint8_t *code = mmap((void *)(uintptr_t)preferred, map_size, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (code == MAP_FAILED || (preferred && (uintptr_t)code != preferred)) return 255;
    if (fread(code, 1, map_size, image) != map_size || fgetc(image) != EOF) return 255;
    if (fclose(image) || mprotect(code, map_size, PROT_READ | PROT_EXEC)) return 255;
    __builtin___clear_cache((char *)code, (char *)code + map_size);
    accessor entries[sizeof type_tables / sizeof type_tables[0]];
    for (size_t i = 0; i < sizeof entries / sizeof entries[0]; ++i) {
        uint64_t offset = get_u64(header + 16 + 8 * i);
        if (offset >= map_size) return 255;
        entries[i] = (accessor)(uintptr_t)(code + offset);
    }
    int status = run_vectors(entries);
    if (munmap(code, map_size)) return 255;
    return status;
}
#else
int main(void) {
    return run_vectors(accessors);
}
#endif
