/* Focused get_active_validator_indices vectors for both presets and every fork. */
#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

typedef CORE_ABI uint64_t (*accessor)(const void *, const void *, void *);

#define EACH_FORK(X) X(phase0), X(altair), X(bellatrix), X(capella), X(deneb), X(electra), X(fulu), X(gloas)
#define SYMBOL(fork) lantern_##fork##_get_active_validator_indices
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
static const accessor accessors[] = { EACH_FORK(SYMBOL) };
static const uint8_t *const type_tables[] = { EACH_FORK(TYPES) };

enum {
    MAX_VALIDATORS = 6,
    MAX_STATE_FIXED = 0x400000,
    VALIDATOR_BYTES = 128,
    OUTPUT_MAX = 80,
    GUARD = 64,
    STATE_BYTES = MAX_STATE_FIXED + MAX_VALIDATORS * (VALIDATOR_BYTES + 8)
};

struct index_vector {
    const char *name;
    uint64_t epoch;
    size_t capacity, count, status, active_count;
    uint64_t epochs[MAX_VALIDATORS][2], indices[MAX_VALIDATORS];
};
#include "active_validator_indices_vectors.h"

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
                             size_t node_index, const struct index_vector *vector) {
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
                put_u64(validator + 104, vector->epochs[v][0]);
                put_u64(validator + 112, vector->epochs[v][1]);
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

static int run_vector(accessor call, const uint8_t *types, const struct index_vector *vector, uint8_t fill) {
    const uint8_t *desc = beacon_state_descriptor(types);
    if (!desc) return 0;
    size_t state_size = init_container(expected_state, sizeof expected_state, desc,
                                       get_u64(desc + DESC_ROOT), vector);
    if (!state_size) return 0;
    _Alignas(8) uint8_t epoch[8], output[OUTPUT_MAX + GUARD], expected_output[OUTPUT_MAX + GUARD];
    put_u64(epoch, vector->epoch);
    for (size_t i = 0; i < state_size; ++i) state[i] = expected_state[i];
    for (size_t i = 0; i < sizeof output; ++i) output[i] = expected_output[i] = fill;
    put_u64(output, vector->capacity);
    put_u64(expected_output, vector->capacity);
    if (!vector->status) {
        put_u64(expected_output + 8, 24);
        put_u64(expected_output + 16, vector->active_count);
        for (size_t i = 0; i < vector->active_count; ++i)
            put_u64(expected_output + 24 + 8 * i, vector->indices[i]);
    }
    struct abi_ctx ctx;
    for (size_t i = 0; i < sizeof ctx; ++i) ((uint8_t *)&ctx)[i] = 0;
    ctx.fn = (uintptr_t)call;
    ctx.arg[0] = (uintptr_t)state;
    ctx.arg[1] = (uintptr_t)epoch;
    ctx.arg[2] = (uintptr_t)output;
    ctx.paint = 512;
    abi_call(&ctx);
/* abi_call's stack paint includes its outgoing stack argument area. */
#if defined(__x86_64__)
    const uint64_t stack_limit = 120 + 48;
#else
    const uint64_t stack_limit = 112 + 32;
#endif
    if (ctx.status != vector->status || ctx.fault || ctx.stack > stack_limit) return 0;
    for (size_t i = 0; i < sizeof epoch; ++i)
        if (epoch[i] != (uint8_t)(vector->epoch >> (i * 8))) return 0;
    for (size_t i = 0; i < sizeof output; ++i)
        if (output[i] != expected_output[i]) return 0;
    for (size_t i = 0; i < state_size; ++i)
        if (state[i] != expected_state[i]) return 0;
    return 1;
}

int main(void) {
    for (size_t fork = 0; fork < sizeof accessors / sizeof accessors[0]; ++fork)
        for (size_t i = 0; i < sizeof vectors / sizeof vectors[0]; ++i)
            if (!run_vector(accessors[fork], type_tables[fork], &vectors[i], 0xa5) ||
                !run_vector(accessors[fork], type_tables[fork], &vectors[i], 0x5a))
                return (int)(1 + fork * (sizeof vectors / sizeof vectors[0]) + i);
    return 0;
}
