#if defined(__linux__)
#define _GNU_SOURCE
#endif
/* Gloas ABI vectors for both presets. The linked type descriptor supplies the state layout. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#if defined(__linux__)
#include <stdlib.h>
#include <sys/mman.h>
#endif

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

typedef CORE_ABI uint64_t (*cover_bid)(const void *, const void *, const void *, void *);
CORE_ABI uint64_t lantern_gloas_can_builder_cover_bid(const void *, const void *, const void *, void *);
extern const uint8_t lantern_gloas_types[];

struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
};
CORE_ABI void abi_call(struct abi_ctx *ctx);

struct obligation { uint64_t index, amount; };
struct bid_vector {
    const char *name;
    uint64_t index, bid;
    size_t builder_count, withdrawal_count, payment_count;
    uint64_t status, covered, balances[2];
    struct obligation withdrawals[3], payments[2];
};
#include "can_builder_cover_bid_vectors.h"

enum {
    DESC_NODES = 8, DESC_FIELDS = 24, DESC_ROOT = 40,
    NODE_LENGTH = 8, NODE_ELEMENT = 16, NODE_FIXED = 48, NODE_BYTES = 72,
    FIELD_MEM = 8, FIELD_FLAGS = 24, FIELD_BYTES = 32,
    BYTE_LIST = 4, BIT_LIST = 6, LIST = 8, CONTAINER = 9, VARIABLE = 1,
    BUILDER_BYTES = 96, BUILDER_BALANCE = 72,
    WITHDRAWAL_BYTES = 40, WITHDRAWAL_AMOUNT = 24, WITHDRAWAL_INDEX = 32,
    PAYMENT_BYTES = 56, PAYMENT_AMOUNT = 32, PAYMENT_INDEX = 40,
    GUARD = 64, ROOM = 16, MAX_STATE = 0x400000
};

_Alignas(8) static uint8_t state[MAX_STATE + 2 * GUARD], baseline[MAX_STATE + 2 * GUARD];

static void put_u64(uint8_t *bytes, uint64_t value) {
    for (size_t i = 0; i < 8; ++i) bytes[i] = (uint8_t)(value >> (8 * i));
}

static uint64_t get_u64(const uint8_t *bytes) {
    uint64_t value = 0;
    for (size_t i = 0; i < 8; ++i) value |= (uint64_t)bytes[i] << (8 * i);
    return value;
}

static const uint8_t *beacon_state_descriptor(void) {
    const uint8_t *types = lantern_gloas_types;
    for (size_t i = 0; i < get_u64(types); ++i) {
        const uint8_t *entry = types + 8 + 16 * i;
        const char *name = (const char *)(types - get_u64(entry + 8));
        if (!strcmp(name, "BeaconState")) return types - get_u64(entry);
    }
    return NULL;
}

static size_t init_container(uint8_t *value, size_t capacity, const uint8_t *desc,
                             size_t node_index, const struct bid_vector *vector, uint8_t fill) {
    const uint8_t *nodes = desc + get_u64(desc + DESC_NODES);
    const uint8_t *node = nodes + NODE_BYTES * node_index;
    const uint8_t *fields = desc + get_u64(desc + DESC_FIELDS);
    size_t fixed = get_u64(node + NODE_FIXED);
    if (get_u64(node) != CONTAINER || fixed > capacity) return 0;
    memset(value, 0, fixed);
    size_t used = fixed;
    for (size_t i = 0; i < get_u64(node + NODE_LENGTH); ++i) {
        const uint8_t *field = fields + FIELD_BYTES * (get_u64(node + NODE_ELEMENT) + i);
        if (!(get_u64(field + FIELD_FLAGS) & VARIABLE)) continue;
        size_t offset = get_u64(field + FIELD_MEM);
        size_t child = get_u64(field);
        size_t kind = get_u64(nodes + NODE_BYTES * child);
        size_t count = 0, bytes = 0;
        if (vector && offset == BUILDERS_HEADER) {
            if (kind != LIST) return 0;
            count = vector->builder_count;
            bytes = count * BUILDER_BYTES;
            if (bytes + ROOM > capacity - used) return 0;
            memset(value + used, 0, bytes);
            for (size_t j = 0; j < count; ++j)
                put_u64(value + used + j * BUILDER_BYTES + BUILDER_BALANCE, vector->balances[j]);
            memset(value + used + bytes, fill, ROOM);
            bytes += ROOM;
        } else if (vector && offset == WITHDRAWALS_HEADER) {
            if (kind != LIST) return 0;
            count = vector->withdrawal_count;
            bytes = count * WITHDRAWAL_BYTES;
            if (bytes + ROOM > capacity - used) return 0;
            memset(value + used, 0, bytes);
            for (size_t j = 0; j < count; ++j) {
                uint8_t *row = value + used + j * WITHDRAWAL_BYTES;
                put_u64(row + WITHDRAWAL_AMOUNT, vector->withdrawals[j].amount);
                put_u64(row + WITHDRAWAL_INDEX, vector->withdrawals[j].index);
            }
            memset(value + used + bytes, fill, ROOM);
            bytes += ROOM;
        } else if (kind == CONTAINER) {
            count = 1;
            bytes = init_container(value + used, capacity - used, desc, child, NULL, fill);
            if (!bytes) return 0;
        } else if (kind != BYTE_LIST && kind != BIT_LIST && kind != LIST) {
            return 0;
        }
        put_u64(value + offset, used);
        put_u64(value + offset + 8, count);
        used += bytes;
    }
    if (vector) {
        if (PAYMENTS_OFFSET + PAYMENTS_COUNT * PAYMENT_BYTES > fixed ||
            get_u64(value + BUILDERS_HEADER + 8) != vector->builder_count ||
            get_u64(value + WITHDRAWALS_HEADER + 8) != vector->withdrawal_count)
            return 0;
        for (size_t j = 0; j < vector->payment_count; ++j) {
            size_t slot = j == 0 ? 0 : PAYMENTS_COUNT - 1;
            uint8_t *row = value + PAYMENTS_OFFSET + slot * PAYMENT_BYTES;
            put_u64(row + PAYMENT_AMOUNT, vector->payments[j].amount);
            put_u64(row + PAYMENT_INDEX, vector->payments[j].index);
        }
    }
    put_u64(value, used);
    return used;
}

static int run_vector(cover_bid fn, const uint8_t *desc, const struct bid_vector *vector, uint8_t fill) {
    _Alignas(8) uint8_t index[8], bid[8], out[2 * GUARD + 8], expected[sizeof out];
    put_u64(index, vector->index);
    put_u64(bid, vector->bid);
    memset(out, fill, sizeof out);
    memset(expected, fill, sizeof expected);
    put_u64(expected + GUARD, vector->covered);
    memset(baseline, fill, GUARD);
    size_t state_size = init_container(baseline + GUARD, MAX_STATE, desc,
                                       get_u64(desc + DESC_ROOT), vector, fill);
    if (!state_size) return 0;
    memset(baseline + GUARD + state_size, fill, GUARD);
    memcpy(state, baseline, state_size + 2 * GUARD);
    struct abi_ctx ctx = {
        .fn = (uintptr_t)fn,
        .arg = {(uintptr_t)(state + GUARD), (uintptr_t)index, (uintptr_t)bid, (uintptr_t)(out + GUARD)},
        .paint = 512,
    };
    abi_call(&ctx);
    /* Include the outgoing argument space used by the ABI harness. */
#if defined(__x86_64__)
    const uint64_t stack_limit = 120 + 48;
#else
    const uint64_t stack_limit = 112 + 32;
#endif
    if (ctx.status != vector->status || ctx.fault || ctx.stack > stack_limit ||
        memcmp(out, expected, sizeof out) || memcmp(state, baseline, state_size + 2 * GUARD) ||
        get_u64(index) != vector->index || get_u64(bid) != vector->bid) {
        fprintf(stderr, "%s: status=%llu ABI faults=%llu stack=%llu output=%llu\n", vector->name,
                (unsigned long long)ctx.status, (unsigned long long)ctx.fault,
                (unsigned long long)ctx.stack, (unsigned long long)get_u64(out + GUARD));
        return 0;
    }
    return 1;
}

#if defined(__linux__)
/* The file contains only verified caller/callee bytes at their original relative addresses. */
static cover_bid map_checked_text(const char *path, const char *entry) {
    char *end;
    unsigned long offset = strtoul(entry, &end, 10);
    if (!*entry || *end) return NULL;
    FILE *image = fopen(path, "rb");
    if (!image) return NULL;
    if (fseek(image, 0, SEEK_END)) { fclose(image); return NULL; }
    long length = ftell(image);
    if (length <= 0 || offset >= (unsigned long)length || fseek(image, 0, SEEK_SET)) {
        fclose(image);
        return NULL;
    }
    size_t size = (size_t)length;
    void *address = NULL;
    int flags = MAP_PRIVATE | MAP_ANONYMOUS;
#if defined(__riscv)
    address = (void *)(uintptr_t)0x90000000;
    flags |= MAP_FIXED_NOREPLACE;
#endif
    uint8_t *text = mmap(address, size, PROT_READ | PROT_WRITE, flags, -1, 0);
    int ok = text != MAP_FAILED && fread(text, 1, size, image) == size;
    fclose(image);
    if (!ok || mprotect(text, size, PROT_READ | PROT_EXEC)) {
        if (text != MAP_FAILED) munmap(text, size);
        return NULL;
    }
    __builtin___clear_cache((char *)text, (char *)text + size);
    return (cover_bid)(uintptr_t)(text + offset);
}
#endif

int main(int argc, char **argv) {
    cover_bid fn = lantern_gloas_can_builder_cover_bid;
    if (argc != 1) {
#if defined(__linux__)
        if (argc != 3 || !(fn = map_checked_text(argv[1], argv[2]))) return 2;
#else
        (void)argv;
        return 2;
#endif
    }
    const uint8_t *desc = beacon_state_descriptor();
    if (!desc) return 1;
    for (size_t i = 0; i < sizeof vectors / sizeof vectors[0]; ++i)
        if (!run_vector(fn, desc, &vectors[i], 0xa5) || !run_vector(fn, desc, &vectors[i], 0x5a))
            return 1;
    printf("%zu Gloas cover-bid ABI calls passed\n", 2 * sizeof vectors / sizeof vectors[0]);
    return 0;
}
