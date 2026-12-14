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

typedef CORE_ABI uint64_t (*builder_bid_limit)(const void *, const void *, void *);
#ifdef BID_LIMIT_LX
#define lantern_gloas_types lx_lantern_gloas_types
#define lantern_gloas_validate_execution_payload_bid_gossip lx_lantern_gloas_validate_execution_payload_bid_gossip
#endif
extern const uint8_t lantern_gloas_types[];
CORE_ABI uint64_t lantern_gloas_validate_execution_payload_bid_gossip(
    void *, const void *, const void *, const void *, const void *, const void *,
    const void *, const void *, void *, void *);

struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
};
CORE_ABI void abi_call(struct abi_ctx *ctx);

struct obligation { uint64_t index, amount; };
struct bid_vector {
    const char *name;
    uint64_t index;
    size_t builder_count, withdrawal_count, payment_count;
    uint64_t status, limit, balances[2];
    struct obligation withdrawals[3], payments[2];
};
#include "get_builder_bid_limit_vectors.h"
#include "get_builder_bid_limit_entry.h"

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

static uint32_t get_u32(const uint8_t *bytes) {
    return (uint32_t)bytes[0] | ((uint32_t)bytes[1] << 8) |
           ((uint32_t)bytes[2] << 16) | ((uint32_t)bytes[3] << 24);
}

static int64_t sign_extend(uint32_t value, unsigned bits) {
    uint32_t sign = UINT32_C(1) << (bits - 1);
    return (int64_t)(value ^ sign) - sign;
}

/* The header identifies a unique transfer in the shipped Gloas archive member.
   Resolve its immediate in this actual linked executable. */
static builder_bid_limit native_entry(void) {
    uintptr_t base = (uintptr_t)lantern_gloas_validate_execution_payload_bid_gossip + BID_LIMIT_CALL_OFFSET;
    const uint8_t *site = (const uint8_t *)base;
#if defined(__x86_64__)
    if (site[0] != 0xe8) return NULL;
    int64_t delta = 5 + sign_extend(get_u32(site + 1), 32);
#elif defined(__aarch64__)
    uint32_t word = get_u32(site);
    if ((word >> 26) != 0x25) return NULL;
    int64_t delta = 4 * sign_extend(word & UINT32_C(0x3ffffff), 26);
#elif defined(__riscv)
    uint32_t upper = get_u32(site), lower = get_u32(site + 4);
    if ((upper & 0xfff) != 0x097 || (lower & 0xfffff) != 0x080e7) return NULL;
    int64_t delta = sign_extend(upper & UINT32_C(0xfffff000), 32) + sign_extend(lower >> 20, 12);
    if (delta % 2) return NULL;
#endif
    return (builder_bid_limit)(base + (uintptr_t)delta);
}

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

static int check_controls(struct abi_ctx *ctx, unsigned variant) {
#if defined(__x86_64__)
    uint32_t mxcsr, before_mxcsr, after_mxcsr;
    uint16_t x87, before_x87, after_x87;
    __asm__ volatile ("stmxcsr %0; fnstcw %1" : "=m"(mxcsr), "=m"(x87));
    before_mxcsr = (mxcsr & ~UINT32_C(0x6000)) | (variant ? 0x4000 : 0x2000);
    before_x87 = (uint16_t)((x87 & ~0x0c00) | (variant ? 0x0800 : 0x0400));
    __asm__ volatile ("ldmxcsr %0; fldcw %1" :: "m"(before_mxcsr), "m"(before_x87) : "memory");
    abi_call(ctx);
    __asm__ volatile ("stmxcsr %0; fnstcw %1" : "=m"(after_mxcsr), "=m"(after_x87));
    __asm__ volatile ("ldmxcsr %0; fldcw %1" :: "m"(mxcsr), "m"(x87) : "memory");
    return after_mxcsr == before_mxcsr && after_x87 == before_x87;
#elif defined(__aarch64__)
    uint64_t fpcr, before_fpcr, after_fpcr, fpsr, before_fpsr, after_fpsr;
    __asm__ volatile ("mrs %0, fpcr\n\tmrs %1, fpsr" : "=r"(fpcr), "=r"(fpsr));
    before_fpcr = (fpcr & ~UINT64_C(0xc00000)) | (variant ? 0x800000 : 0x400000);
    before_fpsr = variant ? 0x19 : 0x12;
    __asm__ volatile ("msr fpcr, %0\n\tmsr fpsr, %1" :: "r"(before_fpcr), "r"(before_fpsr) : "memory");
    abi_call(ctx);
    __asm__ volatile ("mrs %0, fpcr\n\tmrs %1, fpsr" : "=r"(after_fpcr), "=r"(after_fpsr));
    __asm__ volatile ("msr fpcr, %0\n\tmsr fpsr, %1" :: "r"(fpcr), "r"(fpsr) : "memory");
    return after_fpcr == before_fpcr && after_fpsr == before_fpsr;
#elif defined(__riscv)
    unsigned long fcsr, before = variant ? 0x59 : 0x32, after;
    __asm__ volatile ("csrrw %0, fcsr, %1" : "=r"(fcsr) : "r"(before) : "memory");
    abi_call(ctx);
    __asm__ volatile ("csrrw %0, fcsr, %1" : "=r"(after) : "r"(fcsr) : "memory");
    return after == before;
#endif
}


static int run_vector(builder_bid_limit fn, const uint8_t *desc, const struct bid_vector *vector,
                      uint8_t fill, int aliases_state) {
    _Alignas(8) uint8_t index[2 * GUARD + 8], out[2 * GUARD + 8], expected[sizeof out];
    uint8_t saved_index[sizeof index];
    memset(index, fill, sizeof index);
    put_u64(index + GUARD, vector->index);
    memcpy(saved_index, index, sizeof index);
    memset(out, fill, sizeof out);
    memset(expected, fill, sizeof expected);
    if (vector->status == 0) put_u64(expected + GUARD, vector->limit);
    memset(baseline, fill, GUARD);
    size_t state_size = init_container(baseline + GUARD, MAX_STATE, desc,
                                       get_u64(desc + DESC_ROOT), vector, fill);
    if (!state_size || state_size + ROOM > MAX_STATE) return 0;
    /* Trailing readable capacity is independent of the stored logical size. */
    size_t span = state_size + ROOM + 2 * GUARD;
    memset(baseline + GUARD + state_size, fill, ROOM);
    if (aliases_state) put_u64(baseline + GUARD + state_size, vector->index);
    memset(baseline + GUARD + state_size + ROOM, fill, GUARD);
    uint8_t *input = state;
#if defined(__linux__)
    input = mmap(NULL, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (input == MAP_FAILED) return 0;
#endif
    memcpy(input, baseline, span);
#if defined(__linux__)
    if (mprotect(input, span, PROT_READ)) { munmap(input, span); return 0; }
#endif
    const uint8_t *index_word = aliases_state ? input + GUARD + state_size : index + GUARD;
    struct abi_ctx ctx = {
        .fn = (uintptr_t)fn,
        .arg = {(uintptr_t)(input + GUARD), (uintptr_t)index_word, (uintptr_t)(out + GUARD)},
        .paint = 512,
    };
    int controls_ok = check_controls(&ctx, aliases_state);
    /* Include the outgoing argument space used by the ABI harness. */
#if defined(__x86_64__)
    const uint64_t stack_limit = 56 + 48;
#else
    const uint64_t stack_limit = 48 + 32;
#endif
    int state_changed = memcmp(input, baseline, span) != 0;
#if defined(__linux__)
    munmap(input, span);
#endif
    if (ctx.status != vector->status || ctx.fault || ctx.stack > stack_limit || !controls_ok || state_changed ||
        memcmp(out, expected, sizeof out) || memcmp(index, saved_index, sizeof index)) {
        fprintf(stderr, "%s: status=%llu ABI faults=%llu stack=%llu output=%llu\n", vector->name,
                (unsigned long long)ctx.status, (unsigned long long)ctx.fault,
                (unsigned long long)ctx.stack, (unsigned long long)get_u64(out + GUARD));
        return 0;
    }
    return 1;
}

#if defined(__linux__)
/* The image keeps the original linked helper-to-callee displacement. */
static builder_bid_limit map_checked_text(const char *path, const char *entry) {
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
    return (builder_bid_limit)(uintptr_t)(text + offset);
}
#endif

int main(int argc, char **argv) {
    builder_bid_limit fn = native_entry();
    if (argc != 1) {
#if defined(__linux__)
        if (argc != 3 || !(fn = map_checked_text(argv[1], argv[2]))) return 2;
#else
        (void)argv;
        return 2;
#endif
    }
    const uint8_t *desc = beacon_state_descriptor();
    if (!fn || !desc) return 1;
    size_t fixed = get_u64(desc + get_u64(desc + DESC_NODES) +
                           NODE_BYTES * get_u64(desc + DESC_ROOT) + NODE_FIXED);
    if (fixed != FIXED_STATE_BYTES) return 1;
    for (size_t i = 0; i < sizeof vectors / sizeof vectors[0]; ++i)
        if (!run_vector(fn, desc, &vectors[i], 0xa5, 0) || !run_vector(fn, desc, &vectors[i], 0x5a, 1))
            return 1;
    printf("%zu Gloas builder bid-limit ABI calls passed\n", 2 * sizeof vectors / sizeof vectors[0]);
    return 0;
}
