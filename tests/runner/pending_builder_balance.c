#if defined(__linux__)
#define _GNU_SOURCE
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__linux__)
#include <sys/mman.h>
#endif

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif
#if defined(PENDING_LX)
#define PENDING_SYMBOL lx_lantern_gloas_get_pending_balance_to_withdraw_for_builder
#define TYPES_SYMBOL lx_lantern_gloas_types
#else
#define PENDING_SYMBOL lantern_gloas_get_pending_balance_to_withdraw_for_builder
#define TYPES_SYMBOL lantern_gloas_types
#endif

typedef CORE_ABI uint64_t (*pending_fn)(const void *, const void *, void *);
CORE_ABI uint64_t PENDING_SYMBOL(const void *, const void *, void *);
extern const uint8_t TYPES_SYMBOL[];

struct abi_ctx {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
};
CORE_ABI void abi_call(struct abi_ctx *ctx);

struct withdrawal { uint64_t index, amount; };
struct payment { unsigned slot; uint64_t index, amount; };
struct pending_vector {
    const char *name;
    uint64_t query, status, expected;
    int alias_index;
    size_t withdrawals;
    struct withdrawal withdrawal[5];
    size_t payments;
    struct payment payment[4];
};

#include "pending_builder_balance_vectors.h"

enum {
    DESC_NODES = 8, DESC_FIELDS = 24, DESC_ROOT = 40,
    NODE_LENGTH = 8, NODE_ELEMENT = 16, NODE_FIXED = 48, NODE_BYTES = 72,
    FIELD_MEM = 8, FIELD_FLAGS = 24, FIELD_BYTES = 32,
    BYTE_LIST = 4, BIT_LIST = 6, LIST = 8, CONTAINER = 9, VARIABLE = 1,
    WITHDRAWAL_BYTES = 40, WITHDRAWAL_AMOUNT = 24, WITHDRAWAL_INDEX = 32,
    PAYMENT_BYTES = 56, PAYMENT_AMOUNT = 32, PAYMENT_INDEX = 40,
    GUARD = 64, PADDING = 24, EXTRA_CAPACITY = 64, MAX_EXTENT = 0x400000
};

#if PENDING_MAINNET
enum { STATE_FIXED = 0x2fd740, WITHDRAWALS_OFFSET = 0x29d710, PAYMENTS_OFFSET = 0x29c910, PAYMENTS_COUNT = 64 };
#else
enum { STATE_FIXED = 0x3948, WITHDRAWALS_OFFSET = 0x2d18, PAYMENTS_OFFSET = 0x2998, PAYMENTS_COUNT = 16 };
#endif

_Alignas(8) static uint8_t baseline[MAX_EXTENT + 2 * GUARD];
#if !defined(__linux__)
_Alignas(8) static uint8_t state_storage[sizeof baseline];
#endif

static void put_word(uint8_t *dst, uint64_t word) {
    for (size_t i = 0; i < 8; ++i) dst[i] = (uint8_t)(word >> (8 * i));
}

static uint64_t get_word(const uint8_t *src) {
    uint64_t word = 0;
    for (size_t i = 0; i < 8; ++i) word |= (uint64_t)src[i] << (8 * i);
    return word;
}

static const uint8_t *beacon_state_descriptor(void) {
    const uint8_t *types = TYPES_SYMBOL;
    for (size_t i = 0; i < get_word(types); ++i) {
        const uint8_t *record = types + 8 + 16 * i;
        if (!strcmp((const char *)(types - get_word(record + 8)), "BeaconState"))
            return types - get_word(record);
    }
    return NULL;
}

/* Construct portable in-memory containers with ordered PartRefs, including the nested bid. */
static size_t init_container(uint8_t *value, size_t capacity, const uint8_t *desc,
                             size_t node_index, const struct pending_vector *vector, uint8_t fill) {
    const uint8_t *nodes = desc + get_word(desc + DESC_NODES);
    const uint8_t *node = nodes + NODE_BYTES * node_index;
    const uint8_t *fields = desc + get_word(desc + DESC_FIELDS);
    size_t used = get_word(node + NODE_FIXED);
    if (get_word(node) != CONTAINER || used > capacity || (vector && used != STATE_FIXED)) return 0;
    memset(value, 0, used);
    for (size_t i = 0; i < get_word(node + NODE_LENGTH); ++i) {
        const uint8_t *field = fields + FIELD_BYTES * (get_word(node + NODE_ELEMENT) + i);
        if (!(get_word(field + FIELD_FLAGS) & VARIABLE)) continue;
        size_t offset = get_word(field + FIELD_MEM);
        size_t child = get_word(field);
        size_t kind = get_word(nodes + NODE_BYTES * child);
        size_t count = 0, bytes = 0;
        if (vector && offset == WITHDRAWALS_OFFSET) {
            if (kind != LIST) return 0;
            count = vector->withdrawals;
            bytes = count * WITHDRAWAL_BYTES;
            if (bytes + PADDING > capacity - used) return 0;
            memset(value + used, 0, bytes);
            for (size_t j = 0; j < count; ++j) {
                uint8_t *row = value + used + j * WITHDRAWAL_BYTES;
                put_word(row + WITHDRAWAL_INDEX, vector->withdrawal[j].index);
                put_word(row + WITHDRAWAL_AMOUNT, vector->withdrawal[j].amount);
            }
            memset(value + used + bytes, fill, PADDING);
            bytes += PADDING;
        } else if (kind == CONTAINER) {
            count = 1;
            bytes = init_container(value + used, capacity - used, desc, child, NULL, fill);
            if (!bytes) return 0;
        } else if (kind != BYTE_LIST && kind != BIT_LIST && kind != LIST) {
            return 0;
        }
        put_word(value + offset, used);
        put_word(value + offset + 8, count);
        used += bytes;
    }
    if (vector) {
        if (PAYMENTS_OFFSET + PAYMENTS_COUNT * PAYMENT_BYTES > STATE_FIXED ||
            get_word(value + WITHDRAWALS_OFFSET + 8) != vector->withdrawals) return 0;
        for (size_t j = 0; j < vector->payments; ++j) {
            unsigned slot = vector->payment[j].slot;
            if (slot == 255) slot = PAYMENTS_COUNT - 1;
            if (slot == 254) slot = PAYMENTS_COUNT / 2;
            if (slot >= PAYMENTS_COUNT) return 0;
            uint8_t *row = value + PAYMENTS_OFFSET + slot * PAYMENT_BYTES;
            put_word(row + PAYMENT_INDEX, vector->payment[j].index);
            put_word(row + PAYMENT_AMOUNT, vector->payment[j].amount);
        }
    }
    put_word(value, used);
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

static int run_vector(pending_fn fn, const uint8_t *desc, uint8_t *state,
                      const struct pending_vector *v, uint8_t fill) {
    _Alignas(8) uint8_t index[3 * 8], original_index[sizeof index], out[2 * GUARD + 8], expected[sizeof out];
    memset(index, fill, sizeof index);
    memset(out, fill, sizeof out);
    memset(expected, fill, sizeof expected);
    put_word(index + 8, v->query);
    memcpy(original_index, index, sizeof index);
    if (!v->status) put_word(expected + GUARD, v->expected);
    memset(baseline, fill, GUARD);
    size_t used = init_container(baseline + GUARD, MAX_EXTENT - EXTRA_CAPACITY, desc,
                                 get_word(desc + DESC_ROOT), v, fill);
    if (!used) return 0;
    size_t span = used + EXTRA_CAPACITY + 2 * GUARD;
    memset(baseline + GUARD + used, fill, EXTRA_CAPACITY + GUARD);
    memcpy(state, baseline, span);
    const uint8_t *input = state + GUARD;
    const uint8_t *builder = index + 8;
    if (v->alias_index) {
        if (!v->withdrawals) return 0;
        builder = input + get_word(input + WITHDRAWALS_OFFSET) + WITHDRAWAL_INDEX;
        if (get_word(builder) != v->query) return 0;
    }
#if defined(__linux__)
    if (mprotect(state, sizeof baseline, PROT_READ)) return 0;
#endif
    struct abi_ctx ctx = {
        .fn = (uintptr_t)fn,
        .arg = {(uintptr_t)input, (uintptr_t)builder, (uintptr_t)(out + GUARD)},
        .paint = 512,
    };
    int controls = check_controls(&ctx, fill == 0xa5);
#if defined(__linux__)
    if (mprotect(state, sizeof baseline, PROT_READ | PROT_WRITE)) return 0;
#endif
#if defined(__x86_64__)
    const uint64_t stack_limit = 48 + 8;
#else
    const uint64_t stack_limit = 32;
#endif
    if (!controls || ctx.fault || ctx.status != v->status || ctx.stack > stack_limit ||
        memcmp(out, expected, sizeof out) || memcmp(state, baseline, span) || memcmp(index, original_index, sizeof index)) {
        fprintf(stderr, "%s: status=%llu output=%llu ABI faults=%#llx stack=%llu controls=%d\n",
                v->name, (unsigned long long)ctx.status, (unsigned long long)get_word(out + GUARD),
                (unsigned long long)ctx.fault, (unsigned long long)ctx.stack, controls);
        return 0;
    }
    return 1;
}

#if defined(__linux__)
static pending_fn map_text(const char *path) {
    FILE *file = fopen(path, "rb");
    if (!file) return NULL;
    uint8_t bytes[256];
    size_t length = fread(bytes, 1, sizeof bytes, file);
    int complete = feof(file) && !ferror(file);
    fclose(file);
    if (!complete || !length) return NULL;
    void *where = NULL;
    int flags = MAP_PRIVATE | MAP_ANONYMOUS;
#if defined(__riscv)
    where = (void *)(uintptr_t)0x80010000;
    flags |= MAP_FIXED_NOREPLACE;
#endif
    uint8_t *code = mmap(where, length, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (code == MAP_FAILED) return NULL;
    memcpy(code, bytes, length);
    if (mprotect(code, length, PROT_READ | PROT_EXEC)) {
        munmap(code, length);
        return NULL;
    }
    __builtin___clear_cache((char *)code, (char *)code + length);
    printf("mapped RX entry=%p ", (void *)code);
    return (pending_fn)(uintptr_t)code;
}
#endif

int main(int argc, char **argv) {
    pending_fn fn = PENDING_SYMBOL;
#if defined(__linux__)
    if (argc != 1 && (argc != 2 || !(fn = map_text(argv[1])))) return 2;
    uint8_t *state = mmap(NULL, sizeof baseline, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (state == MAP_FAILED) return 2;
#else
    (void)argv;
    if (argc != 1) return 2;
    uint8_t *state = state_storage;
#endif
    const uint8_t *desc = beacon_state_descriptor();
    if (!desc) return 1;
    for (size_t i = 0; i < sizeof vectors / sizeof vectors[0]; ++i) {
        if (!run_vector(fn, desc, state, &vectors[i], 0xa5) ||
            !run_vector(fn, desc, state, &vectors[i], 0x5a)) return 1;
    }
    printf("%zu Gloas pending builder balance ABI calls passed\n", 2 * sizeof vectors / sizeof vectors[0]);
    return 0;
}
