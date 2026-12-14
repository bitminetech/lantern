/* Test-only direct ABI and Gloas block hash regression vectors. */
#ifdef LANTERN_TEST_MAPPED
#define _GNU_SOURCE
#include <sys/mman.h>
#endif
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef LANTERN_SHA_VARIANT
#include "sha_variant.h"
#endif

#if defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#define HASH_STACK 528
#define HARNESS_STACK 48
#elif defined(__aarch64__)
#define CORE_ABI
#define HASH_STACK 432
#define HARNESS_STACK 32
#else
#define CORE_ABI
#define HASH_STACK 496
#define HARNESS_STACK 32
#endif

typedef struct {
    uint64_t fn, arg[5], paint, status, fault, stack, scratch[4], arg5, more[6];
} abi_ctx;

struct message_case {
    size_t length;
    uint8_t separate[32], shared[32];
};

struct caller_case {
    size_t ssz_len, minimum_for_requests;
    uint8_t expected[32], ssz[1200];
};

#include "sha256_at_vectors.h"

CORE_ABI void abi_call(abi_ctx *);
typedef CORE_ABI uint64_t (*hash_fn)(const void *, const void *, void *, void *);
#ifdef LANTERN_TEST_MAPPED
static hash_fn hash;
#else
CORE_ABI uint64_t lantern_test_sha256_at(const void *, const void *, void *, void *);
static hash_fn hash = lantern_test_sha256_at;
CORE_ABI uint64_t lantern_test_compute_execution_block_hash(const void *, const void *, const void *, void *, void *);
CORE_ABI uint64_t ssz_deserialize_size(const void *, const void *, void *, void *);
CORE_ABI uint64_t ssz_deserialize(const void *, const void *, void *, void *);

#ifdef LANTERN_TEST_LX
#define TYPES lx_lantern_gloas_types
#define SSZ_SIZE lx_ssz_deserialize_size
#define SSZ_DECODE lx_ssz_deserialize
CORE_ABI uint64_t lx_ssz_deserialize_size(const void *, const void *, void *, void *);
CORE_ABI uint64_t lx_ssz_deserialize(const void *, const void *, void *, void *);
#else
#define TYPES lantern_gloas_types
#define SSZ_SIZE ssz_deserialize_size
#define SSZ_DECODE ssz_deserialize
#endif

extern const uint8_t TYPES[];

static uint64_t get(const uint8_t *p) {
    uint64_t n = 0;
    memcpy(&n, p, sizeof n);
    return n;
}
#endif

static void put(uint8_t *p, uint64_t n) { memcpy(p, &n, sizeof n); }

static void fail(const char *test, size_t value, uint64_t status, uint64_t fault) {
    fprintf(stderr, "%s case %zu: status %" PRIu64 ", ABI fault %" PRIu64 "\n",
            test, value, status, fault);
    exit(1);
}

static void direct(const struct message_case *row, size_t gap, unsigned arrangement, int fill) {
    _Alignas(16) uint8_t region[704], expected[sizeof region];
    _Alignas(8) uint64_t count[3] = {0x12345678, row->length, 0x87654321};
    uint8_t *header = region + 48;
    uint8_t *bytes = header + 24 + gap;
    uint8_t *digest = arrangement & 1 ? region + 8 : region + sizeof region - 40;
    const uint8_t *length = (const uint8_t *)&count[1];
    memset(region, fill, sizeof region);
    for (size_t i = 0; i < row->length; ++i)
        bytes[i] = (uint8_t)(3 + i * 29);
    if (arrangement & 2) {
        put(bytes, row->length);
        length = bytes;
    }
    memcpy(expected, region, sizeof region);
    put(expected + (header - region), 24 + gap + row->length);
    put(expected + (header - region) + 8, 24 + gap);
    put(expected + (header - region) + 16, row->length);
    memcpy(expected + (digest - region), arrangement & 2 ? row->shared : row->separate, 32);
    abi_ctx ctx = {
        .fn = (uintptr_t)hash, .paint = 1024,
        .arg = {(uintptr_t)bytes, (uintptr_t)length, (uintptr_t)header, (uintptr_t)digest},
    };
    abi_call(&ctx);
    if (ctx.status || ctx.fault || ctx.stack > HARNESS_STACK + HASH_STACK ||
        count[0] != 0x12345678 || count[1] != row->length || count[2] != 0x87654321 ||
        memcmp(region, expected, sizeof region))
        fail("direct digest or frame", row->length, ctx.status, ctx.fault);
}

static void overflow(uint64_t count, int extent_wrap) {
    _Alignas(16) uint8_t region[128], expected[sizeof region];
    uint8_t *header = region + 16;
    uintptr_t data = (uintptr_t)(region + 40);
    memset(region, 0xa5, sizeof region);
    memcpy(expected, region, sizeof region);
    if (extent_wrap) {
        data = UINTPTR_MAX - 7;
        count = (uintptr_t)header + 8;
        if (count >= UINT64_C(1) << 61)
            fail("test requires an ordinary low-half user address", 0, 0, 0);
    }
    abi_ctx ctx = {
        .fn = (uintptr_t)hash, .paint = 1024,
        .arg = {data, (uintptr_t)&count, (uintptr_t)header, (uintptr_t)(region + 64)},
    };
    abi_call(&ctx);
    if (ctx.status != 4 || ctx.fault || ctx.stack > HARNESS_STACK + 16 ||
        memcmp(region, expected, sizeof region))
        fail("overflow digest or frame", extent_wrap, ctx.status, ctx.fault);
}

#ifndef LANTERN_TEST_MAPPED
static uint8_t *decode(const char *name, const uint8_t *data, size_t length) {
    const uint8_t *type = NULL;
    for (size_t i = 0; i < get(TYPES); ++i) {
        const uint8_t *entry = TYPES + 8 + 16 * i;
        if (!strcmp(name, (const char *)(TYPES - get(entry + 8)))) {
            type = TYPES - get(entry);
            break;
        }
    }
    if (!type)
        fail("caller descriptor", length, 0, 0);
    const uint8_t *root = type + get(type + 8) + 72 * get(type + 40);
    uint64_t workspace = get(root + 64), size = 0;
    uint8_t *serialized = malloc(24 + length), *scratch = malloc(workspace);
    if (!serialized || !scratch)
        exit(2);
    put(serialized, 24 + length);
    put(serialized + 8, 24);
    put(serialized + 16, length);
    memcpy(serialized + 24, data, length);
    put(scratch, workspace);
    if (SSZ_SIZE(type, serialized, scratch, &size))
        fail("caller decode size", length, 0, 0);
    uint8_t *value = calloc(1, size);
    if (!value)
        exit(2);
    put(value, size);
    if (SSZ_DECODE(type, serialized, scratch, value))
        fail("caller decode", length, 0, 0);
    free(serialized);
    free(scratch);
    return value;
}

static void block_hash(const struct caller_case *row, uint8_t *payload, size_t capacity, int want) {
    _Alignas(8) uint8_t beacon[32] = {0};
    _Alignas(8) uint8_t digest[48];
    const uint64_t payload_size = get(payload);
    uint8_t *requests = decode("ExecutionRequests", row->ssz, row->ssz_len);
    const uint64_t requests_size = get(requests);
    uint8_t *scratch = malloc(capacity + 16), *payload_copy = malloc(payload_size);
    uint8_t *requests_copy = malloc(requests_size);
    if (!scratch || !payload_copy || !requests_copy)
        exit(2);
    memcpy(payload_copy, payload, payload_size);
    memcpy(requests_copy, requests, requests_size);
    memset(digest, 0xa5, sizeof digest);
    memset(scratch, 0x5a, capacity + 16);
    put(scratch, capacity);
    abi_ctx ctx = {
        .fn = (uintptr_t)lantern_test_compute_execution_block_hash, .paint = 4096,
        .arg = {(uintptr_t)payload, (uintptr_t)beacon, (uintptr_t)requests,
                (uintptr_t)scratch, (uintptr_t)(digest + 8)},
    };
    abi_call(&ctx);
    uint8_t unchanged[32];
    memset(unchanged, 0xa5, sizeof unchanged);
    const uint8_t *expected = want ? unchanged : row->expected;
    if (ctx.status != (uint64_t)want || ctx.fault ||
        memcmp(digest + 8, expected, sizeof unchanged) ||
        memcmp(payload_copy, payload, payload_size) || memcmp(requests_copy, requests, requests_size))
        fail("Gloas execution block hash", capacity, ctx.status, ctx.fault);
    for (size_t i = 0; i < 8; ++i)
        if (digest[i] != 0xa5 || digest[40+i] != 0xa5)
            fail("Gloas digest guard", capacity, ctx.status, ctx.fault);
    for (size_t i = 0; i < 16; ++i)
        if (scratch[capacity+i] != 0x5a)
            fail("Gloas scratch guard", capacity, ctx.status, ctx.fault);
    free(requests_copy);
    free(payload_copy);
    free(scratch);
    free(requests);
}

#else
/* Replay the two spans at their original relative addresses under the Linux/ISA ABI. */
static void load_spans(const char *path) {
    uint64_t sizes[4];
    FILE *f = fopen(path, "rb");
    if (!f || fread(sizes, sizeof *sizes, 4, f) != 4)
        fail("read mapped code header", 0, 0, 0);
    const uint64_t wrapper = sizes[0], sha = sizes[1], n = sizes[2], m = sizes[3];
    const uint64_t limit = UINT64_C(1) << 28;
    if (wrapper >= limit || sha >= limit || !n || n > limit - wrapper ||
        !m || m > limit - sha || (wrapper + n > sha && sha + m > wrapper))
        fail("mapped code bounds", 0, 0, 0);
    const size_t total = wrapper + n > sha + m ? wrapper + n : sha + m;
    uint8_t *span = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (span == MAP_FAILED || fread(span + wrapper, 1, n, f) != n ||
        fread(span + sha, 1, m, f) != m || fgetc(f) != EOF || fclose(f))
        fail("read mapped code spans", total, 0, 0);
    __builtin___clear_cache((char *)span, (char *)span + total);
    if (mprotect(span, total, PROT_READ | PROT_EXEC))
        fail("protect mapped code spans", total, 0, 0);
    hash = (hash_fn)(uintptr_t)(span + wrapper);
}
#endif

#ifdef LANTERN_TEST_MAPPED
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    load_spans(argv[1]);
    (void)callers;
#else
int main(void) {
#ifdef LANTERN_SHA_VARIANT
    if (!sha_variant_supported()) {
        puts("SKIP SHA-at accelerated vectors: this CPU lacks the SHA features");
        return 0;
    }
#endif
#endif
    for (size_t i = 0; i < sizeof messages / sizeof *messages; ++i)
        for (size_t gap = 0; gap <= 48; gap += 8)
            for (unsigned arrangement = 0; arrangement < 4; ++arrangement) {
                direct(&messages[i], gap, arrangement, 0xa5);
                direct(&messages[i], gap, arrangement, 0x36);
            }
    overflow(UINT64_C(1) << 61, 0);
    overflow((UINT64_C(1) << 61) + 1, 0);
    overflow(UINT64_MAX, 0);
    overflow(0, 1);
#ifndef LANTERN_TEST_MAPPED
    size_t count = sizeof callers / sizeof *callers;
    /* SSZ fixed part of Gloas ExecutionPayload, with all four byte parts empty. */
    uint8_t empty_payload[540] = {0};
    const uint32_t part = sizeof empty_payload;
    for (size_t i = 0; i < 4; ++i) {
        const size_t offsets[] = {436, 504, 508, 528};
        memcpy(empty_payload + offsets[i], &part, 4);
    }
    uint8_t *payload = decode("ExecutionPayload", empty_payload, sizeof empty_payload);
    for (size_t i = 0; i < count; ++i) {
        const struct caller_case *row = &callers[i];
        size_t capacity = row->minimum_for_requests > 1074 ? row->minimum_for_requests : 1074;
        block_hash(row, payload, capacity, 0);
        block_hash(row, payload, row->minimum_for_requests - 1, 1);
    }
    free(payload);
    printf("SHA-at: %zu direct calls, %zu Gloas caller cases\n",
           sizeof messages / sizeof *messages * 56 + 4, count * 2);
#else
    printf("SHA-at: %zu direct calls from mapped code spans\n",
           sizeof messages / sizeof *messages * 56 + 4);
#endif
    return 0;
}
