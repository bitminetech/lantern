/* Finality arithmetic in the actual linked gossip validators. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ABI __attribute__((sysv_abi))
#else
#define ABI
#endif

ABI uint64_t lantern_gloas_validate_execution_payload_envelope_gossip(
    void *, const void *, const void *, const void *, void *, uint64_t *);
ABI uint64_t lantern_fulu_validate_partial_data_column_sidecar_gossip(
    void *, const void *, const void *, const uint64_t *, const void *,
    const uint64_t *, const void *, const void *, const void *, void *, uint64_t *);
ABI uint64_t lantern_capella_validate_beacon_block_gossip(
    void *, const void *, const void *, const uint64_t *, const void *, const void *, void *, uint64_t *);
ABI uint64_t lantern_capella_validate_blinded_block_gossip(
    void *, const void *, const void *, const uint64_t *, const void *, const void *, void *, uint64_t *);

enum {
    OK = 0, OVERFLOW = 4, IGNORE = 44, REJECT = 45,
    STORE_EPOCH = 64, STORE_BLOCKS = 264, STORE_SLOT_DURATION = 296 + 120,
    STORE_MAX_BLOBS_ELECTRA = 296 + 208, STORE_CLOCK_DISPARITY = 296 + 344, BLOCK_NODE_SLOT = 64,
    SEEN_KEYS = 8, SEEN_BLOCKS = 40, SEEN_HEADERS = 56, SEEN_HEADER_BYTES = 72, SEEN_INDEX = 80, SEEN_ROOTS = 96,
    SEEN_HEADER_VALUE = 64, SEEN_ROOT_KIND = 0, SEEN_ROOT_INDEX = 16, SEEN_ROOT_ROOT = 24,
    SIGNED_MESSAGE = 8, ENVELOPE_PAYLOAD = 8, ENVELOPE_BUILDER = 40,
    ENVELOPE_BLOCK_ROOT = 48, PAYLOAD_SLOT = 592, BLOCK_SLOT = 8,
    PARTIAL_BITMAP = 8, PARTIAL_COLUMN = 24, PARTIAL_PROOFS = 40, PARTIAL_HEADER = 56,
    COLUMN_HEADER_COMMITMENTS = 8, COLUMN_HEADER_SIGNED = 24,
    STORE_NODE_OFFSET = 2304, SEEN_ENTRY_OFFSET = 128, MESSAGE_OFFSET = 128,
    PAYLOAD_OFFSET = 256, BITMAP_OFFSET = 128, CELLS_OFFSET = 256,
    PROOFS_OFFSET = 1024, HEADER_OFFSET = 128, COMMITMENT_OFFSET = 360, SEEN_INDEX_OFFSET = 2048, SEEN_INDEX_COUNT = 16, SCRATCH_SIZE = 2 * 1048576, STATE_SIZE = 4 * 1048576
};

_Alignas(16) static uint8_t store[4096], seen[4096], envelope[4096], partial[4096], block[4096];
_Alignas(16) static uint8_t state[STATE_SIZE], scratch[SCRATCH_SIZE];
static uint8_t group[40];
static const uint64_t builder = 17;

static void put(void *p, size_t off, uint64_t v) {
    memcpy((uint8_t *)p + off, &v, sizeof v);
}

static void part(void *p, size_t off, uint64_t base, uint64_t count) {
    put(p, off, base);
    put(p, off + sizeof base, count);
}

static void reset(uint64_t epoch) {
    memset(store, 0, sizeof store);
    memset(seen, 0, sizeof seen);
    put(store, 0, sizeof store);
    put(store, STORE_EPOCH, epoch);
    put(store, STORE_SLOT_DURATION, 12000);
    put(store, STORE_CLOCK_DISPARITY, 500);
    put(store, STORE_MAX_BLOBS_ELECTRA, 1);
    put(seen, 0, sizeof seen);
    part(seen, SEEN_INDEX, SEEN_INDEX_OFFSET, SEEN_INDEX_COUNT);
    put(state, 0, sizeof state);
    put(scratch, 0, sizeof scratch);
}

static int outcome(const char *label, uint64_t status, uint64_t result, uint64_t expected,
                   const uint8_t *old_store, const uint8_t *old_seen) {
    if (status == OK && result == expected &&
        memcmp(store, old_store, sizeof store) == 0 && memcmp(seen, old_seen, sizeof seen) == 0)
        return 1;
    fprintf(stderr, "%s: status=%" PRIu64 " result=%" PRIu64 " expected=%" PRIu64
            " store=%d seen=%d\n", label, status, result, expected,
            memcmp(store, old_store, sizeof store), memcmp(seen, old_seen, sizeof seen));
    return 0;
}

enum envelope_block { KNOWN, UNKNOWN, UNVALIDATED, ALREADY_SEEN };

static int envelope_case(const char *label, uint64_t epoch, uint64_t slot,
                         enum envelope_block block_status, uint64_t expected) {
    reset(epoch);
    uint8_t *message = envelope + MESSAGE_OFFSET;
    uint8_t *payload = envelope + PAYLOAD_OFFSET;
    put(envelope, 0, sizeof envelope);
    part(envelope, SIGNED_MESSAGE, MESSAGE_OFFSET, 1);
    put(message, 0, sizeof envelope - MESSAGE_OFFSET);
    part(message, ENVELOPE_PAYLOAD, PAYLOAD_OFFSET - MESSAGE_OFFSET, 1);
    put(message, ENVELOPE_BUILDER, builder);
    memset(message + ENVELOPE_BLOCK_ROOT, 0x49, 32);
    put(payload, 0, sizeof envelope - PAYLOAD_OFFSET);
    put(payload, PAYLOAD_SLOT, slot);
    if (block_status == KNOWN || block_status == ALREADY_SEEN) {
        part(store, STORE_BLOCKS, STORE_NODE_OFFSET, 1);
        memcpy(store + STORE_NODE_OFFSET, message + ENVELOPE_BLOCK_ROOT, 32);
        /* A payload that reaches the check after finality fails slot matching. */
        put(store + STORE_NODE_OFFSET, BLOCK_NODE_SLOT, slot ^ 1);
    }
    if (block_status == UNVALIDATED) {
        part(seen, SEEN_BLOCKS, SEEN_ENTRY_OFFSET, 1);
        memcpy(seen + SEEN_ENTRY_OFFSET, message + ENVELOPE_BLOCK_ROOT, 32);
    }
    if (block_status == ALREADY_SEEN) {
        part(seen, SEEN_ROOTS, SEEN_ENTRY_OFFSET, 1);
        put(seen + SEEN_ENTRY_OFFSET, SEEN_ROOT_KIND, 2);
        put(seen + SEEN_ENTRY_OFFSET, SEEN_ROOT_INDEX, builder);
        memcpy(seen + SEEN_ENTRY_OFFSET + SEEN_ROOT_ROOT, message + ENVELOPE_BLOCK_ROOT, 32);
    }
    uint8_t old_store[sizeof store], old_seen[sizeof seen];
    memcpy(old_store, store, sizeof store);
    memcpy(old_seen, seen, sizeof seen);
    uint64_t result = UINT64_MAX;
    uint64_t status = lantern_gloas_validate_execution_payload_envelope_gossip(
        seen, store, envelope, state, scratch, &result);
    return outcome(label, status, result, expected, old_store, old_seen);
}

static int partial_case(const char *label, uint64_t epoch, uint64_t slot,
                        uint64_t now, int known_header, uint64_t expected) {
    reset(epoch);
    memset(group, 0x29, 32);
    memset(partial, 0, sizeof partial);
    put(partial, 0, sizeof partial);
    part(partial, PARTIAL_BITMAP, BITMAP_OFFSET, 1);
    put(partial, BITMAP_OFFSET, 1);
    part(partial, PARTIAL_COLUMN, CELLS_OFFSET, 1);
    part(partial, PARTIAL_PROOFS, PROOFS_OFFSET, 1);
    if (known_header) {
        part(seen, SEEN_HEADERS, SEEN_ENTRY_OFFSET, 1);
        put(seen, SEEN_HEADER_BYTES, sizeof seen - SEEN_ENTRY_OFFSET);
        memcpy(seen + SEEN_ENTRY_OFFSET, group, 32);
        uint8_t *header = seen + SEEN_ENTRY_OFFSET + SEEN_HEADER_VALUE;
        put(header, 0, 512);
        put(header, COLUMN_HEADER_SIGNED, slot);
    }
    uint8_t old_store[sizeof store], old_seen[sizeof seen];
    memcpy(old_store, store, sizeof store);
    memcpy(old_seen, seen, sizeof seen);
    uint64_t result = UINT64_MAX, column = 0;
    uint64_t status = lantern_fulu_validate_partial_data_column_sidecar_gossip(
        seen, store, partial, &now, group, &column, state, state, NULL, scratch, &result);
    return outcome(label, status, result, expected, old_store, old_seen);
}

static int fresh_header_case(uint64_t epoch, int mismatched_group, uint64_t expected) {
    /* SSZ root of a BeaconBlockHeader with all five fields zero. */
    static const uint8_t header_root[] = {
        0xc7, 0x80, 0x09, 0xfd, 0xf0, 0x7f, 0xc5, 0x6a,
        0x11, 0xf1, 0x22, 0x37, 0x06, 0x58, 0xa3, 0x53,
        0xaa, 0xa5, 0x42, 0xed, 0x63, 0xe4, 0x4c, 0x4b,
        0xc1, 0x5f, 0xf4, 0xcd, 0x10, 0x5a, 0xb3, 0x3c
    };
    reset(epoch);
    memset(partial, 0, sizeof partial);
    put(partial, 0, sizeof partial);
    part(partial, PARTIAL_HEADER, HEADER_OFFSET, 1);
    uint8_t *header = partial + HEADER_OFFSET;
    put(header, 0, COMMITMENT_OFFSET + 48);
    part(header, COLUMN_HEADER_COMMITMENTS, COMMITMENT_OFFSET, 1);
    memcpy(group, header_root, sizeof header_root);
    if (mismatched_group)
        group[0] ^= 1;
    uint8_t old_store[sizeof store], old_seen[sizeof seen];
    memcpy(old_store, store, sizeof store);
    memcpy(old_seen, seen, sizeof seen);
    uint64_t result = UINT64_MAX, column = 0, now = 0;
    uint64_t status = lantern_fulu_validate_partial_data_column_sidecar_gossip(
        seen, store, partial, &now, group, &column, state, state, NULL, scratch, &result);
    return outcome(mismatched_group ? "mismatched group before header overflow" :
                                     "overflow before recording a new header",
                   status, result, expected, old_store, old_seen);
}

static int block_case(int blinded, uint64_t epoch, uint64_t slot, uint64_t now,
                      int already_seen, uint64_t expected) {
    reset(epoch);
    put(block, 0, sizeof block);
    part(block, SIGNED_MESSAGE, MESSAGE_OFFSET, 1);
    put(block + MESSAGE_OFFSET, 0, sizeof block - MESSAGE_OFFSET);
    put(block + MESSAGE_OFFSET, BLOCK_SLOT, slot);
    if (already_seen) {
        const uint64_t multiplier = UINT64_C(0xffffffff9e3779b1);
        uint64_t hash = multiplier * multiplier * multiplier + slot;
        size_t bucket = (hash ^ (hash >> 29)) & (SEEN_INDEX_COUNT - 1);
        const uint32_t index = 1;
        part(seen, SEEN_KEYS, SEEN_ENTRY_OFFSET, 1);
        put(seen, SEEN_ENTRY_OFFSET, 1);
        put(seen, SEEN_ENTRY_OFFSET + 8, slot);
        memcpy(seen + SEEN_INDEX_OFFSET + bucket * sizeof index, &index, sizeof index);
    }
    uint8_t old_store[sizeof store], old_seen[sizeof seen];
    memcpy(old_store, store, sizeof store);
    memcpy(old_seen, seen, sizeof seen);
    uint64_t result = UINT64_MAX;
    uint64_t status = (blinded ? lantern_capella_validate_blinded_block_gossip :
                                 lantern_capella_validate_beacon_block_gossip)(
        seen, store, block, &now, state, state, scratch, &result);
    return outcome(blinded ? "blinded block" : "beacon block", status, result, expected,
                   old_store, old_seen);
}

int main(void) {
    const uint64_t slots_per_epoch = FINALITY_MAINNET ? 32 : 8;
    const uint64_t highest = UINT64_MAX / slots_per_epoch;
    const uint64_t last_slot = highest * slots_per_epoch;
    const uint64_t overflow = highest + 1;
    int pass = envelope_case("highest valid epoch, preceding payload slot", highest, last_slot - 1, KNOWN, IGNORE)
        & envelope_case("highest valid epoch, equal payload slot", highest, last_slot, KNOWN, REJECT)
        & envelope_case("first overflow, max wire slot", overflow, UINT64_MAX, KNOWN, OVERFLOW)
        & envelope_case("max epoch, max wire slot", UINT64_MAX, UINT64_MAX, KNOWN, OVERFLOW)
        & envelope_case("unknown block before overflow", overflow, UINT64_MAX, UNKNOWN, IGNORE)
        & envelope_case("unvalidated block before overflow", overflow, UINT64_MAX, UNVALIDATED, REJECT)
        & envelope_case("seen envelope before overflow", overflow, UINT64_MAX, ALREADY_SEEN, IGNORE)
        & partial_case("cells with a previously validated header", overflow, 0, 0, 1, OVERFLOW)
        & partial_case("cells with a future header", overflow, 1, 0, 1, IGNORE)
        & partial_case("cells without a validated header", overflow, 0, 0, 0, IGNORE)
        & partial_case("cells with equal finalized slot", 0, 0, 0, 1, IGNORE)
        & fresh_header_case(overflow, 0, OVERFLOW)
        & fresh_header_case(overflow, 1, REJECT);
    for (int blinded = 0; blinded <= 1; ++blinded) {
        pass &= block_case(blinded, overflow, 0, 0, 0, OVERFLOW);
        pass &= block_case(blinded, overflow, 1, 0, 0, IGNORE);
        pass &= block_case(blinded, 0, 0, 0, 0, IGNORE);
        pass &= block_case(blinded, overflow, 0, 0, 1, IGNORE);
    }
    if (pass) puts("21 signed block, blinded block, partial sidecar and envelope checks passed");
    return !pass;
}
