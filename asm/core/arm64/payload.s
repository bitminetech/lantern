/*
 * The execution payload, ARM64. Requirements: docs/reference/block-processing.md.
 */

.if FORK >= FORK_FULU
SPEC_LEAF get_blob_parameters
    ldr     x3, [x0]                        /* epoch */
    ldr     x4, [x1, #CONFIG_BLOB_SCHEDULE_COUNT]
    add     x5, x1, #CONFIG_BLOB_SCHEDULE
1:  cbz     x4, 2f                          /* the schedule, from its latest epoch down */
    sub     x4, x4, #1
    add     x6, x5, x4, lsl #4
    ldr     x7, [x6]
    cmp     x3, x7
    b.lo    1b
    ldr     x8, [x6, #8]
    stp     x7, x8, [x2]
    RETURN_OK
2:  ldr     x7, [x1, #CONFIG_ELECTRA_FORK_EPOCH]
    ldr     x8, [x1, #CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA]
    stp     x7, x8, [x2]
    RETURN_OK
SPEC_END get_blob_parameters
.endif

.if FORK >= FORK_DENEB
SPEC_FUNCTION kzg_commitment_to_versioned_hash
    FRAME 16
    str     x1, [sp, #16]
    mov     x2, x1
    mov     x1, #48
    str     x1, [sp, #24]
    add     x1, sp, #24
    bl      lantern_sha256_short
    ldr     x1, [sp, #16]
    mov     w9, #VERSIONED_HASH_VERSION_KZG
    strb    w9, [x1]
    mov     x0, #LANTERN_OK
    UNFRAME 16
SPEC_END kzg_commitment_to_versioned_hash
.endif

SPEC_LEAF compute_time_at_slot
    ldr     x4, [x0]                        /* genesis_time */
    ldr     x5, [x1]                        /* slot */
    mov     x6, #1000
    mov     x7, #-1                         /* seconds_to_milliseconds saturates at UINT64_MAX */
    umulh   x8, x4, x6
    mul     x9, x4, x6
    cmp     x8, #0
    csel    x9, x9, x7, eq
    ldr     x7, [x2, #CONFIG_SLOT_DURATION_MS]
    umulh   x8, x5, x7                      /* genesis_time_ms + slot * SLOT_DURATION_MS */
    cbnz    x8, 1f
    mul     x8, x5, x7
    adds    x9, x9, x8
    b.cs    1f
    udiv    x9, x9, x6                      /* milliseconds_to_seconds */
    str     x9, [x3]
    RETURN_OK
1:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END compute_time_at_slot

.if FORK >= FORK_BELLATRIX
/* dst = the bytes of the transactions part of payload p: up to the withdrawals part from capella on, else to the end of the value. Uses tmp, x16. */
.macro TX_BYTES dst, p, tmp
.if FORK >= FORK_CAPELLA
    LDQ     \dst, \p, ExecutionPayload_withdrawals
.else
    ldr     \dst, [\p]
.endif
    LDQ     \tmp, \p, ExecutionPayload_transactions
    sub     \dst, \dst, \tmp
.endm
.if FORK >= FORK_CAPELLA
.set PAYLOAD_WLIST_BYTES, WLIST_BYTES
.else
.set PAYLOAD_WLIST_BYTES, 0
.endif
.endif

.if FORK == FORK_BELLATRIX
/* See include/lantern.inc for the pointer ABI. */
LOCAL_FUNCTION lantern_all_zero
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    mov     x10, #0
1:  cbz     x1, 2f
    ldrb    w9, [x0], #1
    orr     x10, x10, x9
    sub     x1, x1, #1
    b       1b
2:  cmp     x10, #0
    cset    x10, eq
    str     x10, [x2]
    mov     x9, #0                          /* release the last loaded byte */
    RETURN_OK
END_FUNCTION lantern_all_zero

/* x0 points to the bytes. Use two aligned u64 locals after the caller's first local. */
.macro ALL_ZERO count
    mov     x1, #\count
    str     x1, [sp, #(L + 8)]
    add     x1, sp, #(L + 8)
    add     x2, sp, #(L + 16)
    bl      lantern_all_zero
    ldr     x0, [sp, #(L + 16)]
.endm

/*
 * x0 = 1 when the fields that ExecutionPayload and ExecutionPayloadHeader share are all zero
 * and extra_data is empty in the value of type at x0, else 0: parent_hash to prev_randao,
 * block_number to timestamp, extra_data, base_fee_per_gas and block_hash. Uses x19.
 */
.macro EMPTY_SHARED_FIELDS type
    mov     x19, x0
    add     x0, x19, #\type\()_parent_hash
    ALL_ZERO (\type\()_prev_randao + 32 - \type\()_parent_hash)
    cbz     x0, 99f
    add     x0, x19, #\type\()_block_number
    ALL_ZERO 32
    cbz     x0, 99f
    LDQ     x9, x19, \type\()_extra_data + 8
    mov     x0, #0
    cbnz    x9, 99f
    add     x0, x19, #\type\()_base_fee_per_gas
    ALL_ZERO 64
99:
.endm

/* The first span packs byte fields without padding. Every borrowed span starts aligned. */
.macro CHECK_EMPTY_SPANS type
    .if ((\type\()_parent_hash | \type\()_block_number | \type\()_base_fee_per_gas) & 7)
        .error "ALL_ZERO needs an aligned start"
    .endif
    .if (\type\()_fee_recipient != \type\()_parent_hash + 32) || (\type\()_state_root != \type\()_fee_recipient + 20) || (\type\()_receipts_root != \type\()_state_root + 32) || (\type\()_logs_bloom != \type\()_receipts_root + 32) || (\type\()_prev_randao != \type\()_logs_bloom + 256)
        .error "ALL_ZERO shared byte fields must be contiguous"
    .endif
    .if (\type\()_gas_limit != \type\()_block_number + 8) || (\type\()_gas_used != \type\()_gas_limit + 8) || (\type\()_timestamp != \type\()_gas_used + 8) || (\type\()_block_hash != \type\()_base_fee_per_gas + 32)
        .error "ALL_ZERO shared numeric and hash fields must be contiguous"
    .endif
.endm
CHECK_EMPTY_SPANS ExecutionPayload
CHECK_EMPTY_SPANS ExecutionPayloadHeader
.if (ExecutionPayloadHeader_transactions_root & 7)
    .error "ALL_ZERO needs an aligned transactions_root"
.endif

/* x19 the header. Locals: L out. */
SPEC_FUNCTION is_merge_transition_complete
    ENTER 32
    str     x1, [sp, #L]
    LDQ     x9, x0, BeaconState_latest_execution_payload_header
    add     x0, x0, x9                      /* state.latest_execution_payload_header != ExecutionPayloadHeader.empty() */
    EMPTY_SHARED_FIELDS ExecutionPayloadHeader
    cbz     x0, 1f
    add     x0, x19, #ExecutionPayloadHeader_transactions_root
    ALL_ZERO 32
1:  eor     x0, x0, #1
    ldr     x1, [sp, #L]
    str     x0, [x1]
    mov     x0, #LANTERN_OK
    LEAVE 32
SPEC_END is_merge_transition_complete

/* Pass 0 tests the latest header. Only an empty header needs pass 1
 * over the payload. The shared scan skips ExtraData's offset, discards
 * the four padding bytes after prev_randao and reads the word at 536
 * as a transactions-root limb or the payload's transaction count. */
.if (ExecutionPayload_parent_hash != 8) || (ExecutionPayload_prev_randao != 380) || (ExecutionPayload_block_number != 416) || (ExecutionPayload_extra_data != 448) || (ExecutionPayload_base_fee_per_gas != 464) || (ExecutionPayload_transactions != 528)
.error "unexpected Bellatrix payload layout"
.endif
.if (ExecutionPayloadHeader_parent_hash != 8) || (ExecutionPayloadHeader_prev_randao != 380) || (ExecutionPayloadHeader_block_number != 416) || (ExecutionPayloadHeader_extra_data != 448) || (ExecutionPayloadHeader_base_fee_per_gas != 464) || (ExecutionPayloadHeader_transactions_root != 528)
.error "unexpected Bellatrix header layout"
.endif
SPEC_LEAF is_merge_transition_block
    movz    x5, #(BeaconState_latest_execution_payload_header & 65535)
    movk    x5, #(BeaconState_latest_execution_payload_header >> 16), lsl #16
    add     x5, x0, x5
    ldr     x5, [x5]
    add     x5, x0, x5
    mov     x4, #0
    ldr     x6, [x5, #ExecutionPayloadHeader_transactions_root]
    ldr     x7, [x5, #(ExecutionPayloadHeader_transactions_root + 16)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayloadHeader_transactions_root + 24)]
    orr     x6, x6, x7
1:  ldr     x7, [x5, #(ExecutionPayload_prev_randao + 28)]
    lsl     x7, x7, #32
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_block_number + 0)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_block_number + 8)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_block_number + 16)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_block_number + 24)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_extra_data + 8)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_base_fee_per_gas + 0)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_base_fee_per_gas + 8)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_base_fee_per_gas + 16)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_base_fee_per_gas + 24)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_base_fee_per_gas + 32)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_base_fee_per_gas + 40)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_base_fee_per_gas + 48)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_base_fee_per_gas + 56)]
    orr     x6, x6, x7
    ldr     x7, [x5, #(ExecutionPayload_transactions + 8)]
    orr     x6, x6, x7
    mov     x8, #50
2:  ldr     x7, [x5, #8]
    orr     x6, x6, x7
    add     x5, x5, #8
    sub     x8, x8, #1
    cbnz    x8, 2b
    cbnz    x6, 4f
    cbnz    x4, 3f
    ldr     x5, [x1, #BeaconBlockBody_execution_payload]
    add     x5, x1, x5
    mov     x4, #1
    mov     x6, #0
    b       1b
3:  mov     x4, #0
4:  str     x4, [x2]
    mov     x0, #0
    ret
SPEC_END is_merge_transition_block

/* x19 state, x20 body, x21 out. Locals: L block, L+8 complete. */
SPEC_FUNCTION is_execution_enabled
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    add     x2, sp, #L
    bl      lantern_is_merge_transition_block
    mov     x0, x19
    add     x1, sp, #(L + 8)
    bl      lantern_is_merge_transition_complete
    ldp     x9, x10, [sp, #L]               /* is_merge_transition_block(state, body) or is_merge_transition_complete(state) */
    orr     x9, x9, x10
    str     x9, [x21]
    mov     x0, #LANTERN_OK
    LEAVE 16
SPEC_END is_execution_enabled
.endif

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/*
 * x19 state, x20 body, x21 execution_valid, x22 config, x23 scratch, x24 result,
 * x25 payload, x26 the new header, x27 scratch size.
 * Locals: L epoch, L+8 mix, L+40 time, L+48 blob parameters (16).
 */
SPEC_FUNCTION process_execution_payload
    ENTER 64
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    PART    x25, x9, x20, BeaconBlockBody_execution_payload
    /* Scratch: the new header value, then a standalone Transactions or Withdrawals value to hash. */
    TX_BYTES x11, x25, x12
    MOVQ    x9, LANTERN_SCRATCH_FIXED + HEADER_ROOM + 24 + PAYLOAD_WLIST_BYTES
    add     x9, x9, x11
    ldr     x27, [x23]
    cmp     x27, x9
    b.lo    9f
.if FORK == FORK_BELLATRIX
    mov     x0, x19                         /* if is_merge_transition_complete(state): */
    add     x1, sp, #(L + 48)
    bl      lantern_is_merge_transition_complete
    ldr     x9, [sp, #(L + 48)]
    cbz     x9, 2f
.endif
    LDQ     x9, x19, BeaconState_latest_execution_payload_header     /* the header value in its part */
    add     x9, x19, x9
    add     x9, x9, #ExecutionPayloadHeader_block_hash
    add     x14, x25, #ExecutionPayload_parent_hash
    NE32    x14, x9, 1f                     /* assert payload.parent_hash == latest header's block_hash */
    b       2f
1:  mov     x0, #LANTERN_INVALID_PAYLOAD_PARENT_HASH
    b       6f
2:  mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    mov     x0, x19                         /* assert payload.prev_randao == get_randao_mix(state, epoch) */
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    bl      lantern_get_randao_mix
    add     x14, x25, #ExecutionPayload_prev_randao
    add     x15, sp, #(L + 8)
    NE32    x14, x15, 3f
    b       4f
3:  mov     x0, #LANTERN_INVALID_PAYLOAD_PREV_RANDAO
    b       6f
4:  ADDQ    x0, x19, BeaconState_genesis_time   /* assert payload.timestamp == compute_time_at_slot(...) */
    ADDQ    x1, x19, BeaconState_slot
    mov     x2, x22
    add     x3, sp, #(L + 40)
    bl      lantern_compute_time_at_slot
    cbnz    x0, 6f
    ldr     x9, [x25, #ExecutionPayload_timestamp]
    ldr     x10, [sp, #(L + 40)]
    cmp     x9, x10
    mov     x0, #LANTERN_INVALID_PAYLOAD_TIMESTAMP
    b.ne    6f
.if FORK >= FORK_DENEB
.if FORK >= FORK_FULU
    add     x0, sp, #L                      /* assert len(blob_kzg_commitments) <= get_blob_parameters(epoch).max_blobs_per_block */
    mov     x1, x22
    add     x2, sp, #(L + 48)
    bl      lantern_get_blob_parameters
    ldr     x10, [sp, #(L + 56)]
.elseif FORK == FORK_ELECTRA
    ldr     x10, [x22, #CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA]
.else
    LDQ     x10, x22, CONFIG_MAX_BLOBS_PER_BLOCK
.endif
    LDQ     x9, x20, BeaconBlockBody_blob_kzg_commitments + 8
    cmp     x9, x10
    mov     x0, #LANTERN_INVALID_BLOB_COUNT
    b.hi    6f
.endif
    ldr     x9, [x21]                       /* assert execution_engine.verify_and_notify_new_payload(...): bit 0 */
    mov     x0, #LANTERN_INVALID_PAYLOAD
    tbz     x9, #0, 6f
    /* The new header, built in scratch before the state changes. */
    MOVQ    x9, HEADER_ROOM
    sub     x9, x27, x9
    add     x26, x23, x9
    mov     x0, x26
    bl      lantern_build_payload_header
    cbnz    x0, 7f
    LDQ     x9, x19, BeaconState_latest_execution_payload_header       /* state.latest_execution_payload_header = header */
    add     x0, x19, x9
    mov     x1, x26
    ldr     x2, [x26]
    bl      lantern_copy
    str     xzr, [x24]
    mov     x0, #LANTERN_OK
7:  LEAVE 64
6:  str     x0, [x24]
    mov     x0, #LANTERN_OK
    LEAVE 64
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
SPEC_END process_execution_payload
.endif

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/*
 * The ExecutionPayloadHeader of payload x25 at x0, with scratch x23 of size x27 whose last
 * HEADER_ROOM bytes hold x0. Uses the callee saved registers of
 * lantern_process_execution_payload, and saves its own.
 */
LOCAL_FUNCTION lantern_build_payload_header
    ENTER 16
    mov     x19, x0
    MOVQ    x9, ExecutionPayloadHeader__fixed
    str     x9, [x19]                       /* size, without extra_data so far */
    add     x0, x19, #ExecutionPayloadHeader_parent_hash    /* parent_hash to prev_randao: one layout */
    add     x1, x25, #ExecutionPayload_parent_hash
    MOVQ    x2, ExecutionPayload_block_number - ExecutionPayload_parent_hash
    bl      lantern_copy
    ldr     x9, [x25, #ExecutionPayload_block_number]
    str     x9, [x19, #ExecutionPayloadHeader_block_number]
    ldr     x9, [x25, #ExecutionPayload_gas_limit]
    str     x9, [x19, #ExecutionPayloadHeader_gas_limit]
    ldr     x9, [x25, #ExecutionPayload_gas_used]
    str     x9, [x19, #ExecutionPayloadHeader_gas_used]
    ldr     x9, [x25, #ExecutionPayload_timestamp]
    str     x9, [x19, #ExecutionPayloadHeader_timestamp]
    add     x0, x19, #ExecutionPayloadHeader_base_fee_per_gas
    add     x1, x25, #ExecutionPayload_base_fee_per_gas
    COPY32  x0, x1
    add     x0, x19, #ExecutionPayloadHeader_block_hash
    add     x1, x25, #ExecutionPayload_block_hash
    COPY32  x0, x1
.if FORK >= FORK_DENEB
    ldr     x9, [x25, #ExecutionPayload_blob_gas_used]
    str     x9, [x19, #ExecutionPayloadHeader_blob_gas_used]
    ldr     x9, [x25, #ExecutionPayload_excess_blob_gas]
    str     x9, [x19, #ExecutionPayloadHeader_excess_blob_gas]
.endif
    PART    x1, x2, x25, ExecutionPayload_extra_data        /* extra_data: its part after the fixed fields */
    MOVQ    x9, ExecutionPayloadHeader__fixed
    str     x9, [x19, #ExecutionPayloadHeader_extra_data]
    str     x2, [x19, #(ExecutionPayloadHeader_extra_data + 8)]
    add     x0, x19, x9
    add     x9, x9, x2
    add     x9, x9, #7
    and     x9, x9, #-8
    str     x9, [x19]
    bl      lantern_copy
.if FORK >= FORK_CAPELLA
    /* withdrawals_root = hash_tree_root(payload.withdrawals): a standalone Withdrawals value in scratch. */
    MOVQ    x9, HEADER_ROOM + WLIST_BYTES
    sub     x9, x27, x9
    add     x20, x23, x9
    MOVQ    x9, WLIST_BYTES
    str     x9, [x20, #LIST_SIZE]
    mov     x9, #LIST_FIXED
    str     x9, [x20, #LIST_OFFSET]
    PART    x1, x2, x25, ExecutionPayload_withdrawals
    str     x2, [x20, #LIST_COUNT]
    add     x0, x20, #LIST_FIXED
    mov     x9, #Withdrawal__mem
    mul     x2, x2, x9
    bl      lantern_copy
    MOVQ    x9, HEADER_ROOM + WLIST_BYTES
    sub     x9, x27, x9
    str     x9, [x23]
    ADDRESS x0, lantern_type_Withdrawals
    mov     x1, x20
    mov     x2, x23
    add     x3, x19, #ExecutionPayloadHeader_withdrawals_root
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
.endif
    /* transactions_root = hash_tree_root(payload.transactions): its part copied into a standalone value. */
    TX_BYTES x21, x25, x10                  /* bytes of the part */
    MOVQ    x9, HEADER_ROOM + LIST_FIXED
    add     x9, x9, x21
    sub     x9, x27, x9
    add     x20, x23, x9
    add     x9, x21, #LIST_FIXED
    str     x9, [x20, #LIST_SIZE]
    mov     x9, #LIST_FIXED
    str     x9, [x20, #LIST_OFFSET]
    PART    x1, x2, x25, ExecutionPayload_transactions
    str     x2, [x20, #LIST_COUNT]
    add     x0, x20, #LIST_FIXED
    mov     x2, x21
    bl      lantern_copy
    sub     x9, x20, x23
    str     x9, [x23]
    ADDRESS x0, lantern_type_Transactions
    mov     x1, x20
    mov     x2, x23
    add     x3, x19, #ExecutionPayloadHeader_transactions_root
    CALL_GLOBAL ssz_hash_tree_root
7:  LEAVE 16
END_FUNCTION lantern_build_payload_header
.endif

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
.if (ExecutionPayload_parent_hash != ExecutionPayloadHeader_parent_hash) || (ExecutionPayload_prev_randao != ExecutionPayloadHeader_prev_randao) || (ExecutionPayload_block_number != ExecutionPayloadHeader_block_number)
.error "build_payload_header copies parent_hash to prev_randao in one block"
.endif
.endif

.if FORK >= FORK_GLOAS
/* ---------------------------------------------------------------- The execution payload bid */

/*
 * (state, signed_bid, config, scratch, valid). x19 state, x20 signed bid, x21 scratch, x22 out,
 * x23 the bid, x24 the builder. Locals: L domain type, L+8 epoch, L+16 domain (32), L+48 message (24 + 32,
 * the signing root at L+72).
 */
SPEC_FUNCTION verify_execution_payload_bid_signature
    ENTER 112
    mov     x19, x0
    mov     x20, x1
    mov     x21, x3
    mov     x22, x4
    str     xzr, [x22]
    PART    x23, x9, x20, SignedExecutionPayloadBid_message
    ldr     x9, [x23, #ExecutionPayloadBid_builder_index]   /* builder = state.builders[signed_bid.message.builder_index] */
    PART    x24, x10, x19, BeaconState_builders
    cmp     x9, x10
    b.hs    6f
    mov     x10, #Builder__mem
    madd    x24, x9, x10, x24
    mov     w9, #DOMAIN_BEACON_BUILDER      /* get_domain(state, DOMAIN_BEACON_BUILDER) */
    str     w9, [sp, #L]
    mov     x0, x19
    add     x1, sp, #(L + 8)
    bl      lantern_get_current_epoch
    mov     x0, x19
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    mov     x3, x21
    add     x4, sp, #(L + 16)
    bl      lantern_get_domain
    cbnz    x0, 7f
    ADDRESS x0, lantern_type_ExecutionPayloadBid    /* signing_root = compute_signing_root(signed_bid.message, domain) */
    mov     x1, x23
    add     x2, sp, #(L + 16)
    mov     x3, x21
    add     x4, sp, #(L + 72)
    bl      lantern_compute_signing_root
    cbnz    x0, 7f
    mov     x9, #56
    str     x9, [sp, #(L + 48)]
    mov     x9, #24
    str     x9, [sp, #(L + 56)]
    mov     x9, #32
    str     x9, [sp, #(L + 64)]
    add     x0, x24, #Builder_pubkey        /* bls.Verify(builder.pubkey, signing_root, signed_bid.signature) */
    add     x1, sp, #(L + 48)
    add     x2, x20, #SignedExecutionPayloadBid_signature
    mov     x3, x21
    mov     x4, x22
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 112
6:  mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    LEAVE 112
SPEC_END verify_execution_payload_bid_signature

/*
 * (state, signed_envelope, config, scratch, valid). x19 state, x20 signed envelope, x21 scratch, x22 out,
 * x23 the envelope, x24 the signer's pubkey. Locals: L domain type, L+8 epoch, L+16 domain (32),
 * L+48 message (24 + 32, the signing root at L+72).
 */
SPEC_FUNCTION verify_execution_payload_envelope_signature
    ENTER 112
    mov     x19, x0
    mov     x20, x1
    mov     x21, x3
    mov     x22, x4
    str     xzr, [x22]
    PART    x23, x9, x20, SignedExecutionPayloadEnvelope_message
    ldr     x9, [x23, #ExecutionPayloadEnvelope_builder_index]
    cmn     x9, #1                          /* builder_index == BUILDER_INDEX_SELF_BUILD: */
    b.ne    1f
    ADDQ    x10, x19, BeaconState_latest_block_header   /* state.validators[latest_block_header.proposer_index].pubkey */
    ldr     x9, [x10, #BeaconBlockHeader_proposer_index]
    PART    x24, x10, x19, BeaconState_validators
    cmp     x9, x10
    b.hs    6f
    add     x24, x24, x9, lsl #7
    add     x24, x24, #Validator_pubkey
    b       2f
1:  PART    x24, x10, x19, BeaconState_builders /* else state.builders[builder_index].pubkey */
    cmp     x9, x10
    b.hs    6f
    mov     x10, #Builder__mem
    madd    x24, x9, x10, x24
    add     x24, x24, #Builder_pubkey
2:  mov     w9, #DOMAIN_BEACON_BUILDER      /* get_domain(state, DOMAIN_BEACON_BUILDER) */
    str     w9, [sp, #L]
    mov     x0, x19
    add     x1, sp, #(L + 8)
    bl      lantern_get_current_epoch
    mov     x0, x19
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    mov     x3, x21
    add     x4, sp, #(L + 16)
    bl      lantern_get_domain
    cbnz    x0, 7f
    ADDRESS x0, lantern_type_ExecutionPayloadEnvelope   /* signing_root = compute_signing_root(signed_envelope.message, domain) */
    mov     x1, x23
    add     x2, sp, #(L + 16)
    mov     x3, x21
    add     x4, sp, #(L + 72)
    bl      lantern_compute_signing_root
    cbnz    x0, 7f
    mov     x9, #56
    str     x9, [sp, #(L + 48)]
    mov     x9, #24
    str     x9, [sp, #(L + 56)]
    mov     x9, #32
    str     x9, [sp, #(L + 64)]
    mov     x0, x24                         /* bls.Verify(pubkey, signing_root, signed_envelope.signature) */
    add     x1, sp, #(L + 48)
    add     x2, x20, #SignedExecutionPayloadEnvelope_signature
    mov     x3, x21
    mov     x4, x22
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 112
6:  mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    LEAVE 112
SPEC_END verify_execution_payload_envelope_signature

/*
 * x19 state, x20 signed bid, x21 config, x22 scratch, x23 result, x24 scratch size, x25 the bid,
 * x26 builder index, x27 amount. Locals: L the answer, L+8 epoch, L+16 BlobParameters (16),
 * L+32 state.slot - 1, L+40 a root (32), L+72 the payment's proposer index.
 */
SPEC_FUNCTION process_execution_payload_bid
    ENTER 80
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    str     xzr, [x23]
    ldr     x24, [x22]
    PART    x25, x9, x20, SignedExecutionPayloadBid_message
    ldr     x9, [x25]                       /* room for the bid in state.latest_execution_payload_bid, before any change */
    LDQ     x10, x19, BeaconState_latest_execution_payload_bid
    LDQ     x11, x19, BeaconState_payload_expected_withdrawals
    sub     x11, x11, x10
    cmp     x9, x11
    b.hi    9f
    ldr     x26, [x25, #ExecutionPayloadBid_builder_index]
    ldr     x27, [x25, #ExecutionPayloadBid_value]
    mov     x0, #LANTERN_INVALID_PAYLOAD_BID
    cmn     x26, #1                         /* builder_index == BUILDER_INDEX_SELF_BUILD: */
    b.ne    2f
    cbnz    x27, 6f                         /* assert amount == 0 */
    add     x9, x20, #SignedExecutionPayloadBid_signature   /* assert signed_bid.signature == bls.G2_POINT_AT_INFINITY */
    ldrb    w10, [x9]
    cmp     w10, #0xc0
    b.ne    6f
    mov     x10, #1
1:  ldrb    w11, [x9, x10]
    cbnz    w11, 6f
    add     x10, x10, #1
    cmp     x10, #96
    b.lo    1b
    b       3f
2:  str     x26, [sp, #(L + 32)]            /* assert is_active_builder(state, builder_index) */
    mov     x0, x19
    add     x1, sp, #(L + 32)
    add     x2, sp, #L
    bl      lantern_is_active_builder
    CHECK_STATUS x23, 7f, 8f
    ldr     x9, [sp, #L]
    mov     x0, #LANTERN_INVALID_PAYLOAD_BID
    cbz     x9, 6f
    PART    x9, x10, x19, BeaconState_builders  /* assert state.builders[builder_index].version == PAYLOAD_BUILDER_VERSION */
    mov     x10, #Builder__mem
    madd    x9, x26, x10, x9
    ldrb    w9, [x9, #Builder_version]
    cmp     w9, #PAYLOAD_BUILDER_VERSION
    b.ne    6f
    str     x27, [sp, #(L + 40)]            /* assert can_builder_cover_bid(state, builder_index, amount) */
    mov     x0, x19
    add     x1, sp, #(L + 32)
    add     x2, sp, #(L + 40)
    add     x3, sp, #L
    bl      lantern_can_builder_cover_bid
    CHECK_STATUS x23, 7f, 8f
    ldr     x9, [sp, #L]
    mov     x0, #LANTERN_INVALID_PAYLOAD_BID
    cbz     x9, 6f
    str     x24, [x22]                      /* assert verify_execution_payload_bid_signature(state, signed_bid) */
    mov     x0, x19
    mov     x1, x20
    mov     x2, x21
    mov     x3, x22
    add     x4, sp, #L
    bl      lantern_verify_execution_payload_bid_signature
    CHECK_STATUS x23, 7f, 8f
    ldr     x9, [sp, #L]
    mov     x0, #LANTERN_INVALID_PAYLOAD_BID
    cbz     x9, 6f
3:  LDQ     x9, x19, BeaconState_slot       /* assert len(bid.blob_kzg_commitments) <= get_blob_parameters(epoch).max_blobs_per_block */
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    str     x9, [sp, #(L + 8)]
    add     x0, sp, #(L + 8)
    mov     x1, x21
    add     x2, sp, #(L + 16)
    bl      lantern_get_blob_parameters
    LDQ     x9, x25, ExecutionPayloadBid_blob_kzg_commitments + 8
    ldr     x10, [sp, #(L + 24)]
    cmp     x9, x10
    mov     x0, #LANTERN_INVALID_PAYLOAD_BID
    b.hi    6f
    ldr     x9, [x25, #ExecutionPayloadBid_slot]
    LDQ     x10, x19, BeaconState_slot
    cmp     x9, x10                         /* assert bid.slot == state.slot */
    b.ne    6f
    cbz     x10, 6f                         /* assert state.slot > GENESIS_SLOT */
    add     x14, x25, #ExecutionPayloadBid_parent_block_hash
    ADDQ    x15, x19, BeaconState_latest_block_hash
    NE32    x14, x15, 6f                    /* assert bid.parent_block_hash == state.latest_block_hash */
    add     x15, x25, #ExecutionPayloadBid_block_hash
    NE32    x14, x15, 4f                    /* assert bid.block_hash != bid.parent_block_hash */
    b       6f
4:  LDQ     x9, x19, BeaconState_slot
    sub     x9, x9, #1
    str     x9, [sp, #(L + 32)]
    mov     x0, x19                         /* assert bid.parent_block_root == get_block_root_at_slot(state, state.slot - 1) */
    add     x1, sp, #(L + 32)
    add     x2, sp, #(L + 40)
    bl      lantern_get_block_root_at_slot
    CHECK_STATUS x23, 7f, 8f
    add     x14, x25, #ExecutionPayloadBid_parent_block_root
    add     x15, sp, #(L + 40)
    mov     x0, #LANTERN_INVALID_PAYLOAD_BID
    NE32    x14, x15, 6f
    mov     x0, x19                         /* assert bid.prev_randao == get_randao_mix(state, get_current_epoch(state)) */
    add     x1, sp, #(L + 8)
    add     x2, sp, #(L + 40)
    bl      lantern_get_randao_mix
    add     x14, x25, #ExecutionPayloadBid_prev_randao
    add     x15, sp, #(L + 40)
    mov     x0, #LANTERN_INVALID_PAYLOAD_BID
    NE32    x14, x15, 6f
    cbz     x27, 5f                         /* if amount > 0: record the pending payment */
    mov     x0, x19
    add     x1, sp, #(L + 72)
    bl      lantern_get_beacon_proposer_index
    ldr     x9, [x25, #ExecutionPayloadBid_slot]
    and     x9, x9, #(SLOTS_PER_EPOCH - 1)
    add     x9, x9, #SLOTS_PER_EPOCH        /* builder_pending_payments[SLOTS_PER_EPOCH + bid.slot % SLOTS_PER_EPOCH] */
    mov     x10, #BuilderPendingPayment__mem
    ADDQ    x11, x19, BeaconState_builder_pending_payments
    madd    x9, x9, x10, x11
    str     xzr, [x9, #BuilderPendingPayment_weight]
    add     x10, x9, #(BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_fee_recipient)
    add     x11, x25, #ExecutionPayloadBid_fee_recipient
    ldr     x12, [x11]
    str     x12, [x10]
    ldr     x12, [x11, #8]
    str     x12, [x10, #8]
    ldr     w12, [x11, #16]
    str     w12, [x10, #16]
    str     wzr, [x10, #20]                 /* padding */
    str     x27, [x9, #(BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_amount)]
    str     x26, [x9, #(BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_builder_index)]
    ldr     x12, [sp, #(L + 72)]
    str     x12, [x9, #BuilderPendingPayment_proposer_index]
5:  ldr     x2, [x25]                       /* state.latest_execution_payload_bid = bid, in the room checked first */
    LDQ     x9, x19, BeaconState_latest_execution_payload_bid
    add     x0, x19, x9
    mov     x1, x25
    bl      lantern_copy
8:  mov     x0, #LANTERN_OK
7:  str     x24, [x22]
    LEAVE 80
6:  str     x0, [x23]
    b       8b
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    b       7b
SPEC_END process_execution_payload_bid
.endif
