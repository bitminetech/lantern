/*
 * The execution payload, RISC-V. Requirements: docs/reference/block-processing.md.
 */

.if FORK >= FORK_FULU
SPEC_LEAF get_blob_parameters
    ld      a3, 0(a0)                       # epoch
    ld      a4, CONFIG_BLOB_SCHEDULE_COUNT(a1)
    addi    a5, a1, CONFIG_BLOB_SCHEDULE
1:  beqz    a4, 2f                          # the schedule, from its latest epoch down
    addi    a4, a4, -1
    slli    a6, a4, 4
    add     a6, a5, a6
    ld      t0, 0(a6)
    bltu    a3, t0, 1b
    ld      t1, 8(a6)
    sd      t0, 0(a2)
    sd      t1, 8(a2)
    RETURN_OK
2:  ld      t0, CONFIG_ELECTRA_FORK_EPOCH(a1)
    ld      t1, CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA(a1)
    sd      t0, 0(a2)
    sd      t1, 8(a2)
    RETURN_OK
SPEC_END get_blob_parameters
.endif

.if FORK >= FORK_DENEB
/* Locals: sp+0 out. */
SPEC_FUNCTION kzg_commitment_to_versioned_hash
    FRAME 16
    sd      a1, 0(sp)
    mv      a2, a1
    li      a1, 48
    sd      a1, 8(sp)
    addi    a1, sp, 8
    call    lantern_sha256_short
    ld      a1, 0(sp)
    li      t0, VERSIONED_HASH_VERSION_KZG
    sb      t0, 0(a1)
    li      a0, LANTERN_OK
    UNFRAME 16
SPEC_END kzg_commitment_to_versioned_hash
.endif

SPEC_LEAF compute_time_at_slot
    ld      a4, 0(a0)                       # genesis_time
    ld      a5, 0(a1)                       # slot
    li      a6, 1000
    mulhu   t0, a4, a6                      # seconds_to_milliseconds saturates at UINT64_MAX
    mul     t1, a4, a6
    beqz    t0, 1f
    li      t1, -1
1:  ld      t2, CONFIG_SLOT_DURATION_MS(a2)
    mulhu   t0, a5, t2                      # genesis_time_ms + slot * SLOT_DURATION_MS
    bnez    t0, 2f
    mul     t0, a5, t2
    add     t1, t1, t0
    bltu    t1, t0, 2f
    divu    t1, t1, a6                      # milliseconds_to_seconds
    sd      t1, 0(a3)
    RETURN_OK
2:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
SPEC_END compute_time_at_slot

.if FORK >= FORK_BELLATRIX
/* dst = the bytes of the transactions part of payload p: up to the withdrawals part from capella on, else to the end of the value. Uses tmp. */
.macro TX_BYTES dst, p, tmp
.if FORK >= FORK_CAPELLA
    LDQ     \dst, \p, ExecutionPayload_withdrawals
.else
    ld      \dst, 0(\p)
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
.p2align 2
LOCAL_FUNCTION lantern_all_zero
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a1, 0(a1)
    li      t1, 0
1:  beqz    a1, 2f
    lbu     t0, 0(a0)
    or      t1, t1, t0
    addi    a0, a0, 1
    addi    a1, a1, -1
    j       1b
2:  seqz    t1, t1
    sd      t1, 0(a2)
    li      t0, 0                           # release the last loaded byte
    RETURN_OK
    .option pop
END_FUNCTION lantern_all_zero

/* a0 points to the bytes. Use two aligned u64 locals after the caller's first local. */
.macro ALL_ZERO count
    li      a1, \count
    sd      a1, (L + 8)(sp)
    addi    a1, sp, L + 8
    addi    a2, sp, L + 16
    call    lantern_all_zero
    ld      a0, (L + 16)(sp)
.endm

/*
 * a0 = 1 when the fields that ExecutionPayload and ExecutionPayloadHeader share are all zero
 * and extra_data is empty in the value of type at a0, else 0: parent_hash to prev_randao,
 * block_number to timestamp, extra_data, base_fee_per_gas and block_hash. Uses s1.
 */
.macro EMPTY_SHARED_FIELDS type
    mv      s1, a0
    ADDQ    a0, s1, \type\()_parent_hash
    ALL_ZERO (\type\()_prev_randao + 32 - \type\()_parent_hash)
    beqz    a0, 99f
    ADDQ    a0, s1, \type\()_block_number
    ALL_ZERO 32
    beqz    a0, 99f
    LDQ     t0, s1, \type\()_extra_data + 8
    li      a0, 0
    bnez    t0, 99f
    ADDQ    a0, s1, \type\()_base_fee_per_gas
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

/* s1 the header. Locals: L out. */
SPEC_FUNCTION is_merge_transition_complete
    ENTER 32
    sd      a1, L(sp)
    LDQ     t0, a0, BeaconState_latest_execution_payload_header
    add     a0, a0, t0                      # state.latest_execution_payload_header != ExecutionPayloadHeader.empty()
    EMPTY_SHARED_FIELDS ExecutionPayloadHeader
    beqz    a0, 1f
    ADDQ    a0, s1, ExecutionPayloadHeader_transactions_root
    ALL_ZERO 32
1:  xori    a0, a0, 1
    ld      a1, L(sp)
    sd      a0, 0(a1)
    li      a0, LANTERN_OK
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
    .option push
    .option norvc
    li      t0, BeaconState_latest_execution_payload_header
    add     t0, a0, t0
    ld      t0, 0(t0)
    add     t0, a0, t0
    li      a4, 0
    ld      t1, ExecutionPayloadHeader_transactions_root(t0)
    ld      t2, (ExecutionPayloadHeader_transactions_root + 16)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayloadHeader_transactions_root + 24)(t0)
    or      t1, t1, t2
1:  ld      t2, (ExecutionPayload_prev_randao + 28)(t0)
    slli    t2, t2, 32
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_block_number + 0)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_block_number + 8)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_block_number + 16)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_block_number + 24)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_extra_data + 8)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_base_fee_per_gas + 0)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_base_fee_per_gas + 8)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_base_fee_per_gas + 16)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_base_fee_per_gas + 24)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_base_fee_per_gas + 32)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_base_fee_per_gas + 40)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_base_fee_per_gas + 48)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_base_fee_per_gas + 56)(t0)
    or      t1, t1, t2
    ld      t2, (ExecutionPayload_transactions + 8)(t0)
    or      t1, t1, t2
    li      a5, 50
2:  ld      t2, 8(t0)
    or      t1, t1, t2
    addi    t0, t0, 8
    addi    a5, a5, -1
    bnez    a5, 2b
    bnez    t1, 4f
    bnez    a4, 3f
    ld      t0, BeaconBlockBody_execution_payload(a1)
    add     t0, a1, t0
    li      a4, 1
    li      t1, 0
    beq     zero, zero, 1b
3:  li      a4, 0
4:  sd      a4, 0(a2)
    li      a0, 0
    ret
    .option pop
SPEC_END is_merge_transition_block

/* s1 state, s2 body, s3 out. Locals: L block, L+8 complete. */
SPEC_FUNCTION is_execution_enabled
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    addi    a2, sp, L
    call    lantern_is_merge_transition_block
    mv      a0, s1
    addi    a1, sp, (L + 8)
    call    lantern_is_merge_transition_complete
    ld      t0, L(sp)                       # is_merge_transition_block(state, body) or is_merge_transition_complete(state)
    ld      t1, (L + 8)(sp)
    or      t0, t0, t1
    sd      t0, 0(s3)
    li      a0, LANTERN_OK
    LEAVE 16
SPEC_END is_execution_enabled
.endif

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/*
 * s1 state, s2 body, s3 execution_valid, s4 config, s5 scratch, s6 result,
 * s7 payload, s8 the new header, s9 scratch size.
 * Locals: L epoch, L+8 mix, L+40 time, L+48 blob parameters (16).
 */
SPEC_FUNCTION process_execution_payload
    ENTER 64
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    PART    s7, t0, s2, BeaconBlockBody_execution_payload
    # Scratch: the new header value, then a standalone Transactions or Withdrawals value to hash.
    TX_BYTES t1, s7, t2                     # bytes of the transactions part
    li      t0, LANTERN_SCRATCH_FIXED + HEADER_ROOM + 24 + PAYLOAD_WLIST_BYTES
    add     t0, t0, t1
    ld      s9, 0(s5)
    bltu    s9, t0, 9f
.if FORK == FORK_BELLATRIX
    mv      a0, s1                          # if is_merge_transition_complete(state):
    addi    a1, sp, (L + 48)
    call    lantern_is_merge_transition_complete
    ld      t0, (L + 48)(sp)
    beqz    t0, 2f
.endif
    LDQ     t0, s1, BeaconState_latest_execution_payload_header   # the header value in its part
    add     t0, s1, t0
    ADDQ    t0, t0, ExecutionPayloadHeader_block_hash
    addi    t1, s7, ExecutionPayload_parent_hash
    li      a0, LANTERN_INVALID_PAYLOAD_PARENT_HASH  # assert payload.parent_hash == latest header's block_hash
    NE32    t1, t0, 6f
2:  mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    mv      a0, s1                          # assert payload.prev_randao == get_randao_mix(state, epoch)
    addi    a1, sp, L
    addi    a2, sp, (L + 8)
    call    lantern_get_randao_mix
    ADDQ    t0, s7, ExecutionPayload_prev_randao
    addi    t1, sp, (L + 8)
    li      a0, LANTERN_INVALID_PAYLOAD_PREV_RANDAO
    NE32W   t0, t1, 6f                      # prev_randao is 4-aligned
    ADDQ    a0, s1, BeaconState_genesis_time    # assert payload.timestamp == compute_time_at_slot(...)
    ADDQ    a1, s1, BeaconState_slot
    mv      a2, s4
    addi    a3, sp, (L + 40)
    call    lantern_compute_time_at_slot
    bnez    a0, 6f
    LDQ     t0, s7, ExecutionPayload_timestamp
    ld      t1, (L + 40)(sp)
    li      a0, LANTERN_INVALID_PAYLOAD_TIMESTAMP
    bne     t0, t1, 6f
.if FORK >= FORK_DENEB
.if FORK >= FORK_FULU
    addi    a0, sp, L                       # assert len(blob_kzg_commitments) <= get_blob_parameters(epoch).max_blobs_per_block
    mv      a1, s4
    addi    a2, sp, (L + 48)
    call    lantern_get_blob_parameters
    ld      t1, (L + 56)(sp)
.elseif FORK == FORK_ELECTRA
    LDQ     t1, s4, CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA
.else
    LDQ     t1, s4, CONFIG_MAX_BLOBS_PER_BLOCK
.endif
    LDQ     t0, s2, BeaconBlockBody_blob_kzg_commitments + 8
    li      a0, LANTERN_INVALID_BLOB_COUNT
    bgtu    t0, t1, 6f
.endif
    ld      t0, 0(s3)                       # assert execution_engine.verify_and_notify_new_payload(...): bit 0
    li      a0, LANTERN_INVALID_PAYLOAD
    andi    t0, t0, 1
    beqz    t0, 6f
    # The new header, built in scratch before the state changes.
    li      t0, HEADER_ROOM
    sub     t0, s9, t0
    add     s8, s5, t0
    mv      a0, s8
    call    lantern_build_payload_header
    bnez    a0, 7f
    LDQ     t0, s1, BeaconState_latest_execution_payload_header     # state.latest_execution_payload_header = header
    add     a0, s1, t0
    mv      a1, s8
    ld      a2, 0(s8)
    call    lantern_copy
    sd      zero, 0(s6)
    li      a0, LANTERN_OK
7:  LEAVE 64
6:  sd      a0, 0(s6)
    li      a0, LANTERN_OK
    LEAVE 64
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
SPEC_END process_execution_payload
.endif

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/*
 * The ExecutionPayloadHeader of payload s7 at a0, with scratch s5 of size s9 whose last
 * HEADER_ROOM bytes hold a0. Uses the callee saved registers of
 * lantern_process_execution_payload, and saves its own.
 */
LOCAL_FUNCTION lantern_build_payload_header
    ENTER 16
    mv      s1, a0
    li      t0, ExecutionPayloadHeader__fixed
    sd      t0, 0(s1)                       # size, without extra_data so far
    addi    a0, s1, ExecutionPayloadHeader_parent_hash  # parent_hash to prev_randao: one layout
    addi    a1, s7, ExecutionPayload_parent_hash
    li      a2, ExecutionPayload_block_number - ExecutionPayload_parent_hash
    call    lantern_copy
    .irp f, block_number, gas_limit, gas_used, timestamp
    LDQ     t0, s7, ExecutionPayload_\f
    STQ     t0, s1, ExecutionPayloadHeader_\f
    .endr
.if FORK >= FORK_DENEB
    .irp f, blob_gas_used, excess_blob_gas
    LDQ     t0, s7, ExecutionPayload_\f
    STQ     t0, s1, ExecutionPayloadHeader_\f
    .endr
.endif
    ADDQ    a0, s1, ExecutionPayloadHeader_base_fee_per_gas
    ADDQ    a1, s7, ExecutionPayload_base_fee_per_gas
    COPY32  a0, a1
    ADDQ    a0, s1, ExecutionPayloadHeader_block_hash
    ADDQ    a1, s7, ExecutionPayload_block_hash
    COPY32  a0, a1
    PART    a1, a2, s7, ExecutionPayload_extra_data     # extra_data: its part after the fixed fields
    li      t0, ExecutionPayloadHeader__fixed
    STQ     t0, s1, ExecutionPayloadHeader_extra_data
    STQ     a2, s1, ExecutionPayloadHeader_extra_data + 8
    add     a0, s1, t0
    add     t0, t0, a2
    addi    t0, t0, 7
    andi    t0, t0, -8
    sd      t0, 0(s1)
    call    lantern_copy
.if FORK >= FORK_CAPELLA
    # withdrawals_root = hash_tree_root(payload.withdrawals): a standalone Withdrawals value in scratch.
    li      t0, HEADER_ROOM + WLIST_BYTES
    sub     t0, s9, t0
    add     s2, s5, t0
    li      t0, WLIST_BYTES
    sd      t0, LIST_SIZE(s2)
    li      t0, LIST_FIXED
    sd      t0, LIST_OFFSET(s2)
    PART    a1, a2, s7, ExecutionPayload_withdrawals
    sd      a2, LIST_COUNT(s2)
    addi    a0, s2, LIST_FIXED
    li      t0, Withdrawal__mem
    mul     a2, a2, t0
    call    lantern_copy
    li      t0, HEADER_ROOM + WLIST_BYTES
    sub     t0, s9, t0
    sd      t0, 0(s5)
    ADDRESS a0, lantern_type_Withdrawals
    mv      a1, s2
    mv      a2, s5
    ADDQ    a3, s1, ExecutionPayloadHeader_withdrawals_root
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
.endif
    # transactions_root = hash_tree_root(payload.transactions): its part copied into a standalone value.
    TX_BYTES s3, s7, t1                     # bytes of the part
    li      t0, HEADER_ROOM + LIST_FIXED
    add     t0, t0, s3
    sub     t0, s9, t0
    add     s2, s5, t0
    addi    t0, s3, LIST_FIXED
    sd      t0, LIST_SIZE(s2)
    li      t0, LIST_FIXED
    sd      t0, LIST_OFFSET(s2)
    PART    a1, a2, s7, ExecutionPayload_transactions
    sd      a2, LIST_COUNT(s2)
    addi    a0, s2, LIST_FIXED
    mv      a2, s3
    call    lantern_copy
    sub     t0, s2, s5
    sd      t0, 0(s5)
    ADDRESS a0, lantern_type_Transactions
    mv      a1, s2
    mv      a2, s5
    ADDQ    a3, s1, ExecutionPayloadHeader_transactions_root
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
 * (state, signed_bid, config, scratch, valid). s1 state, s2 signed bid, s3 scratch, s4 out,
 * s5 the bid, s6 the builder. Locals: L domain type, L+8 epoch, L+16 domain (32), L+48 message
 * (24 + 32, the signing root at L+72).
 */
SPEC_FUNCTION verify_execution_payload_bid_signature
    ENTER 112
    mv      s1, a0
    mv      s2, a1
    mv      s3, a3
    mv      s4, a4
    sd      zero, 0(s4)
    PART    s5, t0, s2, SignedExecutionPayloadBid_message
    ld      t0, (ExecutionPayloadBid_builder_index)(s5) # builder = state.builders[signed_bid.message.builder_index]
    PART    s6, t1, s1, BeaconState_builders
    bgeu    t0, t1, 6f
    li      t1, Builder__mem
    mul     t0, t0, t1
    add     s6, s6, t0
    li      t0, DOMAIN_BEACON_BUILDER       # get_domain(state, DOMAIN_BEACON_BUILDER)
    sw      t0, L(sp)
    mv      a0, s1
    addi    a1, sp, (L + 8)
    call    lantern_get_current_epoch
    mv      a0, s1
    addi    a1, sp, L
    addi    a2, sp, (L + 8)
    mv      a3, s3
    addi    a4, sp, (L + 16)
    call    lantern_get_domain
    bnez    a0, 7f
    ADDRESS a0, lantern_type_ExecutionPayloadBid    # signing_root = compute_signing_root(signed_bid.message, domain)
    mv      a1, s5
    addi    a2, sp, (L + 16)
    mv      a3, s3
    addi    a4, sp, (L + 72)
    call    lantern_compute_signing_root
    bnez    a0, 7f
    li      t0, 56
    sd      t0, (L + 48)(sp)
    li      t0, 24
    sd      t0, (L + 56)(sp)
    li      t0, 32
    sd      t0, (L + 64)(sp)
    addi    a0, s6, Builder_pubkey          # bls.Verify(builder.pubkey, signing_root, signed_bid.signature)
    addi    a1, sp, (L + 48)
    ADDQ    a2, s2, SignedExecutionPayloadBid_signature
    mv      a3, s3
    mv      a4, s4
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 112
6:  li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    LEAVE 112
SPEC_END verify_execution_payload_bid_signature

/*
 * (state, signed_envelope, config, scratch, valid). s1 state, s2 signed envelope, s3 scratch, s4 out,
 * s5 the envelope, s6 the signer's pubkey. Locals: L domain type, L+8 epoch, L+16 domain (32),
 * L+48 message (24 + 32, the signing root at L+72).
 */
SPEC_FUNCTION verify_execution_payload_envelope_signature
    ENTER 112
    mv      s1, a0
    mv      s2, a1
    mv      s3, a3
    mv      s4, a4
    sd      zero, 0(s4)
    PART    s5, t0, s2, SignedExecutionPayloadEnvelope_message
    ld      t0, ExecutionPayloadEnvelope_builder_index(s5)
    li      t1, -1                          # builder_index == BUILDER_INDEX_SELF_BUILD:
    bne     t0, t1, 1f
    ADDQ    t2, s1, BeaconState_latest_block_header     # state.validators[latest_block_header.proposer_index].pubkey
    ld      t0, BeaconBlockHeader_proposer_index(t2)
    PART    s6, t1, s1, BeaconState_validators
    bgeu    t0, t1, 6f
    slli    t0, t0, 7
    add     s6, s6, t0
    addi    s6, s6, Validator_pubkey
    j       2f
1:  PART    s6, t1, s1, BeaconState_builders    # else state.builders[builder_index].pubkey
    bgeu    t0, t1, 6f
    li      t1, Builder__mem
    mul     t0, t0, t1
    add     s6, s6, t0
    addi    s6, s6, Builder_pubkey
2:  li      t0, DOMAIN_BEACON_BUILDER       # get_domain(state, DOMAIN_BEACON_BUILDER)
    sw      t0, L(sp)
    mv      a0, s1
    addi    a1, sp, (L + 8)
    call    lantern_get_current_epoch
    mv      a0, s1
    addi    a1, sp, L
    addi    a2, sp, (L + 8)
    mv      a3, s3
    addi    a4, sp, (L + 16)
    call    lantern_get_domain
    bnez    a0, 7f
    ADDRESS a0, lantern_type_ExecutionPayloadEnvelope   # signing_root = compute_signing_root(signed_envelope.message, domain)
    mv      a1, s5
    addi    a2, sp, (L + 16)
    mv      a3, s3
    addi    a4, sp, (L + 72)
    call    lantern_compute_signing_root
    bnez    a0, 7f
    li      t0, 56
    sd      t0, (L + 48)(sp)
    li      t0, 24
    sd      t0, (L + 56)(sp)
    li      t0, 32
    sd      t0, (L + 64)(sp)
    mv      a0, s6                          # bls.Verify(pubkey, signing_root, signed_envelope.signature)
    addi    a1, sp, (L + 48)
    ADDQ    a2, s2, SignedExecutionPayloadEnvelope_signature
    mv      a3, s3
    mv      a4, s4
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 112
6:  li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    LEAVE 112
SPEC_END verify_execution_payload_envelope_signature

/*
 * s1 state, s2 signed bid, s3 config, s4 scratch, s5 result, s6 scratch size, s7 the bid,
 * s8 builder index, s9 amount. Locals: L the answer, L+8 epoch, L+16 BlobParameters (16),
 * L+32 the builder index or state.slot - 1, L+40 the amount or a root (32), L+72 the payment's
 * proposer index.
 */
SPEC_FUNCTION process_execution_payload_bid
    ENTER 80
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    sd      zero, 0(s5)
    ld      s6, 0(s4)
    PART    s7, t0, s2, SignedExecutionPayloadBid_message
    ld      t0, 0(s7)                       # room for the bid in state.latest_execution_payload_bid, before any change
    LDQ     t1, s1, BeaconState_latest_execution_payload_bid
    LDQ     t2, s1, BeaconState_payload_expected_withdrawals
    sub     t2, t2, t1
    bltu    t2, t0, 9f
    ld      s8, (ExecutionPayloadBid_builder_index)(s7)
    ld      s9, (ExecutionPayloadBid_value)(s7)
    li      a0, LANTERN_INVALID_PAYLOAD_BID
    li      t0, -1
    bne     s8, t0, 2f                      # builder_index == BUILDER_INDEX_SELF_BUILD:
    bnez    s9, 6f                          # assert amount == 0
    ADDQ    t0, s2, SignedExecutionPayloadBid_signature # assert signed_bid.signature == bls.G2_POINT_AT_INFINITY
    lbu     t1, 0(t0)
    li      t2, 0xc0
    bne     t1, t2, 6f
    li      t1, 1
1:  add     t2, t0, t1
    lbu     t2, 0(t2)
    bnez    t2, 6f
    addi    t1, t1, 1
    li      t2, 96
    bltu    t1, t2, 1b
    j       3f
2:  sd      s8, (L + 32)(sp)                # assert is_active_builder(state, builder_index)
    mv      a0, s1
    addi    a1, sp, (L + 32)
    addi    a2, sp, L
    call    lantern_is_active_builder
    CHECK_STATUS s5, 7f, 8f
    ld      t0, L(sp)
    li      a0, LANTERN_INVALID_PAYLOAD_BID
    beqz    t0, 6f
    PART    t0, t1, s1, BeaconState_builders    # assert state.builders[builder_index].version == PAYLOAD_BUILDER_VERSION
    li      t1, Builder__mem
    mul     t1, s8, t1
    add     t0, t0, t1
    lbu     t0, (Builder_version)(t0)
    li      t1, PAYLOAD_BUILDER_VERSION
    bne     t0, t1, 6f
    sd      s9, (L + 40)(sp)                # assert can_builder_cover_bid(state, builder_index, amount)
    mv      a0, s1
    addi    a1, sp, (L + 32)
    addi    a2, sp, (L + 40)
    addi    a3, sp, L
    call    lantern_can_builder_cover_bid
    CHECK_STATUS s5, 7f, 8f
    ld      t0, L(sp)
    li      a0, LANTERN_INVALID_PAYLOAD_BID
    beqz    t0, 6f
    sd      s6, 0(s4)                       # assert verify_execution_payload_bid_signature(state, signed_bid)
    mv      a0, s1
    mv      a1, s2
    mv      a2, s3
    mv      a3, s4
    addi    a4, sp, L
    call    lantern_verify_execution_payload_bid_signature
    CHECK_STATUS s5, 7f, 8f
    ld      t0, L(sp)
    li      a0, LANTERN_INVALID_PAYLOAD_BID
    beqz    t0, 6f
3:  LDQ     t0, s1, BeaconState_slot        # assert len(bid.blob_kzg_commitments) <= get_blob_parameters(epoch).max_blobs_per_block
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    sd      t0, (L + 8)(sp)
    addi    a0, sp, (L + 8)
    mv      a1, s3
    addi    a2, sp, (L + 16)
    call    lantern_get_blob_parameters
    LDQ     t0, s7, ExecutionPayloadBid_blob_kzg_commitments + 8
    ld      t1, (L + 24)(sp)
    li      a0, LANTERN_INVALID_PAYLOAD_BID
    bgtu    t0, t1, 6f
    ld      t0, (ExecutionPayloadBid_slot)(s7)
    LDQ     t1, s1, BeaconState_slot
    bne     t0, t1, 6f                      # assert bid.slot == state.slot
    beqz    t1, 6f                          # assert state.slot > GENESIS_SLOT
    addi    t5, s7, ExecutionPayloadBid_parent_block_hash
    ADDQ    t6, s1, BeaconState_latest_block_hash
    NE32    t5, t6, 6f                      # assert bid.parent_block_hash == state.latest_block_hash
    addi    t6, s7, ExecutionPayloadBid_block_hash
    NE32    t5, t6, 4f                      # assert bid.block_hash != bid.parent_block_hash
    j       6f
4:  LDQ     t0, s1, BeaconState_slot
    addi    t0, t0, -1
    sd      t0, (L + 32)(sp)
    mv      a0, s1                          # assert bid.parent_block_root == get_block_root_at_slot(state, state.slot - 1)
    addi    a1, sp, (L + 32)
    addi    a2, sp, (L + 40)
    call    lantern_get_block_root_at_slot
    CHECK_STATUS s5, 7f, 8f
    addi    t5, s7, ExecutionPayloadBid_parent_block_root
    addi    t6, sp, (L + 40)
    li      a0, LANTERN_INVALID_PAYLOAD_BID
    NE32    t5, t6, 6f
    mv      a0, s1                          # assert bid.prev_randao == get_randao_mix(state, get_current_epoch(state))
    addi    a1, sp, (L + 8)
    addi    a2, sp, (L + 40)
    call    lantern_get_randao_mix
    addi    t5, s7, ExecutionPayloadBid_prev_randao
    addi    t6, sp, (L + 40)
    li      a0, LANTERN_INVALID_PAYLOAD_BID
    NE32    t5, t6, 6f
    beqz    s9, 5f                          # if amount > 0: record the pending payment
    mv      a0, s1
    addi    a1, sp, (L + 72)
    call    lantern_get_beacon_proposer_index
    ld      t0, (ExecutionPayloadBid_slot)(s7)
    andi    t0, t0, (SLOTS_PER_EPOCH - 1)
    addi    t0, t0, SLOTS_PER_EPOCH         # builder_pending_payments[SLOTS_PER_EPOCH + bid.slot % SLOTS_PER_EPOCH]
    li      t1, BuilderPendingPayment__mem
    mul     t0, t0, t1
    ADDQ    t1, s1, BeaconState_builder_pending_payments
    add     t0, t1, t0
    sd      zero, (BuilderPendingPayment_weight)(t0)
    addi    t1, t0, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_fee_recipient)
    addi    t2, s7, ExecutionPayloadBid_fee_recipient
    ld      t3, 0(t2)
    sd      t3, 0(t1)
    ld      t3, 8(t2)
    sd      t3, 8(t1)
    lwu     t3, 16(t2)
    sw      t3, 16(t1)
    sw      zero, 20(t1)                    # padding
    sd      s9, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_amount)(t0)
    sd      s8, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_builder_index)(t0)
    ld      t3, (L + 72)(sp)
    sd      t3, (BuilderPendingPayment_proposer_index)(t0)
5:  ld      a2, 0(s7)                       # state.latest_execution_payload_bid = bid, in the room checked first
    LDQ     t0, s1, BeaconState_latest_execution_payload_bid
    add     a0, s1, t0
    mv      a1, s7
    call    lantern_copy
8:  li      a0, LANTERN_OK
7:  sd      s6, 0(s4)
    LEAVE 80
6:  sd      a0, 0(s5)
    j       8b
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    j       7b
SPEC_END process_execution_payload_bid
.endif
