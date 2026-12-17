/*
 * The gloas gossip validations of the execution payload, the payload attestation message, the bid and the
 * proposer preferences, and their helpers, RISC-V; from fulu those of the proposer preferences, for the
 * messages of the epoch before the gloas fork.
 * Requirements: docs/reference/networking.md.
 */

.if FORK >= FORK_FULU

/* ---------------------------------------------------------------- Helpers */

/* a0 = is_past_slot(store a0, slot a1, current_time_ms a2). A leaf; uses a3, a4, a6, a7. */
LOCAL_FUNCTION lantern_is_past_slot
    UNWIND_END_PROLOGUE
    SLOT_TIME a3, a0, a1
    WITH_DISPARITY a4, a0, a3
    sltu    a0, a4, a2
    ret
END_FUNCTION lantern_is_past_slot

/* The SeenRoot at sp + at: every byte 0, then kind k. Uses the registers a call may change. */
.macro SEEN_ROOT_AT at, k
    addi    a0, sp, (\at)
    ZERO_LENGTH a0, .Lseen_root_zero_size
    li      t0, \k
    sd      t0, ((\at) + SeenRoot_kind)(sp)
.endm

/* Branch to fail when scratch s has fewer than LANTERN_SCRATCH_FIXED bytes. Uses t0, t1. */
.macro NEED_SCRATCH_FIXED s, fail
    ld      t0, 0(\s)
    li      t1, LANTERN_SCRATCH_FIXED
    bltu    t0, t1, \fail
.endm

.endif

.if FORK >= FORK_GLOAS

/* a0 = is_current_or_next_slot(store a0, slot a1, current_time_ms a2), for a slot that is not 0. Locals: sp+0 store, slot, time. */
LOCAL_FUNCTION lantern_is_current_or_next_slot
    FRAME 32
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    mv      a3, a2                          # is_current_slot(store, slot, current_time_ms)
    li      a2, 0
    call    lantern_is_within_slot_range
    bnez    a0, 1f
    ld      a0, 0(sp)                       # is_current_slot(store, slot - 1, current_time_ms)
    ld      a1, 8(sp)
    addi    a1, a1, -1
    li      a2, 0
    ld      a3, 16(sp)
    call    lantern_is_within_slot_range
1:  UNFRAME 32
END_FUNCTION lantern_is_current_or_next_slot

/*
 * a0 = status, a1 = is_gas_limit_target_compatible(parent_gas_limit a0, gas_limit a1, target_gas_limit a2).
 * A leaf; uses a3-a5.
 */
LOCAL_FUNCTION lantern_is_gas_limit_target_compatible
    UNWIND_END_PROLOGUE
    srli    a3, a0, 10                      # max_gas_limit_difference = saturating_sub(parent_gas_limit // 1024, 1)
    beqz    a3, 1f
    addi    a3, a3, -1
1:  sub     a4, a0, a3                      # min_gas_limit
    add     a5, a0, a3                      # max_gas_limit
    bltu    a5, a0, 9f
    bltu    a2, a4, 2f
    bltu    a5, a2, 3f
    sub     a1, a1, a2                      # gas_limit == target_gas_limit
    j       4f
2:  sub     a1, a1, a4                      # gas_limit == min_gas_limit
    j       4f
3:  sub     a1, a1, a5                      # gas_limit == max_gas_limit
4:  seqz    a1, a1
    li      a0, LANTERN_OK
    ret
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_is_gas_limit_target_compatible

/*
 * a0 = get_builder_bid_limit(state a0, builder_index* a1, limit* a2).
 * Frame words: index, pending amount, state pointer, limit pointer.
 */
LOCAL_FUNCTION lantern_get_builder_bid_limit
    FRAME 32
    sd      a0, 16(sp)
    sd      a2, 24(sp)
    ld      a1, 0(a1)
    sd      a1, 0(sp)
    mv      a1, sp
    addi    a2, sp, 8
    call    lantern_get_pending_balance_to_withdraw_for_builder
    bnez    a0, 9f
    ld      t0, 16(sp)
    ld      t1, 0(sp)
    PART    t2, t3, t0, BeaconState_builders
    li      t3, Builder__mem
    mul     t1, t1, t3
    add     t2, t2, t1
    ld      t2, Builder_balance(t2)         # saturating_sub(balance, pending_withdrawals_amount) // ETH_TO_GWEI
    ld      t3, 8(sp)
    sub     t4, t2, t3
    bgeu    t2, t3, 1f
    li      t4, 0
1:  li      t3, ETH_TO_GWEI
    divu    a1, t4, t3
    ld      t0, 24(sp)
    sd      a1, 0(t0)
    li      a0, LANTERN_OK
9:  UNFRAME 32
END_FUNCTION lantern_get_builder_bid_limit

/*
 * a0 = status, a1 = get_max_payload_gas_limit(store a0, node a1): the gas limit of a node is its bid's,
 * which is its payload's once the payload is verified. A leaf; uses a2-a7.
 */
LOCAL_FUNCTION lantern_get_max_payload_gas_limit
    UNWIND_END_PROLOGUE
    NODE    a2, a0, a1
    ld      a3, BlockNode_gas_limit(a2)     # bid.gas_limit
1:  ld      a4, BlockNode_parent(a2)        # while block.parent_root in store.blocks
    li      a5, -1
    beq     a4, a5, 8f
    ld      a5, BlockNode_parent_payload(a2)    # is_parent_node_full(store, block)
    NODE    a2, a0, a4
    addi    a5, a5, -PAYLOAD_STATUS_FULL
    bnez    a5, 1b
    ld      a5, BlockNode_payload_verified(a2)  # store.payloads[block.parent_root]
    beqz    a5, 7f
    ld      a3, BlockNode_gas_limit(a2)     # parent_gas_limit + saturating_sub(parent_gas_limit // 1024, 1)
    srli    a4, a3, 10
    beqz    a4, 2f
    addi    a4, a4, -1
2:  add     a4, a3, a4
    bltu    a4, a3, 6f
    mv      a3, a4
8:  mv      a1, a3
    li      a0, LANTERN_OK
    ret
7:  li      a0, LANTERN_INVALID_PARENT_PAYLOAD
    ret
6:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_get_max_payload_gas_limit

/* Eight resolved comparisons and store facts in the order of the public query. */
LOCAL_FUNCTION lantern_is_bid_compatible_with_head
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, 0(a0)
    ld      t1, 8(a0)
    and     t0, t0, t1
    ld      t2, 24(a0)
    ld      t3, 32(a0)
    or      t2, t2, t3
    ld      t4, 16(a0)
    and     t2, t2, t4
    and     t2, t2, t0
    ld      t3, 56(a0)
    xor     t3, t3, t1
    ld      t4, 48(a0)
    and     t3, t3, t4
    xor     t3, t3, t1
    ld      t4, 40(a0)
    and     t3, t3, t4
    xori    t0, t0, 1
    and     t3, t3, t0
    or      t2, t2, t3
    sd      t2, 0(a1)
    RETURN_OK
    .option pop
END_FUNCTION lantern_is_bid_compatible_with_head

/* ---------------------------------------------------------------- Gossip: execution_payload */

/*
 * s1 seen, s2 store, s3 signed envelope, s4 block state, s5 scratch, s6 result, s7 envelope,
 * s8 payload, s9 the bid, s10 scratch size.
 * Locals: L the envelope key (128), L+128 a root (32), L+160 a withdrawal list, L+168 a time,
 * L+176 a root (32), L+208 out, L+216 the block's node.
 */
SPEC_FUNCTION validate_execution_payload_envelope_gossip
    ENTER 368
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    sd      zero, 0(s6)
    NEED_SCRATCH_FIXED s5, 9f
    ld      s10, 0(s5)
    PART    s7, t0, s3, SignedExecutionPayloadEnvelope_message
    PART    s8, t0, s7, ExecutionPayloadEnvelope_payload
    SEEN_ROOT_AT L, SEEN_ROOT_ENVELOPE      # [IGNORE] the first envelope for (block_root, builder_index)
    ld      t0, ExecutionPayloadEnvelope_builder_index(s7)
    sd      t0, (L + SeenRoot_index)(sp)
    ld      t0, ExecutionPayload_slot_number(s8)
    sd      t0, (L + SeenRoot_keep)(sp)
    addi    t5, sp, L + SeenRoot_root
    addi    t6, s7, ExecutionPayloadEnvelope_beacon_block_root
    COPY32  t5, t6
    mv      a0, s1
    addi    a1, sp, L
    FIND_SEEN_ROOT (L + 224)
    bnez    a0, 4f
    mv      a0, s2                          # [IGNORE] the block has been seen; [REJECT] it passes validation
    mv      a1, s1
    addi    a2, s7, ExecutionPayloadEnvelope_beacon_block_root
    LOOKUP_BLOCK 272
    beqz    a1, 4f
    li      t0, 2
    bne     a1, t0, 5f
    sd      a0, (L + 216)(sp)
    /* Finalized epoch overflow is a protocol exception. */
    addi    a0, s2, (Store_finalized_checkpoint + Checkpoint_epoch)
    addi    a1, sp, (L + 168)
    call    lantern_finalized_slot
    ld      a0, (L + 168)(sp)
    addi    t1, a0, 1
    bnez    t1, 90f
    li      a0, LANTERN_INVALID_OVERFLOW
    j       6f
90:
    ld      t0, ExecutionPayload_slot_number(s8)
    bltu    t0, a0, 4f
    ld      t0, (L + 216)(sp)
    NODE    t0, s2, t0
    PART    s9, t1, s4, BeaconState_latest_execution_payload_bid   # bid = block.body.signed_execution_payload_bid.message
    ld      t1, BlockNode_slot(t0)          # [REJECT] block.slot == payload.slot_number
    sd      t1, (L + 168)(sp)
    ld      t2, ExecutionPayload_slot_number(s8)
    bne     t1, t2, 5f
    addi    t5, s7, ExecutionPayloadEnvelope_parent_beacon_block_root  # [REJECT] == block.parent_root
    addi    t6, t0, BlockNode_parent_root
    NE32    t5, t6, 5f
    ld      t0, ExecutionPayloadEnvelope_builder_index(s7)  # [REJECT] the bid's builder
    ld      t1, ExecutionPayloadBid_builder_index(s9)
    bne     t0, t1, 5f
    addi    t5, s8, ExecutionPayload_prev_randao        # [REJECT] the bid's prev_randao: the payload's is 4-aligned
    addi    t6, s9, ExecutionPayloadBid_prev_randao
    NE32W   t5, t6, 5f
    ld      t0, ExecutionPayload_gas_limit(s8)          # [REJECT] the bid's gas_limit
    ld      t1, ExecutionPayloadBid_gas_limit(s9)
    bne     t0, t1, 5f
    addi    t5, s8, ExecutionPayload_block_hash         # [REJECT] the bid's block_hash
    addi    t6, s9, ExecutionPayloadBid_block_hash
    NE32    t5, t6, 5f
    ADDRESS a0, lantern_type_ExecutionRequests         # [REJECT] the bid's execution_requests_root
    PART    a1, t0, s7, ExecutionPayloadEnvelope_execution_requests
    mv      a2, s5
    addi    a3, sp, L + 128
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
    addi    t5, s9, ExecutionPayloadBid_execution_requests_root
    addi    t6, sp, L + 128
    NE32    t5, t6, 5f
    PART    a0, t0, s7, ExecutionPayloadEnvelope_execution_requests    # [REJECT] verify_execution_requests_limits
    call    lantern_verify_execution_requests_limits
    bnez    a0, 6f
    LDQ     t0, s8, ExecutionPayload_withdrawals + 8    # [REJECT] at most MAX_WITHDRAWALS_PER_PAYLOAD withdrawals
    li      t1, MAX_WITHDRAWALS_PER_PAYLOAD
    bltu    t1, t0, 5f
    mv      a0, s2                          # [REJECT] at most get_max_payload_gas_limit // MIN_TRANSACTION_GAS transactions
    ld      a1, (L + 216)(sp)
    call    lantern_get_max_payload_gas_limit
    bnez    a0, 6f
    LDQ     t0, s2, Store_config + CONFIG_MIN_TRANSACTION_GAS
    divu    t0, a1, t0
    LDQ     t1, s8, ExecutionPayload_transactions + 8
    bltu    t0, t1, 5f
    addi    t5, s8, ExecutionPayload_parent_hash        # [REJECT] payload.parent_hash == state.latest_block_hash
    ADDQ    t6, s4, BeaconState_latest_block_hash
    NE32    t5, t6, 5f
    ADDQ    a0, s4, BeaconState_genesis_time    # [REJECT] payload.timestamp == compute_time_at_slot(state.genesis_time, block.slot)
    addi    a1, sp, L + 168
    addi    a2, s2, Store_config
    addi    a3, sp, L + 168
    call    lantern_compute_time_at_slot
    bnez    a0, 6f
    ld      t0, ExecutionPayload_timestamp(s8)
    ld      t1, (L + 168)(sp)
    bne     t0, t1, 5f
    PART    t0, t1, s8, ExecutionPayload_transactions  # [REJECT] no empty transaction
1:  beqz    t1, 2f
    ld      t2, 16(t0)
    beqz    t2, 5f
    ld      t2, 0(t0)
    add     t0, t0, t2
    addi    t1, t1, -1
    j       1b
2:  ENV_WCOUNT t0, s8, s4                   # [REJECT] the expected withdrawals: room for the larger list at the end of scratch
    li      t1, Withdrawal__mem
    mulhu   t2, t0, t1
    bnez    t2, 9f
    mul     t0, t0, t1
    li      t1, LANTERN_SCRATCH_FIXED + LIST_FIXED
    add     t0, t0, t1
    bltu    t0, t1, 9f
    bltu    s10, t0, 9f
    ENV_WROOT s8, ExecutionPayload_withdrawals, L + 128
    ENV_WROOT s4, BeaconState_payload_expected_withdrawals, L + 176
    sd      s10, 0(s5)
    addi    t5, sp, L + 128
    addi    t6, sp, L + 176
    NE32    t5, t6, 5f
    mv      a0, s8                          # [REJECT] compute_execution_block_hash(...) == payload.block_hash
    addi    a1, s7, ExecutionPayloadEnvelope_parent_beacon_block_root
    PART    a2, t0, s7, ExecutionPayloadEnvelope_execution_requests
    mv      a3, s5
    addi    a4, sp, L + 128
    call    lantern_compute_execution_block_hash
    sd      s10, 0(s5)
    bnez    a0, 7f
    addi    t5, s8, ExecutionPayload_block_hash
    addi    t6, sp, L + 128
    NE32    t5, t6, 5f
    mv      a0, s4                          # [REJECT] verify_execution_payload_envelope_signature
    mv      a1, s3
    addi    a2, s2, Store_config
    mv      a3, s5
    addi    a4, sp, L + 208
    call    lantern_verify_execution_payload_envelope_signature
    CHECK_STATUS s6, 7f, 8f
    ld      t0, (L + 208)(sp)
    beqz    t0, 5f
    addi    a0, s1, Seen_headers            # room for the envelope key and the payload
    addi    a1, sp, L + 208
    call    lantern_seen_root_room
    ld      a0, (L + 208)(sp)
    li      t0, 2
    bltu    a0, t0, 9f
    mv      a0, s1                          # seen.execution_payload_envelopes.add(envelope_key)
    addi    a1, sp, L
    call    lantern_seen_add_root
    SEEN_ROOT_AT L, SEEN_ROOT_PAYLOAD       # seen.execution_payloads[payload.block_hash] = payload: its gas_limit
    addi    t5, sp, L + SeenRoot_hash
    addi    t6, s8, ExecutionPayload_block_hash
    COPY32  t5, t6
    ld      t0, ExecutionPayload_slot_number(s8)
    sd      t0, (L + SeenRoot_keep)(sp)
    ld      t0, ExecutionPayload_gas_limit(s8)
    sd      t0, (L + SeenRoot_value)(sp)
    mv      a0, s1
    addi    a1, sp, L
    FIND_SEEN_ROOT (L + 224)
    beqz    a0, 3f
    ld      t0, (L + SeenRoot_value)(sp)
    ld      t1, (L + SeenRoot_keep)(sp)
    sd      t0, SeenRoot_value(a0)
    sd      t1, SeenRoot_keep(a0)
    j       8f
3:  mv      a0, s1
    addi    a1, sp, L
    call    lantern_seen_add_root
    j       8f
4:  li      a0, LANTERN_GOSSIP_IGNORE
    j       6f
5:  li      a0, LANTERN_GOSSIP_REJECT
6:  sd      a0, 0(s6)
8:  li      a0, LANTERN_OK
7:  LEAVE 368
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 368
SPEC_END validate_execution_payload_envelope_gossip

/* ---------------------------------------------------------------- Gossip: payload_attestation_message */

/*
 * s1 seen, s2 store, s3 message, s4 current_time_ms, s5 head state, s6 scratch, s7 result,
 * s8 data, s9 validator index, s10 data.slot. Locals: L the epoch.
 */
SPEC_FUNCTION validate_payload_attestation_message_gossip
    ENTER 160
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    ld      s4, 0(a3)
    mv      s5, a4
    mv      s6, a5
    mv      s7, a6
    sd      zero, 0(s7)
    NEED_SCRATCH s6, s5, 0, 9f
    addi    s8, s3, PayloadAttestationMessage_data
    ld      s9, PayloadAttestationMessage_validator_index(s3)
    ld      s10, PayloadAttestationData_slot(s8)
    srli    t0, s10, LOG2_SLOTS_PER_EPOCH   # [REJECT] the slot is at or after the gloas fork
    sd      t0, L(sp)
    LDQ     t1, s2, Store_config + CONFIG_GLOAS_FORK_EPOCH
    bltu    t0, t1, 5f
    mv      a0, s1                          # [IGNORE] the first message from the validator for the slot
    li      a1, SEEN_PAYLOAD_ATTESTATION
    mv      a2, s10
    mv      a3, s9
    li      a4, 0
    SEEN_FIND_KEY 16
    bnez    a0, 4f
    mv      a0, s2                          # [IGNORE] is_current_slot
    mv      a1, s10
    li      a2, 0
    mv      a3, s4
    call    lantern_is_within_slot_range
    beqz    a0, 4f
    mv      a0, s2                          # [IGNORE] the block has been seen; [REJECT] it passes validation
    mv      a1, s1
    addi    a2, s8, PayloadAttestationData_beacon_block_root
    LOOKUP_BLOCK 64
    beqz    a1, 4f
    li      t0, 2
    bne     a1, t0, 5f
    bne     a3, s10, 4f                     # [IGNORE] the block is at the slot
    LDQ     t0, s5, BeaconState_validators + 8  # [REJECT] the validator index is valid
    bgeu    s9, t0, 5f
    mv      a0, s5                          # [REJECT] a member of get_ptc(state, data.slot), at the front of scratch
    addi    a1, s8, PayloadAttestationData_slot
    addi    a2, s2, Store_config
    addi    a3, s6, 8
    call    lantern_get_ptc
    CHECK_STATUS s7, 7f, 8f
    addi    t0, s6, 8
    li      t1, PTC_SIZE
1:  beqz    t1, 5f
    ld      t2, 0(t0)
    addi    t0, t0, 8
    beq     t2, s9, 2f
    addi    t1, t1, -1
    j       1b
2:  VALIDATOR_AT t0, s5, s9, 5f             # [REJECT] the signature: DOMAIN_PTC_ATTESTER at the slot's epoch
    mv      a0, s5
    li      a1, DOMAIN_PTC_ATTESTER
    ld      a2, L(sp)
    ADDRESS a3, lantern_type_PayloadAttestationData
    mv      a4, s8
    addi    a5, t0, Validator_pubkey
    addi    a6, s3, PayloadAttestationMessage_signature
    mv      a7, s6
    call    lantern_verify_signed
    CHECK_STATUS s7, 7f, 8f
    beqz    a1, 5f
    addi    a0, s1, Seen_keys              # seen.payload_attestation_validators.add(payload_attestation_key)
    addi    a1, sp, 104
    call    lantern_seen_key_room
    ld      a0, 104(sp)
    beqz    a0, 9f
    mv      a0, s1
    li      a1, SEEN_PAYLOAD_ATTESTATION
    mv      a2, s10
    mv      a3, s9
    li      a4, 0
    SEEN_ADD_KEY 16
    j       8f
4:  li      a0, LANTERN_GOSSIP_IGNORE
    j       6f
5:  li      a0, LANTERN_GOSSIP_REJECT
6:  sd      a0, 0(s7)
8:  li      a0, LANTERN_OK
7:  LEAVE 160
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 160
SPEC_END validate_payload_attestation_message_gossip

/* ---------------------------------------------------------------- Gossip: execution_payload_bid */

.macro BEST_BID_KEY
    SEEN_ROOT_AT L, SEEN_ROOT_BEST_BID
    ld      t0, ExecutionPayloadBid_slot(s9)
    sd      t0, (L + SeenRoot_slot)(sp)
    sd      t0, (L + SeenRoot_keep)(sp)
    addi    t5, sp, L + SeenRoot_root
    addi    t6, s9, ExecutionPayloadBid_parent_block_root
    COPY32  t5, t6
    addi    t5, sp, L + SeenRoot_hash
    addi    t6, s9, ExecutionPayloadBid_parent_block_hash
    COPY32  t5, t6
.endm

/*
 * s1 seen, s2 store, s3 signed bid, s4 current_time_ms, s5 head, s6 the parent's state, then the bid's,
 * s7 scratch, s8 result, s9 the bid, s10 the parent's node, then the builder.
 * Locals: L the best bid key (128), L+128 the bid count key (128), L+256 bid_state, L+264 parent_envelope,
 * L+272 an epoch, L+280 max_blobs_per_block, L+288 the proposal epoch, L+296 a root (32), L+328 the
 * preferences, L+336 the parent's gas_limit, L+344 out.
 */
SPEC_FUNCTION validate_execution_payload_bid_gossip
    ENTER (352 + 48)
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    ld      s4, 0(a3)
    mv      s5, a4
    mv      s6, a5
    sd      a6, (L + 256)(sp)
    sd      a7, (L + 264)(sp)
    ld      s7, (400 + 96)(sp)              # the ninth and tenth arguments
    ld      s8, (400 + 96 + 8)(sp)
    sd      zero, 0(s8)
    NEED_SCRATCH_FIXED s7, 9f
    PART    s9, t0, s3, SignedExecutionPayloadBid_message
    BEST_BID_KEY
    mv      a0, s1
    addi    a1, sp, L
    FIND_SEEN_ROOT (L + 352)
    beqz    a0, 1f
    ld      t0, SeenRoot_value(a0)
    ld      t1, ExecutionPayloadBid_value(s9)
    bgeu    t0, t1, 4f
1:  ld      a1, ExecutionPayloadBid_slot(s9)    # [IGNORE] the current or the next slot: slot - 1 raises for slot 0
    beqz    a1, 10f
    mv      a0, s2
    mv      a2, s4
    call    lantern_is_current_or_next_slot
    beqz    a0, 4f
    ld      t0, ExecutionPayloadBid_slot(s9)    # [IGNORE] after the payload attestation due time of the slot before
    addi    t0, t0, -1
    SLOT_TIME t1, s2, t0
    LDQ     t2, s2, Store_config + CONFIG_PAYLOAD_ATTESTATION_DUE_BPS  # get_payload_attestation_due_ms()
    LDQ     t3, s2, Store_config + CONFIG_SLOT_DURATION_MS
    mulhu   t4, t2, t3
    bnez    t4, 10f
    mul     t2, t2, t3
    li      t4, BASIS_POINTS / 2
    add     t2, t2, t4
    bltu    t2, t4, 10f
    li      t4, BASIS_POINTS
    divu    t2, t2, t4
    add     t1, t1, t2
    bltu    t1, t2, 10f
    bltu    s4, t1, 4f
    ld      t0, ExecutionPayloadBid_execution_payment(s9)  # [REJECT] execution_payment is 0
    bnez    t0, 5f
    addi    t5, s9, ExecutionPayloadBid_block_hash  # [REJECT] block_hash != parent_block_hash
    addi    t6, s9, ExecutionPayloadBid_parent_block_hash
    NE32    t5, t6, 2f
    j       5f
2:  ld      t0, ExecutionPayloadBid_slot(s9)    # [REJECT] at most get_blob_parameters(proposal_epoch).max_blobs_per_block commitments
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    sd      t0, (L + 288)(sp)
    addi    a0, sp, L + 288
    addi    a1, s2, Store_config
    addi    a2, sp, L + 272
    call    lantern_get_blob_parameters
    LDQ     t0, s9, ExecutionPayloadBid_blob_kzg_commitments + 8
    ld      t1, (L + 280)(sp)
    bltu    t1, t0, 5f
    mv      a0, s2                          # [IGNORE] the parent block is known
    mv      a1, s1
    addi    a2, s9, ExecutionPayloadBid_parent_block_root
    LOOKUP_BLOCK 304
    beqz    a1, 4f
    ld      t0, ExecutionPayloadBid_slot(s9)    # [REJECT] bid.slot > the parent's slot
    bgeu    a3, t0, 5f
    li      t0, 2                           # [IGNORE] the parent has been imported
    bne     a1, t0, 4f
    mv      s10, a0
    LDQ     t0, s6, BeaconState_slot        # [IGNORE] proposal_epoch <= get_current_epoch(state) + MIN_SEED_LOOKAHEAD
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    sd      t0, (L + 272)(sp)
    addi    t0, t0, MIN_SEED_LOOKAHEAD
    ld      t1, (L + 288)(sp)
    bltu    t0, t1, 4f
    SEEN_ROOT_AT L + 128, SEEN_ROOT_PREFERENCES    # [IGNORE] the preferences for (bid.slot, dependent_root) have been seen
    ld      t0, ExecutionPayloadBid_slot(s9)
    sd      t0, (L + 128 + SeenRoot_slot)(sp)
    ld      t1, (L + 288)(sp)               # dependent_root = get_shuffling_dependent_root(store, parent_block_root, proposal_epoch)
    li      t0, MIN_SEED_LOOKAHEAD
    li      a2, 0
    bltu    t1, t0, 11f
    sub     a2, t1, t0
11: slli    a2, a2, LOG2_SLOTS_PER_EPOCH
    beqz    a2, 13f
    addi    a2, a2, -1
13: mv      a0, s2
    mv      a1, s10
    ANCESTOR_AT (L + 352)
    bnez    a0, 6f
    NODE    t0, s2, a1
    addi    t5, sp, L + 128 + SeenRoot_root
    addi    t6, t0, BlockNode_root
    COPY32  t5, t6
    mv      a0, s1
    addi    a1, sp, L + 128
    FIND_SEEN_ROOT (L + 352)
    beqz    a0, 4f
    sd      a0, (L + 328)(sp)
    ld      t0, SeenRoot_fee_recipient(a0)  # [IGNORE] bid.fee_recipient == the preferences' fee_recipient
    ld      t1, ExecutionPayloadBid_fee_recipient(s9)
    bne     t0, t1, 4f
    ld      t0, (SeenRoot_fee_recipient + 8)(a0)
    ld      t1, (ExecutionPayloadBid_fee_recipient + 8)(s9)
    bne     t0, t1, 4f
    lwu     t0, (SeenRoot_fee_recipient + 16)(a0)
    lwu     t1, (ExecutionPayloadBid_fee_recipient + 16)(s9)
    bne     t0, t1, 4f
    SEEN_ROOT_AT L + 128, SEEN_ROOT_PAYLOAD # [IGNORE] parent_block_hash is a known execution payload
    addi    t5, sp, L + 128 + SeenRoot_hash
    addi    t6, s9, ExecutionPayloadBid_parent_block_hash
    COPY32  t5, t6
    mv      a0, s1
    addi    a1, sp, L + 128
    FIND_SEEN_ROOT (L + 352)
    beqz    a0, 4f
    ld      a0, SeenRoot_value(a0)          # [IGNORE] is_gas_limit_target_compatible
    ld      a1, ExecutionPayloadBid_gas_limit(s9)
    ld      a2, (L + 328)(sp)
    ld      a2, SeenRoot_value(a2)
    call    lantern_is_gas_limit_target_compatible
    bnez    a0, 6f
    beqz    a1, 4f
    /* Resolve bid compatibility at L+296 with the answer at L+360.
     * The vote query reuses both seen keys. Rebuild them before updating Seen. */
    ld      t0, 0(s5)
    NODE    s4, s2, t0
    sd      zero, (L + 296)(sp)
    sd      zero, (L + 304)(sp)
    sd      zero, (L + 312)(sp)
    sd      zero, (L + 320)(sp)
    sd      zero, (L + 328)(sp)
    sd      zero, (L + 336)(sp)
    sd      zero, (L + 344)(sp)
    sd      zero, (L + 352)(sp)
    li      t0, 1
    addi    t5, s9, ExecutionPayloadBid_parent_block_root
    addi    t6, s4, BlockNode_parent_root
    NE32    t5, t6, 83f
    sd      t0, (L + 296)(sp)
83: addi    t5, s9, ExecutionPayloadBid_parent_block_hash
    addi    t6, s4, BlockNode_parent_block_hash
    NE32    t5, t6, 85f
    sd      t0, (L + 304)(sp)
    ld      t1, (L + 296)(sp)
    beqz    t1, 85f
    ld      t1, BlockNode_slot(s4)
    addi    t1, t1, 1
    beqz    t1, 10f
    ld      t2, ExecutionPayloadBid_slot(s9)
    bne     t1, t2, 89f
    sd      t0, (L + 312)(sp)
    ld      t1, BlockNode_timely(s4)
    andi    t1, t1, (1 << ATTESTATION_TIMELINESS_INDEX)
    bnez    t1, 84f
    sd      t0, (L + 320)(sp)
    j       89f
84: mv      a0, s2
    ld      a1, 0(s5)
    call    lantern_is_proposer_equivocation
    sd      a0, (L + 328)(sp)
    j       89f
85: addi    t5, s9, ExecutionPayloadBid_parent_block_root
    addi    t6, s4, BlockNode_root
    NE32    t5, t6, 89f
    sd      t0, (L + 336)(sp)
    mv      t2, s4
    ld      t1, 8(s5)
    ld      a2, ExecutionPayloadBid_slot(s9)
    BUILD_ON_FULL 6f
    sd      a0, (L + 344)(sp)
    addi    t5, s9, ExecutionPayloadBid_parent_block_hash
    addi    t6, s4, BlockNode_block_hash
    NE32    t5, t6, 89f
    li      t0, 1
    sd      t0, (L + 352)(sp)
89: addi    a0, sp, L + 296
    addi    a1, sp, L + 360
    call    lantern_is_bid_compatible_with_head
    bnez    a0, 6f
    ld      t0, (L + 360)(sp)
    beqz    t0, 4f
    mv      a0, s6                          # [REJECT] bid.prev_randao == get_randao_mix(state, get_current_epoch(state))
    addi    a1, sp, L + 272
    addi    a2, sp, L + 296
    call    lantern_get_randao_mix
    bnez    a0, 6f
    addi    t5, s9, ExecutionPayloadBid_prev_randao
    addi    t6, sp, L + 296
    NE32    t5, t6, 5f
    ld      s6, (L + 256)(sp)               # state = bid_state: the parent's state after process_slots(state, bid.slot)
    ld      t0, ExecutionPayloadBid_builder_index(s9)  # [REJECT] the builder index is valid
    PART    s10, t1, s6, BeaconState_builders
    bgeu    t0, t1, 5f
    li      t1, Builder__mem
    mul     t0, t0, t1
    add     s10, s10, t0
    lbu     t0, Builder_version(s10)        # [REJECT] a payload builder
    li      t1, PAYLOAD_BUILDER_VERSION
    bne     t0, t1, 5f
    mv      a0, s6                          # [REJECT] is_active_builder
    addi    a1, s9, ExecutionPayloadBid_builder_index
    addi    a2, sp, L + 344
    call    lantern_is_active_builder
    bnez    a0, 6f
    ld      t0, (L + 344)(sp)
    beqz    t0, 5f
    SEEN_ROOT_AT L + 128, SEEN_ROOT_BID_COUNT   # [IGNORE] the builder's bids for (slot, parent_block_hash, parent_block_root) are below its limit
    ld      t0, ExecutionPayloadBid_slot(s9)
    sd      t0, (L + 128 + SeenRoot_slot)(sp)
    sd      t0, (L + 128 + SeenRoot_keep)(sp)
    ld      t0, ExecutionPayloadBid_builder_index(s9)
    sd      t0, (L + 128 + SeenRoot_index)(sp)
    addi    t5, sp, L + 128 + SeenRoot_root
    addi    t6, s9, ExecutionPayloadBid_parent_block_root
    COPY32  t5, t6
    addi    t5, sp, L + 128 + SeenRoot_hash
    addi    t6, s9, ExecutionPayloadBid_parent_block_hash
    COPY32  t5, t6
    mv      a0, s6
    addi    a1, s9, ExecutionPayloadBid_builder_index
    addi    a2, sp, L + 344
    call    lantern_get_builder_bid_limit
    bnez    a0, 6f
    mv      a0, s1
    addi    a1, sp, L + 128
    FIND_SEEN_ROOT (L + 352)
    li      t0, 0                           # a Counter: 0 for a key with no entry
    beqz    a0, 3f
    ld      t0, SeenRoot_value(a0)
3:  ld      t1, (L + 344)(sp)
    bgeu    t0, t1, 4f
    mv      a0, s6                          # [IGNORE] can_builder_cover_bid
    addi    a1, s9, ExecutionPayloadBid_builder_index
    addi    a2, s9, ExecutionPayloadBid_value
    addi    a3, sp, L + 344
    call    lantern_can_builder_cover_bid
    bnez    a0, 6f
    ld      t0, (L + 344)(sp)
    beqz    t0, 4f
    PART    t0, t1, s6, BeaconState_latest_execution_payload_bid   # [IGNORE] the parent's payload does not exit the builder
    addi    t5, s9, ExecutionPayloadBid_parent_block_hash
    addi    t6, t0, ExecutionPayloadBid_block_hash
    NE32    t5, t6, 20f
    ld      t0, (L + 264)(sp)               # envelope = store.payloads[bid.parent_block_root]
    li      a0, LANTERN_INVALID_PARENT_PAYLOAD
    beqz    t0, 6f
    PART    t2, t1, t0, SignedExecutionPayloadEnvelope_message
    PART    t0, t1, t2, ExecutionPayloadEnvelope_execution_requests
    PART    t2, t1, t0, ExecutionRequests_builder_exits
    mv      t0, t2
12: beqz    t1, 20f
    addi    t5, t0, BuilderExitRequest_pubkey   # request.pubkey == builder.pubkey: the request is 4-aligned
    addi    t6, s10, Builder_pubkey
    NE48W   t5, t6, 13f
    addi    t5, t0, BuilderExitRequest_source_address   # request.source_address == builder.execution_address, a byte at a time
    addi    t6, s10, Builder_execution_address
    li      t2, 20
14: lbu     t3, 0(t5)
    lbu     t4, 0(t6)
    bne     t3, t4, 13f
    addi    t5, t5, 1
    addi    t6, t6, 1
    addi    t2, t2, -1
    bnez    t2, 14b
    j       4f
13: addi    t0, t0, BuilderExitRequest__mem
    addi    t1, t1, -1
    j       12b
20: mv      a0, s6                          # [REJECT] verify_execution_payload_bid_signature
    mv      a1, s3
    addi    a2, s2, Store_config
    mv      a3, s7
    addi    a4, sp, L + 344
    call    lantern_verify_execution_payload_bid_signature
    CHECK_STATUS s8, 7f, 8f
    ld      t0, (L + 344)(sp)
    beqz    t0, 5f
    addi    a0, s1, Seen_headers            # room for the count and the best bid
    addi    a1, sp, L + 344
    call    lantern_seen_root_room
    ld      a0, (L + 344)(sp)
    li      t0, 2
    bltu    a0, t0, 9f
    mv      a0, s1                          # seen.execution_payload_bid_counts[bid_key] += 1
    addi    a1, sp, L + 128
    FIND_SEEN_ROOT (L + 352)
    beqz    a0, 21f
    ld      t0, SeenRoot_value(a0)
    addi    t0, t0, 1
    sd      t0, SeenRoot_value(a0)
    j       22f
21: li      t0, 1
    sd      t0, (L + 128 + SeenRoot_value)(sp)
    mv      a0, s1
    addi    a1, sp, L + 128
    call    lantern_seen_add_root
22: BEST_BID_KEY
    mv      a0, s1                          # seen.best_execution_payload_bid[best_bid_key] = bid.value
    addi    a1, sp, L
    FIND_SEEN_ROOT (L + 352)
    ld      t0, ExecutionPayloadBid_value(s9)
    beqz    a0, 23f
    sd      t0, SeenRoot_value(a0)
    j       8f
23: sd      t0, (L + SeenRoot_value)(sp)
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_seen_add_root
    j       8f
10: li      a0, LANTERN_INVALID_OVERFLOW
    j       6f
4:  li      a0, LANTERN_GOSSIP_IGNORE
    j       6f
5:  li      a0, LANTERN_GOSSIP_REJECT
6:  sd      a0, 0(s8)
8:  li      a0, LANTERN_OK
7:  LEAVE (352 + 48)
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE (352 + 48)
SPEC_END validate_execution_payload_bid_gossip

.endif

.if FORK >= FORK_FULU

/* ---------------------------------------------------------------- Gossip: proposer_preferences */

/*
 * s1 seen, s2 store, s3 signed preferences, s4 current_time_ms, s5 head, s6 dependent state,
 * s7 scratch, s8 result, s9 lookahead_start_slot, s10 the preferences.
 * Locals: L the key (128), L+128 the proposal epoch, L+136 the fork version, L+144 the domain (32),
 * L+176 the domain type, L+184 the dependent node.
 */
SPEC_FUNCTION validate_proposer_preferences_gossip
    ENTER 336
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    ld      s4, 0(a3)
    mv      s5, a4
    mv      s6, a5
    mv      s7, a6
    mv      s8, a7
    sd      zero, 0(s8)
    NEED_SCRATCH_FIXED s7, 9f
    addi    s10, s3, SignedProposerPreferences_message
    SEEN_ROOT_AT L, SEEN_ROOT_PREFERENCES   # [IGNORE] the first preferences for (proposal_slot, dependent_root)
    ld      t0, ProposerPreferences_proposal_slot(s10)
    sd      t0, (L + SeenRoot_slot)(sp)
    sd      t0, (L + SeenRoot_keep)(sp)
    addi    t5, sp, L + SeenRoot_root
    addi    t6, s10, ProposerPreferences_dependent_root
    COPY32  t5, t6
    mv      a0, s1
    addi    a1, sp, L
    FIND_SEEN_ROOT (L + 192)
    bnez    a0, 4f
    ld      t0, ProposerPreferences_proposal_slot(s10) # [IGNORE] the proposal epoch is at or after the gloas fork
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    sd      t0, (L + 128)(sp)
    LDQ     t1, s2, Store_config + CONFIG_GLOAS_FORK_EPOCH
    bltu    t0, t1, 4f
    mv      a0, s2                          # [IGNORE] the proposal slot has not started
    ld      a1, ProposerPreferences_proposal_slot(s10)
    mv      a2, s4
    call    lantern_is_past_slot
    bnez    a0, 4f
    ld      t0, (L + 128)(sp)               # [IGNORE] the proposer is known: lookahead_start_slot is not in the future
    li      t1, MIN_SEED_LOOKAHEAD
    li      s9, 0
    bltu    t0, t1, 1f
    sub     s9, t0, t1
1:  slli    s9, s9, LOG2_SLOTS_PER_EPOCH
    mv      a0, s2
    mv      a1, s9
    mv      a2, s4
    call    lantern_is_future_slot
    bnez    a0, 4f
    mv      a0, s2                          # [IGNORE] the dependent block has been seen and passes validation
    mv      a1, s1
    addi    a2, s10, ProposerPreferences_dependent_root
    LOOKUP_BLOCK 240
    li      t0, 2
    bne     a1, t0, 4f
    sd      a0, (L + 184)(sp)
    mv      a2, s9                          # [REJECT] its slot is at or below compute_shuffling_dependent_slot
    beqz    a2, 2f
    addi    a2, a2, -1
2:  bltu    a2, a3, 5f
    mv      a1, a0                          # [IGNORE] is_valid_dependent_root
    mv      a0, s2
    ld      a3, 0(s5)
    call    lantern_is_valid_dependent_root
    beqz    a0, 4f
    ld      t0, ProposerPreferences_proposal_slot(s10) # [REJECT] state.proposer_lookahead[proposal_slot - lookahead_start_slot]
    sub     t0, t0, s9
    ADDQ    t1, s6, BeaconState_proposer_lookahead
    slli    t0, t0, 3
    add     t1, t1, t0
    ld      t1, 0(t1)
    ld      t2, ProposerPreferences_validator_index(s10)
    bne     t1, t2, 5f
.if FORK >= FORK_GLOAS
    addi    a0, sp, L + 128                 # [REJECT] the signature: compute_domain(DOMAIN_PROPOSER_PREFERENCES,
    addi    a1, s2, Store_config            # compute_fork_version(proposal_epoch), state.genesis_validators_root)
    addi    a2, sp, L + 136
    call    lantern_compute_fork_version
    bnez    a0, 6f
.else
    ADDQ    t1, s2, Store_config + CONFIG_GLOAS_FORK_VERSION  # [REJECT] the signature; fulu: GLOAS_FORK_VERSION,
    lw      t0, 0(t1)                       # compute_fork_version of a proposal epoch of gloas
    sw      t0, (L + 136)(sp)
.endif
    li      t0, DOMAIN_PROPOSER_PREFERENCES
    sw      t0, (L + 176)(sp)
    addi    a0, sp, L + 176
    addi    a1, sp, L + 136
    ADDQ    a2, s6, BeaconState_genesis_validators_root
    mv      a3, s7
    addi    a4, sp, L + 144
    call    lantern_compute_domain
    bnez    a0, 7f
    ld      t0, ProposerPreferences_validator_index(s10)
    VALIDATOR_AT t1, s6, t0, 5f
    addi    a0, sp, L + 144
    ADDRESS a1, lantern_type_ProposerPreferences
    mv      a2, s10
    addi    a3, t1, Validator_pubkey
    addi    a4, s3, SignedProposerPreferences_signature
    mv      a5, s7
    call    lantern_verify_with_domain
    CHECK_STATUS s8, 7f, 8f
    beqz    a1, 5f
    addi    a0, s1, Seen_headers            # seen.proposer_preferences[prefs_key] = preferences
    addi    a1, sp, L + 184
    call    lantern_seen_root_room
    ld      a0, (L + 184)(sp)
    beqz    a0, 9f
    ld      t0, ProposerPreferences_target_gas_limit(s10)
    sd      t0, (L + SeenRoot_value)(sp)
    ld      t0, ProposerPreferences_fee_recipient(s10)
    sd      t0, (L + SeenRoot_fee_recipient)(sp)
    ld      t0, (ProposerPreferences_fee_recipient + 8)(s10)
    sd      t0, (L + SeenRoot_fee_recipient + 8)(sp)
    lwu     t0, (ProposerPreferences_fee_recipient + 16)(s10)
    sw      t0, (L + SeenRoot_fee_recipient + 16)(sp)
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_seen_add_root
    j       8f
4:  li      a0, LANTERN_GOSSIP_IGNORE
    j       6f
5:  li      a0, LANTERN_GOSSIP_REJECT
6:  sd      a0, 0(s8)
8:  li      a0, LANTERN_OK
7:  LEAVE 336
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 336
SPEC_END validate_proposer_preferences_gossip
.endif

RODATA
.p2align 3
.Lseen_root_zero_size:
.quad SeenRoot__mem
.text
