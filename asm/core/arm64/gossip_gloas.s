/*
 * The gloas gossip validations of the execution payload, the payload attestation message, the bid and the
 * proposer preferences, and their helpers, ARM64; from fulu those of the proposer preferences, for the
 * messages of the epoch before the gloas fork.
 * Requirements: docs/reference/networking.md.
 */

.if FORK >= FORK_FULU

/* ---------------------------------------------------------------- Helpers */

/* x0 = is_past_slot(store x0, slot x1, current_time_ms x2). A leaf; uses x3, x16, x17. */
LOCAL_FUNCTION lantern_is_past_slot
    UNWIND_END_PROLOGUE
    SLOT_TIME x3, x0, x1
    WITH_DISPARITY x3, x0, x3
    cmp     x2, x3
    cset    x0, hi
    ret
END_FUNCTION lantern_is_past_slot

/* The SeenRoot at sp + at: every byte 0, then kind k. Uses x0-x17. */
.macro SEEN_ROOT_AT at, k
    add     x0, sp, #(\at)
    ZERO_LENGTH x0, .Lseen_root_zero_size
    mov     x9, #\k
    str     x9, [sp, #((\at) + SeenRoot_kind)]
.endm

/* Branch to fail when scratch s has fewer than LANTERN_SCRATCH_FIXED bytes. Uses x9, x10. */
.macro NEED_SCRATCH_FIXED s, fail
    ldr     x9, [\s]
    MOVQ    x10, LANTERN_SCRATCH_FIXED
    cmp     x9, x10
    b.lo    \fail
.endm

.endif

.if FORK >= FORK_GLOAS

/* x0 = is_current_or_next_slot(store x0, slot x1, current_time_ms x2), for a slot that is not 0. Locals: sp+16 store, slot, time. */
LOCAL_FUNCTION lantern_is_current_or_next_slot
    FRAME 32
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    mov     x3, x2                          /* is_current_slot(store, slot, current_time_ms) */
    mov     x2, #0
    bl      lantern_is_within_slot_range
    cbnz    x0, 1f
    ldp     x0, x1, [sp, #16]               /* is_current_slot(store, slot - 1, current_time_ms) */
    sub     x1, x1, #1
    mov     x2, #0
    ldr     x3, [sp, #32]
    bl      lantern_is_within_slot_range
1:  UNFRAME 32
END_FUNCTION lantern_is_current_or_next_slot

/*
 * x0 = status, x1 = is_gas_limit_target_compatible(parent_gas_limit x0, gas_limit x1, target_gas_limit x2).
 * A leaf; uses x3-x5.
 */
LOCAL_FUNCTION lantern_is_gas_limit_target_compatible
    UNWIND_END_PROLOGUE
    lsr     x3, x0, #10                     /* max_gas_limit_difference = saturating_sub(parent_gas_limit // 1024, 1) */
    subs    x3, x3, #1
    csel    x3, x3, xzr, hs
    sub     x4, x0, x3                      /* min_gas_limit */
    adds    x5, x0, x3                      /* max_gas_limit */
    b.cs    9f
    cmp     x2, x4
    b.lo    1f
    cmp     x2, x5
    b.hi    2f
    cmp     x1, x2                          /* gas_limit == target_gas_limit */
    b       3f
1:  cmp     x1, x4                          /* gas_limit == min_gas_limit */
    b       3f
2:  cmp     x1, x5                          /* gas_limit == max_gas_limit */
3:  cset    x1, eq
    mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_is_gas_limit_target_compatible

/*
 * x0 = get_builder_bid_limit(state x0, builder_index* x1, limit* x2).
 * Frame words after FP/LR: index, pending amount, state pointer, limit pointer.
 */
LOCAL_FUNCTION lantern_get_builder_bid_limit
    FRAME 32
    str     x0, [sp, #32]
    str     x2, [sp, #40]
    ldr     x1, [x1]
    str     x1, [sp, #16]
    add     x1, sp, #16
    add     x2, sp, #24
    bl      lantern_get_pending_balance_to_withdraw_for_builder
    cbnz    x0, 9f
    ldr     x9, [sp, #32]
    ldr     x10, [sp, #16]
    PART    x11, x12, x9, BeaconState_builders
    mov     x12, #Builder__mem
    madd    x11, x10, x12, x11
    ldr     x11, [x11, #Builder_balance]    /* saturating_sub(balance, pending_withdrawals_amount) // ETH_TO_GWEI */
    ldr     x12, [sp, #24]
    subs    x11, x11, x12
    csel    x11, x11, xzr, hs
    MOVQ    x12, ETH_TO_GWEI
    udiv    x1, x11, x12
    ldr     x9, [sp, #40]
    str     x1, [x9]
    mov     x0, #LANTERN_OK
9:  UNFRAME 32
END_FUNCTION lantern_get_builder_bid_limit

/*
 * x0 = status, x1 = get_max_payload_gas_limit(store x0, node x1): the gas limit of a node is its bid's,
 * which is its payload's once the payload is verified. A leaf; uses x2-x5, x16, x17.
 */
LOCAL_FUNCTION lantern_get_max_payload_gas_limit
    UNWIND_END_PROLOGUE
    NODE    x2, x0, x1
    ldr     x3, [x2, #BlockNode_gas_limit]  /* bid.gas_limit */
1:  ldr     x4, [x2, #BlockNode_parent]     /* while block.parent_root in store.blocks */
    cmn     x4, #1
    b.eq    8f
    ldr     x5, [x2, #BlockNode_parent_payload]     /* is_parent_node_full(store, block) */
    NODE    x2, x0, x4
    cmp     x5, #PAYLOAD_STATUS_FULL
    b.ne    1b
    ldr     x5, [x2, #BlockNode_payload_verified]   /* store.payloads[block.parent_root] */
    cbz     x5, 7f
    ldr     x3, [x2, #BlockNode_gas_limit]  /* parent_gas_limit + saturating_sub(parent_gas_limit // 1024, 1) */
    lsr     x4, x3, #10
    subs    x4, x4, #1
    csel    x4, x4, xzr, hs
    adds    x3, x3, x4
    b.cs    6f
8:  mov     x1, x3
    mov     x0, #LANTERN_OK
    ret
7:  mov     x0, #LANTERN_INVALID_PARENT_PAYLOAD
    ret
6:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_get_max_payload_gas_limit

/*
 * x0 = is_bid_compatible_with_head(store x0, bid x1) for the ForkChoiceNode x2 of get_head(store).
 * x19 store, x20 bid, x21 head, x22 the head's BlockNode, x23 builds_on_parent_block, x24 builds_on_parent_payload.
 */
LOCAL_FUNCTION lantern_is_bid_compatible_with_head
    ENTER 0
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x9, [x21]
    NODE    x22, x19, x9
    mov     x23, #0                         /* builds_on_parent_block = bid.parent_block_root == head_block.parent_root */
    add     x14, x20, #ExecutionPayloadBid_parent_block_root
    add     x15, x22, #BlockNode_parent_root
    NE32    x14, x15, 1f
    mov     x23, #1
1:  mov     x24, #0                         /* builds_on_parent_payload = bid.parent_block_hash == head_bid.parent_block_hash */
    add     x14, x20, #ExecutionPayloadBid_parent_block_hash
    add     x15, x22, #BlockNode_parent_block_hash
    NE32    x14, x15, 2f
    mov     x24, #1
2:  and     x9, x23, x24
    cbz     x9, 3f
    ldr     x9, [x22, #BlockNode_slot]      /* bid_slot_ok = head_block.slot + 1 == bid.slot */
    add     x9, x9, #1
    ldr     x10, [x20, #ExecutionPayloadBid_slot]
    cmp     x9, x10
    b.ne    8f
    ldr     x9, [x22, #BlockNode_timely]    /* head_late = is_head_late(store, head_node.root) */
    tst     x9, #(1 << ATTESTATION_TIMELINESS_INDEX)
    b.eq    9f
    mov     x0, x19                         /* or proposer_equivocation */
    ldr     x1, [x21]
    bl      lantern_is_proposer_equivocation
    b       7f
3:  add     x14, x20, #ExecutionPayloadBid_parent_block_root   /* bid.parent_block_root != head_node.root: False */
    add     x15, x22, #BlockNode_root
    NE32    x14, x15, 8f
    mov     x0, x19                         /* should_build_on_full(store, head_node, bid.slot) */
    mov     x1, x21
    ldr     x2, [x20, #ExecutionPayloadBid_slot]
    bl      lantern_should_build_on_full
    cbz     x0, 4f
    add     x14, x20, #ExecutionPayloadBid_parent_block_hash   /* builds_on_head_payload */
    add     x15, x22, #BlockNode_block_hash
    NE32    x14, x15, 8f
    b       9f
4:  mov     x0, x24                         /* builds_on_parent_payload */
    b       7f
8:  mov     x0, #0
    b       7f
9:  mov     x0, #1
7:  LEAVE 0
END_FUNCTION lantern_is_bid_compatible_with_head

/* ---------------------------------------------------------------- Gossip: execution_payload */

/*
 * x19 seen, x20 store, x21 signed envelope, x22 block state, x23 scratch, x24 result, x25 envelope,
 * x26 payload, x27 the bid, x28 scratch size.
 * Locals: L the envelope key (128), L+128 a root (32), L+160 a withdrawal list, L+168 a time,
 * L+176 a root (32), L+208 out, L+216 the block's node.
 */
SPEC_FUNCTION validate_execution_payload_envelope_gossip
    ENTER (224 + 48)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    str     xzr, [x24]
    NEED_SCRATCH_FIXED x23, 9f
    ldr     x28, [x23]
    PART    x25, x9, x21, SignedExecutionPayloadEnvelope_message
    PART    x26, x9, x25, ExecutionPayloadEnvelope_payload
    SEEN_ROOT_AT L, SEEN_ROOT_ENVELOPE      /* [IGNORE] the first envelope for (block_root, builder_index) */
    ldr     x9, [x25, #ExecutionPayloadEnvelope_builder_index]
    str     x9, [sp, #(L + SeenRoot_index)]
    ldr     x9, [x26, #ExecutionPayload_slot_number]
    str     x9, [sp, #(L + SeenRoot_keep)]
    add     x14, sp, #(L + SeenRoot_root)
    add     x15, x25, #ExecutionPayloadEnvelope_beacon_block_root
    COPY32  x14, x15
    mov     x0, x19
    add     x1, sp, #L
    FIND_SEEN_ROOT (L + 224)
    cbnz    x0, 4f
    mov     x0, x20                         /* [IGNORE] the block has been seen; [REJECT] it passes validation */
    mov     x1, x19
    add     x2, x25, #ExecutionPayloadEnvelope_beacon_block_root
    bl      lantern_block_lookup
    cbz     x1, 4f
    cmp     x1, #2
    b.ne    5f
    str     x0, [sp, #(L + 216)]
    /* Finalized epoch overflow is a protocol exception. */
    add     x0, x20, #(Store_finalized_checkpoint + Checkpoint_epoch)
    add     x1, sp, #(L + 168)
    bl      lantern_finalized_slot
    ldr     x0, [sp, #(L + 168)]
    cmn     x0, #1
    b.ne    90f
    mov     x0, #LANTERN_INVALID_OVERFLOW
    b       6f
90:
    ldr     x9, [x26, #ExecutionPayload_slot_number]
    cmp     x9, x0
    b.lo    4f
    ldr     x9, [sp, #(L + 216)]
    NODE    x9, x20, x9
    PART    x27, x10, x22, BeaconState_latest_execution_payload_bid    /* bid = block.body.signed_execution_payload_bid.message */
    ldr     x10, [x9, #BlockNode_slot]      /* [REJECT] block.slot == payload.slot_number */
    str     x10, [sp, #(L + 168)]
    ldr     x11, [x26, #ExecutionPayload_slot_number]
    cmp     x10, x11
    b.ne    5f
    add     x14, x25, #ExecutionPayloadEnvelope_parent_beacon_block_root   /* [REJECT] == block.parent_root */
    add     x15, x9, #BlockNode_parent_root
    NE32    x14, x15, 5f
    ldr     x9, [x25, #ExecutionPayloadEnvelope_builder_index]  /* [REJECT] the bid's builder */
    ldr     x10, [x27, #ExecutionPayloadBid_builder_index]
    cmp     x9, x10
    b.ne    5f
    add     x14, x26, #ExecutionPayload_prev_randao     /* [REJECT] the bid's prev_randao */
    add     x15, x27, #ExecutionPayloadBid_prev_randao
    NE32    x14, x15, 5f
    ldr     x9, [x26, #ExecutionPayload_gas_limit]      /* [REJECT] the bid's gas_limit */
    ldr     x10, [x27, #ExecutionPayloadBid_gas_limit]
    cmp     x9, x10
    b.ne    5f
    add     x14, x26, #ExecutionPayload_block_hash      /* [REJECT] the bid's block_hash */
    add     x15, x27, #ExecutionPayloadBid_block_hash
    NE32    x14, x15, 5f
    ADDRESS x0, lantern_type_ExecutionRequests         /* [REJECT] the bid's execution_requests_root */
    PART    x1, x9, x25, ExecutionPayloadEnvelope_execution_requests
    mov     x2, x23
    add     x3, sp, #(L + 128)
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
    add     x14, x27, #ExecutionPayloadBid_execution_requests_root
    add     x15, sp, #(L + 128)
    NE32    x14, x15, 5f
    PART    x0, x9, x25, ExecutionPayloadEnvelope_execution_requests  /* [REJECT] verify_execution_requests_limits */
    bl      lantern_verify_execution_requests_limits
    cbnz    x0, 6f
    LDQ     x9, x26, ExecutionPayload_withdrawals + 8   /* [REJECT] at most MAX_WITHDRAWALS_PER_PAYLOAD withdrawals */
    cmp     x9, #MAX_WITHDRAWALS_PER_PAYLOAD
    b.hi    5f
    mov     x0, x20                         /* [REJECT] at most get_max_payload_gas_limit // MIN_TRANSACTION_GAS transactions */
    ldr     x1, [sp, #(L + 216)]
    bl      lantern_get_max_payload_gas_limit
    cbnz    x0, 6f
    LDQ     x9, x20, Store_config + CONFIG_MIN_TRANSACTION_GAS
    udiv    x9, x1, x9
    LDQ     x10, x26, ExecutionPayload_transactions + 8
    cmp     x10, x9
    b.hi    5f
    add     x14, x26, #ExecutionPayload_parent_hash     /* [REJECT] payload.parent_hash == state.latest_block_hash */
    ADDQ    x15, x22, BeaconState_latest_block_hash
    NE32    x14, x15, 5f
    ADDQ    x0, x22, BeaconState_genesis_time   /* [REJECT] payload.timestamp == compute_time_at_slot(state.genesis_time, block.slot) */
    add     x1, sp, #(L + 168)
    add     x2, x20, #Store_config
    add     x3, sp, #(L + 168)
    bl      lantern_compute_time_at_slot
    cbnz    x0, 6f
    ldr     x9, [x26, #ExecutionPayload_timestamp]
    ldr     x10, [sp, #(L + 168)]
    cmp     x9, x10
    b.ne    5f
    PART    x9, x10, x26, ExecutionPayload_transactions     /* [REJECT] no empty transaction */
1:  cbz     x10, 2f
    ldr     x11, [x9, #16]
    cbz     x11, 5f
    ldr     x11, [x9]
    add     x9, x9, x11
    sub     x10, x10, #1
    b       1b
2:  ENV_WCOUNT x9, x26, x22                 /* [REJECT] the expected withdrawals: room for the larger list at the end of scratch */
    mov     x10, #Withdrawal__mem
    umulh   x11, x9, x10
    cbnz    x11, 9f
    mul     x9, x9, x10
    MOVQ    x10, LANTERN_SCRATCH_FIXED + LIST_FIXED
    adds    x9, x9, x10
    b.cs    9f
    cmp     x28, x9
    b.lo    9f
    ENV_WROOT x26, ExecutionPayload_withdrawals, L + 128
    ENV_WROOT x22, BeaconState_payload_expected_withdrawals, L + 176
    str     x28, [x23]
    add     x14, sp, #(L + 128)
    add     x15, sp, #(L + 176)
    NE32    x14, x15, 5f
    mov     x0, x26                         /* [REJECT] compute_execution_block_hash(...) == payload.block_hash */
    add     x1, x25, #ExecutionPayloadEnvelope_parent_beacon_block_root
    PART    x2, x9, x25, ExecutionPayloadEnvelope_execution_requests
    mov     x3, x23
    add     x4, sp, #(L + 128)
    bl      lantern_compute_execution_block_hash
    str     x28, [x23]
    cbnz    x0, 7f
    add     x14, x26, #ExecutionPayload_block_hash
    add     x15, sp, #(L + 128)
    NE32    x14, x15, 5f
    mov     x0, x22                         /* [REJECT] verify_execution_payload_envelope_signature */
    mov     x1, x21
    add     x2, x20, #Store_config
    mov     x3, x23
    add     x4, sp, #(L + 208)
    bl      lantern_verify_execution_payload_envelope_signature
    CHECK_STATUS x24, 7f, 8f
    ldr     x9, [sp, #(L + 208)]
    cbz     x9, 5f
    add     x0, x19, #Seen_headers          /* room for the envelope key and the payload */
    add     x1, sp, #(L + 208)
    bl      lantern_seen_root_room
    ldr     x0, [sp, #(L + 208)]
    cmp     x0, #2
    b.lo    9f
    mov     x0, x19                         /* seen.execution_payload_envelopes.add(envelope_key) */
    add     x1, sp, #L
    bl      lantern_seen_add_root
    SEEN_ROOT_AT L, SEEN_ROOT_PAYLOAD       /* seen.execution_payloads[payload.block_hash] = payload: its gas_limit */
    add     x14, sp, #(L + SeenRoot_hash)
    add     x15, x26, #ExecutionPayload_block_hash
    COPY32  x14, x15
    ldr     x9, [x26, #ExecutionPayload_slot_number]
    str     x9, [sp, #(L + SeenRoot_keep)]
    ldr     x9, [x26, #ExecutionPayload_gas_limit]
    str     x9, [sp, #(L + SeenRoot_value)]
    mov     x0, x19
    add     x1, sp, #L
    FIND_SEEN_ROOT (L + 224)
    cbz     x0, 3f
    ldr     x9, [sp, #(L + SeenRoot_value)]
    ldr     x10, [sp, #(L + SeenRoot_keep)]
    str     x9, [x0, #SeenRoot_value]
    str     x10, [x0, #SeenRoot_keep]
    b       8f
3:  mov     x0, x19
    add     x1, sp, #L
    bl      lantern_seen_add_root
    b       8f
4:  mov     x0, #LANTERN_GOSSIP_IGNORE
    b       6f
5:  mov     x0, #LANTERN_GOSSIP_REJECT
6:  str     x0, [x24]
8:  mov     x0, #LANTERN_OK
7:  LEAVE (224 + 48)
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (224 + 48)
SPEC_END validate_execution_payload_envelope_gossip

/* ---------------------------------------------------------------- Gossip: payload_attestation_message */

/*
 * x19 seen, x20 store, x21 message, x22 current_time_ms, x23 head state, x24 scratch, x25 result,
 * x26 data, x27 validator index, x28 data.slot. Locals: L the epoch.
 */
SPEC_FUNCTION validate_payload_attestation_message_gossip
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x22, [x3]
    mov     x23, x4
    mov     x24, x5
    mov     x25, x6
    str     xzr, [x25]
    NEED_SCRATCH x24, x23, 0, 9f
    add     x26, x21, #PayloadAttestationMessage_data
    ldr     x27, [x21, #PayloadAttestationMessage_validator_index]
    ldr     x28, [x26, #PayloadAttestationData_slot]
    lsr     x9, x28, #LOG2_SLOTS_PER_EPOCH  /* [REJECT] the slot is at or after the gloas fork */
    str     x9, [sp, #L]
    LDQ     x10, x20, Store_config + CONFIG_GLOAS_FORK_EPOCH
    cmp     x9, x10
    b.lo    5f
    mov     x0, x19                         /* [IGNORE] the first message from the validator for the slot */
    mov     x1, #SEEN_PAYLOAD_ATTESTATION
    mov     x2, x28
    mov     x3, x27
    mov     x4, #0
    bl      lantern_seen_find_key
    cbnz    x0, 4f
    mov     x0, x20                         /* [IGNORE] is_current_slot */
    mov     x1, x28
    mov     x2, #0
    mov     x3, x22
    bl      lantern_is_within_slot_range
    cbz     x0, 4f
    mov     x0, x20                         /* [IGNORE] the block has been seen; [REJECT] it passes validation */
    mov     x1, x19
    add     x2, x26, #PayloadAttestationData_beacon_block_root
    bl      lantern_block_lookup
    cbz     x1, 4f
    cmp     x1, #2
    b.ne    5f
    cmp     x3, x28                         /* [IGNORE] the block is at the slot */
    b.ne    4f
    LDQ     x9, x23, BeaconState_validators + 8     /* [REJECT] the validator index is valid */
    cmp     x27, x9
    b.hs    5f
    mov     x0, x23                         /* [REJECT] a member of get_ptc(state, data.slot), at the front of scratch */
    add     x1, x26, #PayloadAttestationData_slot
    add     x2, x20, #Store_config
    add     x3, x24, #8
    bl      lantern_get_ptc
    CHECK_STATUS x25, 7f, 8f
    add     x9, x24, #8
    mov     x10, #PTC_SIZE
1:  cbz     x10, 5f
    ldr     x11, [x9], #8
    cmp     x11, x27
    b.eq    2f
    sub     x10, x10, #1
    b       1b
2:  VALIDATOR_AT x9, x23, x27, 5f           /* [REJECT] the signature: DOMAIN_PTC_ATTESTER at the slot's epoch */
    mov     x0, x23
    mov     w1, #DOMAIN_PTC_ATTESTER
    ldr     x2, [sp, #L]
    ADDRESS x3, lantern_type_PayloadAttestationData
    mov     x4, x26
    add     x5, x9, #Validator_pubkey
    add     x6, x21, #PayloadAttestationMessage_signature
    mov     x7, x24
    bl      lantern_verify_signed
    CHECK_STATUS x25, 7f, 8f
    cbz     x1, 5f
    add     x0, x19, #Seen_keys            /* seen.payload_attestation_validators.add(payload_attestation_key) */
    add     x1, sp, #(L + 8)
    bl      lantern_seen_key_room
    ldr     x0, [sp, #(L + 8)]
    cbz     x0, 9f
    mov     x0, x19
    mov     x1, #SEEN_PAYLOAD_ATTESTATION
    mov     x2, x28
    mov     x3, x27
    mov     x4, #0
    bl      lantern_seen_add_key
    b       8f
4:  mov     x0, #LANTERN_GOSSIP_IGNORE
    b       6f
5:  mov     x0, #LANTERN_GOSSIP_REJECT
6:  str     x0, [x25]
8:  mov     x0, #LANTERN_OK
7:  LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END validate_payload_attestation_message_gossip

/* ---------------------------------------------------------------- Gossip: execution_payload_bid */

/*
 * x19 seen, x20 store, x21 signed bid, x22 current_time_ms, x23 head, x24 the parent's state, then the bid's,
 * x25 scratch, x26 result, x27 the bid, x28 the parent's node, then the builder.
 * Locals: L the best bid key (128), L+128 the bid count key (128), L+256 bid_state, L+264 parent_envelope,
 * L+272 an epoch, L+280 max_blobs_per_block, L+288 the proposal epoch, L+296 a root (32), L+328 the
 * preferences, L+336 the parent's gas_limit, L+344 out.
 */
SPEC_FUNCTION validate_execution_payload_bid_gossip
    ENTER (352 + 48)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x22, [x3]
    mov     x23, x4
    mov     x24, x5
    stp     x6, x7, [sp, #(L + 256)]
    ldr     x25, [sp, #(96 + 400)]          /* the ninth and tenth arguments */
    ldr     x26, [sp, #(96 + 400 + 8)]
    str     xzr, [x26]
    NEED_SCRATCH_FIXED x25, 9f
    PART    x27, x9, x21, SignedExecutionPayloadBid_message
    SEEN_ROOT_AT L, SEEN_ROOT_BEST_BID      /* [IGNORE] the highest value bid for (slot, parent_block_hash, parent_block_root) */
    ldr     x9, [x27, #ExecutionPayloadBid_slot]
    str     x9, [sp, #(L + SeenRoot_slot)]
    str     x9, [sp, #(L + SeenRoot_keep)]
    add     x14, sp, #(L + SeenRoot_root)
    add     x15, x27, #ExecutionPayloadBid_parent_block_root
    COPY32  x14, x15
    add     x14, sp, #(L + SeenRoot_hash)
    add     x15, x27, #ExecutionPayloadBid_parent_block_hash
    COPY32  x14, x15
    mov     x0, x19
    add     x1, sp, #L
    FIND_SEEN_ROOT (L + 352)
    cbz     x0, 1f
    ldr     x9, [x0, #SeenRoot_value]
    ldr     x10, [x27, #ExecutionPayloadBid_value]
    cmp     x10, x9
    b.ls    4f
1:  ldr     x1, [x27, #ExecutionPayloadBid_slot]    /* [IGNORE] the current or the next slot: slot - 1 raises for slot 0 */
    cbz     x1, 10f
    mov     x0, x20
    mov     x2, x22
    bl      lantern_is_current_or_next_slot
    cbz     x0, 4f
    ldr     x9, [x27, #ExecutionPayloadBid_slot]    /* [IGNORE] after the payload attestation due time of the slot before */
    sub     x9, x9, #1
    SLOT_TIME x10, x20, x9
    LDQ     x11, x20, Store_config + CONFIG_PAYLOAD_ATTESTATION_DUE_BPS    /* get_payload_attestation_due_ms() */
    LDQ     x12, x20, Store_config + CONFIG_SLOT_DURATION_MS
    umulh   x13, x11, x12
    cbnz    x13, 10f
    mul     x11, x11, x12
    mov     x13, #(BASIS_POINTS / 2)
    adds    x11, x11, x13
    b.cs    10f
    mov     x13, #BASIS_POINTS
    udiv    x11, x11, x13
    adds    x10, x10, x11
    b.cs    10f
    cmp     x22, x10
    b.lo    4f
    ldr     x9, [x27, #ExecutionPayloadBid_execution_payment]  /* [REJECT] execution_payment is 0 */
    cbnz    x9, 5f
    add     x14, x27, #ExecutionPayloadBid_block_hash   /* [REJECT] block_hash != parent_block_hash */
    add     x15, x27, #ExecutionPayloadBid_parent_block_hash
    NE32    x14, x15, 2f
    b       5f
2:  ldr     x9, [x27, #ExecutionPayloadBid_slot]    /* [REJECT] at most get_blob_parameters(proposal_epoch).max_blobs_per_block commitments */
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    str     x9, [sp, #(L + 288)]
    add     x0, sp, #(L + 288)
    add     x1, x20, #Store_config
    add     x2, sp, #(L + 272)
    bl      lantern_get_blob_parameters
    LDQ     x9, x27, ExecutionPayloadBid_blob_kzg_commitments + 8
    ldr     x10, [sp, #(L + 280)]
    cmp     x9, x10
    b.hi    5f
    mov     x0, x20                         /* [IGNORE] the parent block is known */
    mov     x1, x19
    add     x2, x27, #ExecutionPayloadBid_parent_block_root
    bl      lantern_block_lookup
    cbz     x1, 4f
    ldr     x9, [x27, #ExecutionPayloadBid_slot]    /* [REJECT] bid.slot > the parent's slot */
    cmp     x9, x3
    b.ls    5f
    cmp     x1, #2                          /* [IGNORE] the parent has been imported */
    b.ne    4f
    mov     x28, x0
    LDQ     x9, x24, BeaconState_slot       /* [IGNORE] proposal_epoch <= get_current_epoch(state) + MIN_SEED_LOOKAHEAD */
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    str     x9, [sp, #(L + 272)]
    add     x9, x9, #MIN_SEED_LOOKAHEAD
    ldr     x10, [sp, #(L + 288)]
    cmp     x10, x9
    b.hi    4f
    SEEN_ROOT_AT L + 128, SEEN_ROOT_PREFERENCES    /* [IGNORE] the preferences for (bid.slot, dependent_root) have been seen */
    ldr     x9, [x27, #ExecutionPayloadBid_slot]
    str     x9, [sp, #(L + 128 + SeenRoot_slot)]
    ldr     x2, [sp, #(L + 288)]            /* dependent_root = get_shuffling_dependent_root(store, parent_block_root, proposal_epoch) */
    subs    x2, x2, #MIN_SEED_LOOKAHEAD
    csel    x2, x2, xzr, hs
    lsl     x2, x2, #LOG2_SLOTS_PER_EPOCH
    subs    x2, x2, #1
    csel    x2, x2, xzr, hs
    mov     x0, x20
    mov     x1, x28
    mov     x7, #PAYLOAD_STATUS_PENDING
    bl      lantern_ancestor
    cbnz    x0, 6f
    NODE    x9, x20, x1
    add     x14, sp, #(L + 128 + SeenRoot_root)
    add     x15, x9, #BlockNode_root
    COPY32  x14, x15
    mov     x0, x19
    add     x1, sp, #(L + 128)
    FIND_SEEN_ROOT (L + 352)
    cbz     x0, 4f
    str     x0, [sp, #(L + 328)]
    ldp     x9, x10, [x0, #SeenRoot_fee_recipient]  /* [IGNORE] bid.fee_recipient == the preferences' fee_recipient */
    ldr     x11, [x27, #ExecutionPayloadBid_fee_recipient]
    ldr     x12, [x27, #(ExecutionPayloadBid_fee_recipient + 8)]
    cmp     x9, x11
    ccmp    x10, x12, #0, eq
    b.ne    4f
    ldr     w9, [x0, #(SeenRoot_fee_recipient + 16)]
    ldr     w10, [x27, #(ExecutionPayloadBid_fee_recipient + 16)]
    cmp     w9, w10
    b.ne    4f
    SEEN_ROOT_AT L + 128, SEEN_ROOT_PAYLOAD /* [IGNORE] parent_block_hash is a known execution payload */
    add     x14, sp, #(L + 128 + SeenRoot_hash)
    add     x15, x27, #ExecutionPayloadBid_parent_block_hash
    COPY32  x14, x15
    mov     x0, x19
    add     x1, sp, #(L + 128)
    FIND_SEEN_ROOT (L + 352)
    cbz     x0, 4f
    ldr     x0, [x0, #SeenRoot_value]       /* [IGNORE] is_gas_limit_target_compatible */
    ldr     x1, [x27, #ExecutionPayloadBid_gas_limit]
    ldr     x2, [sp, #(L + 328)]
    ldr     x2, [x2, #SeenRoot_value]
    bl      lantern_is_gas_limit_target_compatible
    cbnz    x0, 6f
    cbz     x1, 4f
    mov     x0, x20                         /* [IGNORE] is_bid_compatible_with_head */
    mov     x1, x27
    mov     x2, x23
    bl      lantern_is_bid_compatible_with_head
    cbz     x0, 4f
    mov     x0, x24                         /* [REJECT] bid.prev_randao == get_randao_mix(state, get_current_epoch(state)) */
    add     x1, sp, #(L + 272)
    add     x2, sp, #(L + 296)
    bl      lantern_get_randao_mix
    cbnz    x0, 6f
    add     x14, x27, #ExecutionPayloadBid_prev_randao
    add     x15, sp, #(L + 296)
    NE32    x14, x15, 5f
    ldr     x24, [sp, #(L + 256)]           /* state = bid_state: the parent's state after process_slots(state, bid.slot) */
    ldr     x9, [x27, #ExecutionPayloadBid_builder_index]  /* [REJECT] the builder index is valid */
    PART    x28, x10, x24, BeaconState_builders
    cmp     x9, x10
    b.hs    5f
    mov     x10, #Builder__mem
    madd    x28, x9, x10, x28
    ldrb    w9, [x28, #Builder_version]     /* [REJECT] a payload builder */
    cmp     w9, #PAYLOAD_BUILDER_VERSION
    b.ne    5f
    mov     x0, x24                         /* [REJECT] is_active_builder */
    add     x1, x27, #ExecutionPayloadBid_builder_index
    add     x2, sp, #(L + 344)
    bl      lantern_is_active_builder
    cbnz    x0, 6f
    ldr     x9, [sp, #(L + 344)]
    cbz     x9, 5f
    SEEN_ROOT_AT L + 128, SEEN_ROOT_BID_COUNT   /* [IGNORE] the builder's bids for (slot, parent_block_hash, parent_block_root) are below its limit */
    ldr     x9, [x27, #ExecutionPayloadBid_slot]
    str     x9, [sp, #(L + 128 + SeenRoot_slot)]
    str     x9, [sp, #(L + 128 + SeenRoot_keep)]
    ldr     x9, [x27, #ExecutionPayloadBid_builder_index]
    str     x9, [sp, #(L + 128 + SeenRoot_index)]
    add     x14, sp, #(L + 128 + SeenRoot_root)
    add     x15, x27, #ExecutionPayloadBid_parent_block_root
    COPY32  x14, x15
    add     x14, sp, #(L + 128 + SeenRoot_hash)
    add     x15, x27, #ExecutionPayloadBid_parent_block_hash
    COPY32  x14, x15
    mov     x0, x24
    add     x1, x27, #ExecutionPayloadBid_builder_index
    add     x2, sp, #(L + 344)
    bl      lantern_get_builder_bid_limit
    cbnz    x0, 6f
    mov     x0, x19
    add     x1, sp, #(L + 128)
    FIND_SEEN_ROOT (L + 352)
    mov     x9, #0                          /* a Counter: 0 for a key with no entry */
    cbz     x0, 3f
    ldr     x9, [x0, #SeenRoot_value]
3:  ldr     x10, [sp, #(L + 344)]
    cmp     x9, x10
    b.hs    4f
    mov     x0, x24                         /* [IGNORE] can_builder_cover_bid */
    add     x1, x27, #ExecutionPayloadBid_builder_index
    add     x2, x27, #ExecutionPayloadBid_value
    add     x3, sp, #(L + 344)
    bl      lantern_can_builder_cover_bid
    cbnz    x0, 6f
    ldr     x9, [sp, #(L + 344)]
    cbz     x9, 4f
    PART    x9, x10, x24, BeaconState_latest_execution_payload_bid  /* [IGNORE] the parent's payload does not exit the builder */
    add     x14, x27, #ExecutionPayloadBid_parent_block_hash
    add     x15, x9, #ExecutionPayloadBid_block_hash
    NE32    x14, x15, 20f
    ldr     x9, [sp, #(L + 264)]            /* envelope = store.payloads[bid.parent_block_root] */
    mov     x0, #LANTERN_INVALID_PARENT_PAYLOAD
    cbz     x9, 6f
    PART    x11, x10, x9, SignedExecutionPayloadEnvelope_message
    PART    x9, x10, x11, ExecutionPayloadEnvelope_execution_requests
    PART    x11, x17, x9, ExecutionRequests_builder_exits   /* x17 the requests left: NE32 uses x10-x13 */
    mov     x9, x11
12: cbz     x17, 20f
    add     x14, x9, #BuilderExitRequest_pubkey     /* request.pubkey == builder.pubkey */
    add     x15, x28, #Builder_pubkey
    NE32    x14, x15, 13f
    ldp     x11, x12, [x14, #32]
    ldp     x13, x16, [x15, #32]
    cmp     x11, x13
    ccmp    x12, x16, #0, eq
    b.ne    13f
    add     x14, x9, #BuilderExitRequest_source_address /* request.source_address == builder.execution_address */
    add     x15, x28, #Builder_execution_address
    ldp     x11, x12, [x14]
    ldp     x13, x16, [x15]
    cmp     x11, x13
    ccmp    x12, x16, #0, eq
    b.ne    13f
    ldr     w11, [x14, #16]
    ldr     w13, [x15, #16]
    cmp     w11, w13
    b.eq    4f
13: add     x9, x9, #BuilderExitRequest__mem
    sub     x17, x17, #1
    b       12b
20: mov     x0, x24                         /* [REJECT] verify_execution_payload_bid_signature */
    mov     x1, x21
    add     x2, x20, #Store_config
    mov     x3, x25
    add     x4, sp, #(L + 344)
    bl      lantern_verify_execution_payload_bid_signature
    CHECK_STATUS x26, 7f, 8f
    ldr     x9, [sp, #(L + 344)]
    cbz     x9, 5f
    add     x0, x19, #Seen_headers          /* room for the count and the best bid */
    add     x1, sp, #(L + 344)
    bl      lantern_seen_root_room
    ldr     x0, [sp, #(L + 344)]
    cmp     x0, #2
    b.lo    9f
    mov     x0, x19                         /* seen.execution_payload_bid_counts[bid_key] += 1 */
    add     x1, sp, #(L + 128)
    FIND_SEEN_ROOT (L + 352)
    cbz     x0, 21f
    ldr     x9, [x0, #SeenRoot_value]
    add     x9, x9, #1
    str     x9, [x0, #SeenRoot_value]
    b       22f
21: mov     x9, #1
    str     x9, [sp, #(L + 128 + SeenRoot_value)]
    mov     x0, x19
    add     x1, sp, #(L + 128)
    bl      lantern_seen_add_root
22: mov     x0, x19                         /* seen.best_execution_payload_bid[best_bid_key] = bid.value */
    add     x1, sp, #L
    FIND_SEEN_ROOT (L + 352)
    ldr     x9, [x27, #ExecutionPayloadBid_value]
    cbz     x0, 23f
    str     x9, [x0, #SeenRoot_value]
    b       8f
23: str     x9, [sp, #(L + SeenRoot_value)]
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_seen_add_root
    b       8f
10: mov     x0, #LANTERN_INVALID_OVERFLOW
    b       6f
4:  mov     x0, #LANTERN_GOSSIP_IGNORE
    b       6f
5:  mov     x0, #LANTERN_GOSSIP_REJECT
6:  str     x0, [x26]
8:  mov     x0, #LANTERN_OK
7:  LEAVE (352 + 48)
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (352 + 48)
SPEC_END validate_execution_payload_bid_gossip

.endif

.if FORK >= FORK_FULU

/* ---------------------------------------------------------------- Gossip: proposer_preferences */

/*
 * x19 seen, x20 store, x21 signed preferences, x22 current_time_ms, x23 head, x24 dependent state,
 * x25 scratch, x26 result, x27 lookahead_start_slot, x28 the preferences.
 * Locals: L the key (128), L+128 the proposal epoch, L+136 the fork version, L+144 the domain (32),
 * L+176 the domain type, L+184 the dependent node.
 */
SPEC_FUNCTION validate_proposer_preferences_gossip
    ENTER (192 + 48)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x22, [x3]
    mov     x23, x4
    mov     x24, x5
    mov     x25, x6
    mov     x26, x7
    str     xzr, [x26]
    NEED_SCRATCH_FIXED x25, 9f
    add     x28, x21, #SignedProposerPreferences_message
    SEEN_ROOT_AT L, SEEN_ROOT_PREFERENCES   /* [IGNORE] the first preferences for (proposal_slot, dependent_root) */
    ldr     x9, [x28, #ProposerPreferences_proposal_slot]
    str     x9, [sp, #(L + SeenRoot_slot)]
    str     x9, [sp, #(L + SeenRoot_keep)]
    add     x14, sp, #(L + SeenRoot_root)
    add     x15, x28, #ProposerPreferences_dependent_root
    COPY32  x14, x15
    mov     x0, x19
    add     x1, sp, #L
    FIND_SEEN_ROOT (L + 192)
    cbnz    x0, 4f
    ldr     x9, [x28, #ProposerPreferences_proposal_slot]  /* [IGNORE] the proposal epoch is at or after the gloas fork */
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    str     x9, [sp, #(L + 128)]
    LDQ     x10, x20, Store_config + CONFIG_GLOAS_FORK_EPOCH
    cmp     x9, x10
    b.lo    4f
    mov     x0, x20                         /* [IGNORE] the proposal slot has not started */
    ldr     x1, [x28, #ProposerPreferences_proposal_slot]
    mov     x2, x22
    bl      lantern_is_past_slot
    cbnz    x0, 4f
    ldr     x9, [sp, #(L + 128)]            /* [IGNORE] the proposer is known: lookahead_start_slot is not in the future */
    subs    x9, x9, #MIN_SEED_LOOKAHEAD
    csel    x9, x9, xzr, hs
    lsl     x27, x9, #LOG2_SLOTS_PER_EPOCH
    mov     x0, x20
    mov     x1, x27
    mov     x2, x22
    bl      lantern_is_future_slot
    cbnz    x0, 4f
    mov     x0, x20                         /* [IGNORE] the dependent block has been seen and passes validation */
    mov     x1, x19
    add     x2, x28, #ProposerPreferences_dependent_root
    bl      lantern_block_lookup
    cmp     x1, #2
    b.ne    4f
    str     x0, [sp, #(L + 184)]
    subs    x2, x27, #1                     /* [REJECT] its slot is at or below compute_shuffling_dependent_slot */
    csel    x2, x2, xzr, hs
    cmp     x3, x2
    b.hi    5f
    mov     x1, x0                          /* [IGNORE] is_valid_dependent_root */
    mov     x0, x20
    ldr     x3, [x23]
    bl      lantern_is_valid_dependent_root
    cbz     x0, 4f
    ldr     x9, [x28, #ProposerPreferences_proposal_slot]  /* [REJECT] state.proposer_lookahead[proposal_slot - lookahead_start_slot] */
    sub     x9, x9, x27
    ADDQ    x10, x24, BeaconState_proposer_lookahead
    ldr     x10, [x10, x9, lsl #3]
    ldr     x11, [x28, #ProposerPreferences_validator_index]
    cmp     x10, x11
    b.ne    5f
.if FORK >= FORK_GLOAS
    add     x0, sp, #(L + 128)              /* [REJECT] the signature: compute_domain(DOMAIN_PROPOSER_PREFERENCES, */
    add     x1, x20, #Store_config          /* compute_fork_version(proposal_epoch), state.genesis_validators_root) */
    add     x2, sp, #(L + 136)
    bl      lantern_compute_fork_version
    cbnz    x0, 6f
.else
    ADDQ    x9, x20, Store_config + CONFIG_GLOAS_FORK_VERSION  /* [REJECT] the signature; fulu: GLOAS_FORK_VERSION, */
    ldr     w10, [x9]                       /* compute_fork_version of a proposal epoch of gloas */
    str     w10, [sp, #(L + 136)]
.endif
    mov     w9, #DOMAIN_PROPOSER_PREFERENCES
    str     w9, [sp, #(L + 176)]
    add     x0, sp, #(L + 176)
    add     x1, sp, #(L + 136)
    ADDQ    x2, x24, BeaconState_genesis_validators_root
    mov     x3, x25
    add     x4, sp, #(L + 144)
    bl      lantern_compute_domain
    cbnz    x0, 7f
    ldr     x9, [x28, #ProposerPreferences_validator_index]
    VALIDATOR_AT x10, x24, x9, 5f
    add     x0, sp, #(L + 144)
    ADDRESS x1, lantern_type_ProposerPreferences
    mov     x2, x28
    add     x3, x10, #Validator_pubkey
    add     x4, x21, #SignedProposerPreferences_signature
    mov     x5, x25
    bl      lantern_verify_with_domain
    CHECK_STATUS x26, 7f, 8f
    cbz     x1, 5f
    add     x0, x19, #Seen_headers          /* seen.proposer_preferences[prefs_key] = preferences */
    add     x1, sp, #(L + 184)
    bl      lantern_seen_root_room
    ldr     x0, [sp, #(L + 184)]
    cbz     x0, 9f
    ldr     x9, [x28, #ProposerPreferences_target_gas_limit]
    str     x9, [sp, #(L + SeenRoot_value)]
    add     x9, x28, #ProposerPreferences_fee_recipient
    ldp     x10, x11, [x9]
    stp     x10, x11, [sp, #(L + SeenRoot_fee_recipient)]
    ldr     w10, [x9, #16]
    str     w10, [sp, #(L + SeenRoot_fee_recipient + 16)]
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_seen_add_root
    b       8f
4:  mov     x0, #LANTERN_GOSSIP_IGNORE
    b       6f
5:  mov     x0, #LANTERN_GOSSIP_REJECT
6:  str     x0, [x26]
8:  mov     x0, #LANTERN_OK
7:  LEAVE (192 + 48)
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (192 + 48)
SPEC_END validate_proposer_preferences_gossip
.endif

RODATA
.p2align 3
.Lseen_root_zero_size:
.quad SeenRoot__mem
.text
