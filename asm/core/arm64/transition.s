/*
 * The block steps, the block, slots and the state transition, ARM64.
 * Requirements: docs/reference/block-processing.md and docs/reference/state-transition.md.
 */

/* ---------------------------------------------------------------- RANDAO and eth1 data */

/*
 * x19 state, x20 body, x21 config, x22 scratch, x23 result, x24 proposer.
 * Locals: L epoch, L+8 proposer index, L+16 domain type, L+24 domain (32),
 * L+56 signing root as a ByteList (56), L+112 sha256(reveal), L+144 mix.
 */
SPEC_LEAF process_randao
    mov     x5, #0
    b       lantern_randao_step
SPEC_END process_randao

/*
 * (state, body, config, scratch, result, skip x5): process_randao; with skip 1, no check of the
 * reveal's signature (block production with skip_randao_verification, block-processing.md).
 * x19 state, x20 body, x21 config, x22 scratch, x23 result, x24 the proposer, x25 skip.
 */
LOCAL_FUNCTION lantern_randao_step
    ENTER 176
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x25, x5
.if FORK >= FORK_FULU
    NEED_SCRATCH x22, x19, 0, 9f
.else
    NEED_SCRATCH x22, x19, 2, 9f                /* get_beacon_proposer_index takes S(2) */
.endif
    str     xzr, [x23]
    ldr     x24, [x22]
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    mov     x0, x19
.if FORK >= FORK_FULU
    add     x1, sp, #(L + 8)
    bl      lantern_get_beacon_proposer_index
.else
    mov     x1, x22
    add     x2, sp, #(L + 8)
    bl      lantern_get_beacon_proposer_index
    str     x24, [x22]
    cbz     x0, 1f
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    7f
    b       6f
1:
.endif
    ldr     x9, [sp, #(L + 8)]
    PART    x24, x10, x19, BeaconState_validators
    cmp     x9, x10
    mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    b.hs    6f
    add     x24, x24, x9, lsl #7
    mov     w9, #DOMAIN_RANDAO              /* signing_root = compute_signing_root(epoch, get_domain(state, DOMAIN_RANDAO)) */
    str     w9, [sp, #(L + 16)]
    mov     x0, x19
    add     x1, sp, #(L + 16)
    add     x2, sp, #L
    mov     x3, x22
    add     x4, sp, #(L + 24)
    bl      lantern_get_domain
    cbnz    x0, 7f
    ADDRESS x0, lantern_type_Uint64
    add     x1, sp, #L
    add     x2, sp, #(L + 24)
    mov     x3, x22
    add     x4, sp, #(L + 80)
    bl      lantern_compute_signing_root
    cbnz    x0, 7f
    cbnz    x25, 3f                         /* skip: no check of the reveal's signature */
    add     x0, x24, #Validator_pubkey      /* assert bls.Verify(proposer.pubkey, signing_root, body.randao_reveal) */
    add     x1, x20, #BeaconBlockBody_randao_reveal
    add     x2, sp, #(L + 56)
    mov     x3, x22
    bl      lantern_verify_root_signature
    cbnz    x0, 7f
    mov     x0, #LANTERN_INVALID_RANDAO_REVEAL
    cbz     x1, 6f
3:  add     x0, x20, #BeaconBlockBody_randao_reveal     /* mix = xor(get_randao_mix(state, epoch), sha256(randao_reveal)) */
    ADDRESS x1, .Lsha256_length_96
    add     x2, sp, #(L + 112)
    bl      lantern_sha256_short
    mov     x0, x19
    add     x1, sp, #L
    add     x2, sp, #(L + 144)
    bl      lantern_get_randao_mix
    ldr     x9, [sp, #L]
    and     x9, x9, #(EPOCHS_PER_HISTORICAL_VECTOR - 1)
    ADDQ    x2, x19, BeaconState_randao_mixes
    add     x2, x2, x9, lsl #5
    add     x0, sp, #(L + 144)
    add     x1, sp, #(L + 112)
    bl      lantern_xor
    mov     x0, #LANTERN_OK
7:  LEAVE 176
6:  str     x0, [x23]
    mov     x0, #LANTERN_OK
    LEAVE 176
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 176
END_FUNCTION lantern_randao_step

/* Count prior votes before appending. The new vote supplies the first
 * match. Reject a full voting period even if the allocation is larger. */
.set EV_PERIOD, EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH
.if (EV_PERIOD != 32) && (EV_PERIOD != 2048)
.error "unexpected Eth1 voting period"
.endif
.if (BeaconState_validators != BeaconState_eth1_data_votes + 24) || (BeaconState_eth1_data + 72 != BeaconState_eth1_data_votes) || (BeaconBlockBody_eth1_data != 104)
.error "unexpected Eth1 vote layout"
.endif
SPEC_LEAF process_eth1_data
    ldr     x6, [x3]
    cmp     x6, #(LANTERN_SCRATCH_FIXED >> 12), lsl #12
    b.lo    9f
    add     x13, x0, #(BeaconState_eth1_data_votes >> 12), lsl #12
    ldr     x5, [x13, #(BeaconState_eth1_data_votes & 4095)]
    ldr     x9, [x13, #((BeaconState_eth1_data_votes+8) & 4095)]
    ldr     x6, [x13, #(BeaconState_validators & 4095)]
    cmp     x9, #EV_PERIOD
    b.hs    9f
    sub     x6, x6, x5
    mov     x7, #Eth1Data__mem
    mul     x8, x9, x7
    sub     x6, x6, x8
    cmp     x6, x7
    b.hs    1f
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
1:  add     x5, x0, x5
    mov     x10, #1
    mov     x11, x9
    cbz     x11, 4f
2:
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64
    ldr     x6, [x5, #\k]
    ldr     x7, [x1, #(BeaconBlockBody_eth1_data+\k)]
    cmp     x6, x7
    b.ne    3f
    .endr
    add     x10, x10, #1
3:  add     x5, x5, #Eth1Data__mem
    sub     x11, x11, #1
    cbnz    x11, 2b
4:  add     x9, x9, #1
    str     x9, [x13, #((BeaconState_eth1_data_votes+8) & 4095)]
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64
    ldr     x6, [x1, #(BeaconBlockBody_eth1_data+\k)]
    str     x6, [x5, #\k]
    .endr
    cmp     x10, #(EV_PERIOD / 2)
    b.ls    5f
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64
    ldr     x6, [x1, #(BeaconBlockBody_eth1_data+\k)]
    str     x6, [x13, #((BeaconState_eth1_data+\k) & 4095)]
    .endr
5:  str     xzr, [x4]
    mov     x0, #LANTERN_OK
    ret
SPEC_END process_eth1_data

.if Eth1Data__mem != 72
.error "lantern_process_eth1_data compares Eth1Data 8 bytes at a time"
.endif

/* ---------------------------------------------------------------- Operations */

/* Call fn(state, entry, config, scratch, result) for each entry of a list of fixed size entries. */
.macro FOR_FIXED value, ref, stride, fn
    PART    x25, x26, \value, \ref
91: cbz     x26, 92f
    str     x24, [x22]
    mov     x0, x19
    mov     x1, x25
    /* The packed request stride is 116. Pass an eight-byte aligned copy. */
    .ifc \fn,lantern_process_consolidation_request
    .irp k,0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112
    ldr     w9, [x25, #\k]
    str     w9, [sp, #(L+\k)]
    .endr
    add     x1, sp, #L
    .endif
    mov     x2, x21
    mov     x3, x22
    mov     x4, x23
    bl      \fn
    cbnz    x0, 7f
    ldr     x9, [x23]
    cbnz    x9, 8f
    MOVQ    x9, \stride
    add     x25, x25, x9
    sub     x26, x26, #1
    b       91b
92:
.endm

/* The same for a list of nested values: each starts with its size. */
.macro FOR_VARIABLE value, ref, fn, memo=0
    PART    x25, x26, \value, \ref
91: cbz     x26, 92f
    str     x24, [x22]
    mov     x0, x19
    mov     x1, x25
    mov     x2, x21
    mov     x3, x22
    mov     x4, x23
.if \memo
    add     x5, sp, #L                      /* the block's base reward factor */
.if FORK >= FORK_GLOAS
    ldr     x6, [sp, #(L + 8)]              /* parent_slot */
.endif
.endif
    bl      \fn
    cbnz    x0, 7f
    ldr     x9, [x23]
    cbnz    x9, 8f
    ldr     x9, [x25]
    add     x25, x25, x9
    sub     x26, x26, #1
    b       91b
92:
.endm

.if FORK >= FORK_GLOAS
/* Branch to 6f with x11 = LANTERN_INVALID_OPERATIONS when list ref of body x20 has more than max entries. Uses x9-x11, x16. */
.macro MAX_OPS ref, max
    LDQ     x9, x20, (\ref) + 8
    MOVQ    x10, \max
    mov     x11, #LANTERN_INVALID_OPERATIONS
    cmp     x9, x10
    b.hi    6f
.endm

/*
 * (state, body, parent_slot, config, scratch, result). x19 state, x20 body, x21 config, x22 scratch,
 * x23 result, x24 scratch size, x25 entry, x26 left. Locals: L the attestations' base reward factor,
 * L+8 the parent_slot pointer.
 */
SPEC_FUNCTION process_operations
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    str     x2, [sp, #(L + 8)]
    mov     x21, x3
    mov     x22, x4
    mov     x23, x5
    ldr     x24, [x22]
    str     xzr, [x23]
    str     xzr, [sp, #L]
    LDQ     x9, x20, BeaconBlockBody_deposits + 8   /* assert len(body.deposits) == 0 */
    mov     x11, #LANTERN_INVALID_DEPOSITS
    cbnz    x9, 6f
    MAX_OPS BeaconBlockBody_proposer_slashings, MAX_PROPOSER_SLASHINGS
    MAX_OPS BeaconBlockBody_attester_slashings, MAX_ATTESTER_SLASHINGS_ELECTRA
    MAX_OPS BeaconBlockBody_attestations, MAX_ATTESTATIONS_ELECTRA
    MAX_OPS BeaconBlockBody_voluntary_exits, MAX_VOLUNTARY_EXITS
    MAX_OPS BeaconBlockBody_bls_to_execution_changes, MAX_BLS_TO_EXECUTION_CHANGES
    MAX_OPS BeaconBlockBody_payload_attestations, MAX_PAYLOAD_ATTESTATIONS
    FOR_FIXED x20, BeaconBlockBody_proposer_slashings, ProposerSlashing__mem, lantern_process_proposer_slashing
    FOR_VARIABLE x20, BeaconBlockBody_attester_slashings, lantern_process_attester_slashing
    FOR_VARIABLE x20, BeaconBlockBody_attestations, lantern_attestation_memo, 1
    FOR_FIXED x20, BeaconBlockBody_voluntary_exits, SignedVoluntaryExit__mem, lantern_process_voluntary_exit
    FOR_FIXED x20, BeaconBlockBody_bls_to_execution_changes, SignedBLSToExecutionChange__mem, lantern_process_bls_to_execution_change
    FOR_FIXED x20, BeaconBlockBody_payload_attestations, PayloadAttestation__mem, lantern_process_payload_attestation
8:  mov     x0, #LANTERN_OK
7:  LEAVE 16
6:  str     x11, [x23]
    b       8b
SPEC_END process_operations

/* ---------------------------------------------------------------- The parent's execution payload */

.if PendingDeposit__mem != 192
.error "unexpected PendingDeposit stride"
.endif
.if PendingPartialWithdrawal__mem != 24
.error "unexpected PendingPartialWithdrawal stride"
.endif
.if PendingConsolidation__mem != 16
.error "unexpected PendingConsolidation stride"
.endif
.if Builder__mem != 96
.error "unexpected Builder stride"
.endif
.if BuilderPendingWithdrawal__mem != 40
.error "unexpected BuilderPendingWithdrawal stride"
.endif

/* Copy five consecutive state PartRefs, their final bound and four request counts. */
.macro PARENT_CAPACITY base
    LDQ     x9, x0, BeaconState_pending_deposits
    str     x9, [sp, #(\base + 0)]
    LDQ     x9, x0, BeaconState_pending_deposits + 8
    str     x9, [sp, #(\base + 8)]
    LDQ     x9, x0, BeaconState_pending_partial_withdrawals
    str     x9, [sp, #(\base + 16)]
    LDQ     x9, x0, BeaconState_pending_partial_withdrawals + 8
    str     x9, [sp, #(\base + 24)]
    LDQ     x9, x0, BeaconState_pending_consolidations
    str     x9, [sp, #(\base + 32)]
    LDQ     x9, x0, BeaconState_pending_consolidations + 8
    str     x9, [sp, #(\base + 40)]
    LDQ     x9, x0, BeaconState_builders
    str     x9, [sp, #(\base + 48)]
    LDQ     x9, x0, BeaconState_builders + 8
    str     x9, [sp, #(\base + 56)]
    LDQ     x9, x0, BeaconState_builder_pending_withdrawals
    str     x9, [sp, #(\base + 64)]
    LDQ     x9, x0, BeaconState_builder_pending_withdrawals + 8
    str     x9, [sp, #(\base + 72)]
    LDQ     x9, x0, BeaconState_latest_execution_payload_bid
    str     x9, [sp, #(\base + 80)]
    LDQ     x9, x1, ExecutionRequests_deposits + 8
    str     x9, [sp, #(\base + 88)]
    LDQ     x9, x1, ExecutionRequests_withdrawals + 8
    str     x9, [sp, #(\base + 96)]
    LDQ     x9, x1, ExecutionRequests_consolidations + 8
    str     x9, [sp, #(\base + 104)]
    LDQ     x9, x1, ExecutionRequests_builder_deposits + 8
    str     x9, [sp, #(\base + 112)]
    add     x0, sp, #(\base)
    bl      lantern_parent_room
.endm

/*
 * (state, requests, config, scratch, result). x19 state, x20 requests, x21 config, x22 scratch,
 * x23 result, x24 scratch size, x25 entry, x26 left, x27 the parent bid, x28 parent_slot.
 * Locals: L payment index, L+16 the BuilderPendingWithdrawal.
 */
SPEC_FUNCTION apply_parent_execution_payload
    ENTER 192
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    ldr     x24, [x22]
    str     xzr, [x23]
    PART    x27, x9, x19, BeaconState_latest_execution_payload_bid  /* parent_bid */
    LDQ     x28, x19, BeaconState_latest_block_header + BeaconBlockHeader_slot  /* parent_slot */
    mov     x11, #LANTERN_INVALID_PARENT_REQUESTS
    LDQ     x9, x20, ExecutionRequests_withdrawals + 8
    cmp     x9, #MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD
    b.hi    6f
    LDQ     x9, x20, ExecutionRequests_consolidations + 8
    cmp     x9, #MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD
    b.hi    6f
    LDQ     x9, x20, ExecutionRequests_builder_deposits + 8
    cmp     x9, #MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD
    b.hi    6f
    LDQ     x9, x20, ExecutionRequests_builder_exits + 8
    cmp     x9, #MAX_BUILDER_EXIT_REQUESTS_PER_PAYLOAD
    b.hi    6f
    NEED_SCRATCH x22, x19, 1, 9f            /* the scratch and the room of the steps, before any change */
    mov     x0, x19
    mov     x1, x20
    PARENT_CAPACITY (L + 64)
    cbnz    x0, 7f
    lsr     x9, x28, #LOG2_SLOTS_PER_EPOCH  /* parent_epoch */
    LDQ     x10, x19, BeaconState_slot
    lsr     x10, x10, #LOG2_SLOTS_PER_EPOCH /* get_current_epoch(state) */
    and     x12, x28, #(SLOTS_PER_EPOCH - 1)
    cmp     x9, x10
    b.ne    1f
    add     x12, x12, #SLOTS_PER_EPOCH      /* the current epoch: payment_index = SLOTS_PER_EPOCH + parent_slot % SLOTS_PER_EPOCH */
    b       2f
1:  sub     x13, x10, #1                    /* get_previous_epoch(state) */
    cmp     x10, #0
    csel    x13, x13, xzr, ne
    cmp     x9, x13
    b.ne    3f                              /* the previous epoch: payment_index = parent_slot % SLOTS_PER_EPOCH */
2:  str     x12, [sp, #L]                   /* settle_builder_payment(state, payment_index) */
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_settle_builder_payment
    CHECK_STATUS x23, 7f, 8f
    b       4f
3:  ldr     x9, [x27, #ExecutionPayloadBid_value]   /* elif parent_bid.value > 0: append its withdrawal */
    cbz     x9, 4f
    add     x10, sp, #(L + 16)
    add     x11, x27, #ExecutionPayloadBid_fee_recipient
    ldr     x12, [x11]
    str     x12, [x10, #BuilderPendingWithdrawal_fee_recipient]
    ldr     x12, [x11, #8]
    str     x12, [x10, #(BuilderPendingWithdrawal_fee_recipient + 8)]
    ldr     w12, [x11, #16]
    str     w12, [x10, #(BuilderPendingWithdrawal_fee_recipient + 16)]
    str     wzr, [x10, #(BuilderPendingWithdrawal_fee_recipient + 20)]  /* padding */
    str     x9, [x10, #BuilderPendingWithdrawal_amount]
    ldr     x12, [x27, #ExecutionPayloadBid_builder_index]
    str     x12, [x10, #BuilderPendingWithdrawal_builder_index]
    mov     x0, x19
    ADDRESS x1, part_builder_pending_withdrawals
    /* Keep the index and value disjoint from the writable state. */
    LDQ     x9, x19, BeaconState_builder_pending_withdrawals + 8
    str     x9, [sp, #(L + 8)]
    add     x2, sp, #(L + 8)
    add     x3, sp, #(L + 16)
    bl      lantern_set_or_append_list
    cbnz    x0, 7f
4:  FOR_FIXED x20, ExecutionRequests_deposits, DepositRequest__mem, lantern_process_deposit_request
    FOR_FIXED x20, ExecutionRequests_withdrawals, WithdrawalRequest__mem, lantern_process_withdrawal_request
    FOR_FIXED x20, ExecutionRequests_consolidations, ConsolidationRequest__mem, lantern_process_consolidation_request
    FOR_FIXED x20, ExecutionRequests_builder_deposits, BuilderDepositRequest__mem, lantern_process_builder_deposit_request
    FOR_FIXED x20, ExecutionRequests_builder_exits, BuilderExitRequest__mem, lantern_process_builder_exit_request
    and     x9, x28, #(SLOTS_PER_HISTORICAL_ROOT - 1)  /* execution_payload_availability[parent_slot % SLOTS_PER_HISTORICAL_ROOT] = True */
    ADDQ    x10, x19, BeaconState_execution_payload_availability
    lsr     x11, x9, #3
    ldrb    w12, [x10, x11]
    and     x13, x9, #7
    mov     w14, #1
    lsl     w14, w14, w13
    orr     w12, w12, w14
    strb    w12, [x10, x11]
    ADDQ    x0, x19, BeaconState_latest_block_hash  /* state.latest_block_hash = parent_bid.block_hash */
    add     x1, x27, #ExecutionPayloadBid_block_hash
    COPY32  x0, x1
8:  mov     x0, #LANTERN_OK
7:  str     x24, [x22]
    LEAVE 192
6:  str     x11, [x23]
    b       8b
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    b       7b
SPEC_END apply_parent_execution_payload

/*
 * (state, block, config, scratch, result). x19 state, x20 body, x21 config, x22 scratch, x23 result,
 * x24 the requests, x25 the bid. Locals: L hash_tree_root(requests) (32).
 */
SPEC_FUNCTION process_parent_execution_payload
    ENTER 32
    mov     x19, x0
    PART    x20, x9, x1, BeaconBlock_body
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    str     xzr, [x23]
    PART    x9, x10, x20, BeaconBlockBody_signed_execution_payload_bid
    PART    x25, x10, x9, SignedExecutionPayloadBid_message     /* bid */
    PART    x24, x10, x20, BeaconBlockBody_parent_execution_requests
    add     x14, x25, #ExecutionPayloadBid_parent_block_hash
    PART    x15, x10, x19, BeaconState_latest_execution_payload_bid
    add     x15, x15, #ExecutionPayloadBid_block_hash
    NE32    x14, x15, 1f                    /* bid.parent_block_hash != parent_bid.block_hash: the parent was empty */
    ADDRESS x0, lantern_type_ExecutionRequests  /* assert hash_tree_root(requests) == parent_bid.execution_requests_root */
    mov     x1, x24
    mov     x2, x22
    add     x3, sp, #L
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
    add     x14, sp, #L
    PART    x15, x10, x19, BeaconState_latest_execution_payload_bid
    add     x15, x15, #ExecutionPayloadBid_execution_requests_root
    NE32    x14, x15, 6f
    mov     x0, x19                         /* apply_parent_execution_payload(state, requests) */
    mov     x1, x24
    mov     x2, x21
    mov     x3, x22
    mov     x4, x23
    bl      lantern_apply_parent_execution_payload
    LEAVE 32
1:  .irp f, deposits, withdrawals, consolidations, builder_deposits, builder_exits
    LDQ     x9, x24, ExecutionRequests_\f + 8  /* assert requests == ExecutionRequests.empty() */
    cbnz    x9, 6f
    .endr
8:  mov     x0, #LANTERN_OK
7:  LEAVE 32
6:  mov     x9, #LANTERN_INVALID_PARENT_REQUESTS
    str     x9, [x23]
    b       8b
SPEC_END process_parent_execution_payload
.else
/* x19 state, x20 body, x21 config, x22 scratch, x23 result, x24 scratch size, x25 entry, x26 left, x27 requests. Locals: L the attestations' base reward factor. */
.if FORK >= FORK_ELECTRA && FORK <= FORK_FULU
.set OP_LOCALS, 128
.else
.set OP_LOCALS, 16
.endif
SPEC_FUNCTION process_operations
    ENTER OP_LOCALS
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    ldr     x24, [x22]
    str     xzr, [x23]
    str     xzr, [sp, #L]                   /* the attestations' base reward factor: not found yet */
.if FORK >= FORK_FULU
    LDQ     x9, x20, BeaconBlockBody_deposits + 8   /* assert len(body.deposits) == 0 */
    cbz     x9, 1f
.elseif FORK == FORK_ELECTRA
    LDQ     x9, x19, BeaconState_eth1_data + Eth1Data_deposit_count
    LDQ     x10, x19, BeaconState_deposit_requests_start_index
    cmp     x9, x10
    csel    x9, x9, x10, lo                 /* eth1_deposit_index_limit */
    LDQ     x10, x19, BeaconState_eth1_deposit_index
    subs    x9, x9, x10
    csel    x9, x9, xzr, hi                 /* limit - eth1_deposit_index while below the limit, else 0 */
    mov     x10, #MAX_DEPOSITS
    cmp     x9, x10
    csel    x9, x9, x10, lo
    LDQ     x10, x20, BeaconBlockBody_deposits + 8   /* assert len(body.deposits) == that */
    cmp     x10, x9
    b.eq    1f
.else
    LDQ     x9, x19, BeaconState_eth1_data + Eth1Data_deposit_count
    LDQ     x10, x19, BeaconState_eth1_deposit_index
    subs    x9, x9, x10                     /* state.eth1_data.deposit_count - state.eth1_deposit_index */
    mov     x11, #LANTERN_INVALID_OVERFLOW
    b.lo    2f
    mov     x10, #MAX_DEPOSITS
    cmp     x9, x10
    csel    x9, x9, x10, lo
    LDQ     x10, x20, BeaconBlockBody_deposits + 8   /* assert len(body.deposits) == min(MAX_DEPOSITS, ...) */
    cmp     x10, x9
    b.eq    1f
.endif
    mov     x11, #LANTERN_INVALID_DEPOSITS
2:  str     x11, [x23]
    b       8f
1:  FOR_FIXED x20, BeaconBlockBody_proposer_slashings, ProposerSlashing__mem, lantern_process_proposer_slashing
    FOR_VARIABLE x20, BeaconBlockBody_attester_slashings, lantern_process_attester_slashing
.if FORK >= FORK_ALTAIR
    FOR_VARIABLE x20, BeaconBlockBody_attestations, lantern_attestation_memo, 1
.else
    FOR_VARIABLE x20, BeaconBlockBody_attestations, lantern_process_attestation
.endif
.if FORK < FORK_FULU
    FOR_FIXED x20, BeaconBlockBody_deposits, Deposit__mem, lantern_process_deposit
.endif
    FOR_FIXED x20, BeaconBlockBody_voluntary_exits, SignedVoluntaryExit__mem, lantern_process_voluntary_exit
.if FORK >= FORK_CAPELLA
    FOR_FIXED x20, BeaconBlockBody_bls_to_execution_changes, SignedBLSToExecutionChange__mem, lantern_process_bls_to_execution_change
.endif
.if FORK >= FORK_ELECTRA && FORK <= FORK_FULU
    PART    x27, x9, x20, BeaconBlockBody_execution_requests
    FOR_FIXED x27, ExecutionRequests_deposits, DepositRequest__mem, lantern_process_deposit_request
    FOR_FIXED x27, ExecutionRequests_withdrawals, WithdrawalRequest__mem, lantern_process_withdrawal_request
    FOR_FIXED x27, ExecutionRequests_consolidations, ConsolidationRequest__mem, lantern_process_consolidation_request
.endif
8:  mov     x0, #LANTERN_OK
7:  LEAVE OP_LOCALS
SPEC_END process_operations
.endif

/* ---------------------------------------------------------------- The block */

/* x9 = free entries of one list of state x0: (next part offset - offset) // stride - count. Uses x10-x13, x16. */
.macro FREE ref, next, stride
    LDQ     x10, x0, \ref
    LDQ     x11, x0, (\ref) + 8
    LDQ     x12, x0, \next
    sub     x12, x12, x10
    mov     x13, #\stride
    udiv    x12, x12, x13
    sub     x9, x12, x11
.endm

.if FORK >= FORK_ELECTRA
.if FORK >= FORK_GLOAS
/*
 * Check the storage needed by the parent execution requests, in 8-byte words.
 * Each deficit sets bit 63. Strides and bounds keep successful differences below it.
 */
LOCAL_FUNCTION lantern_parent_room
    UNWIND_END_PROLOGUE
    /* Pending deposits, including switches to compounding. */
    mov     x10, #0
    ldr     x13, [x0]
    ldr     x12, [x0, #16]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x14, [x0, #8]
    ldr     x13, [x0, #88]
    add     x14, x14, x13
    ldr     x13, [x0, #104]
    add     x14, x14, x13
    mov     x13, x14
    lsl     x14, x14, #1
    add     x14, x14, x13
    lsl     x14, x14, #3
    sub     x12, x12, x14
    orr     x10, x10, x12
    /* Pending partial withdrawals. */
    ldr     x13, [x0, #16]
    ldr     x12, [x0, #32]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x14, [x0, #24]
    ldr     x13, [x0, #96]
    add     x14, x14, x13
    mov     x13, x14
    lsl     x14, x14, #1
    add     x14, x14, x13
    sub     x12, x12, x14
    orr     x10, x10, x12
    /* Pending consolidations. */
    ldr     x13, [x0, #32]
    ldr     x12, [x0, #48]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x14, [x0, #40]
    ldr     x13, [x0, #104]
    add     x14, x14, x13
    lsl     x14, x14, #1
    sub     x12, x12, x14
    orr     x10, x10, x12
    /* Builders. */
    ldr     x13, [x0, #48]
    ldr     x12, [x0, #64]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x14, [x0, #56]
    ldr     x13, [x0, #112]
    add     x14, x14, x13
    mov     x13, x14
    lsl     x14, x14, #1
    add     x14, x14, x13
    lsl     x14, x14, #2
    sub     x12, x12, x14
    orr     x10, x10, x12
    /* One pending builder withdrawal. */
    ldr     x13, [x0, #64]
    ldr     x12, [x0, #80]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x14, [x0, #72]
    add     x14, x14, #1
    mov     x13, x14
    lsl     x14, x14, #2
    add     x14, x14, x13
    sub     x12, x12, x14
    orr     x10, x10, x12
    lsr     x10, x10, #63
    mov     x0, x10
    ret
END_FUNCTION lantern_parent_room
.else
/*
 * Check the storage needed by the block and its execution requests, in 8-byte words.
 * Each deficit sets bit 63. Strides and bounds keep successful differences below it.
 */
LOCAL_FUNCTION lantern_requests_room
    UNWIND_END_PROLOGUE
    /* Pending deposits, including switches to compounding. */
    mov     x10, #0
    ldr     x13, [x0]
    ldr     x12, [x0, #16]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x14, [x0, #8]
    ldr     x13, [x0, #80]
    add     x14, x14, x13
    ldr     x13, [x0, #96]
    add     x14, x14, x13
    ldr     x13, [x0, #104]
    add     x14, x14, x13
    mov     x13, x14
    lsl     x14, x14, #1
    add     x14, x14, x13
    lsl     x14, x14, #3
    sub     x12, x12, x14
    orr     x10, x10, x12
    /* Pending partial withdrawals. */
    ldr     x13, [x0, #16]
    ldr     x12, [x0, #32]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x14, [x0, #24]
    ldr     x13, [x0, #88]
    add     x14, x14, x13
    mov     x13, x14
    lsl     x14, x14, #1
    add     x14, x14, x13
    sub     x12, x12, x14
    orr     x10, x10, x12
    /* Pending consolidations. */
    ldr     x13, [x0, #32]
    ldr     x12, [x0, #48]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x14, [x0, #40]
    ldr     x13, [x0, #96]
    add     x14, x14, x13
    lsl     x14, x14, #1
    sub     x12, x12, x14
    orr     x10, x10, x12
    /* One Eth1 data vote. */
    ldr     x13, [x0, #56]
    ldr     x12, [x0, #72]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x14, [x0, #64]
    add     x14, x14, #1
    mov     x13, x14
    lsl     x14, x14, #3
    add     x14, x14, x13
    sub     x12, x12, x14
    orr     x10, x10, x12
    lsr     x10, x10, #63
    mov     x0, x10
    ret
END_FUNCTION lantern_requests_room

.if PendingDeposit__mem != 192
.error "unexpected PendingDeposit stride"
.endif
.if PendingPartialWithdrawal__mem != 24
.error "unexpected PendingPartialWithdrawal stride"
.endif
.if PendingConsolidation__mem != 16
.error "unexpected PendingConsolidation stride"
.endif
.if Eth1Data__mem != 72
.error "unexpected Eth1Data stride"
.endif

.endif
.endif

    RODATA
    .p2align 3
/* State PartRef offsets. Zero ends the validator, request or builder group.
 * A zero following a final part selects the state's size header. */
block_room_parts:
    .quad BeaconState_eth1_data_votes, BeaconState_validators
.if FORK < FORK_FULU
    .quad BeaconState_balances
.if FORK == FORK_PHASE0
    .quad BeaconState_previous_epoch_attestations, BeaconState_current_epoch_attestations, 0, 0
.else
    .quad BeaconState_previous_epoch_participation, BeaconState_current_epoch_participation
    .quad BeaconState_inactivity_scores, INACTIVITY_SCORES_NEXT
.endif
.else
    .quad 0, 0, 0, 0, 0
.endif
.if FORK >= FORK_ELECTRA
.if FORK >= FORK_GLOAS
    .quad BeaconBlockBody_parent_execution_requests
.else
    .quad BeaconBlockBody_execution_requests
.endif
    .quad BeaconState_pending_deposits, BeaconState_pending_partial_withdrawals, BeaconState_pending_consolidations
.else
    .quad 0, 0, 0, 0
.endif
.if FORK >= FORK_GLOAS
    .quad BeaconState_builders, BeaconState_builder_pending_withdrawals
    .quad BeaconState_latest_execution_payload_bid, BeaconState_payload_expected_withdrawals
    .quad BeaconBlockBody_signed_execution_payload_bid, (MAX_WITHDRAWALS_PER_PAYLOAD * Withdrawal__mem)
.else
    .quad 0, 0, 0, 0, 0, 0
.endif
    .text

/* Check all block reservations in place. Use 8-byte words for votes
 * and requests so a projected progressive list cannot wrap the byte count.
 * Only Phase 0 needs to walk variable-size entries. */
LOCAL_FUNCTION lantern_block_room
    UNWIND_END_PROLOGUE
    ADDRESS x5, block_room_parts
    /* One vote, then registry growth through Electra. */
    mov     x3, #1
    ldr     x4, [x5]
    add     x4, x4, x0
    ldr     x6, [x5, #8]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    lsr     x6, x6, #3
    mov     x4, #9
    mul     x7, x7, x4
    cmp     x6, x7
    b.lo    9f
    mov     x3, #0
    ldr     x4, [x5, #16]
    cbz     x4, 2f
    ldr     x3, [x1, #264]
    ldr     x4, [x5, #8]
    add     x4, x4, x0
    ldr     x6, [x5, #16]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    mov     x4, #128
    mul     x7, x7, x4
    cmp     x6, x7
    b.lo    9f
    ldr     x4, [x5, #16]
    add     x4, x4, x0
    ldr     x6, [x5, #24]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    mov     x4, #8
    mul     x7, x7, x4
    cmp     x6, x7
    b.lo    9f
    ldr     x4, [x5, #40]
    cbz     x4, 4f
    ldr     x4, [x5, #24]
    add     x4, x4, x0
    ldr     x6, [x5, #32]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    cmp     x6, x7
    b.lo    9f
    ldr     x4, [x5, #32]
    add     x4, x4, x0
    ldr     x6, [x5, #40]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    cmp     x6, x7
    b.lo    9f
    ldr     x4, [x5, #40]
    add     x4, x4, x0
    ldr     x6, [x5, #48]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    mov     x4, #8
    mul     x7, x7, x4
    cmp     x6, x7
    b.lo    9f
2:
    /* Execution requests. Each consolidation could also queue a deposit. */
    ldr     x2, [x5, #56]
    cbz     x2, 11f
    add     x2, x2, x1
    ldr     x2, [x2]
    add     x2, x2, x1
    ldr     x4, [x2, #16]
    add     x3, x3, x4
    ldr     x4, [x2, #48]
    add     x3, x3, x4
    ldr     x4, [x5, #64]
    add     x4, x4, x0
    ldr     x6, [x5, #72]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    lsr     x6, x6, #3
    mov     x4, #24
    mul     x7, x7, x4
    cmp     x6, x7
    b.lo    9f
    ldr     x3, [x2, #32]
    ldr     x4, [x5, #72]
    add     x4, x4, x0
    ldr     x6, [x5, #80]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    lsr     x6, x6, #3
    mov     x4, #3
    mul     x7, x7, x4
    cmp     x6, x7
    b.lo    9f
    ldr     x3, [x2, #48]
    ldr     x4, [x5, #80]
    add     x4, x4, x0
    ldr     x6, [x5, #88]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    lsr     x6, x6, #3
    mov     x4, #2
    mul     x7, x7, x4
    cmp     x6, x7
    b.lo    9f
    /* Gloas builder deposits, one pending withdrawal, the bid and the payload withdrawals. */
    ldr     x4, [x5, #88]
    cbz     x4, 11f
    ldr     x3, [x2, #64]
    ldr     x4, [x5, #88]
    add     x4, x4, x0
    ldr     x6, [x5, #96]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    lsr     x6, x6, #3
    mov     x4, #12
    mul     x7, x7, x4
    cmp     x6, x7
    b.lo    9f
    mov     x3, #1
    ldr     x4, [x5, #96]
    add     x4, x4, x0
    ldr     x6, [x5, #104]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x7, [x4, #8]
    add     x7, x7, x3
    lsr     x6, x6, #3
    mov     x4, #5
    mul     x7, x7, x4
    cmp     x6, x7
    b.lo    9f
    ldr     x3, [x5, #120]
    add     x3, x3, x1
    ldr     x3, [x3]
    add     x3, x3, x1
    ldr     x4, [x3, #8]
    add     x3, x3, x4
    ldr     x3, [x3]
    ldr     x4, [x5, #104]
    add     x4, x4, x0
    ldr     x6, [x5, #112]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    cmp     x6, x3
    b.lo    9f
    ldr     x3, [x5, #128]
    ldr     x4, [x5, #112]
    add     x4, x4, x0
    ldr     x6, [x0]
    ldr     x7, [x4]
    sub     x6, x6, x7
    cmp     x6, x3
    b.lo    9f
    b       11f
4:
    /* Phase 0. Reserve the full pending-attestation stride in each epoch list. */
    ldr     x3, [x1, #248]
    mov     x4, #424
    mul     x3, x3, x4
    ldr     x4, [x5, #24]
    add     x4, x4, x0
    ldr     x6, [x5, #32]
    add     x6, x6, x0
    ldr     x6, [x6]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x8, [x4, #8]
    add     x7, x7, x0
5:
    cbz     x8, 6f
    ldr     x4, [x7]
    sub     x6, x6, x4
    add     x7, x7, x4
    sub     x8, x8, #1
    b       5b
6:
    cmp     x6, x3
    b.lo    9f
    ldr     x4, [x5, #32]
    add     x4, x4, x0
    ldr     x6, [x0]
    ldr     x7, [x4]
    sub     x6, x6, x7
    ldr     x8, [x4, #8]
    add     x7, x7, x0
7:
    cbz     x8, 8f
    ldr     x4, [x7]
    sub     x6, x6, x4
    add     x7, x7, x4
    sub     x8, x8, #1
    b       7b
8:
    cmp     x6, x3
    b.lo    9f
11:
    mov     x0, #LANTERN_OK
    ret
9:
    mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
END_FUNCTION lantern_block_room

/*
 * Scratch size in bytes for a block. Each unsigned maximum selects the
 * difference exactly when the subtraction has no borrow.
 */
LOCAL_FUNCTION lantern_block_scratch
    UNWIND_END_PROLOGUE
    /* Attestations and sync aggregate. */
    ldr     x12, [x0]
    lsl     x12, x12, #3
    mov     x10, x12
    lsl     x10, x10, #2
    add     x10, x10, x12
    lsl     x10, x10, #1
    ldr     x13, [x0, #8]
    add     x10, x10, x13
    ldr     x13, [x0, #16]
    add     x12, x12, x13
    mov     x13, x12
    sub     x13, x13, x10
    mov     x15, #0
    sub     x15, x15, #1
    sub     x15, x15, x12
    mov     x12, x10
    orr     x12, x12, x15
    and     x12, x12, x13
    and     x15, x15, x10
    orr     x12, x12, x15
    lsr     x12, x12, #63
    sub     x12, x12, #1
    and     x13, x13, x12
    add     x10, x10, x13
    /* Withdrawals. */
    ldr     x12, [x0, #24]
    mov     x13, x12
    sub     x13, x13, x10
    mov     x15, #0
    sub     x15, x15, #1
    sub     x15, x15, x12
    mov     x12, x10
    orr     x12, x12, x15
    and     x12, x12, x13
    and     x15, x15, x10
    orr     x12, x12, x15
    lsr     x12, x12, #63
    sub     x12, x12, #1
    and     x13, x13, x12
    add     x10, x10, x13
    /* Payload attestations. */
    ldr     x12, [x0, #32]
    mov     x13, x12
    sub     x13, x13, x10
    mov     x15, #0
    sub     x15, x15, #1
    sub     x15, x15, x12
    mov     x12, x10
    orr     x12, x12, x15
    and     x12, x12, x13
    and     x15, x15, x10
    orr     x12, x12, x15
    lsr     x12, x12, #63
    sub     x12, x12, #1
    and     x13, x13, x12
    add     x10, x10, x13
    /* Execution payload and transactions. */
    ldr     x12, [x0, #40]
    ldr     x13, [x0, #48]
    add     x12, x12, x13
    mov     x13, x12
    sub     x13, x13, x10
    mov     x15, #0
    sub     x15, x15, #1
    sub     x15, x15, x12
    mov     x12, x10
    orr     x12, x12, x15
    and     x12, x12, x13
    and     x15, x15, x10
    orr     x12, x12, x15
    lsr     x12, x12, #63
    sub     x12, x12, #1
    and     x13, x13, x12
    add     x10, x10, x13
    str     x10, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_block_scratch

/* Query words occupy L..L+55, followed by the scratch size. */
.macro BLOCK_SCRATCH_SIZE
    str     x2, [sp, #(L + 0)]
    MOVQ    x9, (LANTERN_SCRATCH_FIXED + 10 * LIST_FIXED + ATTEST_EXTRA)
    str     x9, [sp, #(L + 8)]
.if FORK >= FORK_ALTAIR
    MOVQ    x9, (LANTERN_SCRATCH_FIXED + LIST_FIXED + SYNC_AGG_EXTRA)
    str     x9, [sp, #(L + 16)]
.else
    MOVQ    x9, (0)
    str     x9, [sp, #(L + 16)]
.endif
.if FORK >= FORK_GLOAS
    MOVQ    x9, (LANTERN_SCRATCH_FIXED + EXPECTED_SCRATCH + EXPECTED_BYTES)
    str     x9, [sp, #(L + 24)]
    MOVQ    x9, (LANTERN_SCRATCH_FIXED + PAYLOAD_INDEXED_BYTES + PAYLOAD_KEYS_BYTES)
    str     x9, [sp, #(L + 32)]
.else
    MOVQ    x9, (0)
    str     x9, [sp, #(L + 24)]
    MOVQ    x9, (0)
    str     x9, [sp, #(L + 32)]
.endif
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
    LDQ     x12, x1, BeaconBlockBody_execution_payload
    add     x12, x1, x12
    TX_BYTES x13, x12, x14
    str     x13, [sp, #(L + 40)]
    MOVQ    x9, (LANTERN_SCRATCH_FIXED + HEADER_ROOM + 24 + PAYLOAD_WLIST_BYTES)
    str     x9, [sp, #(L + 48)]
    adds    x9, x9, x13
    b.cs    9f
.else
    MOVQ    x9, (0)
    str     x9, [sp, #(L + 40)]
    MOVQ    x9, (0)
    str     x9, [sp, #(L + 48)]
.endif
    add     x0, sp, #L
    add     x1, sp, #(L + 56)
    bl      lantern_block_scratch
    ldr     x0, [sp, #(L + 56)]
.endm

/* One block step: stop at a failed status or a failed check. */
.macro BLOCK_STEP
    cbnz    x0, 7f
    ldr     x9, [x24]
    cbnz    x9, 8f
.endm

/*
 * x19 state, x20 block, x21 execution_valid, x22 config, x23 scratch, x24 result, x25 body, x26 scratch size.
 * Locals: L execution enabled, or gloas's parent_slot.
 */
SPEC_FUNCTION process_block
    ENTER 64
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    PART    x25, x9, x20, BeaconBlock_body
    mov     x0, x19
    mov     x1, x25
    bl      lantern_block_room
    cbnz    x0, 7f
    mov     x1, x25
    LDQ     x2, x19, BeaconState_validators + 8
    BLOCK_SCRATCH_SIZE
    ldr     x26, [x23]
    cmp     x26, x0
    b.lo    9f
    str     xzr, [x24]
.if FORK >= FORK_GLOAS
    LDQ     x9, x19, BeaconState_latest_block_header + BeaconBlockHeader_slot
    str     x9, [sp, #L]                    /* parent_slot = state.latest_block_header.slot */
    mov     x0, x19                         /* process_parent_execution_payload(state, block) */
    mov     x1, x20
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
    bl      lantern_process_parent_execution_payload
    BLOCK_STEP
    str     x26, [x23]
.endif
    mov     x0, x19
    mov     x1, x20
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
    bl      lantern_process_block_header
    BLOCK_STEP
.if FORK >= FORK_GLOAS
    str     x26, [x23]
    mov     x0, x19                         /* process_withdrawals(state) */
    mov     x1, x22
    mov     x2, x23
    mov     x3, x24
    bl      lantern_process_withdrawals
    BLOCK_STEP
    str     x26, [x23]
    mov     x0, x19                         /* process_execution_payload_bid(state, block.body.signed_execution_payload_bid) */
    PART    x1, x9, x25, BeaconBlockBody_signed_execution_payload_bid
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
    bl      lantern_process_execution_payload_bid
    BLOCK_STEP
.endif
.if FORK >= FORK_CAPELLA && FORK <= FORK_FULU
    str     x26, [x23]
    mov     x0, x19
    PART    x1, x9, x25, BeaconBlockBody_execution_payload
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
    bl      lantern_process_withdrawals
    BLOCK_STEP
    str     x26, [x23]
    mov     x0, x19
    mov     x1, x25
    mov     x2, x21
    mov     x3, x22
    mov     x4, x23
    mov     x5, x24
    bl      lantern_process_execution_payload
    BLOCK_STEP
.elseif FORK == FORK_BELLATRIX
    mov     x0, x19                         /* if is_execution_enabled(state, block.body): */
    mov     x1, x25
    add     x2, sp, #L
    bl      lantern_is_execution_enabled
    ldr     x9, [sp, #L]
    cbz     x9, 1f
    str     x26, [x23]
    mov     x0, x19
    mov     x1, x25
    mov     x2, x21
    mov     x3, x22
    mov     x4, x23
    mov     x5, x24
    bl      lantern_process_execution_payload
    BLOCK_STEP
1:
.endif
    str     x26, [x23]
    mov     x0, x19
    mov     x1, x25
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
    ldr     x5, [x21]                       /* bit 1 of execution_valid: no check of the reveal's signature */
    ubfx    x5, x5, #1, #1
    bl      lantern_randao_step
    BLOCK_STEP
    str     x26, [x23]
    mov     x0, x19
    mov     x1, x25
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
    bl      lantern_process_eth1_data
    BLOCK_STEP
    str     x26, [x23]
    mov     x0, x19
    mov     x1, x25
.if FORK >= FORK_GLOAS
    add     x2, sp, #L                      /* process_operations(state, block.body, parent_slot) */
    mov     x3, x22
    mov     x4, x23
    mov     x5, x24
.else
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
.endif
    bl      lantern_process_operations
    BLOCK_STEP
.if FORK >= FORK_ALTAIR
    str     x26, [x23]
    mov     x0, x19
    add     x1, x25, #BeaconBlockBody_sync_aggregate
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
    bl      lantern_process_sync_aggregate
    BLOCK_STEP
.endif
8:  mov     x0, #LANTERN_OK
7:  LEAVE 64
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
SPEC_END process_block

/* ---------------------------------------------------------------- Slots */

/* x19 state, x20 scratch, x21 slot index, x22 config. Locals: L the state root, L+32 the header root. */
SPEC_FUNCTION process_slot
    ENTER 64
    mov     x19, x0
    mov     x22, x1
    mov     x20, x2
    LDQ     x21, x19, BeaconState_slot
    and     x21, x21, #(SLOTS_PER_HISTORICAL_ROOT - 1)
    mov     x0, x19                         /* previous_state_root = hash_tree_root(state) */
    ldr     x1, [x22, #CONFIG_STATE_CACHE]
    mov     x2, x20
    add     x3, sp, #L
    bl      lantern_state_root
    cbnz    x0, 7f
    ADDQ    x9, x19, BeaconState_state_roots
    add     x9, x9, x21, lsl #5
    add     x10, sp, #L
    COPY32  x9, x10
    ADDQ    x9, x19, BeaconState_latest_block_header + BeaconBlockHeader_state_root
    ldp     x10, x11, [x9]
    ldp     x12, x13, [x9, #16]
    orr     x10, x10, x11
    orr     x12, x12, x13
    orr     x10, x10, x12
    cbnz    x10, 1f
    add     x10, sp, #L                     /* the latest header's state root, when it is zero */
    COPY32  x9, x10
1:  ADDRESS x0, lantern_type_BeaconBlockHeader  /* previous_block_root = hash_tree_root(state.latest_block_header) */
    ADDQ    x1, x19, BeaconState_latest_block_header
    mov     x2, x20
    add     x3, sp, #(L + 32)
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
    ADDQ    x9, x19, BeaconState_block_roots
    add     x9, x9, x21, lsl #5
    add     x10, sp, #(L + 32)
    COPY32  x9, x10
.if FORK >= FORK_GLOAS
    LDQ     x9, x19, BeaconState_slot       /* execution_payload_availability[(state.slot + 1) % SLOTS_PER_HISTORICAL_ROOT] = False */
    add     x9, x9, #1
    and     x9, x9, #(SLOTS_PER_HISTORICAL_ROOT - 1)
    ADDQ    x10, x19, BeaconState_execution_payload_availability
    lsr     x11, x9, #3
    ldrb    w12, [x10, x11]
    and     x13, x9, #7
    mov     w14, #1
    lsl     w14, w14, w13
    bic     w12, w12, w14
    strb    w12, [x10, x11]
.endif
    mov     x0, #LANTERN_OK
7:  LEAVE 64
SPEC_END process_slot

/* Each budget row gives the part, its end, the bytes per entry,
 * the growth in bytes per boundary and the largest safe multiplier.
 * The first row counts historical batches. All others count epochs. */
SSZ_DEPTH SLOTS_ROOM_BATCH_SHIFT, SLOTS_PER_HISTORICAL_ROOT
.macro SLOTS_ROOM_VAL label, ref, next, stride
    .quad \ref, \next, \stride, ((\stride) * MAX_PENDING_DEPOSITS_PER_EPOCH)
    SIZE_LIMIT ((\stride) * MAX_PENDING_DEPOSITS_PER_EPOCH)
.endm
    RODATA
    .p2align 3
slots_room_parts:
    .quad LOG2_SLOTS_PER_EPOCH, SLOTS_ROOM_BATCH_SHIFT
.if FORK >= FORK_CAPELLA
    .quad BeaconState_historical_summaries
.if FORK >= FORK_ELECTRA
    .quad BeaconState_pending_deposits
.else
    .quad 0
.endif
    .quad 64, 64
    SIZE_LIMIT 64
.else
    .quad BeaconState_historical_roots, BeaconState_eth1_data_votes, 32, 32
    SIZE_LIMIT 32
.endif
.if FORK >= FORK_ELECTRA
    VALIDATOR_LISTS SLOTS_ROOM_VAL
.endif
.if FORK >= FORK_GLOAS
    .quad BeaconState_builder_pending_withdrawals, BeaconState_latest_execution_payload_bid
    .quad BuilderPendingWithdrawal__mem, (BuilderPendingWithdrawal__mem * SLOTS_PER_EPOCH)
    SIZE_LIMIT (BuilderPendingWithdrawal__mem * SLOTS_PER_EPOCH)
.endif
    .quad 0, (BeaconState_validators + 8)
.if FORK >= FORK_ELECTRA
    .quad MAX_PENDING_DEPOSITS_PER_EPOCH
.else
    .quad 0
.endif
    .quad (8 * EPOCH_LISTS), (LANTERN_SCRATCH_FIXED + EPOCH_EXTRA + LIST_FIXED * EPOCH_LISTS)
.if FORK == FORK_PHASE0
    .quad BeaconState_previous_epoch_attestations
.else
    .quad 0
.endif
    .text

/* (state, slot, scratch, extra, epochs). All arguments are pointers.
 * Finish every capacity check before writing the number of epochs. */
LOCAL_FUNCTION lantern_slots_room
    UNWIND_END_PROLOGUE
    ADDRESS x5, slots_room_parts
    ldr     x9, [x2]
    ldr     x10, [x3]
    cmp     x9, x10
    b.lo    9f
    ldr     x1, [x1]
    ldr     x2, [x0, #BeaconState_slot]
    ldr     x3, [x5]
    lsr     x6, x1, x3
    lsr     x7, x2, x3
    subs    x6, x6, x7
    csel    x6, x6, xzr, hs
    ldr     x3, [x5, #8]
    lsr     x1, x1, x3
    lsr     x2, x2, x3
    subs    x1, x1, x2
    csel    x1, x1, xzr, hs
    add     x5, x5, #16
3:  ldr     x7, [x5]
    cbz     x7, 4f
    ldr     x10, [x5, #32]
    cmp     x10, x1
    b.lo    9f
    ldr     x8, [x5, #8]
    add     x8, x0, x8
    ldr     x8, [x8]
    add     x7, x0, x7
    ldr     x10, [x7]
    sub     x8, x8, x10
    ldr     x10, [x7, #8]
    ldr     x11, [x5, #16]
    mul     x10, x10, x11
    sub     x8, x8, x10
    ldr     x11, [x5, #24]
    mul     x11, x11, x1
    cmp     x8, x11
    b.lo    9f
    mov     x1, x6
    add     x5, x5, #40
    b       3b
4:  ldr     x7, [x5, #8]
    add     x7, x0, x7
    ldr     x7, [x7]
    ldr     x8, [x5, #16]
    mul     x8, x8, x6
    add     x8, x8, x7
    ldr     x7, [x5, #24]
    mul     x8, x8, x7
    ldr     x7, [x5, #32]
    add     x8, x8, x7
    cmp     x9, x8
    b.lo    9f
    cbz     x6, 8f
    ldr     x7, [x5, #40]
    cbz     x7, 8f
    add     x7, x0, x7
    ldr     x8, [x7]
    ldr     x1, [x7, #16]
    ldr     x2, [x7, #24]
    sub     x9, x1, x8
    add     x1, x0, x1
5:  cbz     x2, 8f
    ldr     x7, [x1]
    cmp     x9, x7
    b.lo    9f
    sub     x9, x9, x7
    add     x1, x1, x7
    sub     x2, x2, #1
    b       5b
8:  str     x6, [x4]
    mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
END_FUNCTION lantern_slots_room

/* x19 state, x20 slot, x21 config, x22 scratch, x23 result, x24 scratch size. */
SPEC_FUNCTION process_slots
    ENTER 16
    mov     x19, x0
    ldr     x20, [x1]
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    str     xzr, [x23]
    LDQ     x9, x19, BeaconState_slot
    cmp     x9, x20                         /* assert state.slot < slot */
    b.lo    1f
    mov     x9, #LANTERN_INVALID_SLOT
    str     x9, [x23]
    b       8f
1:  mov     x0, x19
    mov     x2, x22
    str     xzr, [sp, #L]
    add     x3, sp, #L
    add     x4, sp, #(L + 8)
    bl      lantern_slots_room
    cbnz    x0, 7f
    ldr     x24, [x22]
2:  LDQ     x9, x19, BeaconState_slot
    cmp     x9, x20
    b.hs    8f
    str     x24, [x22]
    mov     x0, x19
    mov     x1, x21
    mov     x2, x22
    bl      lantern_process_slot
    cbnz    x0, 7f
    LDQ     x9, x19, BeaconState_slot
    add     x9, x9, #1
    tst     x9, #(SLOTS_PER_EPOCH - 1)
    b.ne    3f
    str     x24, [x22]
    mov     x0, x19
    mov     x1, x21
    mov     x2, x22
    mov     x3, x23
    bl      lantern_process_epoch
    cbnz    x0, 7f
    ldr     x9, [x23]
    cbnz    x9, 8f
3:  LDQ     x9, x19, BeaconState_slot
    add     x9, x9, #1
    STQ     x9, x19, BeaconState_slot
    b       2b
8:  mov     x0, #LANTERN_OK
7:  LEAVE 16
SPEC_END process_slots

/* ---------------------------------------------------------------- Blocks and the transition */

/*
 * x19 state, x20 signed block, x21 scratch, x22 out, x23 block, x24 proposer.
 * Locals: L epoch, L+8 domain type, L+16 domain (32), L+48 signing root as a ByteList (56).
 */
SPEC_FUNCTION verify_block_signature
    ENTER 112
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    str     xzr, [x22]
    PART    x23, x9, x20, SignedBeaconBlock_message
    ldr     x9, [x23, #BeaconBlock_proposer_index]
    PART    x24, x10, x19, BeaconState_validators
    cmp     x9, x10
    b.hs    6f
    add     x24, x24, x9, lsl #7
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    mov     w9, #DOMAIN_BEACON_PROPOSER
    str     w9, [sp, #(L + 8)]
    mov     x0, x19
    add     x1, sp, #(L + 8)
    add     x2, sp, #L
    mov     x3, x21
    add     x4, sp, #(L + 16)
    bl      lantern_get_domain
    cbnz    x0, 7f
    ADDRESS x0, lantern_type_BeaconBlock
    mov     x1, x23
    add     x2, sp, #(L + 16)
    mov     x3, x21
    add     x4, sp, #(L + 72)
    bl      lantern_compute_signing_root
    cbnz    x0, 7f
    add     x0, x24, #Validator_pubkey
    add     x1, x20, #SignedBeaconBlock_signature
    add     x2, sp, #(L + 48)
    mov     x3, x21
    bl      lantern_verify_root_signature
    cbnz    x0, 7f
    str     x1, [x22]
7:  LEAVE 112
6:  mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    LEAVE 112
SPEC_END verify_block_signature

/*
 * x19 state, x20 signed block, x21 options, x22 config, x23 scratch, x24 result, x25 block,
 * x26 scratch size. Locals: L valid, L+8 state root (32).
 */
SPEC_FUNCTION state_transition
    ENTER 64
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    str     xzr, [x24]
    PART    x25, x9, x20, SignedBeaconBlock_message
    ldr     x26, [x23]
    PART    x1, x9, x25, BeaconBlock_body   /* before any change: room and scratch for the slots and the block */
    mov     x0, x19
    bl      lantern_block_room
    cbnz    x0, 7f
    mov     x0, x19                         /* the epochs the slots cross */
    add     x1, x25, #BeaconBlock_slot
    mov     x2, x23
    str     xzr, [sp, #L]
    add     x3, sp, #L
    add     x4, sp, #(L + 8)
    bl      lantern_slots_room
    cbnz    x0, 7f
.if FORK >= FORK_ELECTRA
    ldr     x1, [sp, #(L + 8)]
    mov     x9, #MAX_PENDING_DEPOSITS_PER_EPOCH    /* the block's scratch, with every validator they may add */
    LDQ     x2, x19, BeaconState_validators + 8
    madd    x2, x1, x9, x2
.else
    LDQ     x2, x19, BeaconState_validators + 8
.endif
    PART    x1, x9, x25, BeaconBlock_body
    BLOCK_SCRATCH_SIZE
    ldr     x9, [x23]
    cmp     x9, x0
    b.lo    9f
    ldr     x9, [x21, #16]                  /* slots_done and a state at the block's slot: no process_slots */
    cbz     x9, 3f
    LDQ     x9, x19, BeaconState_slot
    ldr     x10, [x25, #BeaconBlock_slot]
    cmp     x9, x10
    b.eq    4f
3:  mov     x0, x19                         /* process_slots(state, block.slot) */
    add     x1, x25, #BeaconBlock_slot
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
    bl      lantern_process_slots
    cbnz    x0, 7f
    ldr     x9, [x24]
    cbnz    x9, 8f
4:  ldr     x9, [x21]                       /* if validate_result: assert verify_block_signature(state, signed_block) */
    cbz     x9, 1f
    str     x26, [x23]
    mov     x0, x19
    mov     x1, x20
    mov     x2, x23
    add     x3, sp, #L
    bl      lantern_verify_block_signature
    CHECK_STATUS x24, 7f, 8f
    ldr     x9, [sp, #L]
    cbnz    x9, 1f
    mov     x9, #LANTERN_INVALID_BLOCK_SIGNATURE
    str     x9, [x24]
    b       8f
1:  ldr     x9, [x22, #CONFIG_PUBKEY_CACHE] /* the block's attestation signatures at once, into the SigTable */
    cbz     x9, 11f
    ldr     x10, [x9, #(PUBKEY_SIGS + SigTable_used)]
    str     x10, [sp, #(L + 40)]
    str     x26, [x23]
    mov     x0, x19
    mov     x1, x25
    mov     x2, x22
    mov     x3, x23
    bl      lantern_block_sigs
11: str     x26, [x23]
    mov     x0, x19                         /* process_block(state, block) */
    mov     x1, x25
    add     x2, x21, #8
    mov     x3, x22
    mov     x4, x23
    mov     x5, x24
    bl      lantern_process_block
    ldr     x9, [x22, #CONFIG_PUBKEY_CACHE] /* the SigTable without the block's entries */
    cbz     x9, 12f
    ldr     x10, [sp, #(L + 40)]
    str     x10, [x9, #(PUBKEY_SIGS + SigTable_used)]
12: cbnz    x0, 7f
    ldr     x9, [x24]
    cbnz    x9, 8f
    ldr     x9, [x21]                       /* if validate_result: assert block.state_root == hash_tree_root(state) */
    cbz     x9, 8f
    str     x26, [x23]
    mov     x0, x19
    ldr     x1, [x22, #CONFIG_STATE_CACHE]
    mov     x2, x23
    add     x3, sp, #(L + 8)
    bl      lantern_state_root
    cbnz    x0, 7f
    add     x14, x25, #BeaconBlock_state_root
    add     x15, sp, #(L + 8)
    NE32    x14, x15, 2f
    b       8f
2:  mov     x9, #LANTERN_INVALID_STATE_ROOT
    str     x9, [x24]
8:  mov     x0, #LANTERN_OK
7:  LEAVE 64
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
SPEC_END state_transition
