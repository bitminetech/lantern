/*
 * The block steps, the block, slots and the state transition, RISC-V.
 * Requirements: docs/reference/block-processing.md and docs/reference/state-transition.md.
 */

/* ---------------------------------------------------------------- RANDAO and eth1 data */

/*
 * s1 state, s2 body, s3 config, s4 scratch, s5 result, s6 proposer.
 * Locals: L epoch, L+8 proposer index, L+16 domain type, L+24 domain (32),
 * L+56 signing root as a ByteList (56), L+112 sha256(reveal), L+144 mix.
 */
SPEC_LEAF process_randao
    li      a5, 0
    j       lantern_randao_step
SPEC_END process_randao

/*
 * (state, body, config, scratch, result, skip a5): process_randao; with skip 1, no check of the
 * reveal's signature (block production with skip_randao_verification, block-processing.md).
 * s1 state, s2 body, s3 config, s4 scratch, s5 result, s6 the proposer, s7 skip.
 */
LOCAL_FUNCTION lantern_randao_step
    ENTER 176
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s7, a5
.if FORK >= FORK_FULU
    NEED_SCRATCH s4, s1, 0, 9f
.else
    NEED_SCRATCH s4, s1, 2, 9f                  # get_beacon_proposer_index takes S(2)
.endif
    sd      zero, 0(s5)
    ld      s6, 0(s4)
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    mv      a0, s1
.if FORK >= FORK_FULU
    addi    a1, sp, (L + 8)
    call    lantern_get_beacon_proposer_index
.else
    mv      a1, s4
    addi    a2, sp, (L + 8)
    call    lantern_get_beacon_proposer_index
    sd      s6, 0(s4)
    beqz    a0, 1f
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 7f
    j       6f
1:
.endif
    ld      t0, (L + 8)(sp)
    PART    s6, t1, s1, BeaconState_validators
    li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    bgeu    t0, t1, 6f
    slli    t0, t0, 7
    add     s6, s6, t0
    li      t0, DOMAIN_RANDAO               # signing_root = compute_signing_root(epoch, get_domain(state, DOMAIN_RANDAO))
    sw      t0, (L + 16)(sp)
    mv      a0, s1
    addi    a1, sp, (L + 16)
    addi    a2, sp, L
    mv      a3, s4
    addi    a4, sp, (L + 24)
    call    lantern_get_domain
    bnez    a0, 7f
    ADDRESS a0, lantern_type_Uint64
    addi    a1, sp, L
    addi    a2, sp, (L + 24)
    mv      a3, s4
    addi    a4, sp, (L + 80)
    call    lantern_compute_signing_root
    bnez    a0, 7f
    bnez    s7, 3f                          # skip: no check of the reveal's signature
    addi    a0, s6, Validator_pubkey        # assert bls.Verify(proposer.pubkey, signing_root, body.randao_reveal)
    addi    a1, s2, BeaconBlockBody_randao_reveal
    addi    a2, sp, (L + 56)
    mv      a3, s4
    call    lantern_verify_root_signature
    bnez    a0, 7f
    li      a0, LANTERN_INVALID_RANDAO_REVEAL
    beqz    a1, 6f
3:  addi    a0, s2, BeaconBlockBody_randao_reveal   # mix = xor(get_randao_mix(state, epoch), sha256(randao_reveal))
    ADDRESS a1, .Lsha256_length_96
    addi    a2, sp, (L + 112)
    call    lantern_sha256_short
    mv      a0, s1
    addi    a1, sp, L
    addi    a2, sp, (L + 144)
    call    lantern_get_randao_mix
    ld      t0, L(sp)
    li      t1, (EPOCHS_PER_HISTORICAL_VECTOR - 1)
    and     t0, t0, t1
    ADDQ    a2, s1, BeaconState_randao_mixes
    slli    t0, t0, 5
    add     a2, a2, t0
    addi    a0, sp, (L + 144)
    addi    a1, sp, (L + 112)
    call    lantern_xor
    li      a0, LANTERN_OK
7:  LEAVE 176
6:  sd      a0, 0(s5)
    li      a0, LANTERN_OK
    LEAVE 176
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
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
    .option push
    .option norvc
    .set EV_PART, (BeaconState_eth1_data_votes & 4095)
    ld      a6, 0(a3)
    lui     a7, (LANTERN_SCRATCH_FIXED >> 12)
    bltu    a6, a7, 9f
    lui     t3, (BeaconState_eth1_data_votes >> 12)
    add     t3, a0, t3
    ld      a5, EV_PART(t3)
    ld      t1, EV_PART+8(t3)
    ld      a6, EV_PART+24(t3)
.if EV_PERIOD == 2048
    srli    t0, t1, 11
.else
    srli    t0, t1, 5
.endif
    bnez    t0, 9f
    sub     a6, a6, a5
    li      a7, Eth1Data__mem
    mul     t0, t1, a7
    sub     a6, a6, t0
    bgeu    a6, a7, 1f
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
1:  add     a5, a0, a5
    li      t4, 1
    mv      t5, t1
    beqz    t5, 4f
2:
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64
    ld      a6, \k(a5)
    ld      a7, (BeaconBlockBody_eth1_data+\k)(a1)
    bne     a6, a7, 3f
    .endr
    addi    t4, t4, 1
3:  addi    a5, a5, Eth1Data__mem
    addi    t5, t5, -1
    bnez    t5, 2b
4:  addi    t1, t1, 1
    sd      t1, EV_PART+8(t3)
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64
    ld      a6, (BeaconBlockBody_eth1_data+\k)(a1)
    sd      a6, \k(a5)
    .endr
    li      a7, (EV_PERIOD / 2)
    bgeu    a7, t4, 5f
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64
    ld      a6, (BeaconBlockBody_eth1_data+\k)(a1)
    sd      a6, (EV_PART-72+\k)(t3)
    .endr
5:  sd      zero, 0(a4)
    li      a0, LANTERN_OK
    ret
    .option pop
SPEC_END process_eth1_data

.if Eth1Data__mem != 72
.error "lantern_process_eth1_data compares Eth1Data 8 bytes at a time"
.endif

/* ---------------------------------------------------------------- Operations */

/* Call fn(state, entry, config, scratch, result) for each entry of a list of fixed size entries. */
.macro FOR_FIXED value, ref, stride, fn
    PART    s7, s8, \value, \ref
91: beqz    s8, 92f
    sd      s6, 0(s4)
    mv      a0, s1
    mv      a1, s7
    /* The packed request stride is 116. Pass an eight-byte aligned copy. */
    .ifc \fn,lantern_process_consolidation_request
    .irp k,0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112
    lw      t0, \k(s7)
    sw      t0, (L+\k)(sp)
    .endr
    addi    a1, sp, L
    .endif
    mv      a2, s3
    mv      a3, s4
    mv      a4, s5
    call    \fn
    bnez    a0, 7f
    ld      t0, 0(s5)
    bnez    t0, 8f
    li      t0, \stride
    add     s7, s7, t0
    addi    s8, s8, -1
    j       91b
92:
.endm

/* The same for a list of nested values: each starts with its size. */
.macro FOR_VARIABLE value, ref, fn, memo=0
    PART    s7, s8, \value, \ref
91: beqz    s8, 92f
    sd      s6, 0(s4)
    mv      a0, s1
    mv      a1, s7
    mv      a2, s3
    mv      a3, s4
    mv      a4, s5
.if \memo
    addi    a5, sp, L                       # the block's base reward factor
.if FORK >= FORK_GLOAS
    ld      a6, (L + 8)(sp)                 # parent_slot
.endif
.endif
    call    \fn
    bnez    a0, 7f
    ld      t0, 0(s5)
    bnez    t0, 8f
    ld      t0, 0(s7)
    add     s7, s7, t0
    addi    s8, s8, -1
    j       91b
92:
.endm

.if FORK >= FORK_GLOAS
/* Branch to 6f with t2 = LANTERN_INVALID_OPERATIONS when list ref of body s2 has more than max entries. Uses t0-t2, a7. */
.macro MAX_OPS ref, max
    LDQ     t0, s2, (\ref) + 8
    li      t1, \max
    li      t2, LANTERN_INVALID_OPERATIONS
    bgtu    t0, t1, 6f
.endm

/*
 * (state, body, parent_slot, config, scratch, result). s1 state, s2 body, s3 config, s4 scratch,
 * s5 result, s6 scratch size, s7 entry, s8 left. Locals: L the attestations' base reward factor,
 * L+8 the parent_slot pointer.
 */
SPEC_FUNCTION process_operations
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    sd      a2, (L + 8)(sp)
    mv      s3, a3
    mv      s4, a4
    mv      s5, a5
    ld      s6, 0(s4)
    sd      zero, 0(s5)
    sd      zero, L(sp)                     # the attestations' base reward factor: not found yet
    LDQ     t0, s2, BeaconBlockBody_deposits + 8    # assert len(body.deposits) == 0
    li      t2, LANTERN_INVALID_DEPOSITS
    bnez    t0, 6f
    MAX_OPS BeaconBlockBody_proposer_slashings, MAX_PROPOSER_SLASHINGS
    MAX_OPS BeaconBlockBody_attester_slashings, MAX_ATTESTER_SLASHINGS_ELECTRA
    MAX_OPS BeaconBlockBody_attestations, MAX_ATTESTATIONS_ELECTRA
    MAX_OPS BeaconBlockBody_voluntary_exits, MAX_VOLUNTARY_EXITS
    MAX_OPS BeaconBlockBody_bls_to_execution_changes, MAX_BLS_TO_EXECUTION_CHANGES
    MAX_OPS BeaconBlockBody_payload_attestations, MAX_PAYLOAD_ATTESTATIONS
    FOR_FIXED s2, BeaconBlockBody_proposer_slashings, ProposerSlashing__mem, lantern_process_proposer_slashing
    FOR_VARIABLE s2, BeaconBlockBody_attester_slashings, lantern_process_attester_slashing
    FOR_VARIABLE s2, BeaconBlockBody_attestations, lantern_attestation_memo, 1
    FOR_FIXED s2, BeaconBlockBody_voluntary_exits, SignedVoluntaryExit__mem, lantern_process_voluntary_exit
    FOR_FIXED s2, BeaconBlockBody_bls_to_execution_changes, SignedBLSToExecutionChange__mem, lantern_process_bls_to_execution_change
    FOR_FIXED s2, BeaconBlockBody_payload_attestations, PayloadAttestation__mem, lantern_process_payload_attestation
8:  li      a0, LANTERN_OK
7:  LEAVE 16
6:  sd      t2, 0(s5)
    j       8b
SPEC_END process_operations

/* ---------------------------------------------------------------- The parent's execution payload */

.if (ExecutionPayloadBid_fee_recipient | BuilderPendingWithdrawal_fee_recipient) & 7
.error "apply_parent_execution_payload copies the fee recipient 8 bytes at a time"
.endif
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
    LDQ     t0, a0, BeaconState_pending_deposits
    sd      t0, (\base + 0)(sp)
    LDQ     t0, a0, BeaconState_pending_deposits + 8
    sd      t0, (\base + 8)(sp)
    LDQ     t0, a0, BeaconState_pending_partial_withdrawals
    sd      t0, (\base + 16)(sp)
    LDQ     t0, a0, BeaconState_pending_partial_withdrawals + 8
    sd      t0, (\base + 24)(sp)
    LDQ     t0, a0, BeaconState_pending_consolidations
    sd      t0, (\base + 32)(sp)
    LDQ     t0, a0, BeaconState_pending_consolidations + 8
    sd      t0, (\base + 40)(sp)
    LDQ     t0, a0, BeaconState_builders
    sd      t0, (\base + 48)(sp)
    LDQ     t0, a0, BeaconState_builders + 8
    sd      t0, (\base + 56)(sp)
    LDQ     t0, a0, BeaconState_builder_pending_withdrawals
    sd      t0, (\base + 64)(sp)
    LDQ     t0, a0, BeaconState_builder_pending_withdrawals + 8
    sd      t0, (\base + 72)(sp)
    LDQ     t0, a0, BeaconState_latest_execution_payload_bid
    sd      t0, (\base + 80)(sp)
    LDQ     t0, a1, ExecutionRequests_deposits + 8
    sd      t0, (\base + 88)(sp)
    LDQ     t0, a1, ExecutionRequests_withdrawals + 8
    sd      t0, (\base + 96)(sp)
    LDQ     t0, a1, ExecutionRequests_consolidations + 8
    sd      t0, (\base + 104)(sp)
    LDQ     t0, a1, ExecutionRequests_builder_deposits + 8
    sd      t0, (\base + 112)(sp)
    addi    a0, sp, (\base)
    call    lantern_parent_room
.endm

/*
 * (state, requests, config, scratch, result). s1 state, s2 requests, s3 config, s4 scratch,
 * s5 result, s6 scratch size, s7 entry, s8 left, s9 the parent bid, s10 parent_slot.
 * Locals: L payment index, L+16 the BuilderPendingWithdrawal.
 */
SPEC_FUNCTION apply_parent_execution_payload
    ENTER 192
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    ld      s6, 0(s4)
    sd      zero, 0(s5)
    PART    s9, t0, s1, BeaconState_latest_execution_payload_bid  # parent_bid
    LDQ     s10, s1, BeaconState_latest_block_header + BeaconBlockHeader_slot  # parent_slot
    li      t2, LANTERN_INVALID_PARENT_REQUESTS
    LDQ     t0, s2, ExecutionRequests_withdrawals + 8
    li      t1, MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD
    bgtu    t0, t1, 6f
    LDQ     t0, s2, ExecutionRequests_consolidations + 8
    li      t1, MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD
    bgtu    t0, t1, 6f
    LDQ     t0, s2, ExecutionRequests_builder_deposits + 8
    li      t1, MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD
    bgtu    t0, t1, 6f
    LDQ     t0, s2, ExecutionRequests_builder_exits + 8
    li      t1, MAX_BUILDER_EXIT_REQUESTS_PER_PAYLOAD
    bgtu    t0, t1, 6f
    NEED_SCRATCH s4, s1, 1, 9f              # the scratch and the room of the steps, before any change
    mv      a0, s1
    mv      a1, s2
    PARENT_CAPACITY (L + 64)
    bnez    a0, 7f
    srli    t0, s10, LOG2_SLOTS_PER_EPOCH   # parent_epoch
    LDQ     t1, s1, BeaconState_slot
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH    # get_current_epoch(state)
    andi    t3, s10, (SLOTS_PER_EPOCH - 1)
    bne     t0, t1, 1f
    addi    t3, t3, SLOTS_PER_EPOCH         # the current epoch: payment_index = SLOTS_PER_EPOCH + parent_slot % SLOTS_PER_EPOCH
    j       2f
1:  li      t4, 0                           # get_previous_epoch(state)
    beqz    t1, 11f
    addi    t4, t1, -1
11: bne     t0, t4, 3f                      # the previous epoch: payment_index = parent_slot % SLOTS_PER_EPOCH
2:  sd      t3, L(sp)                       # settle_builder_payment(state, payment_index)
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_settle_builder_payment
    CHECK_STATUS s5, 7f, 8f
    j       4f
3:  ld      t0, ExecutionPayloadBid_value(s9)   # elif parent_bid.value > 0: append its withdrawal
    beqz    t0, 4f
    ld      t1, ExecutionPayloadBid_fee_recipient(s9)
    sd      t1, (L + 16 + BuilderPendingWithdrawal_fee_recipient)(sp)
    ld      t1, (ExecutionPayloadBid_fee_recipient + 8)(s9)
    sd      t1, (L + 16 + BuilderPendingWithdrawal_fee_recipient + 8)(sp)
    lwu     t1, (ExecutionPayloadBid_fee_recipient + 16)(s9)
    sw      t1, (L + 16 + BuilderPendingWithdrawal_fee_recipient + 16)(sp)
    sw      zero, (L + 16 + BuilderPendingWithdrawal_fee_recipient + 20)(sp)  # padding
    sd      t0, (L + 16 + BuilderPendingWithdrawal_amount)(sp)
    ld      t1, ExecutionPayloadBid_builder_index(s9)
    sd      t1, (L + 16 + BuilderPendingWithdrawal_builder_index)(sp)
    mv      a0, s1
    ADDRESS a1, part_builder_pending_withdrawals
    /* Keep the index and value disjoint from the writable state. */
    LDQ     t0, s1, BeaconState_builder_pending_withdrawals + 8
    sd      t0, (L + 8)(sp)
    addi    a2, sp, (L + 8)
    addi    a3, sp, (L + 16)
    call    lantern_set_or_append_list
    bnez    a0, 7f
4:  FOR_FIXED s2, ExecutionRequests_deposits, DepositRequest__mem, lantern_process_deposit_request
    FOR_FIXED s2, ExecutionRequests_withdrawals, WithdrawalRequest__mem, lantern_process_withdrawal_request
    FOR_FIXED s2, ExecutionRequests_consolidations, ConsolidationRequest__mem, lantern_process_consolidation_request
    FOR_FIXED s2, ExecutionRequests_builder_deposits, BuilderDepositRequest__mem, lantern_process_builder_deposit_request
    FOR_FIXED s2, ExecutionRequests_builder_exits, BuilderExitRequest__mem, lantern_process_builder_exit_request
    li      t1, (SLOTS_PER_HISTORICAL_ROOT - 1)
    and     t0, s10, t1                     # execution_payload_availability[parent_slot % SLOTS_PER_HISTORICAL_ROOT] = True
    ADDQ    t1, s1, BeaconState_execution_payload_availability
    srli    t2, t0, 3
    add     t1, t1, t2
    lbu     t2, 0(t1)
    andi    t3, t0, 7
    li      t4, 1
    sll     t4, t4, t3
    or      t2, t2, t4
    sb      t2, 0(t1)
    ADDQ    a0, s1, BeaconState_latest_block_hash   # state.latest_block_hash = parent_bid.block_hash
    addi    a1, s9, ExecutionPayloadBid_block_hash
    COPY32  a0, a1
8:  li      a0, LANTERN_OK
7:  sd      s6, 0(s4)
    LEAVE 192
6:  sd      t2, 0(s5)
    j       8b
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    j       7b
SPEC_END apply_parent_execution_payload

/*
 * (state, block, config, scratch, result). s1 state, s2 body, s3 config, s4 scratch, s5 result,
 * s6 the requests, s7 the bid. Locals: L hash_tree_root(requests) (32).
 */
SPEC_FUNCTION process_parent_execution_payload
    ENTER 32
    mv      s1, a0
    PART    s2, t0, a1, BeaconBlock_body
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    sd      zero, 0(s5)
    PART    t0, t1, s2, BeaconBlockBody_signed_execution_payload_bid
    PART    s7, t1, t0, SignedExecutionPayloadBid_message     # bid
    PART    s6, t1, s2, BeaconBlockBody_parent_execution_requests
    addi    t0, s7, ExecutionPayloadBid_parent_block_hash
    PART    t1, t2, s1, BeaconState_latest_execution_payload_bid
    addi    t1, t1, ExecutionPayloadBid_block_hash
    NE32    t0, t1, 1f                      # bid.parent_block_hash != parent_bid.block_hash: the parent was empty
    ADDRESS a0, lantern_type_ExecutionRequests  # assert hash_tree_root(requests) == parent_bid.execution_requests_root
    mv      a1, s6
    mv      a2, s4
    addi    a3, sp, L
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
    addi    t0, sp, L
    PART    t1, t2, s1, BeaconState_latest_execution_payload_bid
    addi    t1, t1, ExecutionPayloadBid_execution_requests_root
    NE32    t0, t1, 6f
    mv      a0, s1                          # apply_parent_execution_payload(state, requests)
    mv      a1, s6
    mv      a2, s3
    mv      a3, s4
    mv      a4, s5
    call    lantern_apply_parent_execution_payload
    LEAVE 32
1:  .irp f, deposits, withdrawals, consolidations, builder_deposits, builder_exits
    LDQ     t0, s6, ExecutionRequests_\f + 8    # assert requests == ExecutionRequests.empty()
    bnez    t0, 6f
    .endr
8:  li      a0, LANTERN_OK
7:  LEAVE 32
6:  li      t0, LANTERN_INVALID_PARENT_REQUESTS
    sd      t0, 0(s5)
    j       8b
SPEC_END process_parent_execution_payload
.else
/* s1 state, s2 body, s3 config, s4 scratch, s5 result, s6 scratch size, s7 entry, s8 left, s9 requests. Locals: L the attestations' base reward factor. */
.if FORK >= FORK_ELECTRA && FORK <= FORK_FULU
.set OP_LOCALS, 128
.else
.set OP_LOCALS, 16
.endif
SPEC_FUNCTION process_operations
    ENTER OP_LOCALS
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    ld      s6, 0(s4)
    sd      zero, 0(s5)
    sd      zero, L(sp)                     # the attestations' base reward factor: not found yet
.if FORK >= FORK_FULU
    LDQ     t0, s2, BeaconBlockBody_deposits + 8    # assert len(body.deposits) == 0
    beqz    t0, 1f
.elseif FORK == FORK_ELECTRA
    LDQ     t0, s1, BeaconState_eth1_data + Eth1Data_deposit_count
    LDQ     t1, s1, BeaconState_deposit_requests_start_index
    bleu    t0, t1, 0f
    mv      t0, t1                          # eth1_deposit_index_limit
0:  LDQ     t1, s1, BeaconState_eth1_deposit_index
    li      t2, 0                           # limit - eth1_deposit_index while below the limit, else 0
    bleu    t0, t1, 3f
    sub     t2, t0, t1
3:  li      t1, MAX_DEPOSITS
    bleu    t2, t1, 4f
    mv      t2, t1
4:  LDQ     t1, s2, BeaconBlockBody_deposits + 8    # assert len(body.deposits) == that
    beq     t2, t1, 1f
.else
    LDQ     t0, s1, BeaconState_eth1_data + Eth1Data_deposit_count
    LDQ     t1, s1, BeaconState_eth1_deposit_index
    li      t2, LANTERN_INVALID_OVERFLOW
    bltu    t0, t1, 2f
    sub     t0, t0, t1                      # state.eth1_data.deposit_count - state.eth1_deposit_index
    li      t1, MAX_DEPOSITS
    bleu    t0, t1, 0f
    mv      t0, t1
0:  LDQ     t1, s2, BeaconBlockBody_deposits + 8    # assert len(body.deposits) == min(MAX_DEPOSITS, ...)
    beq     t0, t1, 1f
.endif
    li      t2, LANTERN_INVALID_DEPOSITS
2:  sd      t2, 0(s5)
    j       8f
1:  FOR_FIXED s2, BeaconBlockBody_proposer_slashings, ProposerSlashing__mem, lantern_process_proposer_slashing
    FOR_VARIABLE s2, BeaconBlockBody_attester_slashings, lantern_process_attester_slashing
.if FORK >= FORK_ALTAIR
    FOR_VARIABLE s2, BeaconBlockBody_attestations, lantern_attestation_memo, 1
.else
    FOR_VARIABLE s2, BeaconBlockBody_attestations, lantern_process_attestation
.endif
.if FORK < FORK_FULU
    FOR_FIXED s2, BeaconBlockBody_deposits, Deposit__mem, lantern_process_deposit
.endif
    FOR_FIXED s2, BeaconBlockBody_voluntary_exits, SignedVoluntaryExit__mem, lantern_process_voluntary_exit
.if FORK >= FORK_CAPELLA
    FOR_FIXED s2, BeaconBlockBody_bls_to_execution_changes, SignedBLSToExecutionChange__mem, lantern_process_bls_to_execution_change
.endif
.if FORK >= FORK_ELECTRA && FORK <= FORK_FULU
    PART    s9, t0, s2, BeaconBlockBody_execution_requests
    FOR_FIXED s9, ExecutionRequests_deposits, DepositRequest__mem, lantern_process_deposit_request
    FOR_FIXED s9, ExecutionRequests_withdrawals, WithdrawalRequest__mem, lantern_process_withdrawal_request
    FOR_FIXED s9, ExecutionRequests_consolidations, ConsolidationRequest__mem, lantern_process_consolidation_request
.endif
8:  li      a0, LANTERN_OK
7:  LEAVE OP_LOCALS
SPEC_END process_operations
.endif

/* ---------------------------------------------------------------- The block */

/* t0 = free entries of one list of state a0: (next part offset - offset) // stride - count. Uses t1-t3, a7. */
.macro FREE ref, next, stride
    LDQ     t1, a0, \ref
    LDQ     t2, a0, (\ref) + 8
    LDQ     t3, a0, \next
    sub     t3, t3, t1
    li      t1, \stride
    divu    t3, t3, t1
    sub     t0, t3, t2
.endm

.if FORK >= FORK_ELECTRA
.if FORK >= FORK_GLOAS
/*
 * Check the storage needed by the parent execution requests, in 8-byte words.
 * Each deficit sets bit 63. Strides and bounds keep successful differences below it.
 */
LOCAL_FUNCTION lantern_parent_room
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    /* Pending deposits, including switches to compounding. */
    li      t1, 0
    ld      t4, 0(a0)
    ld      t3, 16(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t5, 8(a0)
    ld      t4, 88(a0)
    add     t5, t5, t4
    ld      t4, 104(a0)
    add     t5, t5, t4
    mv      t4, t5
    slli    t5, t5, 1
    add     t5, t5, t4
    slli    t5, t5, 3
    sub     t3, t3, t5
    or      t1, t1, t3
    /* Pending partial withdrawals. */
    ld      t4, 16(a0)
    ld      t3, 32(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t5, 24(a0)
    ld      t4, 96(a0)
    add     t5, t5, t4
    mv      t4, t5
    slli    t5, t5, 1
    add     t5, t5, t4
    sub     t3, t3, t5
    or      t1, t1, t3
    /* Pending consolidations. */
    ld      t4, 32(a0)
    ld      t3, 48(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t5, 40(a0)
    ld      t4, 104(a0)
    add     t5, t5, t4
    slli    t5, t5, 1
    sub     t3, t3, t5
    or      t1, t1, t3
    /* Builders. */
    ld      t4, 48(a0)
    ld      t3, 64(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t5, 56(a0)
    ld      t4, 112(a0)
    add     t5, t5, t4
    mv      t4, t5
    slli    t5, t5, 1
    add     t5, t5, t4
    slli    t5, t5, 2
    sub     t3, t3, t5
    or      t1, t1, t3
    /* One pending builder withdrawal. */
    ld      t4, 64(a0)
    ld      t3, 80(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t5, 72(a0)
    addi    t5, t5, 1
    mv      t4, t5
    slli    t5, t5, 2
    add     t5, t5, t4
    sub     t3, t3, t5
    or      t1, t1, t3
    srli    t1, t1, 63
    mv      a0, t1
    ret
    .option pop
END_FUNCTION lantern_parent_room
.else
/*
 * Check the storage needed by the block and its execution requests, in 8-byte words.
 * Each deficit sets bit 63. Strides and bounds keep successful differences below it.
 */
LOCAL_FUNCTION lantern_requests_room
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    /* Pending deposits, including switches to compounding. */
    li      t1, 0
    ld      t4, 0(a0)
    ld      t3, 16(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t5, 8(a0)
    ld      t4, 80(a0)
    add     t5, t5, t4
    ld      t4, 96(a0)
    add     t5, t5, t4
    ld      t4, 104(a0)
    add     t5, t5, t4
    mv      t4, t5
    slli    t5, t5, 1
    add     t5, t5, t4
    slli    t5, t5, 3
    sub     t3, t3, t5
    or      t1, t1, t3
    /* Pending partial withdrawals. */
    ld      t4, 16(a0)
    ld      t3, 32(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t5, 24(a0)
    ld      t4, 88(a0)
    add     t5, t5, t4
    mv      t4, t5
    slli    t5, t5, 1
    add     t5, t5, t4
    sub     t3, t3, t5
    or      t1, t1, t3
    /* Pending consolidations. */
    ld      t4, 32(a0)
    ld      t3, 48(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t5, 40(a0)
    ld      t4, 96(a0)
    add     t5, t5, t4
    slli    t5, t5, 1
    sub     t3, t3, t5
    or      t1, t1, t3
    /* One Eth1 data vote. */
    ld      t4, 56(a0)
    ld      t3, 72(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t5, 64(a0)
    addi    t5, t5, 1
    mv      t4, t5
    slli    t5, t5, 3
    add     t5, t5, t4
    sub     t3, t3, t5
    or      t1, t1, t3
    srli    t1, t1, 63
    mv      a0, t1
    ret
    .option pop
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
    .option push
    .option norvc
    ADDRESS a5, block_room_parts
    /* One vote, then registry growth through Electra. */
    li      t0, 1
    ld      t1, 0(a5)
    add     t1, t1, a0
    ld      t2, 8(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    srli    t2, t2, 3
    li      t1, 9
    mul     t3, t3, t1
    bltu    t2, t3, 9f
    li      t0, 0
    ld      t1, 16(a5)
    beqz    t1, 2f
    ld      t0, 264(a1)
    ld      t1, 8(a5)
    add     t1, t1, a0
    ld      t2, 16(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    li      t1, 128
    mul     t3, t3, t1
    bltu    t2, t3, 9f
    ld      t1, 16(a5)
    add     t1, t1, a0
    ld      t2, 24(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    li      t1, 8
    mul     t3, t3, t1
    bltu    t2, t3, 9f
    ld      t1, 40(a5)
    beqz    t1, 4f
    ld      t1, 24(a5)
    add     t1, t1, a0
    ld      t2, 32(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    bltu    t2, t3, 9f
    ld      t1, 32(a5)
    add     t1, t1, a0
    ld      t2, 40(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    bltu    t2, t3, 9f
    ld      t1, 40(a5)
    add     t1, t1, a0
    ld      t2, 48(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    li      t1, 8
    mul     t3, t3, t1
    bltu    t2, t3, 9f
2:
    /* Execution requests. Each consolidation could also queue a deposit. */
    ld      a2, 56(a5)
    beqz    a2, 11f
    add     a2, a2, a1
    ld      a2, 0(a2)
    add     a2, a2, a1
    ld      t1, 16(a2)
    add     t0, t0, t1
    ld      t1, 48(a2)
    add     t0, t0, t1
    ld      t1, 64(a5)
    add     t1, t1, a0
    ld      t2, 72(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    srli    t2, t2, 3
    li      t1, 24
    mul     t3, t3, t1
    bltu    t2, t3, 9f
    ld      t0, 32(a2)
    ld      t1, 72(a5)
    add     t1, t1, a0
    ld      t2, 80(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    srli    t2, t2, 3
    li      t1, 3
    mul     t3, t3, t1
    bltu    t2, t3, 9f
    ld      t0, 48(a2)
    ld      t1, 80(a5)
    add     t1, t1, a0
    ld      t2, 88(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    srli    t2, t2, 3
    li      t1, 2
    mul     t3, t3, t1
    bltu    t2, t3, 9f
    /* Gloas builder deposits, one pending withdrawal, the bid and the payload withdrawals. */
    ld      t1, 88(a5)
    beqz    t1, 11f
    ld      t0, 64(a2)
    ld      t1, 88(a5)
    add     t1, t1, a0
    ld      t2, 96(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    srli    t2, t2, 3
    li      t1, 12
    mul     t3, t3, t1
    bltu    t2, t3, 9f
    li      t0, 1
    ld      t1, 96(a5)
    add     t1, t1, a0
    ld      t2, 104(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t3, 8(t1)
    add     t3, t3, t0
    srli    t2, t2, 3
    li      t1, 5
    mul     t3, t3, t1
    bltu    t2, t3, 9f
    ld      t0, 120(a5)
    add     t0, t0, a1
    ld      t0, 0(t0)
    add     t0, t0, a1
    ld      t1, 8(t0)
    add     t0, t0, t1
    ld      t0, 0(t0)
    ld      t1, 104(a5)
    add     t1, t1, a0
    ld      t2, 112(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    bltu    t2, t0, 9f
    ld      t0, 128(a5)
    ld      t1, 112(a5)
    add     t1, t1, a0
    ld      t2, 0(a0)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    bltu    t2, t0, 9f
    j       11f
4:
    /* Phase 0. Reserve the full pending-attestation stride in each epoch list. */
    ld      t0, 248(a1)
    li      t1, 424
    mul     t0, t0, t1
    ld      t1, 24(a5)
    add     t1, t1, a0
    ld      t2, 32(a5)
    add     t2, t2, a0
    ld      t2, 0(t2)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t4, 8(t1)
    add     t3, t3, a0
5:
    beqz    t4, 6f
    ld      t1, 0(t3)
    sub     t2, t2, t1
    add     t3, t3, t1
    addi    t4, t4, -1
    j       5b
6:
    bltu    t2, t0, 9f
    ld      t1, 32(a5)
    add     t1, t1, a0
    ld      t2, 0(a0)
    ld      t3, 0(t1)
    sub     t2, t2, t3
    ld      t4, 8(t1)
    add     t3, t3, a0
7:
    beqz    t4, 8f
    ld      t1, 0(t3)
    sub     t2, t2, t1
    add     t3, t3, t1
    addi    t4, t4, -1
    j       7b
8:
    bltu    t2, t0, 9f
11:
    li      a0, LANTERN_OK
    ret
9:
    li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
END_FUNCTION lantern_block_room

/*
 * Scratch size in bytes for a block. Each unsigned maximum selects the
 * difference exactly when the subtraction has no borrow.
 */
LOCAL_FUNCTION lantern_block_scratch
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    /* Attestations and sync aggregate. */
    ld      t3, 0(a0)
    slli    t3, t3, 3
    mv      t1, t3
    slli    t1, t1, 2
    add     t1, t1, t3
    slli    t1, t1, 1
    ld      t4, 8(a0)
    add     t1, t1, t4
    ld      t4, 16(a0)
    add     t3, t3, t4
    mv      t4, t3
    sub     t4, t4, t1
    li      t6, 0
    addi    t6, t6, -1
    sub     t6, t6, t3
    mv      t3, t1
    or      t3, t3, t6
    and     t3, t3, t4
    and     t6, t6, t1
    or      t3, t3, t6
    srli    t3, t3, 63
    addi    t3, t3, -1
    and     t4, t4, t3
    add     t1, t1, t4
    /* Withdrawals. */
    ld      t3, 24(a0)
    mv      t4, t3
    sub     t4, t4, t1
    li      t6, 0
    addi    t6, t6, -1
    sub     t6, t6, t3
    mv      t3, t1
    or      t3, t3, t6
    and     t3, t3, t4
    and     t6, t6, t1
    or      t3, t3, t6
    srli    t3, t3, 63
    addi    t3, t3, -1
    and     t4, t4, t3
    add     t1, t1, t4
    /* Payload attestations. */
    ld      t3, 32(a0)
    mv      t4, t3
    sub     t4, t4, t1
    li      t6, 0
    addi    t6, t6, -1
    sub     t6, t6, t3
    mv      t3, t1
    or      t3, t3, t6
    and     t3, t3, t4
    and     t6, t6, t1
    or      t3, t3, t6
    srli    t3, t3, 63
    addi    t3, t3, -1
    and     t4, t4, t3
    add     t1, t1, t4
    /* Execution payload and transactions. */
    ld      t3, 40(a0)
    ld      t4, 48(a0)
    add     t3, t3, t4
    mv      t4, t3
    sub     t4, t4, t1
    li      t6, 0
    addi    t6, t6, -1
    sub     t6, t6, t3
    mv      t3, t1
    or      t3, t3, t6
    and     t3, t3, t4
    and     t6, t6, t1
    or      t3, t3, t6
    srli    t3, t3, 63
    addi    t3, t3, -1
    and     t4, t4, t3
    add     t1, t1, t4
    sd      t1, 0(a1)
    li      a0, 0
    ret
    .option pop
END_FUNCTION lantern_block_scratch

/* Query words occupy L..L+55, followed by the scratch size. */
.macro BLOCK_SCRATCH_SIZE
    sd      a2, (L + 0)(sp)
    li      t0, LANTERN_SCRATCH_FIXED + 10 * LIST_FIXED + ATTEST_EXTRA
    sd      t0, (L + 8)(sp)
.if FORK >= FORK_ALTAIR
    li      t0, LANTERN_SCRATCH_FIXED + LIST_FIXED + SYNC_AGG_EXTRA
    sd      t0, (L + 16)(sp)
.else
    li      t0, 0
    sd      t0, (L + 16)(sp)
.endif
.if FORK >= FORK_GLOAS
    li      t0, LANTERN_SCRATCH_FIXED + EXPECTED_SCRATCH + EXPECTED_BYTES
    sd      t0, (L + 24)(sp)
    li      t0, LANTERN_SCRATCH_FIXED + PAYLOAD_INDEXED_BYTES + PAYLOAD_KEYS_BYTES
    sd      t0, (L + 32)(sp)
.else
    li      t0, 0
    sd      t0, (L + 24)(sp)
    li      t0, 0
    sd      t0, (L + 32)(sp)
.endif
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
    LDQ     t3, a1, BeaconBlockBody_execution_payload
    add     t3, a1, t3
    TX_BYTES t4, t3, t5
    sd      t4, (L + 40)(sp)
    li      t0, LANTERN_SCRATCH_FIXED + HEADER_ROOM + 24 + PAYLOAD_WLIST_BYTES
    sd      t0, (L + 48)(sp)
    add     t0, t0, t4
    bltu    t0, t4, 9f
.else
    li      t0, 0
    sd      t0, (L + 40)(sp)
    li      t0, 0
    sd      t0, (L + 48)(sp)
.endif
    addi    a0, sp, L
    addi    a1, sp, (L + 56)
    call    lantern_block_scratch
    ld      a0, (L + 56)(sp)
.endm

/* One block step: stop at a failed status or a failed check. */
.macro BLOCK_STEP
    bnez    a0, 7f
    ld      t0, 0(s6)
    bnez    t0, 8f
.endm

/*
 * s1 state, s2 block, s3 execution_valid, s4 config, s5 scratch, s6 result, s7 body, s8 scratch size.
 * Locals: L execution enabled, or gloas's parent_slot.
 */
SPEC_FUNCTION process_block
    ENTER 64
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    PART    s7, t0, s2, BeaconBlock_body
    mv      a0, s1
    mv      a1, s7
    call    lantern_block_room
    bnez    a0, 7f
    mv      a1, s7
    LDQ     a2, s1, BeaconState_validators + 8
    BLOCK_SCRATCH_SIZE
    ld      s8, 0(s5)
    bltu    s8, a0, 9f
    sd      zero, 0(s6)
.if FORK >= FORK_GLOAS
    LDQ     t0, s1, BeaconState_latest_block_header + BeaconBlockHeader_slot
    sd      t0, L(sp)                       # parent_slot = state.latest_block_header.slot
    mv      a0, s1                          # process_parent_execution_payload(state, block)
    mv      a1, s2
    mv      a2, s4
    mv      a3, s5
    mv      a4, s6
    call    lantern_process_parent_execution_payload
    BLOCK_STEP
    sd      s8, 0(s5)
.endif
    mv      a0, s1
    mv      a1, s2
    mv      a2, s4
    mv      a3, s5
    mv      a4, s6
    call    lantern_process_block_header
    BLOCK_STEP
.if FORK >= FORK_GLOAS
    sd      s8, 0(s5)
    mv      a0, s1                          # process_withdrawals(state)
    mv      a1, s4
    mv      a2, s5
    mv      a3, s6
    call    lantern_process_withdrawals
    BLOCK_STEP
    sd      s8, 0(s5)
    mv      a0, s1                          # process_execution_payload_bid(state, block.body.signed_execution_payload_bid)
    PART    a1, t0, s7, BeaconBlockBody_signed_execution_payload_bid
    mv      a2, s4
    mv      a3, s5
    mv      a4, s6
    call    lantern_process_execution_payload_bid
    BLOCK_STEP
.endif
.if FORK >= FORK_CAPELLA && FORK <= FORK_FULU
    sd      s8, 0(s5)
    mv      a0, s1
    PART    a1, t0, s7, BeaconBlockBody_execution_payload
    mv      a2, s4
    mv      a3, s5
    mv      a4, s6
    call    lantern_process_withdrawals
    BLOCK_STEP
    sd      s8, 0(s5)
    mv      a0, s1
    mv      a1, s7
    mv      a2, s3
    mv      a3, s4
    mv      a4, s5
    mv      a5, s6
    call    lantern_process_execution_payload
    BLOCK_STEP
.elseif FORK == FORK_BELLATRIX
    mv      a0, s1                          # if is_execution_enabled(state, block.body):
    mv      a1, s7
    addi    a2, sp, L
    call    lantern_is_execution_enabled
    ld      t0, L(sp)
    beqz    t0, 1f
    sd      s8, 0(s5)
    mv      a0, s1
    mv      a1, s7
    mv      a2, s3
    mv      a3, s4
    mv      a4, s5
    mv      a5, s6
    call    lantern_process_execution_payload
    BLOCK_STEP
1:
.endif
    sd      s8, 0(s5)
    mv      a0, s1
    mv      a1, s7
    mv      a2, s4
    mv      a3, s5
    mv      a4, s6
    ld      a5, 0(s3)                       # bit 1 of execution_valid: no check of the reveal's signature
    srli    a5, a5, 1
    andi    a5, a5, 1
    call    lantern_randao_step
    BLOCK_STEP
    sd      s8, 0(s5)
    mv      a0, s1
    mv      a1, s7
    mv      a2, s4
    mv      a3, s5
    mv      a4, s6
    call    lantern_process_eth1_data
    BLOCK_STEP
    sd      s8, 0(s5)
    mv      a0, s1
    mv      a1, s7
.if FORK >= FORK_GLOAS
    addi    a2, sp, L                       # process_operations(state, block.body, parent_slot)
    mv      a3, s4
    mv      a4, s5
    mv      a5, s6
.else
    mv      a2, s4
    mv      a3, s5
    mv      a4, s6
.endif
    call    lantern_process_operations
    BLOCK_STEP
.if FORK >= FORK_ALTAIR
    sd      s8, 0(s5)
    mv      a0, s1
    ADDQ    a1, s7, BeaconBlockBody_sync_aggregate
    mv      a2, s4
    mv      a3, s5
    mv      a4, s6
    call    lantern_process_sync_aggregate
    BLOCK_STEP
.endif
8:  li      a0, LANTERN_OK
7:  LEAVE 64
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
SPEC_END process_block

/* ---------------------------------------------------------------- Slots */

/* s1 state, s2 scratch, s3 slot index. Locals: L the state root, L+32 the header root. */
SPEC_FUNCTION process_slot
    ENTER 64
    mv      s1, a0
    mv      s4, a1
    mv      s2, a2
    LDQ     s3, s1, BeaconState_slot
    li      t0, (SLOTS_PER_HISTORICAL_ROOT - 1)
    and     s3, s3, t0
    mv      a0, s1                          # previous_state_root = hash_tree_root(state)
    ld      a1, CONFIG_STATE_CACHE(s4)
    mv      a2, s2
    addi    a3, sp, L
    call    lantern_state_root
    bnez    a0, 7f
    ADDQ    t0, s1, BeaconState_state_roots
    slli    t1, s3, 5
    add     t0, t0, t1
    addi    t1, sp, L
    COPY32  t0, t1
    ADDQ    t0, s1, BeaconState_latest_block_header + BeaconBlockHeader_state_root
    ld      t1, 0(t0)
    ld      t2, 8(t0)
    or      t1, t1, t2
    ld      t2, 16(t0)
    or      t1, t1, t2
    ld      t2, 24(t0)
    or      t1, t1, t2
    bnez    t1, 1f
    addi    t1, sp, L                       # the latest header's state root, when it is zero
    COPY32  t0, t1
1:  ADDRESS a0, lantern_type_BeaconBlockHeader  # previous_block_root = hash_tree_root(state.latest_block_header)
    ADDQ    a1, s1, BeaconState_latest_block_header
    mv      a2, s2
    addi    a3, sp, (L + 32)
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
    ADDQ    t0, s1, BeaconState_block_roots
    slli    t1, s3, 5
    add     t0, t0, t1
    addi    t1, sp, (L + 32)
    COPY32  t0, t1
.if FORK >= FORK_GLOAS
    LDQ     t0, s1, BeaconState_slot        # execution_payload_availability[(state.slot + 1) % SLOTS_PER_HISTORICAL_ROOT] = False
    addi    t0, t0, 1
    li      t1, (SLOTS_PER_HISTORICAL_ROOT - 1)
    and     t0, t0, t1
    ADDQ    t1, s1, BeaconState_execution_payload_availability
    srli    t2, t0, 3
    add     t1, t1, t2
    lbu     t2, 0(t1)
    andi    t3, t0, 7
    li      t4, 1
    sll     t4, t4, t3
    not     t4, t4
    and     t2, t2, t4
    sb      t2, 0(t1)
.endif
    li      a0, LANTERN_OK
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
    .option push
    .option norvc
    ADDRESS a5, slots_room_parts
    ld      t4, 0(a2)
    ld      t5, 0(a3)
    bltu    t4, t5, 9f
    ld      a1, 0(a1)
    ld      a2, BeaconState_slot(a0)
    ld      a3, 0(a5)
    srl     t1, a1, a3
    srl     t2, a2, a3
    li      t0, 0
    bltu    t1, t2, 1f
    sub     t0, t1, t2
1:  ld      a3, 8(a5)
    srl     t1, a1, a3
    srl     t2, a2, a3
    li      a1, 0
    bltu    t1, t2, 2f
    sub     a1, t1, t2
2:  addi    a5, a5, 16
3:  ld      t2, 0(a5)
    beqz    t2, 4f
    ld      t5, 32(a5)
    bltu    t5, a1, 9f
    ld      t3, 8(a5)
    add     t3, a0, t3
    ld      t3, 0(t3)
    add     t2, a0, t2
    ld      t5, 0(t2)
    sub     t3, t3, t5
    ld      t5, 8(t2)
    ld      t6, 16(a5)
    mul     t5, t5, t6
    sub     t3, t3, t5
    ld      t6, 24(a5)
    mul     t6, t6, a1
    bltu    t3, t6, 9f
    mv      a1, t0
    addi    a5, a5, 40
    j       3b
4:  ld      t2, 8(a5)
    add     t2, a0, t2
    ld      t2, 0(t2)
    ld      t3, 16(a5)
    mul     t3, t3, t0
    add     t3, t3, t2
    ld      t2, 24(a5)
    mul     t3, t3, t2
    ld      t2, 32(a5)
    add     t3, t3, t2
    bltu    t4, t3, 9f
    beqz    t0, 8f
    ld      t2, 40(a5)
    beqz    t2, 8f
    add     t2, a0, t2
    ld      t3, 0(t2)
    ld      a1, 16(t2)
    ld      a2, 24(t2)
    sub     t4, a1, t3
    add     a1, a0, a1
5:  beqz    a2, 8f
    ld      t2, 0(a1)
    bltu    t4, t2, 9f
    sub     t4, t4, t2
    add     a1, a1, t2
    addi    a2, a2, -1
    j       5b
8:  sd      t0, 0(a4)
    li      a0, LANTERN_OK
    ret
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
END_FUNCTION lantern_slots_room

/* s1 state, s2 slot, s3 config, s4 scratch, s5 result, s6 scratch size. */
SPEC_FUNCTION process_slots
    ENTER 16
    mv      s1, a0
    ld      s2, 0(a1)
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    sd      zero, 0(s5)
    LDQ     t0, s1, BeaconState_slot
    bltu    t0, s2, 1f                      # assert state.slot < slot
    li      t0, LANTERN_INVALID_SLOT
    sd      t0, 0(s5)
    j       8f
1:  mv      a0, s1
    mv      a2, s4
    sd      zero, L(sp)
    addi    a3, sp, L
    addi    a4, sp, (L + 8)
    call    lantern_slots_room
    bnez    a0, 7f
    ld      s6, 0(s4)
2:  LDQ     t0, s1, BeaconState_slot
    bgeu    t0, s2, 8f
    sd      s6, 0(s4)
    mv      a0, s1
    mv      a1, s3
    mv      a2, s4
    call    lantern_process_slot
    bnez    a0, 7f
    LDQ     t0, s1, BeaconState_slot
    addi    t0, t0, 1
    andi    t0, t0, (SLOTS_PER_EPOCH - 1)
    bnez    t0, 3f
    sd      s6, 0(s4)
    mv      a0, s1
    mv      a1, s3
    mv      a2, s4
    mv      a3, s5
    call    lantern_process_epoch
    bnez    a0, 7f
    ld      t0, 0(s5)
    bnez    t0, 8f
3:  LDQ     t0, s1, BeaconState_slot
    addi    t0, t0, 1
    STQ     t0, s1, BeaconState_slot
    j       2b
8:  li      a0, LANTERN_OK
7:  LEAVE 16
SPEC_END process_slots

/* ---------------------------------------------------------------- Blocks and the transition */

/*
 * s1 state, s2 signed block, s3 scratch, s4 out, s5 block, s6 proposer.
 * Locals: L epoch, L+8 domain type, L+16 domain (32), L+48 signing root as a ByteList (56).
 */
SPEC_FUNCTION verify_block_signature
    ENTER 112
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    sd      zero, 0(s4)
    PART    s5, t0, s2, SignedBeaconBlock_message
    ld      t0, BeaconBlock_proposer_index(s5)
    PART    s6, t1, s1, BeaconState_validators
    bgeu    t0, t1, 6f
    slli    t0, t0, 7
    add     s6, s6, t0
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    li      t0, DOMAIN_BEACON_PROPOSER
    sw      t0, (L + 8)(sp)
    mv      a0, s1
    addi    a1, sp, (L + 8)
    addi    a2, sp, L
    mv      a3, s3
    addi    a4, sp, (L + 16)
    call    lantern_get_domain
    bnez    a0, 7f
    ADDRESS a0, lantern_type_BeaconBlock
    mv      a1, s5
    addi    a2, sp, (L + 16)
    mv      a3, s3
    addi    a4, sp, (L + 72)
    call    lantern_compute_signing_root
    bnez    a0, 7f
    addi    a0, s6, Validator_pubkey
    addi    a1, s2, SignedBeaconBlock_signature
    addi    a2, sp, (L + 48)
    mv      a3, s3
    call    lantern_verify_root_signature
    bnez    a0, 7f
    sd      a1, 0(s4)
7:  LEAVE 112
6:  li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    LEAVE 112
SPEC_END verify_block_signature

/*
 * s1 state, s2 signed block, s3 options, s4 config, s5 scratch, s6 result, s7 block,
 * s8 scratch size. Locals: L valid, L+8 state root (32).
 */
SPEC_FUNCTION state_transition
    ENTER 64
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    sd      zero, 0(s6)
    PART    s7, t0, s2, SignedBeaconBlock_message
    ld      s8, 0(s5)
    PART    a1, t0, s7, BeaconBlock_body    # before any change: room and scratch for the slots and the block
    mv      a0, s1
    call    lantern_block_room
    bnez    a0, 7f
    mv      a0, s1                          # the epochs the slots cross
    addi    a1, s7, BeaconBlock_slot
    mv      a2, s5
    sd      zero, L(sp)
    addi    a3, sp, L
    addi    a4, sp, (L + 8)
    call    lantern_slots_room
    bnez    a0, 7f
.if FORK >= FORK_ELECTRA
    ld      a1, (L + 8)(sp)
    li      t0, MAX_PENDING_DEPOSITS_PER_EPOCH  # the block's scratch, with every validator they may add
    mul     t0, a1, t0
    LDQ     a2, s1, BeaconState_validators + 8
    add     a2, a2, t0
.else
    LDQ     a2, s1, BeaconState_validators + 8
.endif
    PART    a1, t0, s7, BeaconBlock_body
    BLOCK_SCRATCH_SIZE
    ld      t0, 0(s5)
    bltu    t0, a0, 9f
    ld      t0, 16(s3)                      # slots_done and a state at the block's slot: no process_slots
    beqz    t0, 3f
    LDQ     t0, s1, BeaconState_slot
    ld      t1, BeaconBlock_slot(s7)
    beq     t0, t1, 4f
3:  mv      a0, s1                          # process_slots(state, block.slot)
    addi    a1, s7, BeaconBlock_slot
    mv      a2, s4
    mv      a3, s5
    mv      a4, s6
    call    lantern_process_slots
    bnez    a0, 7f
    ld      t0, 0(s6)
    bnez    t0, 8f
4:  ld      t0, 0(s3)                       # if validate_result: assert verify_block_signature(state, signed_block)
    beqz    t0, 1f
    sd      s8, 0(s5)
    mv      a0, s1
    mv      a1, s2
    mv      a2, s5
    addi    a3, sp, L
    call    lantern_verify_block_signature
    CHECK_STATUS s6, 7f, 8f
    ld      t0, L(sp)
    bnez    t0, 1f
    li      t0, LANTERN_INVALID_BLOCK_SIGNATURE
    sd      t0, 0(s6)
    j       8f
1:  ld      t0, CONFIG_PUBKEY_CACHE(s4)     # the block's attestation signatures at once, into the SigTable
    beqz    t0, 11f
    ld      t0, (PUBKEY_SIGS + SigTable_used)(t0)
    sd      t0, (L + 40)(sp)
    sd      s8, 0(s5)
    mv      a0, s1
    mv      a1, s7
    mv      a2, s4
    mv      a3, s5
    call    lantern_block_sigs
11: sd      s8, 0(s5)
    mv      a0, s1                          # process_block(state, block)
    mv      a1, s7
    addi    a2, s3, 8
    mv      a3, s4
    mv      a4, s5
    mv      a5, s6
    call    lantern_process_block
    ld      t0, CONFIG_PUBKEY_CACHE(s4)     # the SigTable without the block's entries
    beqz    t0, 12f
    ld      t1, (L + 40)(sp)
    sd      t1, (PUBKEY_SIGS + SigTable_used)(t0)
12: bnez    a0, 7f
    ld      t0, 0(s6)
    bnez    t0, 8f
    ld      t0, 0(s3)                       # if validate_result: assert block.state_root == hash_tree_root(state)
    beqz    t0, 8f
    sd      s8, 0(s5)
    mv      a0, s1
    ld      a1, CONFIG_STATE_CACHE(s4)
    mv      a2, s5
    addi    a3, sp, (L + 8)
    call    lantern_state_root
    bnez    a0, 7f
    addi    t0, s7, BeaconBlock_state_root
    addi    t1, sp, (L + 8)
    NE32    t0, t1, 2f
    j       8f
2:  li      t0, LANTERN_INVALID_STATE_ROOT
    sd      t0, 0(s6)
8:  li      a0, LANTERN_OK
7:  LEAVE 64
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
SPEC_END state_transition
