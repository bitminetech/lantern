/*
 * Beacon state buffers, RISC-V. Requirements: docs/reference/state.md.
 */

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/* Room of an ExecutionPayloadHeader value with the longest extra_data. */
.set HEADER_ROOM, (ExecutionPayloadHeader__fixed + MAX_EXTRA_DATA_BYTES + 7) / 8 * 8
.endif
.if FORK >= FORK_GLOAS
/* Room of an ExecutionPayloadBid value with MAX_BLOB_COMMITMENTS_PER_BLOCK commitments. */
.set BID_ROOM, (ExecutionPayloadBid__fixed + Bytes48__mem * MAX_BLOB_COMMITMENTS_PER_BLOCK + 7) / 8 * 8
.endif
.if FORK == FORK_PHASE0
/* Room of a PendingAttestation value with the longest aggregation_bits. */
.set PENDING_ATTESTATION_ROOM, (PendingAttestation__fixed + (MAX_VALIDATORS_PER_COMMITTEE + 7) / 8 + 7) / 8 * 8
.endif

/* The stride of a list of nested values, which each start with their size. */
.set STATE_NESTED, -1

/*
 * The parts of a BeaconState of this fork, in field order: PartRef offset, entry stride
 * (0: one nested value; STATE_NESTED: a list of nested values), StateRoom offset or -1 (for
 * one nested value: its least room in bytes), and the least entries a list part has room for.
 */
.macro STATE_PARTS m
    \m BeaconState_historical_roots, Bytes32__mem, 48
    \m BeaconState_eth1_data_votes, Eth1Data__mem, 8
    \m BeaconState_validators, Validator__mem, 0
    \m BeaconState_balances, 8, 0
.if FORK == FORK_PHASE0
    \m BeaconState_previous_epoch_attestations, STATE_NESTED, 56
    \m BeaconState_current_epoch_attestations, STATE_NESTED, 56
.else
    \m BeaconState_previous_epoch_participation, 1, 0
    \m BeaconState_current_epoch_participation, 1, 0
    \m BeaconState_inactivity_scores, 8, 0
.endif
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
    \m BeaconState_latest_execution_payload_header, 0, HEADER_ROOM
.endif
.if FORK >= FORK_CAPELLA
    \m BeaconState_historical_summaries, HistoricalSummary__mem, 16
.endif
.if FORK >= FORK_ELECTRA
    \m BeaconState_pending_deposits, PendingDeposit__mem, 24
    \m BeaconState_pending_partial_withdrawals, PendingPartialWithdrawal__mem, 32
    \m BeaconState_pending_consolidations, PendingConsolidation__mem, 40
.endif
.if FORK >= FORK_GLOAS
    \m BeaconState_builders, Builder__mem, 64
    \m BeaconState_builder_pending_withdrawals, BuilderPendingWithdrawal__mem, 72
    \m BeaconState_latest_execution_payload_bid, 0, BID_ROOM
    \m BeaconState_payload_expected_withdrawals, Withdrawal__mem, -1, MAX_WITHDRAWALS_PER_PAYLOAD
.endif
.endm

/* Checked layout shared by sizing and copying.
 * The first word is the fixed size. Each row holds PartRef offset, element
 * stride (zero for nested values), room offset, room stride, minimum bytes
 * and the largest room count that can be multiplied without overflow.
 * A zero PartRef offset terminates the plan. */
.macro SIZE_LIMIT width
    .if (\width) <= 1
    .quad -1
    .else
    .quad 0x7fffffffffffffff / ((\width) / 2)
    .endif
.endm
.macro SIZE_PART ref, stride, room, least=0
    .if (\stride) == STATE_NESTED
    .quad \ref, 0, \room, PENDING_ATTESTATION_ROOM, 0
    SIZE_LIMIT PENDING_ATTESTATION_ROOM
    .elseif (\stride) == 0
    .quad \ref, 0, 0, 0, \room, -1
    .elseif (\room) < 0
    .quad \ref, \stride, 0, 0, (\least) * (\stride), -1
    .else
    .quad \ref, \stride, \room, \stride, (\least) * (\stride)
    SIZE_LIMIT \stride
    .endif
.endm
    RODATA
    .p2align 3
state_copy_parts:
    .quad BeaconState__fixed
    STATE_PARTS SIZE_PART
    .quad 0
    .text

SPEC_LEAF beacon_state_copy_size
    .option push
    .option norvc
    ADDRESS a3, state_copy_parts
    ld      t0, 0(a3)
    addi    a3, a3, 8
1:  ld      t1, 0(a3)
    beqz    t1, 8f
    add     t1, a0, t1
    ld      t3, 8(t1)
    ld      t4, 8(a3)
    beqz    t4, 2f
    mul     a6, t3, t4
    mv      t2, a6
    j       4f
2:  ld      t1, 0(t1)
    add     t1, a0, t1
    li      t2, 0
3:  beqz    t3, 4f
    ld      t4, 0(t1)
    add     t2, t2, t4
    add     t1, t1, t4
    addi    t3, t3, -1
    j       3b
4:  ld      t1, 16(a3)
    add     t1, a1, t1
    ld      t3, 0(t1)
    ld      t4, 40(a3)
    bltu    t4, t3, 9f
    ld      t4, 24(a3)
    mul     a6, t3, t4
    add     t2, t2, a6
    bltu    t2, a6, 9f
    ld      t1, 32(a3)
    bgeu    t2, t1, 5f
    mv      t2, t1
5:  addi    t1, t2, 7
    bltu    t1, t2, 9f
    srli    t1, t1, 3
    slli    t1, t1, 3
    add     t0, t0, t1
    bltu    t0, t1, 9f
    addi    a3, a3, 48
    j       1b
8:  sd      t0, 0(a2)
    RETURN_OK
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
    .option pop
SPEC_END beacon_state_copy_size

/* Visit the checked plan once. Relocate only complete parts that fit.
 * Continue the size calculation on shortage so overflow has priority.
 * The size word is never overwritten. Discard incomplete output on error. */
SPEC_LEAF beacon_state_copy
    .option push
    .option norvc
    ADDRESS a3, state_copy_parts
    ld      t0, 0(a3)
    addi    a3, a3, 8
    ld      a4, 0(a2)
    bltu    a4, t0, 1f
    li      t2, 0
    addi    a5, a0, 8
    addi    a6, a2, 8
    addi    a7, t0, -8
    j       20f
1:  ld      t1, 0(a3)
    beqz    t1, 8f
    add     t1, a0, t1
    ld      t3, 8(t1)
    ld      t4, 8(a3)
    beqz    t4, 2f
    mul     a6, t3, t4
    mv      t2, a6
    j       4f
2:  ld      t1, 0(t1)
    add     t1, a0, t1
    li      t2, 0
3:  beqz    t3, 4f
    ld      t4, 0(t1)
    add     t2, t2, t4
    add     t1, t1, t4
    addi    t3, t3, -1
    j       3b
4:  ld      a4, 0(a2)
    bltu    a4, t0, 6f
    sub     a4, a4, t0
    bltu    a4, t2, 6f
    ld      t1, 0(a3)
    add     t3, a2, t1
    sd      t0, 0(t3)
    beqz    t2, 6f
    add     t1, a0, t1
    ld      a5, 0(t1)
    add     a5, a0, a5
    add     a6, a2, t0
    mv      a7, t2
20: li      a4, 32
21: bltu    a7, a4, 22f
    ld      t3, 0(a5)
    ld      t4, 8(a5)
    ld      t5, 16(a5)
    ld      t6, 24(a5)
    sd      t3, 0(a6)
    sd      t4, 8(a6)
    sd      t5, 16(a6)
    sd      t6, 24(a6)
    addi    a5, a5, 32
    addi    a6, a6, 32
    addi    a7, a7, -32
    j       21b
22: li      a4, 8
23: bltu    a7, a4, 24f
    ld      t3, 0(a5)
    sd      t3, 0(a6)
    addi    a5, a5, 8
    addi    a6, a6, 8
    addi    a7, a7, -8
    j       23b
24: beqz    a7, 26f
25: lbu     t3, 0(a5)
    sb      t3, 0(a6)
    addi    a5, a5, 1
    addi    a6, a6, 1
    addi    a7, a7, -1
    bnez    a7, 25b
26: beqz    t2, 1b
6:  ld      t1, 16(a3)
    add     t1, a1, t1
    ld      t3, 0(t1)
    ld      t4, 40(a3)
    bltu    t4, t3, 9f
    ld      t4, 24(a3)
    mul     a6, t3, t4
    add     t2, t2, a6
    bltu    t2, a6, 9f
    ld      t1, 32(a3)
    bgeu    t2, t1, 5f
    mv      t2, t1
5:  addi    t1, t2, 7
    bltu    t1, t2, 9f
    srli    t1, t1, 3
    slli    t1, t1, 3
    add     t0, t0, t1
    bltu    t0, t1, 9f
    addi    a3, a3, 48
    j       1b
8:  ld      a4, 0(a2)
    bltu    a4, t0, 7f
    RETURN_OK
7:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
    .option pop
SPEC_END beacon_state_copy
