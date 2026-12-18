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

/*
 * t0 = the capacity a copy gives one part of state a0 with room a1: its entry
 * bytes plus room, at least its least entries, rounded up to 8. Also t1 = its entry
 * bytes, t2 = its count, t3 = where its entries are. Uses t4-t6, a7.
 */
.macro PART_CAPACITY ref, stride, room, least=0
    PART    t3, t2, a0, \ref
    .if (\stride) == STATE_NESTED
    li      t1, 0                           # the entry bytes: the sum of the nested values' sizes
    mv      t5, t3
    mv      t6, t2
93: beqz    t6, 94f
    ld      t4, 0(t5)
    add     t1, t1, t4
    add     t5, t5, t4
    addi    t6, t6, -1
    j       93b
94: ld      t0, (\room)(a1)
    li      t4, PENDING_ATTESTATION_ROOM
    mul     t0, t0, t4
    add     t0, t0, t1
    .elseif \stride
    li      t4, \stride
    mul     t1, t2, t4
    .if (\room) >= 0
    ld      t0, (\room)(a1)
    mul     t0, t0, t4
    add     t0, t0, t1
    .else
    mv      t0, t1
    .endif
    .if \least
    li      t5, (\least) * (\stride)
    bgeu    t0, t5, 95f
    mv      t0, t5
95:
    .endif
    .else
    li      t1, 0                           # a nested value: its size, when present
    beqz    t2, 91f
    ld      t1, 0(t3)
91: li      t0, \room
    bleu    t1, t0, 92f
    mv      t0, t1
92:
    .endif
    addi    t0, t0, 7
    andi    t0, t0, -8
.endm

/* Checked size plan, generated from the same field list as COPY_PART.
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

/* s1 state, s2 room, s3 out, s4 cursor. */
.macro COPY_PART ref, stride, room, least=0
    mv      a0, s1
    mv      a1, s2
    PART_CAPACITY \ref, \stride, \room, \least
    STQ     s4, s3, \ref                    # out's PartRef: offset and count
    STQ     t2, s3, (\ref) + 8
    add     a0, s3, s4
    mv      a1, t3
    mv      a2, t1
    add     s4, s4, t0
    call    lantern_copy
.endm

SPEC_FUNCTION beacon_state_copy
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    addi    a2, sp, L
    call    lantern_beacon_state_copy_size
    bnez    a0, 8f
    ld      t0, L(sp)
    ld      t1, 0(s3)
    bltu    t1, t0, 9f
    addi    a0, s3, 8                       # the fixed part, after out's own size
    addi    a1, s1, 8
    li      a2, BeaconState__fixed - 8
    call    lantern_copy
    li      s4, BeaconState__fixed
    STATE_PARTS COPY_PART
    li      a0, LANTERN_OK
    LEAVE 16
8:  LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END beacon_state_copy
