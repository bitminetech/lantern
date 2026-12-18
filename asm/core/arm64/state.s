/*
 * Beacon state buffers, ARM64. Requirements: docs/reference/state.md.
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

/* Check that the parts above are in field order. */
.set STATE_PART_LAST, 0
.macro STATE_PART_ORDER ref, stride, room, least=0
    .if (\ref) <= STATE_PART_LAST
    .error "STATE_PARTS: out of field order"
    .endif
    .set STATE_PART_LAST, \ref
.endm
STATE_PARTS STATE_PART_ORDER

/*
 * x9 = the capacity a copy gives one part of state x0 with room x1: its entry
 * bytes plus room, at least its least entries, rounded up to 8. Also x10 = its entry
 * bytes, x11 = its count. Uses x12-x15.
 */
.macro PART_CAPACITY ref, stride, room, least=0
    PART    x12, x11, x0, \ref
    .if (\stride) == STATE_NESTED
    mov     x10, #0                         /* the entry bytes: the sum of the nested values' sizes */
    mov     x13, x12
    mov     x14, x11
93: cbz     x14, 94f
    ldr     x15, [x13]
    add     x10, x10, x15
    add     x13, x13, x15
    sub     x14, x14, #1
    b       93b
94: ldr     x9, [x1, #\room]
    MOVQ    x15, PENDING_ATTESTATION_ROOM
    madd    x9, x9, x15, x10
    .elseif \stride
    mov     x13, #\stride
    mul     x10, x11, x13
    .if (\room) >= 0
    ldr     x9, [x1, #\room]
    madd    x9, x9, x13, x10
    .else
    mov     x9, x10
    .endif
    .if \least
    MOVQ    x15, (\least) * (\stride)
    cmp     x9, x15
    csel    x9, x9, x15, hi
    .endif
    .else
    mov     x10, #0                         /* a nested value: its size, when present */
    cbz     x11, 91f
    ldr     x10, [x12]
91: MOVQ    x9, \room
    cmp     x10, x9
    csel    x9, x10, x9, hi
    .endif
    add     x9, x9, #7
    and     x9, x9, #-8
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
    ADDRESS x3, state_copy_parts
    ldr     x4, [x3]
    add     x3, x3, #8
1:  ldr     x5, [x3]
    cbz     x5, 8f
    add     x5, x0, x5
    ldr     x6, [x5, #8]
    ldr     x7, [x3, #8]
    cbz     x7, 2f
    mul     x8, x6, x7
    b       4f
2:  ldr     x5, [x5]
    add     x5, x0, x5
    mov     x8, #0
3:  cbz     x6, 4f
    ldr     x7, [x5]
    add     x8, x8, x7
    add     x5, x5, x7
    sub     x6, x6, #1
    b       3b
4:  ldr     x5, [x3, #16]
    add     x5, x1, x5
    ldr     x6, [x5]
    ldr     x7, [x3, #40]
    cmp     x7, x6
    b.lo    9f
    ldr     x7, [x3, #24]
    mul     x6, x6, x7
    adds    x8, x8, x6
    b.cs    9f
    ldr     x5, [x3, #32]
    cmp     x8, x5
    csel    x8, x5, x8, lo
    adds    x8, x8, #7
    b.cs    9f
    lsr     x8, x8, #3
    lsl     x8, x8, #3
    adds    x4, x4, x8
    b.cs    9f
    add     x3, x3, #48
    b       1b
8:  str     x4, [x2]
    RETURN_OK
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END beacon_state_copy_size

/* x19 state, x20 room, x21 out, x22 cursor. */
.macro COPY_PART ref, stride, room, least=0
    mov     x0, x19
    mov     x1, x20
    PART_CAPACITY \ref, \stride, \room, \least
    STQ     x22, x21, \ref                  /* out's PartRef: offset and count */
    STQ     x11, x21, (\ref) + 8
    add     x0, x21, x22
    mov     x1, x12
    mov     x2, x10
    add     x22, x22, x9
    bl      lantern_copy
.endm

SPEC_FUNCTION beacon_state_copy
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    add     x2, sp, #L
    bl      lantern_beacon_state_copy_size
    cbnz    x0, 8f
    ldr     x9, [sp, #L]
    ldr     x10, [x21]
    cmp     x10, x9
    b.lo    9f
    add     x0, x21, #8                     /* the fixed part, after out's own size */
    add     x1, x19, #8
    MOVQ    x2, BeaconState__fixed - 8
    bl      lantern_copy
    MOVQ    x22, BeaconState__fixed
    STATE_PARTS COPY_PART
    mov     x0, #LANTERN_OK
    LEAVE 16
8:  LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END beacon_state_copy
