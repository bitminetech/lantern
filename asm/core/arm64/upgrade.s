/*
 * Fork upgrades, ARM64. Requirements: docs/reference/fork-upgrades.md.
 * The object of a fork reads the state of the fork before with the PRE_ layouts.
 */

.if BeaconState_validators != PRE_BeaconState_validators
.error "the validators of the states before and after an upgrade are not at one offset"
.endif

/* How an upgrade fills a part of the new state. */
.set UP_COPY, 1                     /* the part of the same name in the state before */
.set UP_ZEROS, 2                    /* one zero entry for each validator */
.set UP_EMPTY, 3                    /* no entries */
.set UP_HEADER_EMPTY, 4             /* ExecutionPayloadHeader() */
.set UP_HEADER, 5                   /* the header of the state before, with the new fields zero */
.set UP_APPEND, 6                   /* room for x26 entries that the upgrade appends: electra pending deposits, gloas builders */
.set UP_BID, 7                      /* gloas: the ExecutionPayloadBid of upgrade_to_gloas */

/*
 * The parts of the new state, in field order: name, stride (0: one nested value), StateRoom offset
 * or -1 (for one nested value: its least room in bytes), how, the least entries of a list part.
 */
.macro UP_PARTS m
    \m historical_roots, Bytes32__mem, 48, UP_COPY
    \m eth1_data_votes, Eth1Data__mem, 8, UP_COPY
    \m validators, Validator__mem, 0, UP_COPY
    \m balances, 8, 0, UP_COPY
.if FORK == FORK_ALTAIR
    \m previous_epoch_participation, 1, 0, UP_ZEROS
    \m current_epoch_participation, 1, 0, UP_ZEROS
    \m inactivity_scores, 8, 0, UP_ZEROS
.else
    \m previous_epoch_participation, 1, 0, UP_COPY
    \m current_epoch_participation, 1, 0, UP_COPY
    \m inactivity_scores, 8, 0, UP_COPY
.endif
.if FORK == FORK_BELLATRIX
    \m latest_execution_payload_header, 0, HEADER_ROOM, UP_HEADER_EMPTY
.elseif FORK == FORK_CAPELLA || FORK == FORK_DENEB
    \m latest_execution_payload_header, 0, HEADER_ROOM, UP_HEADER
.elseif FORK > FORK_DENEB && FORK <= FORK_FULU
    \m latest_execution_payload_header, 0, HEADER_ROOM, UP_COPY
.endif
.if FORK == FORK_CAPELLA
    \m historical_summaries, HistoricalSummary__mem, 16, UP_EMPTY
.elseif FORK > FORK_CAPELLA
    \m historical_summaries, HistoricalSummary__mem, 16, UP_COPY
.endif
.if FORK == FORK_ELECTRA
    \m pending_deposits, PendingDeposit__mem, 24, UP_APPEND
    \m pending_partial_withdrawals, PendingPartialWithdrawal__mem, 32, UP_EMPTY
    \m pending_consolidations, PendingConsolidation__mem, 40, UP_EMPTY
.elseif FORK > FORK_ELECTRA
    \m pending_deposits, PendingDeposit__mem, 24, UP_COPY
    \m pending_partial_withdrawals, PendingPartialWithdrawal__mem, 32, UP_COPY
    \m pending_consolidations, PendingConsolidation__mem, 40, UP_COPY
.endif
.if FORK == FORK_GLOAS
    \m builders, Builder__mem, 64, UP_APPEND
    \m builder_pending_withdrawals, BuilderPendingWithdrawal__mem, 72, UP_EMPTY
    \m latest_execution_payload_bid, 0, BID_ROOM, UP_BID
    \m payload_expected_withdrawals, Withdrawal__mem, -1, UP_EMPTY, MAX_WITHDRAWALS_PER_PAYLOAD
.endif
.endm

/* Check that the parts above are the parts of STATE_PARTS (state.s), in its order. */
.set UP_PART_LAST, 0
.macro UP_PART_ORDER name, stride, room, how, least=0
    .if (BeaconState_\name) <= UP_PART_LAST
    .error "UP_PARTS: out of field order"
    .endif
    .set UP_PART_LAST, BeaconState_\name
    .set UP_PART_COUNT, UP_PART_COUNT + 1
.endm
.macro STATE_PART_COUNT ref, stride, room, least=0
    .set STATE_PART_TOTAL, STATE_PART_TOTAL + 1
.endm
.set UP_PART_COUNT, 0
.set STATE_PART_TOTAL, 0
UP_PARTS UP_PART_ORDER
STATE_PARTS STATE_PART_COUNT
.if UP_PART_COUNT != STATE_PART_TOTAL
.error "UP_PARTS: not the parts of STATE_PARTS"
.endif

/* The fixed fields that the new state takes from the state before. */
.macro UP_FIXED m
    \m genesis_time
    \m genesis_validators_root
    \m slot
    \m latest_block_header
    \m block_roots
    \m state_roots
    \m eth1_data
    \m eth1_deposit_index
    \m randao_mixes
    \m slashings
    \m justification_bits
    \m previous_justified_checkpoint
    \m current_justified_checkpoint
    \m finalized_checkpoint
.if FORK >= FORK_BELLATRIX
    \m current_sync_committee
    \m next_sync_committee
.endif
.if FORK >= FORK_DENEB
    \m next_withdrawal_index
    \m next_withdrawal_validator_index
.endif
.if FORK >= FORK_FULU
    \m deposit_requests_start_index
    \m deposit_balance_to_consume
    \m exit_balance_to_consume
    \m earliest_exit_epoch
    \m consolidation_balance_to_consume
    \m earliest_consolidation_epoch
.endif
.if FORK >= FORK_GLOAS
    \m proposer_lookahead
.endif
.endm

/* Copy the fixed field name of the state before x19 to the new state x23. */
.macro UP_COPY_FIELD name
    .if BeaconState_\name\()__mem != PRE_BeaconState_\name\()__mem
    .error "UP_FIXED: a field changes its size"
    .endif
    ADDQ    x0, x23, BeaconState_\name
    ADDQ    x1, x19, PRE_BeaconState_\name
    MOVQ    x2, BeaconState_\name\()__mem
    bl      lantern_copy
.endm

/* x10 = the entries of the new part name. */
.macro UP_COUNT name, how
.if (\how) == UP_COPY
    LDQ     x10, x19, PRE_BeaconState_\name + 8
.elseif (\how) == UP_ZEROS
    LDQ     x10, x19, PRE_BeaconState_validators + 8
.elseif (\how) == UP_APPEND
    mov     x10, x26
.elseif (\how) == UP_EMPTY
    mov     x10, #0
.else
    mov     x10, #1                         /* one nested value */
.endif
.endm

/*
 * x9 = the bytes of a part of x10 entries of stride with the room at room of StateRoom x20, at
 * least its least entries, rounded up to 8; a nested value: its least room. Uses x13.
 */
.macro UP_CAPACITY stride, room, least=0
.if \stride
    mov     x13, #\stride
    .if (\room) >= 0
    ldr     x9, [x20, #\room]
    add     x9, x9, x10
    .else
    mov     x9, x10
    .endif
    .if \least
    mov     x14, #(\least)
    cmp     x9, x14
    csel    x9, x9, x14, hi
    .endif
    mul     x9, x9, x13
    add     x9, x9, #7
    and     x9, x9, #-8
.else
    MOVQ    x9, \room
.endif
.endm


/* Write the part name of the new state x23 at cursor x24, from the state before x19, and move the cursor. */
.macro UP_WRITE_PART name, stride, room, how, least=0
    UP_COUNT \name, \how
    UP_CAPACITY \stride, \room, \least
    STQ     x24, x23, BeaconState_\name
.if (\how) == UP_APPEND
    STQ     xzr, x23, BeaconState_\name + 8
.else
    STQ     x10, x23, BeaconState_\name + 8
.endif
    add     x0, x23, x24
    add     x24, x24, x9
.if (\how) == UP_COPY
    PART    x1, x11, x19, PRE_BeaconState_\name
    .if \stride
    mov     x13, #\stride
    mul     x2, x10, x13
    .else
    ldr     x2, [x1]                        /* a nested value: its size */
    .endif
    bl      lantern_copy
.elseif (\how) == UP_ZEROS
    mov     x13, #\stride
    mul     x1, x10, x13
    ZERO_SPAN x0, x1, (L + 240)
.elseif (\how) == UP_HEADER_EMPTY
    bl      lantern_upgrade_empty_header
.elseif (\how) == UP_HEADER
    /* Gather only the live extra_data bytes into the zero-padded input. */
    mov     x2, x0
    PART    x0, x11, x19, PRE_BeaconState_latest_execution_payload_header
    PART    x9, x10, x0, PRE_ExecutionPayloadHeader_extra_data
    add     x1, sp, #(L + 32)
    stp     xzr, xzr, [x1]
    stp     xzr, xzr, [x1, #16]
    mov     x11, #0
971:cmp     x11, x10
    b.hs    972f
    ldrb    w12, [x9, x11]
    strb    w12, [x1, x11]
    add     x11, x11, #1
    b       971b
972:bl      lantern_upgrade_header
.elseif (\how) == UP_BID
    mov     x2, x0
    mov     x0, x19
    mov     x1, x22
    bl      lantern_upgrade_bid
    cbnz    x0, 7f
.endif
.endm

.if FORK == FORK_BELLATRIX
/* ExecutionPayloadHeader() at x0. */
LOCAL_FUNCTION lantern_upgrade_empty_header
    UNWIND_END_PROLOGUE
    /* The empty Bellatrix header has no extra_data storage. Its size and
     * extra_data offset both point to the end of the fixed fields. */
    mov     x9, #ExecutionPayloadHeader__fixed
    mov     x10, #0
    .irp off, 0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400,408,416,424,432,440,448,456,464,472,480,488,496,504,512,520,528,536,544,552
    .if (\off == 0) || (\off == ExecutionPayloadHeader_extra_data)
    str     x9, [x0, #\off]
    .else
    str     x10, [x0, #\off]
    .endif
    .endr
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_upgrade_empty_header
.endif

.if FORK == FORK_CAPELLA || FORK == FORK_DENEB
/* The old fixed part, padded extra_data and new HEADER_ROOM are separate.
 * The size and PartRef are rebuilt. The final word of prev_randao also
 * contains four alignment bytes that are cleared before publication. */
.if (PRE_ExecutionPayloadHeader_extra_data != 448) || (ExecutionPayloadHeader_extra_data != 448) || (MAX_EXTRA_DATA_BYTES != 32)
.error "unexpected payload header layout"
.endif
.if FORK == FORK_CAPELLA
.if (PRE_ExecutionPayloadHeader__fixed != 560) || (ExecutionPayloadHeader__fixed != 592)
.error "unexpected Capella header sizes"
.endif
.else
.if (PRE_ExecutionPayloadHeader__fixed != 592) || (ExecutionPayloadHeader__fixed != 608)
.error "unexpected Deneb header sizes"
.endif
.endif
LOCAL_FUNCTION lantern_upgrade_header
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #456]
    add     x9, x9, #(ExecutionPayloadHeader__fixed + 7)
    and     x9, x9, #-8
    str     x9, [x2]
    .irp off, 8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400
    ldr     x9, [x0, #\off]
    str     x9, [x2, #(\off)]
    .endr
    ldr     x9, [x0, #408]
    lsl     x9, x9, #32
    lsr     x9, x9, #32
    str     x9, [x2, #408]
    .irp off, 416,424,432,440
    ldr     x9, [x0, #\off]
    str     x9, [x2, #(\off)]
    .endr
    mov     x9, #ExecutionPayloadHeader__fixed
    str     x9, [x2, #448]
    .irp off, 456,464,472,480,488,496,504,512,520,528,536,544,552
    ldr     x9, [x0, #\off]
    str     x9, [x2, #(\off)]
    .endr
.if FORK == FORK_DENEB
    .irp off, 560,568,576,584
    ldr     x9, [x0, #\off]
    str     x9, [x2, #(\off)]
    .endr
.endif
    mov     x9, #0
    .irp off, 0,8,16,24
    .if PRE_ExecutionPayloadHeader__fixed + \off < ExecutionPayloadHeader__fixed
    str     x9, [x2, #(PRE_ExecutionPayloadHeader__fixed + \off)]
    .endif
    .endr
    .irp off, 0,8,16,24
    ldr     x9, [x1, #\off]
    str     x9, [x2, #(ExecutionPayloadHeader__fixed + \off)]
    .endr
    RETURN_OK
END_FUNCTION lantern_upgrade_header
.endif

.if FORK == FORK_ELECTRA
/* Electra queue length from Deneb validator and balance arrays. */
LOCAL_FUNCTION lantern_upgrade_deposit_count
    UNWIND_END_PROLOGUE
    mov     x9, #0
    mov     x11, #0
    MOVQ    x12, MIN_ACTIVATION_BALANCE
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0, #Validator_activation_epoch]
    add     x10, x10, #1
    cbz     x10, 4f
    ldrb    w10, [x0, #Validator_withdrawal_credentials]
    cmp     x10, #COMPOUNDING_WITHDRAWAL_PREFIX
    b.ne    3f
    ldr     x10, [x2]
    cmp     x12, x10
    b.hs    3f
4:  add     x11, x11, #1
3:  add     x0, x0, #Validator__mem
    add     x2, x2, #8
    add     x9, x9, #1
    b       1b
2:  str     x11, [x3]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_upgrade_deposit_count

.macro ELIGIBILITY_CMP a, b
    add     x14, x2, \a, lsl #7
    ldr     x14, [x14, #Validator_activation_eligibility_epoch]
    add     x15, x2, \b, lsl #7
    ldr     x15, [x15, #Validator_activation_eligibility_epoch]
    cmp     x14, x15
    b.ne    95f
    cmp     \a, \b
95:
.endm

.macro ELIGIBILITY_SIFT root, end
97: lsl     x5, \root, #1
    add     x5, x5, #1                      /* child = 2 * root + 1 */
    cmp     x5, \end
    b.hs    98f
    ldr     x7, [x0, x5, lsl #3]
    add     x6, x5, #1
    cmp     x6, \end
    b.hs    96f
    ldr     x8, [x0, x6, lsl #3]
    ELIGIBILITY_CMP x8, x7                          /* the larger child */
    csel    x5, x6, x5, hi
    csel    x7, x8, x7, hi
96: ldr     x8, [x0, \root, lsl #3]
    ELIGIBILITY_CMP x8, x7
    b.hs    98f
    str     x7, [x0, \root, lsl #3]
    str     x8, [x0, x5, lsl #3]
    mov     \root, x5
    b       97b
98:
.endm

/* Build one heap on the validator indices. Resolve equal eligibility
 * epochs by index. The count pointer names the caller's list header. */
LOCAL_FUNCTION lantern_sort_by_eligibility
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    lsr     x9, x1, #1
1:  cbz     x9, 2f
    sub     x9, x9, #1
    mov     x3, x9
    b       3f
2:  cmp     x1, #2
    b.lo    9f
    sub     x1, x1, #1
    ldr     x5, [x0]
    ldr     x6, [x0, x1, lsl #3]
    str     x6, [x0]
    str     x5, [x0, x1, lsl #3]
    mov     x3, #0
3:  ELIGIBILITY_SIFT    x3, x1
    b       1b
9:  mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_sort_by_eligibility

.if (Validator_pubkey != PendingDeposit_pubkey) || (Validator_withdrawal_credentials != PendingDeposit_withdrawal_credentials) || (PendingDeposit_amount != 80)
.error "upgrade_to_electra copies the pubkey and credentials of a Validator into a PendingDeposit in one block"
.endif
.endif

.if FORK >= FORK_ALTAIR
/* A checked plan of the new state's fixed and variable lengths. Each
 * row names an old PartRef, its contribution per entry, the extra room
 * field and its stride, a minimum in bytes and a multiplication limit.
 * A zero stride ignores the old count. Appends are counted in the final
 * scan: both append widths are multiples of eight, so no padding changes. */
.macro UP_SIZE_PART name, stride, room, how, least=0
.if (\stride) == 0
    .quad PRE_BeaconState_validators, 0, 0, 0, \room, -1
.elseif (\room) < 0
    .quad PRE_BeaconState_validators, 0, 0, 0, (\least)*(\stride), -1
.else
    .if (\how) == UP_COPY
    .quad PRE_BeaconState_\name, \stride
    .elseif (\how) == UP_ZEROS
    .quad PRE_BeaconState_validators, \stride
    .else
    .quad PRE_BeaconState_validators, 0
    .endif
    .quad \room, \stride, (\least)*(\stride)
    SIZE_LIMIT \stride
.endif
.endm
    RODATA
    .p2align 3
upgrade_size_parts:
    .quad BeaconState__fixed
    UP_PARTS UP_SIZE_PART
    .quad 0
.if FORK == FORK_ELECTRA
    .quad PRE_BeaconState_validators, PRE_BeaconState_balances, MIN_ACTIVATION_BALANCE
.elseif FORK == FORK_GLOAS
    .quad PRE_BeaconState_pending_deposits, 0, 0
.else
    .quad 0, 0, 0
.endif
    .text

SPEC_LEAF upgrade_size
    ADDRESS x3, upgrade_size_parts
    ldr     x4, [x3]
    add     x3, x3, #8
1:  ldr     x5, [x3]
    cbz     x5, 5f
    add     x5, x0, x5
    ldr     x6, [x5, #8]
    ldr     x7, [x3, #8]
    mul     x8, x6, x7
    ldr     x5, [x3, #16]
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
5:  ldr     x5, [x3, #8]
    cbz     x5, 8f
    add     x5, x0, x5
    ldr     x6, [x5, #8]
    ldr     x7, [x5]
    add     x7, x0, x7
    ldr     x5, [x3, #16]
    cbz     x5, 6f
    add     x5, x0, x5
    ldr     x5, [x5]
    add     x5, x0, x5
    ldr     x8, [x3, #24]
1:  cbz     x6, 8f
    ldr     x9, [x7, #104]
    cmn     x9, #1
    b.eq    2f
    ldrb    w9, [x7, #48]
    cmp     x9, #COMPOUNDING_WITHDRAWAL_PREFIX
    b.ne    3f
    ldr     x9, [x5]
    cmp     x9, x8
    b.ls    3f
2:  adds    x4, x4, #192
    b.cs    9f
3:  add     x7, x7, #128
    add     x5, x5, #8
    sub     x6, x6, #1
    b       1b
6:  cbz     x6, 8f
    ldrb    w9, [x7, #48]
    cmp     x9, #BUILDER_WITHDRAWAL_PREFIX
    b.ne    7f
    adds    x4, x4, #96
    b.cs    9f
7:  add     x7, x7, #192
    sub     x6, x6, #1
    b       6b
8:  str     x4, [x2]
    RETURN_OK
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END upgrade_size
.endif

.if FORK == FORK_ALTAIR
/*
 * x19 state, x20 pre, x21 scratch, x22 the entry, x23 entries left, x24 committee, x25 flags mask,
 * x26 scratch size, x27 the size callees get. Locals: L flags (FLAGS_BYTES).
 */
SPEC_FUNCTION translate_participation
    ENTER 64
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    NEED_SCRATCH x21, x19, 2, 9f
    ldr     x26, [x21]
    LDQ     x9, x19, BeaconState_validators + 8
    SCRATCH_LIST x24, x21, x26, 0, x9       /* the committee: the last list */
    SCRATCH_GIVE x21, x26, 1, x9
    ldr     x27, [x21]
    PART    x22, x23, x20, PRE_BeaconState_previous_epoch_attestations
1:  cbz     x23, 8f                         /* for attestation in pending_attestations */
    MOVQ    x9, FLAGS_BYTES
    str     x9, [sp, #L]
    mov     x0, x19                         /* participation_flag_indices = get_attestation_participation_flag_indices(state, data, inclusion_delay) */
    ADDQ    x1, x22, PRE_PendingAttestation_data
    ADDQ    x2, x22, PRE_PendingAttestation_inclusion_delay
    add     x3, sp, #L
    bl      lantern_get_attestation_participation_flag_indices
    cbnz    x0, 7f
    mov     x25, #0                         /* the flags as one mask: add_flag of each */
    ldr     x9, [sp, #(L + LIST_COUNT)]
    add     x10, sp, #(L + LIST_FIXED)
2:  cbz     x9, 3f
    ldr     x11, [x10], #8
    mov     x12, #1
    lsl     x12, x12, x11
    orr     x25, x25, x12
    sub     x9, x9, #1
    b       2b
3:  str     x27, [x21]
    mov     x0, x19                         /* committee = get_beacon_committee(state, data.slot, data.index) */
    ADDQ    x1, x22, PRE_PendingAttestation_data + PRE_AttestationData_slot
    ADDQ    x2, x22, PRE_PendingAttestation_data + PRE_AttestationData_index
    mov     x4, x21
    mov     x5, x24
    mov     x3, xzr
    bl      lantern_get_beacon_committee
    cbnz    x0, 7f
    PART    x10, x11, x22, PRE_PendingAttestation_aggregation_bits
    PART    x12, x13, x19, BeaconState_previous_epoch_participation
    ldr     x14, [x24, #LIST_COUNT]
    add     x15, x24, #LIST_FIXED
    mov     x9, #0
4:  cmp     x9, x14                         /* each committee member whose aggregation bit is set */
    b.hs    6f
    cmp     x9, x11
    b.hs    6f
    lsr     x16, x9, #3
    ldrb    w16, [x10, x16]
    and     x17, x9, #7
    lsr     w16, w16, w17
    tbz     w16, #0, 5f
    ldr     x16, [x15, x9, lsl #3]
    ldrb    w17, [x12, x16]
    orr     w17, w17, w25
    strb    w17, [x12, x16]
5:  add     x9, x9, #1
    b       4b
6:  ldr     x9, [x22]                       /* the next nested value */
    add     x22, x22, x9
    sub     x23, x23, #1
    b       1b
8:  mov     x0, #LANTERN_OK
7:  str     x26, [x21]
    LEAVE 64
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
SPEC_END translate_participation
.endif

.if FORK >= FORK_FULU
/* x19 state, x20 scratch, x21 out, x22 scratch size, x23 i. Locals: L epoch. */
SPEC_FUNCTION initialize_proposer_lookahead
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    NEED_SCRATCH x20, x19, 2, 9f
    ldr     x22, [x20]
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    mov     x23, #0
1:  cmp     x23, #(MIN_SEED_LOOKAHEAD + 1)  /* for i in range(MIN_SEED_LOOKAHEAD + 1) */
    b.hs    8f
    str     x22, [x20]
    mov     x0, x19                         /* lookahead.extend(get_beacon_proposer_indices(state, current_epoch + i)) */
    add     x1, sp, #L
    mov     x2, x20
    MOVQ    x9, 8 * SLOTS_PER_EPOCH
    madd    x3, x23, x9, x21
    bl      lantern_get_beacon_proposer_indices
    cbnz    x0, 7f
    ldr     x9, [sp, #L]
    adds    x9, x9, #1
    b.cs    6f
    str     x9, [sp, #L]
    add     x23, x23, #1
    b       1b
8:  mov     x0, #LANTERN_OK
7:  str     x22, [x20]
    LEAVE 16
6:  mov     x0, #LANTERN_INVALID_OVERFLOW
    b       7b
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END initialize_proposer_lookahead
.endif

.if FORK == FORK_GLOAS
.if (BeaconState_execution_payload_availability % 8) || (SLOTS_PER_HISTORICAL_ROOT % 64)
.error "upgrade_to_gloas sets execution_payload_availability 8 bytes at a time"
.endif

/* PendingDeposit table, its PartRef and the output builder count. */
LOCAL_FUNCTION lantern_upgrade_builder_count
    UNWIND_END_PROLOGUE
    mov     x9, #0
    mov     x11, #0
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldrb    w10, [x0, #PRE_PendingDeposit_withdrawal_credentials]
    cmp     x10, #BUILDER_WITHDRAWAL_PREFIX
    b.ne    3f
    add     x11, x11, #1
3:  add     x0, x0, #PRE_PendingDeposit__mem
    add     x9, x9, #1
    b       1b
2:  str     x11, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_upgrade_builder_count

/* Fulu pre, borrowed scratch, fixed self-build bid, in core ABI order.
 * No execution requests exist at the upgrade. Both preset roots are
 * checked against ETHLIB in LanternReference.UpgradeBidRoot. */
.if ExecutionPayloadBid__fixed != 248 || ExecutionPayloadBid_execution_requests_root != 216
.error "recheck the empty Gloas bid layout"
.endif
LOCAL_FUNCTION lantern_upgrade_bid
    UNWIND_END_PROLOGUE
    movz    x3, #(PRE_BeaconState_latest_execution_payload_header & 0xffff)
    movk    x3, #(PRE_BeaconState_latest_execution_payload_header >> 16), lsl #16
    add     x3, x0, x3
    ldr     x1, [x3]
    add     x1, x0, x1
    mov     x3, #ExecutionPayloadBid__fixed
    str     x3, [x2]
    .irp off, 0,8,16,24
    ldr     x3, [x1, #(PRE_ExecutionPayloadHeader_parent_hash + \off)]
    str     x3, [x2, #(ExecutionPayloadBid_parent_block_hash + \off)]
    .endr
    .irp off, 0,8,16,24
    ldr     x3, [x0, #(PRE_BeaconState_latest_block_header + PRE_BeaconBlockHeader_parent_root + \off)]
    str     x3, [x2, #(ExecutionPayloadBid_parent_block_root + \off)]
    .endr
    .irp off, 0,8,16,24
    ldr     x3, [x1, #(PRE_ExecutionPayloadHeader_block_hash + \off)]
    str     x3, [x2, #(ExecutionPayloadBid_block_hash + \off)]
    .endr
    add     x4, x1, #PRE_ExecutionPayloadHeader_prev_randao
    .irp off, 0,8,16,24
    ldr     x3, [x4, #\off]
    str     x3, [x2, #(ExecutionPayloadBid_prev_randao + \off)]
    .endr
    .irp off, 0,8,16
    str     xzr, [x2, #(ExecutionPayloadBid_fee_recipient + \off)]
    .endr
    ldr     x3, [x1, #(PRE_ExecutionPayloadHeader_gas_limit)]
    str     x3, [x2, #(ExecutionPayloadBid_gas_limit)]
    mov     x3, #-1
    str     x3, [x2, #(ExecutionPayloadBid_builder_index)]
    ldr     x3, [x0, #(PRE_BeaconState_latest_block_header + PRE_BeaconBlockHeader_slot)]
    str     x3, [x2, #(ExecutionPayloadBid_slot)]
    str     xzr, [x2, #(ExecutionPayloadBid_value)]
    str     xzr, [x2, #(ExecutionPayloadBid_execution_payment)]
    mov     x3, #ExecutionPayloadBid__fixed
    str     x3, [x2, #(ExecutionPayloadBid_blob_kzg_commitments)]
    str     xzr, [x2, #(ExecutionPayloadBid_blob_kzg_commitments + 8)]
    MOVQ    x3, 0xd438e6c309ab687
    str     x3, [x2, #(ExecutionPayloadBid_execution_requests_root + 0)]
    MOVQ    x3, 0xce275eacc4f75708
    str     x3, [x2, #(ExecutionPayloadBid_execution_requests_root + 8)]
    MOVQ    x3, 0x5d2e3cd40811facf
    str     x3, [x2, #(ExecutionPayloadBid_execution_requests_root + 16)]
    MOVQ    x3, 0x23a4a7fe568038f7
    str     x3, [x2, #(ExecutionPayloadBid_execution_requests_root + 24)]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_upgrade_bid

/* x19 state, x20 cache, x21 scratch, x22 the window entry, x23 slot, x24 slots left, x25 scratch size. Locals: L slot. */
SPEC_FUNCTION initialize_ptc_window
    ENTER (16 + 16)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    NEED_SCRATCH x21, x19, 4, 9f
    ldr     x25, [x21]
    mov     x0, x22                         /* empty_previous_epoch: SLOTS_PER_EPOCH committees of index 0 */
    MOVQ    x1, SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    ZERO_ALIGNED x0, x1, (L + 16)
    MOVQ    x9, SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    add     x22, x22, x9
    LDQ     x23, x19, BeaconState_slot
    lsr     x23, x23, #LOG2_SLOTS_PER_EPOCH
    lsl     x23, x23, #LOG2_SLOTS_PER_EPOCH /* compute_start_slot_at_epoch(get_current_epoch(state)) */
    mov     x24, #((MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH)
1:  str     x23, [sp, #L]                   /* ptcs += [compute_ptc(state, start_slot + index) for index in range(SLOTS_PER_EPOCH)], each epoch */
    str     x25, [x21]
    mov     x0, x19
    add     x1, sp, #L
    mov     x2, x20
    mov     x3, x21
    mov     x4, x22
    bl      lantern_compute_ptc
    cbnz    x0, 7f
    MOVQ    x9, PayloadTimelinessCommittee__mem
    add     x22, x22, x9
    subs    x24, x24, #1
    b.eq    8f
    adds    x23, x23, #1                    /* a start slot past 2^64 - 1 */
    b.cs    6f
    b       1b
8:  mov     x0, #LANTERN_OK
7:  str     x25, [x21]
    LEAVE (16 + 16)
6:  mov     x0, #LANTERN_INVALID_OVERFLOW
    b       7b
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (16 + 16)
SPEC_END initialize_ptc_window

/*
 * x19 state, x20 config, x21 scratch, x22 result, x23 the deposit, x24 deposits left, x25 the next kept
 * entry, x26 kept count, x27 scratch size. Locals: L valid, L+8 PAYLOAD_BUILDER_VERSION, L+16 kept count.
 */
.if PendingDeposit_pubkey != 0 || PendingDeposit_withdrawal_credentials != 48 || PendingDeposit_amount != 80
.error "recheck borrowed deposit fields"
.endif
SPEC_FUNCTION onboard_builders_from_pending_deposits
    ENTER 112
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    NEED_SCRATCH x21, x19, 0, 9f
    str     xzr, [x22]
    ldr     x27, [x21]
    PART    x23, x24, x19, BeaconState_pending_deposits  /* room for a new builder of each builder deposit, before any change */
    mov     x9, #0
1:  cbz     x24, 2f
    ldrb    w10, [x23, #PendingDeposit_withdrawal_credentials]
    cmp     w10, #BUILDER_WITHDRAWAL_PREFIX
    cinc    x9, x9, eq
    add     x23, x23, #PendingDeposit__mem
    sub     x24, x24, #1
    b       1b
2:  LDQ     x10, x19, BeaconState_builders
    LDQ     x11, x19, BeaconState_builders + 8
    LDQ     x12, x19, BeaconState_builder_pending_withdrawals
    sub     x12, x12, x10
    mov     x13, #Builder__mem
    udiv    x12, x12, x13
    sub     x12, x12, x11
    cmp     x12, x9
    b.lo    9f
    PART    x23, x24, x19, BeaconState_pending_deposits
    mov     x25, x23
    mov     x26, #0
3:  cbz     x24, 8f                         /* for deposit in state.pending_deposits */
    add     x0, x23, #PendingDeposit_withdrawal_credentials
    add     x1, sp, #L
    bl      lantern_is_builder_withdrawal_credential
    ldr     x9, [sp, #L]
    cbz     x9, 5f                          /* not a builder credential: pending_deposits.append(deposit) */
    mov     x0, x19                         /* deposit.pubkey in builder_pubkeys, of the builders now */
    add     x1, x23, #PendingDeposit_pubkey
    FIND_PUBKEY_INDEX lantern_builder_find, BeaconState_builders, Builder__mem, (L + 32)
    PART    x9, x10, x19, BeaconState_builders
    cmp     x0, x10
    b.lo    4f
    str     x27, [x21]
    mov     x0, x23                         /* is_valid_deposit_signature(pubkey, withdrawal_credentials, amount, signature) */
    mov     x1, x20
    mov     x2, x21
    add     x3, sp, #L
    bl      lantern_is_valid_deposit_signature
    cbnz    x0, 7f
    ldr     x9, [sp, #L]
    cbnz    x9, 35f
    mov     x0, x19                         /* not valid: kept when deposit.pubkey in validator_pubkeys */
    add     x1, x23, #PendingDeposit_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 32)
    cmn     x0, #1
    b.ne    5f
    str     x26, [sp, #(L + 16)]            /* or is_pending_validator(pending_deposits, deposit.pubkey): the entries kept so far */
    str     x27, [x21]
    PART    x0, x9, x19, BeaconState_pending_deposits
    add     x1, sp, #(L + 16)
    add     x2, x23, #PendingDeposit_pubkey
    mov     x3, x20
    mov     x4, x21
    add     x5, sp, #L
    bl      lantern_is_pending_validator
    cbnz    x0, 7f
    ldr     x9, [sp, #L]
    cbnz    x9, 5f
    b       6f                              /* else dropped */
35: mov     x9, #PAYLOAD_BUILDER_VERSION
    str     x9, [sp, #(L + 8)]
    /* Reuse the dead lookup workspace. No argument may alias the writable state. */
    ldr     x9, [x23, #0]
    str     x9, [sp, #(L + 16)]
    ldr     x9, [x23, #8]
    str     x9, [sp, #(L + 24)]
    ldr     x9, [x23, #16]
    str     x9, [sp, #(L + 32)]
    ldr     x9, [x23, #24]
    str     x9, [sp, #(L + 40)]
    ldr     x9, [x23, #32]
    str     x9, [sp, #(L + 48)]
    ldr     x9, [x23, #40]
    str     x9, [sp, #(L + 56)]
    ldr     x9, [x23, #48]
    str     x9, [sp, #(L + 64)]
    ldr     x9, [x23, #56]
    str     x9, [sp, #(L + 72)]
    ldr     x9, [x23, #64]
    str     x9, [sp, #(L + 80)]
    ldr     x9, [x23, #72]
    str     x9, [sp, #(L + 88)]
    ldr     x9, [x23, #80]
    str     x9, [sp, #(L + 96)]
    ldr     x9, [x23, #PendingDeposit_slot]
    str     x9, [sp, #(L + 104)]
    mov     x0, x19                         /* add_builder_to_registry(state, pubkey, PAYLOAD_BUILDER_VERSION, withdrawal_credentials[12:], amount, slot) */
    add     x1, sp, #(L + 16)
    add     x2, sp, #(L + 8)
    add     x3, sp, #(L + 76)
    add     x4, sp, #(L + 96)
    add     x5, sp, #(L + 104)
    bl      lantern_add_builder_to_registry
    cbnz    x0, 7f
    b       6f
4:  mov     x10, #Builder__mem              /* state.builders[builder_index].balance += deposit.amount */
    madd    x9, x0, x10, x9
    ldr     x10, [x9, #Builder_balance]
    ldr     x11, [x23, #PendingDeposit_amount]
    adds    x10, x10, x11
    b.cs    96f
    str     x10, [x9, #Builder_balance]
    b       6f
5:  cmp     x25, x23                        /* pending_deposits.append(deposit): in place, as entry x26 */
    b.eq    55f
    mov     x0, x25
    mov     x1, x23
    mov     x2, #PendingDeposit__mem
    bl      lantern_copy
55: add     x25, x25, #PendingDeposit__mem
    add     x26, x26, #1
6:  add     x23, x23, #PendingDeposit__mem
    sub     x24, x24, #1
    b       3b
8:  STQ     x26, x19, BeaconState_pending_deposits + 8  /* state.pending_deposits = pending_deposits */
    mov     x0, #LANTERN_OK
7:  str     x27, [x21]
    LEAVE 112
96: mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [x22]
    mov     x0, #LANTERN_OK
    b       7b
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 112
SPEC_END onboard_builders_from_pending_deposits
.endif

/*
 * The upgrade of the fork, under its spec name.
 * x19 pre, x20 room, x21 config, x22 scratch, x23 out, x24 cursor, x25 validator count,
 * x26 electra: pending deposits, gloas: builder deposits, x27 scratch size, x28 entry.
 * Locals: L size, L+8 epoch, L+16 a number, L+24 index, L+32 PendingDeposit (PendingDeposit__mem).
 */
.macro UPGRADE_FUNCTION name, version
SPEC_FUNCTION \name
    ENTER (240 + 16)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    ldr     x27, [x22]
    mov     x0, x19
    mov     x1, x20
    add     x2, sp, #L
    bl      lantern_upgrade_size
    cbnz    x0, 7f
    ldr     x9, [sp, #L]
    ldr     x10, [x23]
    cmp     x10, x9
    b.lo    9f
.if FORK == FORK_ALTAIR
    NEED_SCRATCH_B x22, x19, 2, SYNC_COMMITTEE_SCRATCH, 9f
.elseif FORK == FORK_ELECTRA || FORK == FORK_FULU
    NEED_SCRATCH x22, x19, 2, 9f
.elseif FORK == FORK_GLOAS
    NEED_SCRATCH x22, x19, 4, 9f
.endif
    LDQ     x25, x19, PRE_BeaconState_validators + 8
.if FORK == FORK_ELECTRA
    MOVQ    x1, PRE_BeaconState_validators
    add     x1, x19, x1
    ldr     x0, [x1]
    add     x0, x19, x0
    LDQ     x2, x19, PRE_BeaconState_balances
    add     x2, x19, x2
    add     x3, sp, #L
    bl      lantern_upgrade_deposit_count
    ldr     x26, [sp, #L]
.elseif FORK == FORK_GLOAS
    MOVQ    x1, PRE_BeaconState_pending_deposits
    add     x1, x19, x1
    ldr     x0, [x1]
    add     x0, x19, x0
    add     x2, sp, #L
    bl      lantern_upgrade_builder_count
    ldr     x26, [sp, #L]
.endif
    add     x0, x23, #8                     /* the fixed part, after out's own size: zero, then the shared fields */
    MOVQ    x1, BeaconState__fixed - 8
    ZERO_ALIGNED x0, x1, (L + 240)
    UP_FIXED UP_COPY_FIELD
    ADDQ    x9, x19, PRE_BeaconState_fork + PRE_Fork_current_version
    ldr     w10, [x9]
    ADDQ    x9, x23, BeaconState_fork       /* fork = Fork(pre.fork.current_version, the fork's version, epoch) */
    str     w10, [x9, #Fork_previous_version]
    ldr     w10, [x21, #\version]
    str     w10, [x9, #Fork_current_version]
    LDQ     x10, x19, PRE_BeaconState_slot
    lsr     x10, x10, #LOG2_SLOTS_PER_EPOCH
    str     x10, [x9, #Fork_epoch]
    str     x10, [sp, #(L + 8)]
    MOVQ    x24, BeaconState__fixed         /* the parts, in field order */
    UP_PARTS UP_WRITE_PART
.if FORK == FORK_ALTAIR
    str     x27, [x22]
    mov     x0, x23                         /* translate_participation(post, pre.previous_epoch_attestations) */
    mov     x1, x19
    mov     x2, x22
    bl      lantern_translate_participation
    cbnz    x0, 7f
    str     x27, [x22]
    mov     x0, x23                         /* post.current_sync_committee = get_next_sync_committee(post) */
    mov     x1, x22
    ADDQ    x2, x23, BeaconState_current_sync_committee
    bl      lantern_get_next_sync_committee
    cbnz    x0, 7f
    str     x27, [x22]
    mov     x0, x23                         /* post.next_sync_committee = get_next_sync_committee(post) */
    mov     x1, x22
    ADDQ    x2, x23, BeaconState_next_sync_committee
    bl      lantern_get_next_sync_committee
    cbnz    x0, 7f
.elseif FORK == FORK_ELECTRA
    add     x0, sp, #(L + 8)                /* earliest_exit_epoch = compute_activation_exit_epoch(epoch) */
    add     x1, sp, #(L + 16)
    bl      lantern_compute_activation_exit_epoch
    cbnz    x0, 7f
    ldr     x10, [sp, #(L + 16)]
    STQ     x10, x23, BeaconState_earliest_consolidation_epoch
    PART    x11, x12, x23, BeaconState_validators
1:  cbz     x12, 2f                         /* max with each exit_epoch other than FAR_FUTURE_EPOCH */
    ldr     x13, [x11, #Validator_exit_epoch]
    add     x11, x11, #Validator__mem
    sub     x12, x12, #1
    cmn     x13, #1
    b.eq    1b
    cmp     x13, x10
    csel    x10, x13, x10, hi
    b       1b
2:  adds    x10, x10, #1                    /* earliest_exit_epoch += 1 */
    b.cs    6f
    STQ     x10, x23, BeaconState_earliest_exit_epoch
    mov     x10, #-1                        /* UNSET_DEPOSIT_REQUESTS_START_INDEX */
    STQ     x10, x23, BeaconState_deposit_requests_start_index
    str     x27, [x22]
    mov     x0, x23                         /* exit_balance_to_consume = get_activation_exit_churn_limit(post) */
    mov     x1, x21
    mov     x2, x22
    add     x3, sp, #(L + 16)
    bl      lantern_get_activation_exit_churn_limit
    cbnz    x0, 7f
    ldr     x10, [sp, #(L + 16)]
    STQ     x10, x23, BeaconState_exit_balance_to_consume
    str     x27, [x22]
    mov     x0, x23                         /* consolidation_balance_to_consume = get_consolidation_churn_limit(post) */
    mov     x1, x21
    mov     x2, x22
    add     x3, sp, #(L + 16)
    bl      lantern_get_consolidation_churn_limit
    cbnz    x0, 7f
    ldr     x10, [sp, #(L + 16)]
    STQ     x10, x23, BeaconState_consolidation_balance_to_consume
    SCRATCH_LIST x28, x22, x27, 0, x25      /* pre_activation: the last list of scratch */
    PART    x11, x12, x23, BeaconState_validators
    add     x13, x28, #LIST_FIXED
    mov     x14, #0
3:  cmp     x14, x12                        /* the validators with activation_epoch FAR_FUTURE_EPOCH, in index order */
    b.hs    4f
    ldr     x15, [x11, #Validator_activation_epoch]
    add     x11, x11, #Validator__mem
    cmn     x15, #1
    b.ne    35f
    str     x14, [x13], #8
35: add     x14, x14, #1
    b       3b
4:  add     x9, x28, #LIST_FIXED
    sub     x13, x13, x9
    lsr     x13, x13, #3
    str     x13, [x28, #LIST_COUNT]
    add     x0, x28, #LIST_FIXED            /* sorted by (activation_eligibility_epoch, index) */
    add     x1, x28, #LIST_COUNT
    PART    x2, x9, x23, BeaconState_validators
    bl      lantern_sort_by_eligibility
    add     x0, sp, #(L + 32 + PendingDeposit_signature)   /* signature: G2_POINT_AT_INFINITY; slot: GENESIS_SLOT */
    mov     x1, #96
    ZERO_ALIGNED x0, x1, (L + 240)
    mov     w9, #0xc0
    strb    w9, [sp, #(L + 32 + PendingDeposit_signature)]
    str     xzr, [sp, #(L + 32 + PendingDeposit_slot)]
    ldr     x9, [x28, #LIST_COUNT]
    add     x9, x28, x9, lsl #3
    add     x9, x9, #LIST_FIXED
    str     x9, [sp, #(L + 16)]             /* the end of the list */
    add     x28, x28, #LIST_FIXED
5:  ldr     x9, [sp, #(L + 16)]
    cmp     x28, x9
    b.hs    55f
    ldr     x10, [x28], #8                  /* for index in pre_activation */
    PART    x11, x12, x23, BeaconState_balances
    ldr     x13, [x11, x10, lsl #3]
    str     xzr, [x11, x10, lsl #3]         /* post.balances[index] = 0 */
    str     x13, [sp, #(L + 32 + PendingDeposit_amount)]
    PART    x11, x12, x23, BeaconState_validators
    add     x11, x11, x10, lsl #7
    str     xzr, [x11, #Validator_effective_balance]
    mov     x12, #-1
    str     x12, [x11, #Validator_activation_eligibility_epoch]
    add     x0, sp, #(L + 32)               /* PendingDeposit(validator.pubkey, validator.withdrawal_credentials, balance, ...) */
    mov     x1, x11
    mov     x2, #(PendingDeposit_amount)
    bl      lantern_copy
    mov     x0, x23
    add     x1, sp, #(L + 32)
    bl      lantern_append_pending_deposit
    cbnz    x0, 7f
    b       5b
55: mov     x28, #0
56: cmp     x28, x25                        /* queue_excess_active_balance for each compounding validator */
    b.hs    8f
    PART    x11, x12, x23, BeaconState_validators
    add     x11, x11, x28, lsl #7
    ldrb    w12, [x11, #Validator_withdrawal_credentials]
    cmp     w12, #COMPOUNDING_WITHDRAWAL_PREFIX
    b.ne    57f
    str     x28, [sp, #(L + 24)]
    mov     x0, x23
    add     x1, sp, #(L + 24)
    bl      lantern_queue_excess_active_balance
    cbnz    x0, 7f
57: add     x28, x28, #1
    b       56b
.elseif FORK == FORK_FULU
    str     x27, [x22]
    mov     x0, x23                         /* post.proposer_lookahead = initialize_proposer_lookahead(post) */
    mov     x1, x22
    ADDQ    x2, x23, BeaconState_proposer_lookahead
    bl      lantern_initialize_proposer_lookahead
    cbnz    x0, 7f
.elseif FORK == FORK_GLOAS
    PART    x1, x9, x19, PRE_BeaconState_latest_execution_payload_header   /* latest_block_hash = pre.latest_execution_payload_header.block_hash */
    ADDQ    x1, x1, PRE_ExecutionPayloadHeader_block_hash
    ADDQ    x0, x23, BeaconState_latest_block_hash
    COPY32  x0, x1
    ADDQ    x9, x23, BeaconState_execution_payload_availability     /* execution_payload_availability: every bit 1 */
    MOVQ    x10, SLOTS_PER_HISTORICAL_ROOT / 64
    mov     x11, #-1
1:  str     x11, [x9], #8
    subs    x10, x10, #1
    b.ne    1b
    LDQ     x9, x23, BeaconState_slot       /* execution_payload_availability[post.slot % SLOTS_PER_HISTORICAL_ROOT] = False */
    and     x9, x9, #(SLOTS_PER_HISTORICAL_ROOT - 1)
    ADDQ    x10, x23, BeaconState_execution_payload_availability
    lsr     x11, x9, #3
    ldrb    w12, [x10, x11]
    and     x13, x9, #7
    mov     w14, #1
    lsl     w14, w14, w13
    bic     w12, w12, w14
    strb    w12, [x10, x11]
    str     x27, [x22]
    mov     x0, x23                         /* post.ptc_window = initialize_ptc_window(post) */
    ldr     x1, [x21, #CONFIG_COMMITTEE_CACHE]
    mov     x2, x22
    ADDQ    x3, x23, BeaconState_ptc_window
    bl      lantern_initialize_ptc_window
    cbnz    x0, 7f
    str     x27, [x22]
    mov     x0, x23                         /* onboard_builders_from_pending_deposits(post) */
    mov     x1, x21
    mov     x2, x22
    add     x3, sp, #(L + 16)
    bl      lantern_onboard_builders_from_pending_deposits
    cbnz    x0, 7f
    ldr     x0, [sp, #(L + 16)]             /* an invalid code: the upgrade's status */
    cbnz    x0, 7f
.endif
8:  mov     x0, #LANTERN_OK
7:  str     x27, [x22]
    LEAVE (240 + 16)
6:  mov     x0, #LANTERN_INVALID_OVERFLOW
    b       7b
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (240 + 16)
SPEC_END \name
.endm

.if FORK == FORK_ALTAIR
UPGRADE_FUNCTION upgrade_to_altair, CONFIG_ALTAIR_FORK_VERSION
.elseif FORK == FORK_BELLATRIX
UPGRADE_FUNCTION upgrade_to_bellatrix, CONFIG_BELLATRIX_FORK_VERSION
.elseif FORK == FORK_CAPELLA
UPGRADE_FUNCTION upgrade_to_capella, CONFIG_CAPELLA_FORK_VERSION
.elseif FORK == FORK_DENEB
UPGRADE_FUNCTION upgrade_to_deneb, CONFIG_DENEB_FORK_VERSION
.elseif FORK == FORK_ELECTRA
UPGRADE_FUNCTION upgrade_to_electra, CONFIG_ELECTRA_FORK_VERSION
.elseif FORK == FORK_FULU
UPGRADE_FUNCTION upgrade_to_fulu, CONFIG_FULU_FORK_VERSION
.elseif FORK == FORK_GLOAS
UPGRADE_FUNCTION upgrade_to_gloas, CONFIG_GLOAS_FORK_VERSION
.endif
