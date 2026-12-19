/*
 * Fork upgrades, RISC-V. Requirements: docs/reference/fork-upgrades.md.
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
.set UP_APPEND, 6                   /* room for s8 entries that the upgrade appends: electra pending deposits, gloas builders */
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

/* Copy the fixed field name of the state before s1 to the new state s5. */
.macro UP_COPY_FIELD name
    .if BeaconState_\name\()__mem != PRE_BeaconState_\name\()__mem
    .error "UP_FIXED: a field changes its size"
    .endif
    ADDQ    a0, s5, BeaconState_\name
    ADDQ    a1, s1, PRE_BeaconState_\name
    li      a2, BeaconState_\name\()__mem
    call    lantern_copy
.endm

/* t0 = the entries of the new part name. */
.macro UP_COUNT name, how
.if (\how) == UP_COPY
    LDQ     t0, s1, PRE_BeaconState_\name + 8
.elseif (\how) == UP_ZEROS
    LDQ     t0, s1, PRE_BeaconState_validators + 8
.elseif (\how) == UP_APPEND
    mv      t0, s8
.elseif (\how) == UP_EMPTY
    li      t0, 0
.else
    li      t0, 1                           # one nested value
.endif
.endm

/*
 * t1 = the bytes of a part of t0 entries of stride with the room at room of StateRoom s2, at least
 * its least entries, rounded up to 8; a nested value: its least room. Uses t2.
 */
.macro UP_CAPACITY stride, room, least=0
.if \stride
    .if (\room) >= 0
    ld      t1, \room(s2)
    add     t1, t1, t0
    .else
    mv      t1, t0
    .endif
    .if \least
    li      t2, \least
    bgeu    t1, t2, 96f
    mv      t1, t2
96:
    .endif
    li      t2, \stride
    mul     t1, t1, t2
    addi    t1, t1, 7
    andi    t1, t1, -8
.else
    li      t1, \room
.endif
.endm


/* Write the part name of the new state s5 at cursor s6, from the state before s1, and move the cursor. */
.macro UP_WRITE_PART name, stride, room, how, least=0
    UP_COUNT \name, \how
    UP_CAPACITY \stride, \room, \least
    STQ     s6, s5, BeaconState_\name
.if (\how) == UP_APPEND
    STQ     zero, s5, BeaconState_\name + 8
.else
    STQ     t0, s5, BeaconState_\name + 8
.endif
    add     a0, s5, s6
    add     s6, s6, t1
.if (\how) == UP_COPY
    PART    a1, a2, s1, PRE_BeaconState_\name
    .if \stride
    li      t2, \stride
    mul     a2, a2, t2
    .else
    ld      a2, 0(a1)                       # a nested value: its size
    .endif
    call    lantern_copy
.elseif (\how) == UP_ZEROS
    li      t2, \stride
    mul     a1, t0, t2
    ZERO_SPAN a0, a1, (88 + 240)
.elseif (\how) == UP_HEADER_EMPTY
    call    lantern_upgrade_empty_header
.elseif (\how) == UP_HEADER
    /* Gather only the live extra_data bytes into the zero-padded input. */
    mv      a2, a0
    PART    a0, t1, s1, PRE_BeaconState_latest_execution_payload_header
    PART    t1, t2, a0, PRE_ExecutionPayloadHeader_extra_data
    addi    a1, sp, L + 32
    sd      zero, 0(a1)
    sd      zero, 8(a1)
    sd      zero, 16(a1)
    sd      zero, 24(a1)
    mv      t3, a1
971:beqz    t2, 972f
    lbu     t4, 0(t1)
    sb      t4, 0(t3)
    addi    t1, t1, 1
    addi    t3, t3, 1
    addi    t2, t2, -1
    j       971b
972:call    lantern_upgrade_header
.elseif (\how) == UP_BID
    mv      a2, a0
    mv      a0, s1
    mv      a1, s4
    call    lantern_upgrade_bid
    bnez    a0, 7f
.endif
.endm

.if FORK == FORK_BELLATRIX
/* ExecutionPayloadHeader() at a0. Locals: sp+0 the header. */
LOCAL_FUNCTION lantern_upgrade_empty_header
    UNWIND_END_PROLOGUE
    /* The empty Bellatrix header has no extra_data storage. Its size and
     * extra_data offset both point to the end of the fixed fields. */
    .option push
    .option norvc
    li      t0, ExecutionPayloadHeader__fixed
    li      t1, 0
    .irp off, 0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400,408,416,424,432,440,448,456,464,472,480,488,496,504,512,520,528,536,544,552
    .if (\off == 0) || (\off == ExecutionPayloadHeader_extra_data)
    sd      t0, \off(a0)
    .else
    sd      t1, \off(a0)
    .endif
    .endr
    .option pop
    li      a0, LANTERN_OK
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
    .option push
    .option norvc
    ld      t0, 456(a0)
    addi    t0, t0, ExecutionPayloadHeader__fixed + 7
    andi    t0, t0, -8
    sd      t0, 0(a2)
    .irp off, 8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400
    ld      t0, \off(a0)
    sd      t0, (\off)(a2)
    .endr
    ld      t0, 408(a0)
    slli    t0, t0, 32
    srli    t0, t0, 32
    sd      t0, 408(a2)
    .irp off, 416,424,432,440
    ld      t0, \off(a0)
    sd      t0, (\off)(a2)
    .endr
    li      t0, ExecutionPayloadHeader__fixed
    sd      t0, 448(a2)
    .irp off, 456,464,472,480,488,496,504,512,520,528,536,544,552
    ld      t0, \off(a0)
    sd      t0, (\off)(a2)
    .endr
.if FORK == FORK_DENEB
    .irp off, 560,568,576,584
    ld      t0, \off(a0)
    sd      t0, (\off)(a2)
    .endr
.endif
    li      t0, 0
    .irp off, 0,8,16,24
    .if PRE_ExecutionPayloadHeader__fixed + \off < ExecutionPayloadHeader__fixed
    sd      t0, (PRE_ExecutionPayloadHeader__fixed + \off)(a2)
    .endif
    .endr
    .irp off, 0,8,16,24
    ld      t0, \off(a1)
    sd      t0, (ExecutionPayloadHeader__fixed + \off)(a2)
    .endr
    RETURN_OK
    .option pop
END_FUNCTION lantern_upgrade_header
.endif

.if FORK == FORK_ELECTRA
/* Electra queue length from Deneb validator and balance arrays. */
LOCAL_FUNCTION lantern_upgrade_deposit_count
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    li      t0, 0
    li      t2, 0
    lui     t3, (MIN_ACTIVATION_BALANCE >> 16)
    addi    t3, t3, ((MIN_ACTIVATION_BALANCE >> 4) & 4095)
    slli    t3, t3, 4
1:  ld      t1, 8(a1)
    bltu    t0, t1, 2f
    sd      t2, 0(a3)
    .option pop
    li      a0, LANTERN_OK
    ret
    .option push
    .option norvc
2:  ld      t1, Validator_activation_epoch(a0)
    addi    t1, t1, 1
    beq     t1, zero, 4f
    ld      t1, Validator_withdrawal_credentials(a0)
    addi    t1, t1, -COMPOUNDING_WITHDRAWAL_PREFIX
    slli    t1, t1, 56
    bne     t1, zero, 3f
    ld      t1, 0(a2)
    bgeu    t3, t1, 3f
4:  addi    t2, t2, 1
3:  addi    a0, a0, Validator__mem
    addi    a2, a2, 8
    addi    t0, t0, 1
    bne     t0, zero, 1b
    .option pop
END_FUNCTION lantern_upgrade_deposit_count

.macro ELIGIBILITY_KEYS
    slli    t5, t4, 7
    add     t5, a2, t5
    ld      t5, Validator_activation_eligibility_epoch(t5)
    slli    t6, t2, 7
    add     t6, a2, t6
    ld      t6, Validator_activation_eligibility_epoch(t6)
    bne     t5, t6, 95f
    mv      t5, t4
    mv      t6, t2
95:
.endm

.macro ELIGIBILITY_SIFT root, end
97: slli    t0, \root, 1
    addi    t0, t0, 1                       # child = 2 * root + 1
    bgeu    t0, \end, 98f
    slli    t3, t0, 3
    add     t3, a0, t3
    ld      t2, 0(t3)
    addi    t1, t0, 1
    bgeu    t1, \end, 96f
    ld      t4, 8(t3)
    ELIGIBILITY_KEYS
    bleu    t5, t6, 96f                     # the larger child
    mv      t0, t1
    mv      t2, t4
96: slli    t3, \root, 3
    add     t3, a0, t3
    ld      t4, 0(t3)
    ELIGIBILITY_KEYS
    bgeu    t5, t6, 98f
    sd      t2, 0(t3)
    slli    t1, t0, 3
    add     t1, a0, t1
    sd      t4, 0(t1)
    mv      \root, t0
    j       97b
98:
.endm

/* Build one heap on the validator indices. Resolve equal eligibility
 * epochs by index. The count pointer names the caller's list header. */
LOCAL_FUNCTION lantern_sort_by_eligibility
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a1, 0(a1)
    srli    a5, a1, 1
1:  beqz    a5, 2f
    addi    a5, a5, -1
    mv      a3, a5
    j       3f
2:  li      t0, 2
    bltu    a1, t0, 9f
    addi    a1, a1, -1
    ld      t0, 0(a0)
    slli    t1, a1, 3
    add     t1, a0, t1
    ld      t2, 0(t1)
    sd      t2, 0(a0)
    sd      t0, 0(t1)
    li      a3, 0
3:  ELIGIBILITY_SIFT    a3, a1
    j       1b
9:  li      a0, LANTERN_OK
    ret
    .option pop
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
    .option push
    .option norvc
    ADDRESS a3, upgrade_size_parts
    ld      t0, 0(a3)
    addi    a3, a3, 8
1:  ld      t1, 0(a3)
    beqz    t1, 50f
    add     t1, a0, t1
    ld      t3, 8(t1)
    ld      t4, 8(a3)
    mul     a6, t3, t4
    mv      t2, a6
    ld      t1, 16(a3)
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
50:  ld      t1, 8(a3)
    beqz    t1, 8f
    add     t1, a0, t1
    ld      t3, 8(t1)
    ld      t4, 0(t1)
    add     t4, a0, t4
    ld      t1, 16(a3)
    beqz    t1, 6f
    add     t1, a0, t1
    ld      t1, 0(t1)
    add     t1, a0, t1
    ld      a6, 24(a3)
1:  beqz    t3, 8f
    ld      t2, 104(t4)
    addi    t2, t2, 1
    beqz    t2, 2f
    lbu     t2, 48(t4)
    addi    t2, t2, -COMPOUNDING_WITHDRAWAL_PREFIX
    bnez    t2, 3f
    ld      t2, 0(t1)
    bgeu    a6, t2, 3f
2:  addi    t0, t0, 192
    sltiu   t2, t0, 192
    bnez    t2, 9f
3:  addi    t4, t4, 128
    addi    t1, t1, 8
    addi    t3, t3, -1
    j       1b
6:  beqz    t3, 8f
    lbu     t2, 48(t4)
    addi    t2, t2, -BUILDER_WITHDRAWAL_PREFIX
    bnez    t2, 7f
    addi    t0, t0, 96
    sltiu   t2, t0, 96
    bnez    t2, 9f
7:  addi    t4, t4, 192
    addi    t3, t3, -1
    j       6b
8:  sd      t0, 0(a2)
    RETURN_OK
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
    .option pop
SPEC_END upgrade_size
.endif

.if FORK == FORK_ALTAIR
/*
 * s1 state, s2 pre, s3 scratch, s4 the entry, s5 entries left, s6 committee, s7 flags mask,
 * s8 scratch size, s9 the size callees get. Locals: L flags (FLAGS_BYTES).
 */
SPEC_FUNCTION translate_participation
    ENTER 64
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    NEED_SCRATCH s3, s1, 2, 9f
    ld      s8, 0(s3)
    LDQ     t2, s1, BeaconState_validators + 8
    SCRATCH_LIST s6, s3, s8, 0, t2          # the committee: the last list
    SCRATCH_GIVE s3, s8, 1, t2
    ld      s9, 0(s3)
    PART    s4, s5, s2, PRE_BeaconState_previous_epoch_attestations
1:  beqz    s5, 8f                          # for attestation in pending_attestations
    li      t0, FLAGS_BYTES
    sd      t0, L(sp)
    mv      a0, s1                          # participation_flag_indices = get_attestation_participation_flag_indices(state, data, inclusion_delay)
    ADDQ    a1, s4, PRE_PendingAttestation_data
    ADDQ    a2, s4, PRE_PendingAttestation_inclusion_delay
    addi    a3, sp, L
    call    lantern_get_attestation_participation_flag_indices
    bnez    a0, 7f
    li      s7, 0                           # the flags as one mask: add_flag of each
    ld      t0, (L + LIST_COUNT)(sp)
    addi    t1, sp, (L + LIST_FIXED)
2:  beqz    t0, 3f
    ld      t2, 0(t1)
    addi    t1, t1, 8
    li      t3, 1
    sll     t3, t3, t2
    or      s7, s7, t3
    addi    t0, t0, -1
    j       2b
3:  sd      s9, 0(s3)
    mv      a0, s1                          # committee = get_beacon_committee(state, data.slot, data.index)
    ADDQ    a1, s4, PRE_PendingAttestation_data + PRE_AttestationData_slot
    ADDQ    a2, s4, PRE_PendingAttestation_data + PRE_AttestationData_index
    mv      a4, s3
    mv      a5, s6
    li      a3, 0
    call    lantern_get_beacon_committee
    bnez    a0, 7f
    PART    t0, t1, s4, PRE_PendingAttestation_aggregation_bits
    PART    t2, t3, s1, BeaconState_previous_epoch_participation
    ld      t4, LIST_COUNT(s6)
    addi    t5, s6, LIST_FIXED
    li      t6, 0
4:  bgeu    t6, t4, 6f                      # each committee member whose aggregation bit is set
    bgeu    t6, t1, 6f
    srli    a1, t6, 3
    add     a1, t0, a1
    lbu     a1, 0(a1)
    andi    a2, t6, 7
    srl     a1, a1, a2
    andi    a1, a1, 1
    beqz    a1, 5f
    slli    a1, t6, 3
    add     a1, t5, a1
    ld      a1, 0(a1)
    add     a1, t2, a1
    lbu     a2, 0(a1)
    or      a2, a2, s7
    sb      a2, 0(a1)
5:  addi    t6, t6, 1
    j       4b
6:  ld      t0, 0(s4)                       # the next nested value
    add     s4, s4, t0
    addi    s5, s5, -1
    j       1b
8:  li      a0, LANTERN_OK
7:  sd      s8, 0(s3)
    LEAVE 64
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
SPEC_END translate_participation
.endif

.if FORK >= FORK_FULU
/* s1 state, s2 scratch, s3 out, s4 scratch size, s5 i. Locals: L epoch. */
SPEC_FUNCTION initialize_proposer_lookahead
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    NEED_SCRATCH s2, s1, 2, 9f
    ld      s4, 0(s2)
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    li      s5, 0
1:  li      t0, MIN_SEED_LOOKAHEAD + 1      # for i in range(MIN_SEED_LOOKAHEAD + 1)
    bgeu    s5, t0, 8f
    sd      s4, 0(s2)
    mv      a0, s1                          # lookahead.extend(get_beacon_proposer_indices(state, current_epoch + i))
    addi    a1, sp, L
    mv      a2, s2
    li      t0, 8 * SLOTS_PER_EPOCH
    mul     t0, s5, t0
    add     a3, s3, t0
    call    lantern_get_beacon_proposer_indices
    bnez    a0, 7f
    ld      t0, L(sp)
    addi    t1, t0, 1
    bltu    t1, t0, 6f
    sd      t1, L(sp)
    addi    s5, s5, 1
    j       1b
8:  li      a0, LANTERN_OK
7:  sd      s4, 0(s2)
    LEAVE 16
6:  li      a0, LANTERN_INVALID_OVERFLOW
    j       7b
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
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
    .option push
    .option norvc
    li      t0, 0
    li      t2, 0
1:  ld      t1, 8(a1)
    bltu    t0, t1, 2f
    sd      t2, 0(a2)
    .option pop
    li      a0, LANTERN_OK
    ret
    .option push
    .option norvc
2:  ld      t1, PRE_PendingDeposit_withdrawal_credentials(a0)
    addi    t1, t1, -BUILDER_WITHDRAWAL_PREFIX
    slli    t1, t1, 56                 # compare just the low byte
    bne     t1, zero, 3f
    addi    t2, t2, 1
3:  addi    a0, a0, PRE_PendingDeposit__mem
    addi    t0, t0, 1
    bne     t0, zero, 1b              # the bounded row index cannot wrap
    .option pop
END_FUNCTION lantern_upgrade_builder_count

/* Fulu pre, borrowed scratch, fixed self-build bid, in core ABI order.
 * No execution requests exist at the upgrade. Both preset roots are
 * checked against ETHLIB in LanternReference.UpgradeBidRoot. */
.if ExecutionPayloadBid__fixed != 248 || ExecutionPayloadBid_execution_requests_root != 216
.error "recheck the empty Gloas bid layout"
.endif
LOCAL_FUNCTION lantern_upgrade_bid
    .option push
    .option norvc
    LDQ     a1, a0, PRE_BeaconState_latest_execution_payload_header
    add     a1, a0, a1
    li      a3, ExecutionPayloadBid__fixed
    sd      a3, 0(a2)
    .irp off, 0,8,16,24
    ld      a3, (PRE_ExecutionPayloadHeader_parent_hash + \off)(a1)
    sd      a3, (ExecutionPayloadBid_parent_block_hash + \off)(a2)
    .endr
    .irp off, 0,8,16,24
    ld      a3, (PRE_BeaconState_latest_block_header + PRE_BeaconBlockHeader_parent_root + \off)(a0)
    sd      a3, (ExecutionPayloadBid_parent_block_root + \off)(a2)
    .endr
    .irp off, 0,8,16,24
    ld      a3, (PRE_ExecutionPayloadHeader_block_hash + \off)(a1)
    sd      a3, (ExecutionPayloadBid_block_hash + \off)(a2)
    .endr
    .irp off, 0,8,16,24
    /* The header's prev_randao starts four bytes into an aligned word. */
    lwu     a3, (PRE_ExecutionPayloadHeader_prev_randao + \off)(a1)
    lwu     a4, (PRE_ExecutionPayloadHeader_prev_randao + \off + 4)(a1)
    slli    a4, a4, 32
    add     a3, a3, a4
    sd      a3, (ExecutionPayloadBid_prev_randao + \off)(a2)
    .endr
    .irp off, 0,8,16
    sd      zero, (ExecutionPayloadBid_fee_recipient + \off)(a2)
    .endr
    ld      a3, (PRE_ExecutionPayloadHeader_gas_limit)(a1)
    sd      a3, (ExecutionPayloadBid_gas_limit)(a2)
    li      a3, -1
    sd      a3, (ExecutionPayloadBid_builder_index)(a2)
    ld      a3, (PRE_BeaconState_latest_block_header + PRE_BeaconBlockHeader_slot)(a0)
    sd      a3, (ExecutionPayloadBid_slot)(a2)
    sd      zero, (ExecutionPayloadBid_value)(a2)
    sd      zero, (ExecutionPayloadBid_execution_payment)(a2)
    li      a3, ExecutionPayloadBid__fixed
    sd      a3, (ExecutionPayloadBid_blob_kzg_commitments)(a2)
    sd      zero, (ExecutionPayloadBid_blob_kzg_commitments + 8)(a2)
    li      a3, 0xd438e6c309ab687
    sd      a3, (ExecutionPayloadBid_execution_requests_root + 0)(a2)
    li      a3, 0xce275eacc4f75708
    sd      a3, (ExecutionPayloadBid_execution_requests_root + 8)(a2)
    li      a3, 0x5d2e3cd40811facf
    sd      a3, (ExecutionPayloadBid_execution_requests_root + 16)(a2)
    li      a3, 0x23a4a7fe568038f7
    sd      a3, (ExecutionPayloadBid_execution_requests_root + 24)(a2)
    li      a0, LANTERN_OK
    ret
    .option pop
END_FUNCTION lantern_upgrade_bid

/* s1 state, s2 cache, s3 scratch, s4 the window entry, s5 slot, s6 slots left, s7 scratch size. Locals: L slot. */
SPEC_FUNCTION initialize_ptc_window
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    NEED_SCRATCH s3, s1, 4, 9f
    ld      s7, 0(s3)
    mv      a0, s4                          # empty_previous_epoch: SLOTS_PER_EPOCH committees of index 0
    li      a1, SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    ZERO_ALIGNED a0, a1, (88 + 16)
    li      t0, SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    add     s4, s4, t0
    LDQ     s5, s1, BeaconState_slot
    srli    s5, s5, LOG2_SLOTS_PER_EPOCH
    slli    s5, s5, LOG2_SLOTS_PER_EPOCH    # compute_start_slot_at_epoch(get_current_epoch(state))
    li      s6, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH
1:  sd      s5, L(sp)                       # ptcs += [compute_ptc(state, start_slot + index) for index in range(SLOTS_PER_EPOCH)], each epoch
    sd      s7, 0(s3)
    mv      a0, s1
    addi    a1, sp, L
    mv      a2, s2
    mv      a3, s3
    mv      a4, s4
    call    lantern_compute_ptc
    bnez    a0, 7f
    li      t0, PayloadTimelinessCommittee__mem
    add     s4, s4, t0
    addi    s6, s6, -1
    beqz    s6, 8f
    addi    s5, s5, 1
    beqz    s5, 6f                          # a start slot past 2^64 - 1
    j       1b
8:  li      a0, LANTERN_OK
7:  sd      s7, 0(s3)
    LEAVE 16
6:  li      a0, LANTERN_INVALID_OVERFLOW
    j       7b
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END initialize_ptc_window

/*
 * s1 state, s2 config, s3 scratch, s4 result, s5 the deposit, s6 deposits left, s7 the next kept entry,
 * s8 kept count, s9 scratch size. Locals: L valid, L+8 PAYLOAD_BUILDER_VERSION, L+16 kept count.
 */
.if PendingDeposit_pubkey != 0 || PendingDeposit_withdrawal_credentials != 48 || PendingDeposit_amount != 80
.error "recheck borrowed deposit fields"
.endif
SPEC_FUNCTION onboard_builders_from_pending_deposits
    ENTER 112
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    NEED_SCRATCH s3, s1, 0, 9f
    sd      zero, 0(s4)
    ld      s9, 0(s3)
    PART    s5, s6, s1, BeaconState_pending_deposits    # room for a new builder of each builder deposit, before any change
    li      t0, 0
    li      t2, BUILDER_WITHDRAWAL_PREFIX
1:  beqz    s6, 2f
    lbu     t1, PendingDeposit_withdrawal_credentials(s5)
    bne     t1, t2, 11f
    addi    t0, t0, 1
11: addi    s5, s5, PendingDeposit__mem
    addi    s6, s6, -1
    j       1b
2:  LDQ     t1, s1, BeaconState_builders
    LDQ     t2, s1, BeaconState_builders + 8
    LDQ     t3, s1, BeaconState_builder_pending_withdrawals
    sub     t3, t3, t1
    li      t4, Builder__mem
    divu    t3, t3, t4
    sub     t3, t3, t2
    bltu    t3, t0, 9f
    PART    s5, s6, s1, BeaconState_pending_deposits
    mv      s7, s5
    li      s8, 0
3:  beqz    s6, 8f                          # for deposit in state.pending_deposits
    addi    a0, s5, PendingDeposit_withdrawal_credentials
    addi    a1, sp, L
    call    lantern_is_builder_withdrawal_credential
    ld      t0, L(sp)
    beqz    t0, 5f                          # not a builder credential: pending_deposits.append(deposit)
    mv      a0, s1                          # deposit.pubkey in builder_pubkeys, of the builders now
    addi    a1, s5, PendingDeposit_pubkey
    FIND_PUBKEY_INDEX lantern_builder_find, BeaconState_builders, Builder__mem, (L + 32)
    PART    t1, t2, s1, BeaconState_builders
    bltu    a0, t2, 4f
    sd      s9, 0(s3)
    mv      a0, s5                          # is_valid_deposit_signature(pubkey, withdrawal_credentials, amount, signature)
    mv      a1, s2
    mv      a2, s3
    addi    a3, sp, L
    call    lantern_is_valid_deposit_signature
    bnez    a0, 7f
    ld      t0, L(sp)
    bnez    t0, 35f
    mv      a0, s1                          # not valid: kept when deposit.pubkey in validator_pubkeys
    addi    a1, s5, PendingDeposit_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 32)
    li      t0, -1
    bne     a0, t0, 5f
    sd      s8, (L + 16)(sp)                # or is_pending_validator(pending_deposits, deposit.pubkey): the entries kept so far
    sd      s9, 0(s3)
    PART    a0, t0, s1, BeaconState_pending_deposits
    addi    a1, sp, L + 16
    addi    a2, s5, PendingDeposit_pubkey
    mv      a3, s2
    mv      a4, s3
    addi    a5, sp, L
    call    lantern_is_pending_validator
    bnez    a0, 7f
    ld      t0, L(sp)
    bnez    t0, 5f
    j       6f                              # else dropped
35: li      t0, PAYLOAD_BUILDER_VERSION
    sd      t0, (L + 8)(sp)
    /* Reuse the dead lookup workspace. No argument may alias the writable state. */
    ld      t0, 0(s5)
    sd      t0, (L + 16)(sp)
    ld      t0, 8(s5)
    sd      t0, (L + 24)(sp)
    ld      t0, 16(s5)
    sd      t0, (L + 32)(sp)
    ld      t0, 24(s5)
    sd      t0, (L + 40)(sp)
    ld      t0, 32(s5)
    sd      t0, (L + 48)(sp)
    ld      t0, 40(s5)
    sd      t0, (L + 56)(sp)
    ld      t0, 48(s5)
    sd      t0, (L + 64)(sp)
    ld      t0, 56(s5)
    sd      t0, (L + 72)(sp)
    ld      t0, 64(s5)
    sd      t0, (L + 80)(sp)
    ld      t0, 72(s5)
    sd      t0, (L + 88)(sp)
    ld      t0, 80(s5)
    sd      t0, (L + 96)(sp)
    ld      t0, PendingDeposit_slot(s5)
    sd      t0, (L + 104)(sp)
    mv      a0, s1                          # add_builder_to_registry(state, pubkey, PAYLOAD_BUILDER_VERSION, withdrawal_credentials[12:], amount, slot)
    addi    a1, sp, (L + 16)
    addi    a2, sp, (L + 8)
    addi    a3, sp, (L + 76)
    addi    a4, sp, (L + 96)
    addi    a5, sp, (L + 104)
    call    lantern_add_builder_to_registry
    bnez    a0, 7f
    j       6f
4:  li      t3, Builder__mem                # state.builders[builder_index].balance += deposit.amount
    mul     t3, a0, t3
    add     t1, t1, t3
    ld      t3, Builder_balance(t1)
    ld      t4, PendingDeposit_amount(s5)
    add     t5, t3, t4
    bltu    t5, t3, 96f
    sd      t5, Builder_balance(t1)
    j       6f
5:  beq     s7, s5, 55f                     # pending_deposits.append(deposit): in place, as entry s8
    mv      a0, s7
    mv      a1, s5
    li      a2, PendingDeposit__mem
    call    lantern_copy
55: addi    s7, s7, PendingDeposit__mem
    addi    s8, s8, 1
6:  addi    s5, s5, PendingDeposit__mem
    addi    s6, s6, -1
    j       3b
8:  STQ     s8, s1, BeaconState_pending_deposits + 8    # state.pending_deposits = pending_deposits
    li      a0, LANTERN_OK
7:  sd      s9, 0(s3)
    LEAVE 112
96: li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(s4)
    li      a0, LANTERN_OK
    j       7b
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 112
SPEC_END onboard_builders_from_pending_deposits
.endif

/*
 * The upgrade of the fork, under its spec name.
 * s1 pre, s2 room, s3 config, s4 scratch, s5 out, s6 cursor, s7 validator count,
 * s8 electra: pending deposits, s9 scratch size, s10 electra: the pre_activation list.
 * Locals: L size, L+8 epoch, L+16 a number, L+24 index, L+32 PendingDeposit (PendingDeposit__mem).
 */
.macro UPGRADE_FUNCTION name, version
SPEC_FUNCTION \name
    ENTER 240
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    ld      s9, 0(s4)
    mv      a0, s1
    mv      a1, s2
    addi    a2, sp, L
    call    lantern_upgrade_size
    bnez    a0, 7f
    ld      t0, L(sp)
    ld      t1, 0(s5)
    bltu    t1, t0, 9f
.if FORK == FORK_ALTAIR
    NEED_SCRATCH_B s4, s1, 2, SYNC_COMMITTEE_SCRATCH, 9f
.elseif FORK == FORK_ELECTRA || FORK == FORK_FULU
    NEED_SCRATCH s4, s1, 2, 9f
.elseif FORK == FORK_GLOAS
    NEED_SCRATCH s4, s1, 4, 9f
.endif
    LDQ     s7, s1, PRE_BeaconState_validators + 8
.if FORK == FORK_ELECTRA
    li      a1, PRE_BeaconState_validators
    add     a1, s1, a1
    ld      a0, 0(a1)
    add     a0, s1, a0
    LDQ     a2, s1, PRE_BeaconState_balances
    add     a2, s1, a2
    addi    a3, sp, L
    call    lantern_upgrade_deposit_count
    ld      s8, L(sp)
.elseif FORK == FORK_GLOAS
    li      a1, PRE_BeaconState_pending_deposits
    add     a1, s1, a1
    ld      a0, 0(a1)
    add     a0, s1, a0
    addi    a2, sp, L
    call    lantern_upgrade_builder_count
    ld      s8, L(sp)
.endif
    addi    a0, s5, 8                       # the fixed part, after out's own size: zero, then the shared fields
    li      a1, BeaconState__fixed - 8
    ZERO_ALIGNED a0, a1, (88 + 240)
    UP_FIXED UP_COPY_FIELD
    ADDQ    t0, s1, PRE_BeaconState_fork + PRE_Fork_current_version
    lw      t1, 0(t0)
    ADDQ    t0, s5, BeaconState_fork        # fork = Fork(pre.fork.current_version, the fork's version, epoch)
    sw      t1, Fork_previous_version(t0)
    lw      t1, \version(s3)
    sw      t1, Fork_current_version(t0)
    LDQ     t1, s1, PRE_BeaconState_slot
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH
    sd      t1, Fork_epoch(t0)
    sd      t1, (L + 8)(sp)
    li      s6, BeaconState__fixed          # the parts, in field order
    UP_PARTS UP_WRITE_PART
.if FORK == FORK_ALTAIR
    sd      s9, 0(s4)
    mv      a0, s5                          # translate_participation(post, pre.previous_epoch_attestations)
    mv      a1, s1
    mv      a2, s4
    call    lantern_translate_participation
    bnez    a0, 7f
    sd      s9, 0(s4)
    mv      a0, s5                          # post.current_sync_committee = get_next_sync_committee(post)
    mv      a1, s4
    ADDQ    a2, s5, BeaconState_current_sync_committee
    call    lantern_get_next_sync_committee
    bnez    a0, 7f
    sd      s9, 0(s4)
    mv      a0, s5                          # post.next_sync_committee = get_next_sync_committee(post)
    mv      a1, s4
    ADDQ    a2, s5, BeaconState_next_sync_committee
    call    lantern_get_next_sync_committee
    bnez    a0, 7f
.elseif FORK == FORK_ELECTRA
    addi    a0, sp, (L + 8)                 # earliest_exit_epoch = compute_activation_exit_epoch(epoch)
    addi    a1, sp, (L + 16)
    call    lantern_compute_activation_exit_epoch
    bnez    a0, 7f
    ld      t0, (L + 16)(sp)
    STQ     t0, s5, BeaconState_earliest_consolidation_epoch
    PART    t1, t2, s5, BeaconState_validators
    li      t4, -1
1:  beqz    t2, 2f                          # max with each exit_epoch other than FAR_FUTURE_EPOCH
    ld      t3, Validator_exit_epoch(t1)
    addi    t1, t1, Validator__mem
    addi    t2, t2, -1
    beq     t3, t4, 1b
    bleu    t3, t0, 1b
    mv      t0, t3
    j       1b
2:  addi    t0, t0, 1                       # earliest_exit_epoch += 1
    beqz    t0, 6f
    STQ     t0, s5, BeaconState_earliest_exit_epoch
    li      t0, -1                          # UNSET_DEPOSIT_REQUESTS_START_INDEX
    STQ     t0, s5, BeaconState_deposit_requests_start_index
    sd      s9, 0(s4)
    mv      a0, s5                          # exit_balance_to_consume = get_activation_exit_churn_limit(post)
    mv      a1, s3
    mv      a2, s4
    addi    a3, sp, (L + 16)
    call    lantern_get_activation_exit_churn_limit
    bnez    a0, 7f
    ld      t0, (L + 16)(sp)
    STQ     t0, s5, BeaconState_exit_balance_to_consume
    sd      s9, 0(s4)
    mv      a0, s5                          # consolidation_balance_to_consume = get_consolidation_churn_limit(post)
    mv      a1, s3
    mv      a2, s4
    addi    a3, sp, (L + 16)
    call    lantern_get_consolidation_churn_limit
    bnez    a0, 7f
    ld      t0, (L + 16)(sp)
    STQ     t0, s5, BeaconState_consolidation_balance_to_consume
    SCRATCH_LIST s10, s4, s9, 0, s7         # pre_activation: the last list of scratch
    PART    t1, t2, s5, BeaconState_validators
    addi    t3, s10, LIST_FIXED
    li      t4, 0
    li      t6, -1
3:  bgeu    t4, t2, 4f                      # the validators with activation_epoch FAR_FUTURE_EPOCH, in index order
    ld      t5, Validator_activation_epoch(t1)
    addi    t1, t1, Validator__mem
    bne     t5, t6, 35f
    sd      t4, 0(t3)
    addi    t3, t3, 8
35: addi    t4, t4, 1
    j       3b
4:  addi    t0, s10, LIST_FIXED
    sub     t3, t3, t0
    srli    t3, t3, 3
    sd      t3, LIST_COUNT(s10)
    addi    a0, s10, LIST_FIXED             # sorted by (activation_eligibility_epoch, index)
    addi    a1, s10, LIST_COUNT
    PART    a2, t0, s5, BeaconState_validators
    call    lantern_sort_by_eligibility
    addi    a0, sp, (L + 32 + PendingDeposit_signature)   # signature: G2_POINT_AT_INFINITY; slot: GENESIS_SLOT
    li      a1, 96
    ZERO_ALIGNED a0, a1, (88 + 240)
    li      t0, 0xc0
    sb      t0, (L + 32 + PendingDeposit_signature)(sp)
    sd      zero, (L + 32 + PendingDeposit_slot)(sp)
    ld      t0, LIST_COUNT(s10)
    slli    t0, t0, 3
    add     t0, s10, t0
    addi    t0, t0, LIST_FIXED
    sd      t0, (L + 16)(sp)                # the end of the list
    addi    s10, s10, LIST_FIXED
5:  ld      t0, (L + 16)(sp)
    bgeu    s10, t0, 55f
    ld      t1, 0(s10)                      # for index in pre_activation
    addi    s10, s10, 8
    PART    t2, t3, s5, BeaconState_balances
    slli    t4, t1, 3
    add     t4, t2, t4
    ld      t5, 0(t4)
    sd      zero, 0(t4)                     # post.balances[index] = 0
    sd      t5, (L + 32 + PendingDeposit_amount)(sp)
    PART    t2, t3, s5, BeaconState_validators
    slli    t4, t1, 7
    add     a1, t2, t4
    sd      zero, Validator_effective_balance(a1)
    li      t0, -1
    sd      t0, Validator_activation_eligibility_epoch(a1)
    addi    a0, sp, (L + 32)                # PendingDeposit(validator.pubkey, validator.withdrawal_credentials, balance, ...)
    li      a2, PendingDeposit_amount
    call    lantern_copy
    mv      a0, s5
    addi    a1, sp, (L + 32)
    call    lantern_append_pending_deposit
    bnez    a0, 7f
    j       5b
55: li      s10, 0
56: bgeu    s10, s7, 8f                     # queue_excess_active_balance for each compounding validator
    PART    t2, t3, s5, BeaconState_validators
    slli    t4, s10, 7
    add     t4, t2, t4
    lbu     t5, Validator_withdrawal_credentials(t4)
    li      t6, COMPOUNDING_WITHDRAWAL_PREFIX
    bne     t5, t6, 57f
    sd      s10, (L + 24)(sp)
    mv      a0, s5
    addi    a1, sp, (L + 24)
    call    lantern_queue_excess_active_balance
    bnez    a0, 7f
57: addi    s10, s10, 1
    j       56b
.elseif FORK == FORK_FULU
    sd      s9, 0(s4)
    mv      a0, s5                          # post.proposer_lookahead = initialize_proposer_lookahead(post)
    mv      a1, s4
    ADDQ    a2, s5, BeaconState_proposer_lookahead
    call    lantern_initialize_proposer_lookahead
    bnez    a0, 7f
.elseif FORK == FORK_GLOAS
    PART    a1, t0, s1, PRE_BeaconState_latest_execution_payload_header    # latest_block_hash = pre.latest_execution_payload_header.block_hash
    ADDQ    a1, a1, PRE_ExecutionPayloadHeader_block_hash
    ADDQ    a0, s5, BeaconState_latest_block_hash
    li      a2, 32
    call    lantern_copy
    ADDQ    t0, s5, BeaconState_execution_payload_availability  # execution_payload_availability: every bit 1
    li      t1, SLOTS_PER_HISTORICAL_ROOT / 64
    li      t2, -1
1:  sd      t2, 0(t0)
    addi    t0, t0, 8
    addi    t1, t1, -1
    bnez    t1, 1b
    LDQ     t0, s5, BeaconState_slot        # execution_payload_availability[post.slot % SLOTS_PER_HISTORICAL_ROOT] = False
    li      t1, (SLOTS_PER_HISTORICAL_ROOT - 1)
    and     t0, t0, t1
    ADDQ    t1, s5, BeaconState_execution_payload_availability
    srli    t2, t0, 3
    add     t1, t1, t2
    lbu     t2, 0(t1)
    andi    t3, t0, 7
    li      t4, 1
    sll     t4, t4, t3
    not     t4, t4
    and     t2, t2, t4
    sb      t2, 0(t1)
    sd      s9, 0(s4)
    mv      a0, s5                          # post.ptc_window = initialize_ptc_window(post)
    LDQ     a1, s3, CONFIG_COMMITTEE_CACHE
    mv      a2, s4
    ADDQ    a3, s5, BeaconState_ptc_window
    call    lantern_initialize_ptc_window
    bnez    a0, 7f
    sd      s9, 0(s4)
    mv      a0, s5                          # onboard_builders_from_pending_deposits(post)
    mv      a1, s3
    mv      a2, s4
    addi    a3, sp, L + 16
    call    lantern_onboard_builders_from_pending_deposits
    bnez    a0, 7f
    ld      a0, (L + 16)(sp)                # an invalid code: the upgrade's status
    bnez    a0, 7f
.endif
8:  li      a0, LANTERN_OK
7:  sd      s9, 0(s4)
    LEAVE 240
6:  li      a0, LANTERN_INVALID_OVERFLOW
    j       7b
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 240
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
