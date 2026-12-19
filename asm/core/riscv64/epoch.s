/*
 * Epoch processing, RISC-V. Requirements: docs/reference/epoch-processing.md.
 * v1: each function follows its spec steps and calls the spec functions it
 * names. A call whose result the loop cannot change is made once, before the loop.
 */

/* ---------------------------------------------------------------- Justification and finalization */

.if FORK >= FORK_ALTAIR
/*
 * A candidate of ARCHITECTURE.md section 9: get_unslashed_participating_indices,
 * get_total_active_balance and get_total_balance inlined in one pass over the validators.
 * s1 state, s2 config, s3 scratch, s4 result. Locals: L current epoch, L+8 previous
 * epoch, L+16 total active balance, L+24 previous target balance, L+32 current target balance.
 */
SPEC_FUNCTION process_justification_and_finalization
    ENTER 48
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    NEED_SCRATCH s3, s1, 3, 9f
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    ld      t0, L(sp)
    li      t1, (GENESIS_EPOCH + 1)
    bleu    t0, t1, 8f
    mv      a0, s1
    addi    a1, sp, (L + 8)
    call    lantern_get_previous_epoch
    PART    a0, a1, s1, BeaconState_validators
    PART    a2, t0, s1, BeaconState_previous_epoch_participation
    PART    a3, t0, s1, BeaconState_current_epoch_participation
    ld      t6, L(sp)                       # current
    ld      a7, (L + 8)(sp)                 # previous
    li      a4, 0                           # total active balance
    li      a5, 0                           # previous target balance
    li      a6, 0                           # current target balance
    beqz    a1, 2f
1:  ld      t0, Validator_activation_epoch(a0)
    ld      t1, Validator_exit_epoch(a0)
    ld      t2, Validator_effective_balance(a0)
    lbu     t3, Validator_slashed(a0)
    bgtu    t0, t6, 3f                      # is_active_validator(validator, current)
    bgeu    t6, t1, 3f
    add     a4, a4, t2
    bnez    t3, 3f                          # and not slashed, with the target flag
    lbu     t4, 0(a3)                       # current_epoch_participation[index]
    srli    t4, t4, TIMELY_TARGET_FLAG_INDEX
    andi    t4, t4, 1
    neg     t4, t4
    and     t4, t4, t2
    add     a6, a6, t4
3:  bgtu    t0, a7, 4f                      # the same in the previous epoch
    bgeu    a7, t1, 4f
    bnez    t3, 4f
    lbu     t4, 0(a2)                       # previous_epoch_participation[index]
    srli    t4, t4, TIMELY_TARGET_FLAG_INDEX
    andi    t4, t4, 1
    neg     t4, t4
    and     t4, t4, t2
    add     a5, a5, t4
4:  addi    a0, a0, Validator__mem
    addi    a2, a2, 1
    addi    a3, a3, 1
    addi    a1, a1, -1
    bnez    a1, 1b
2:  li      t0, EFFECTIVE_BALANCE_INCREMENT # get_total_balance: max(EFFECTIVE_BALANCE_INCREMENT, sum)
    bltu    t0, a4, 21f
    mv      a4, t0
21: bltu    t0, a5, 22f
    mv      a5, t0
22: bltu    t0, a6, 23f
    mv      a6, t0
23: sd      a4, (L + 16)(sp)
    sd      a5, (L + 24)(sp)
    sd      a6, (L + 32)(sp)
    mv      a0, s1
    addi    a1, sp, (L + 16)
    addi    a2, sp, (L + 24)
    addi    a3, sp, (L + 32)
    mv      a4, s4
    call    lantern_weigh_justification_and_finalization
    LEAVE 48
8:  sd      zero, 0(s4)
    li      a0, LANTERN_OK
    LEAVE 48
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 48
SPEC_END process_justification_and_finalization
.endif

/* The four justification bits occupy one padded word. Checkpoint
 * records follow immediately, in previous, current and finalized order. */
.if BeaconState_previous_justified_checkpoint != BeaconState_justification_bits + 8 || BeaconState_current_justified_checkpoint != BeaconState_justification_bits + 48 || BeaconState_finalized_checkpoint != BeaconState_justification_bits + 88 || Checkpoint__mem != 40
.error "justification layout"
.endif
SPEC_LEAF weigh_justification_and_finalization
    .option push
    .option norvc
    /* Compare checked weights in spec order. A nonzero selection stores epoch + 1. */
    ld      a2, 0(a2)
    mv      t0, a2
    mv      t2, t0
    add     t0, t0, a2
    bltu    t0, t2, 98f
    mv      t2, t0
    add     t0, t0, a2
    bltu    t0, t2, 98f
    ld      a1, 0(a1)
    mv      t2, a1
    add     a1, a1, a1
    bltu    a1, t2, 98f
    ld      a5, BeaconState_slot(a0)
    srli    a5, a5, LOG2_SLOTS_PER_EPOCH
    lui     a7, ((BeaconState_justification_bits + 2048) >> 12)
    addi    a7, a7, (((BeaconState_justification_bits + 2048) & 4095) - 2048)
    add     a7, a7, a0
    ld      a6, 0(a7)
    slli    a6, a6, 1
    andi    a6, a6, 14
    li      a2, 0
    bltu    t0, a1, 2f
    mv      a2, a5
    beq     a2, zero, 1f
    addi    a2, a2, -1
1:
    mv      t0, a2
    slli    t0, t0, LOG2_SLOTS_PER_EPOCH
    ld      t3, BeaconState_slot(a0)
    bgeu    t0, t3, 97f
    li      t3, (SLOTS_PER_HISTORICAL_ROOT >> 4)
    slli    t3, t3, 4
    mv      t2, t0
    add     t0, t0, t3
    bltu    t0, t2, 98f
    addi    a2, a2, 1
    ori     a6, a6, 2
2:
    ld      a3, 0(a3)
    mv      t0, a3
    mv      t2, t0
    add     t0, t0, a3
    bltu    t0, t2, 98f
    mv      t2, t0
    add     t0, t0, a3
    bltu    t0, t2, 98f
    bltu    t0, a1, 3f
    mv      a2, a5
    mv      t0, a2
    slli    t0, t0, LOG2_SLOTS_PER_EPOCH
    ld      t3, BeaconState_slot(a0)
    bgeu    t0, t3, 97f
    li      t3, (SLOTS_PER_HISTORICAL_ROOT >> 4)
    slli    t3, t3, 4
    mv      t2, t0
    add     t0, t0, t3
    bltu    t0, t2, 98f
    addi    a2, a2, 1
    ori     a6, a6, 1
3:
    /* Use the original checkpoints for all four rules. Later matches win. */
    li      a1, 0
    mv      t0, a6
    andi    t0, t0, 14
    li      t1, 14
    bne     t0, t1, 4f
    ld      a3, 8(a7)
    mv      t2, a3
    addi    a3, a3, 3
    bltu    a3, t2, 98f
    bne     a3, a5, 4f
    mv      a1, a7
    addi    a1, a1, 8
4:
    mv      t0, a6
    andi    t0, t0, 6
    li      t1, 6
    bne     t0, t1, 5f
    ld      a3, 8(a7)
    mv      t2, a3
    addi    a3, a3, 2
    bltu    a3, t2, 98f
    bne     a3, a5, 5f
    mv      a1, a7
    addi    a1, a1, 8
5:
    mv      t0, a6
    andi    t0, t0, 7
    li      t1, 7
    bne     t0, t1, 6f
    ld      a3, 48(a7)
    mv      t2, a3
    addi    a3, a3, 2
    bltu    a3, t2, 98f
    bne     a3, a5, 6f
    mv      a1, a7
    addi    a1, a1, 48
6:
    mv      t0, a6
    andi    t0, t0, 3
    li      t1, 3
    bne     t0, t1, 7f
    ld      a3, 48(a7)
    mv      t2, a3
    addi    a3, a3, 1
    bltu    a3, t2, 98f
    bne     a3, a5, 7f
    mv      a1, a7
    addi    a1, a1, 48
7:
    /* All checks passed. Commit finalized before overwriting either source. */
    beq     a1, zero, 8f
    ld      t0, 0(a1)
    sd      t0, 88(a7)
    ld      t0, 8(a1)
    sd      t0, 96(a7)
    ld      t0, 16(a1)
    sd      t0, 104(a7)
    ld      t0, 24(a1)
    sd      t0, 112(a7)
    ld      t0, 32(a1)
    sd      t0, 120(a7)
8:
    sd      a6, 0(a7)
    ld      t0, 48(a7)
    sd      t0, 8(a7)
    ld      t0, 56(a7)
    sd      t0, 16(a7)
    ld      t0, 64(a7)
    sd      t0, 24(a7)
    ld      t0, 72(a7)
    sd      t0, 32(a7)
    ld      t0, 80(a7)
    sd      t0, 40(a7)
    beq     a2, zero, 9f
    addi    a2, a2, -1
    sd      a2, 48(a7)
    slli    a2, a2, LOG2_SLOTS_PER_EPOCH
    li      t3, (SLOTS_PER_HISTORICAL_ROOT >> 4)
    slli    t3, t3, 4
    addi    t3, t3, -1
    and     a2, a2, t3
    slli    a2, a2, 5
    add     a2, a2, a0
    ld      t0, (BeaconState_block_roots + 0)(a2)
    sd      t0, 56(a7)
    ld      t0, (BeaconState_block_roots + 8)(a2)
    sd      t0, 64(a7)
    ld      t0, (BeaconState_block_roots + 16)(a2)
    sd      t0, 72(a7)
    ld      t0, (BeaconState_block_roots + 24)(a2)
    sd      t0, 80(a7)
9:
    li      t0, LANTERN_VALID
    sd      t0, 0(a4)
    li      a0, LANTERN_OK
    ret
97:
    li      t0, LANTERN_INVALID_BLOCK_ROOT_SLOT
    sd      t0, 0(a4)
    li      a0, LANTERN_OK
    ret
98:
    li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(a4)
    li      a0, LANTERN_OK
    ret
    .option pop
SPEC_END weigh_justification_and_finalization

/* ---------------------------------------------------------------- Inactivity */

.if FORK >= FORK_ALTAIR
/* The previous epoch is current - 1 after genesis. Compare against
 * current directly. A zero bias pointer records an invalid finality
 * delay until the first eligible validator. Recovery is zero in a leak. */
.if BeaconState_finalized_checkpoint != BeaconState_previous_epoch_participation + 120 || BeaconState_inactivity_scores != BeaconState_previous_epoch_participation + 160
.error "check inactivity layout"
.endif
.if CONFIG_INACTIVITY_SCORE_RECOVERY_RATE != CONFIG_INACTIVITY_SCORE_BIAS + 8 || TIMELY_TARGET_FLAG_INDEX != 1
.error "check inactivity configuration"
.endif
SPEC_LEAF process_inactivity_updates
    .option push
    .option norvc
    lui     t2, ((BeaconState_validators + 2048) >> 12)
    addi    t2, t2, (((BeaconState_validators + 2048) & 4095) - 2048)
    add     t2, a0, t2
    ld      a7, 8(t2)
    add     t0, a7, a7
    add     t0, t0, a7
    slli    t0, t0, 3
    addi    t0, t0, (3*LIST_FIXED)
    lui     t1, (LANTERN_SCRATCH_FIXED >> 12)
    add     t0, t0, t1
    ld      t1, 0(a2)
    bltu    t1, t0, 90f
    ld      a4, BeaconState_slot(a0)
    srli    a4, a4, LOG2_SLOTS_PER_EPOCH
    beqz    a4, 80f
    lui     t3, ((BeaconState_previous_epoch_participation + 2048) >> 12)
    addi    t3, t3, (((BeaconState_previous_epoch_participation + 2048) & 4095) - 2048)
    add     t3, a0, t3
    ld      t0, 120(t3)
    li      a2, 0
    bltu    t0, a4, 1f
    li      a1, 0
    j       2f
1:  addi    a1, a1, CONFIG_INACTIVITY_SCORE_BIAS
    addi    t0, t0, (MIN_EPOCHS_TO_INACTIVITY_PENALTY+1)
    bltu    t0, a4, 2f
    ld      a2, 8(a1)
2:  ld      a5, 0(t3)
    add     a5, a0, a5
    ld      a6, 160(t3)
    add     a6, a0, a6
    ld      t0, 0(t2)
    add     a0, a0, t0
3:  beqz    a7, 80f
    ld      t0, Validator_activation_epoch(a0)
    bgeu    t0, a4, 4f
    ld      t0, Validator_exit_epoch(a0)
    bltu    t0, a4, 4f
    lbu     t0, Validator_slashed(a0)
    bnez    t0, 5f
    lbu     t0, 0(a5)
    andi    t0, t0, 2
    beqz    t0, 5f
    ld      t0, 0(a6)
    beqz    t0, 6f
    addi    t0, t0, -1
    j       6f
4:  lbu     t0, Validator_slashed(a0)
    beqz    t0, 8f
    ld      t0, Validator_withdrawable_epoch(a0)
    bgeu    a4, t0, 8f
5:  beqz    a1, 91f
    ld      t0, 0(a6)
    ld      t1, 0(a1)
    add     t0, t0, t1
    bltu    t0, t1, 91f
    j       7f
6:  beqz    a1, 91f
7:  bgeu    t0, a2, 71f
    li      t0, 0
    j       72f
71: sub     t0, t0, a2
72: sd      t0, 0(a6)
8:  addi    a0, a0, Validator__mem
    addi    a5, a5, 1
    addi    a6, a6, 8
    addi    a7, a7, -1
    j       3b
80: sd      zero, 0(a3)
    li      a0, LANTERN_OK
    ret
90: li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
91: li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(a3)
    li      a0, LANTERN_OK
    ret
    .option pop
SPEC_END process_inactivity_updates
.endif

/* ---------------------------------------------------------------- Rewards and penalties */

/* n points to a u64 entry count. list starts with an accurate accessible-size word. */
LOCAL_FUNCTION lantern_zero_deltas
    addi    sp, sp, -16
    UNWIND_ALLOC 16
    sd      ra, 8(sp)
    UNWIND_SAVE ra, 8
    UNWIND_END_PROLOGUE
    ld      a2, 0(a0)
    li      a3, VALIDATOR_REGISTRY_LIMIT
    bltu    a3, a2, 1f
    slli    a3, a2, 3
    addi    a4, a3, LIST_FIXED
    ld      a5, LIST_SIZE(a1)
    bltu    a5, a4, 2f
    li      a4, LIST_FIXED
    sd      a4, LIST_OFFSET(a1)
    sd      a2, LIST_COUNT(a1)
    sd      a3, 0(sp)
    mv      a0, sp
    addi    a1, a1, LIST_FIXED
    call    lantern_zero
    j       3f
1:  li      a0, LANTERN_INVALID_INDEX
    j       3f
2:  li      a0, LANTERN_BUFFER_TOO_SMALL
3:  UNWIND_BEGIN_EPILOGUE
    ld      ra, 8(sp)
    UNWIND_RESTORE ra
    addi    sp, sp, 16
    UNWIND_FREE 16
    UNWIND_END_EPILOGUE
    ret
END_FUNCTION lantern_zero_deltas

.if FORK >= FORK_ALTAIR
/*
 * s1 state, s2 flag index, s3 scratch, s4 rewards, s5 penalties, s6 validator count,
 * s7 participating list, s8 eligible list, s9 eligible cursor, s10 participating cursor.
 * Locals: L previous epoch, L+8 participating balance, L+16 total active, L+24 leak,
 * L+32 eligible end, L+40 participating end, L+48 base reward, L+56 scratch,
 * L+72 index, L+80 weight, L+88 the scratch size on entry, L+96 base reward per increment.
 */
SPEC_FUNCTION get_flag_index_deltas
    ENTER 112
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    NEED_SCRATCH s3, s1, 3, 9f
    LDQ     s6, s1, BeaconState_validators + 8
    slli    t0, s6, 3                       # each output has room for every validator
    addi    t0, t0, LIST_FIXED
    ld      t1, LIST_SIZE(s4)
    bltu    t1, t0, 9f
    ld      t1, LIST_SIZE(s5)
    bltu    t1, t0, 9f
    ADDQ    a0, s1, BeaconState_validators + 8
    mv      a1, s4
    call    lantern_zero_deltas
    bnez    a0, 8f
    ADDQ    a0, s1, BeaconState_validators + 8
    mv      a1, s5
    call    lantern_zero_deltas
    bnez    a0, 8f
    ld      t0, 0(s3)
    sd      t0, (L + 88)(sp)
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_previous_epoch
    ld      t0, (L + 88)(sp)
    SCRATCH_LIST s7, s3, t0, 0, s6
    SCRATCH_LIST s8, s3, t0, 1, s6
    sd      s3, (L + 56)(sp)
    SCRATCH_GIVE s3, t0, 2, s6
    mv      a0, s1
    mv      a1, s2
    addi    a2, sp, L
    mv      a3, s3
    mv      a4, s7
    call    lantern_get_unslashed_participating_indices
    bnez    a0, 8f
    ld      t0, 0(s2)                       # weight = PARTICIPATION_FLAG_WEIGHTS[flag_index]
    li      t1, TIMELY_SOURCE_WEIGHT        # the source and head weights are equal
    li      t2, TIMELY_TARGET_FLAG_INDEX
    bne     t0, t2, 1f
    li      t1, TIMELY_TARGET_WEIGHT
1:  sd      t1, (L + 80)(sp)
    mv      a0, s1
    mv      a1, s7
    addi    a2, sp, (L + 8)
    call    lantern_get_total_balance
    ld      t0, (L + 88)(sp)
    SCRATCH_GIVE s3, t0, 2, s6
    mv      a0, s1
    ld      a1, (L + 56)(sp)
    addi    a2, sp, (L + 16)
    call    lantern_get_total_active_balance
    bnez    a0, 8f
    mv      a0, s1
    mv      a1, s8
    call    lantern_get_eligible_validator_indices
    bnez    a0, 8f
    mv      a0, s1
    addi    a1, sp, (L + 24)
    call    lantern_is_in_inactivity_leak
    ld      t0, (L + 88)(sp)
    SCRATCH_GIVE s3, t0, 2, s6
    mv      a0, s1                          # get_base_reward's factor, once for every index
    ld      a1, (L + 56)(sp)
    addi    a2, sp, (L + 96)
    call    lantern_get_base_reward_per_increment
    bnez    a0, 8f
    addi    s9, s8, LIST_FIXED
    ld      t0, LIST_COUNT(s8)
    slli    t0, t0, 3
    add     t0, s9, t0
    sd      t0, (L + 32)(sp)
    addi    s10, s7, LIST_FIXED
    ld      t0, LIST_COUNT(s7)
    slli    t0, t0, 3
    add     t0, s10, t0
    sd      t0, (L + 40)(sp)
2:  ld      t0, (L + 32)(sp)
    bgeu    s9, t0, 7f
    ld      t2, 0(s9)
    addi    s9, s9, 8
    sd      t2, (L + 72)(sp)
    PART    t0, t1, s1, BeaconState_validators
    slli    t3, t2, 7                       # base_reward = get_base_reward(state, index):
    add     t0, t0, t3
    ld      t0, Validator_effective_balance(t0)
    li      t1, EFFECTIVE_BALANCE_INCREMENT
    divu    t0, t0, t1                      # increments * base_reward_per_increment
    ld      t1, (L + 96)(sp)
    mul     t0, t0, t1
    sd      t0, (L + 48)(sp)
    ld      t4, (L + 40)(sp)
    IN_SORTED t2, s10, t4, t5
    beqz    t5, 3f
    ld      t0, (L + 24)(sp)                # participating: a reward unless leaking
    bnez    t0, 2b
    ld      t0, (L + 48)(sp)
    ld      t1, (L + 80)(sp)
    mul     t0, t0, t1
    ld      t1, (L + 8)(sp)
    li      t3, EFFECTIVE_BALANCE_INCREMENT
    divu    t1, t1, t3                      # unslashed_participating_increments
    mul     t0, t0, t1
    ld      t1, (L + 16)(sp)
    divu    t1, t1, t3                      # active_increments
    li      t3, WEIGHT_DENOMINATOR
    mul     t1, t1, t3
    divu    t0, t0, t1
    slli    t1, t2, 3
    add     t1, s4, t1
    ld      t3, LIST_FIXED(t1)
    add     t3, t3, t0
    sd      t3, LIST_FIXED(t1)
    j       2b
3:  ld      t0, 0(s2)                       # not participating: a penalty unless the flag is head
    li      t1, TIMELY_HEAD_FLAG_INDEX
    beq     t0, t1, 2b
    ld      t0, (L + 48)(sp)
    ld      t1, (L + 80)(sp)
    mul     t0, t0, t1
    srli    t0, t0, 6                       # // WEIGHT_DENOMINATOR, which is 64
    slli    t1, t2, 3
    add     t1, s5, t1
    ld      t3, LIST_FIXED(t1)
    add     t3, t3, t0
    sd      t3, LIST_FIXED(t1)
    j       2b
7:  li      a0, LANTERN_OK
8:  LEAVE 112
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 112
SPEC_END get_flag_index_deltas
.endif

.if FORK >= FORK_ALTAIR
/*
 * s1 state, s2 config, s3 scratch, s4 rewards, s5 penalties, s6 validator count,
 * s7 participating list, s8 eligible list, s9 eligible cursor, s10 participating cursor.
 * Locals: L previous epoch, L+8 flag index, L+24 eligible end, L+32 participating end, L+40 the scratch size.
 */
SPEC_FUNCTION get_inactivity_penalty_deltas
    ENTER 64
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    NEED_SCRATCH s3, s1, 3, 9f
    LDQ     s6, s1, BeaconState_validators + 8
    slli    t0, s6, 3
    addi    t0, t0, LIST_FIXED
    ld      t1, LIST_SIZE(s4)
    bltu    t1, t0, 9f
    ld      t1, LIST_SIZE(s5)
    bltu    t1, t0, 9f
    ADDQ    a0, s1, BeaconState_validators + 8
    mv      a1, s4
    call    lantern_zero_deltas
    bnez    a0, 8f
    ADDQ    a0, s1, BeaconState_validators + 8
    mv      a1, s5
    call    lantern_zero_deltas
    bnez    a0, 8f
    ld      t0, 0(s3)
    sd      t0, (L + 40)(sp)
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_previous_epoch
    ld      t0, (L + 40)(sp)
    SCRATCH_LIST s7, s3, t0, 0, s6
    SCRATCH_LIST s8, s3, t0, 1, s6
    SCRATCH_GIVE s3, t0, 2, s6
    li      t0, TIMELY_TARGET_FLAG_INDEX
    sd      t0, (L + 8)(sp)
    mv      a0, s1
    addi    a1, sp, (L + 8)
    addi    a2, sp, L
    mv      a3, s3
    mv      a4, s7
    call    lantern_get_unslashed_participating_indices
    bnez    a0, 8f
    mv      a0, s1
    mv      a1, s8
    call    lantern_get_eligible_validator_indices
    bnez    a0, 8f
    addi    s9, s8, LIST_FIXED
    ld      t0, LIST_COUNT(s8)
    slli    t0, t0, 3
    add     t0, s9, t0
    sd      t0, (L + 24)(sp)
    addi    s10, s7, LIST_FIXED
    ld      t0, LIST_COUNT(s7)
    slli    t0, t0, 3
    add     t0, s10, t0
    sd      t0, (L + 32)(sp)
1:  ld      t0, (L + 24)(sp)
    bgeu    s9, t0, 7f
    ld      t2, 0(s9)
    addi    s9, s9, 8
    ld      t4, (L + 32)(sp)
    IN_SORTED t2, s10, t4, t5
    bnez    t5, 1b
    PART    t0, t1, s1, BeaconState_validators
    slli    t1, t2, 7
    add     t0, t0, t1
    ld      t0, Validator_effective_balance(t0)
    PART    t1, t3, s1, BeaconState_inactivity_scores
    slli    t3, t2, 3
    add     t1, t1, t3
    ld      t1, 0(t1)
    mul     t0, t0, t1                      # penalty_numerator
    ld      t1, CONFIG_INACTIVITY_SCORE_BIAS(s2)
    li      t3, FORK_INACTIVITY_PENALTY_QUOTIENT
    mul     t1, t1, t3                      # penalty_denominator
    divu    t0, t0, t1
    slli    t1, t2, 3
    add     t1, s5, t1
    ld      t3, LIST_FIXED(t1)
    add     t3, t3, t0
    sd      t3, LIST_FIXED(t1)
    j       1b
7:  li      a0, LANTERN_OK
8:  LEAVE 64
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
SPEC_END get_inactivity_penalty_deltas
.endif

.if FORK >= FORK_ALTAIR
/*
 * A candidate of ARCHITECTURE.md section 9: get_flag_index_deltas and
 * get_inactivity_penalty_deltas inlined in two passes over the validators, with no lists.
 * Pass 1 sums the total active balance and each flag's unslashed participating balance;
 * pass 2 changes each eligible validator's balance by its deltas, in the spec's order.
 * s1 state, s2 config, s3 scratch, s4 result, s5 EFFECTIVE_BALANCE_INCREMENT,
 * s6-s8 weight * unslashed_participating_increments of the source, target and head flags,
 * s9 the inactivity penalty denominator, s10 leak. Locals: L current epoch,
 * L+8 previous epoch, L+16 total active balance, L+24 its square root, L+32 leak.
 */
SPEC_FUNCTION process_rewards_and_penalties
    ENTER 48
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    NEED_SCRATCH s3, s1, 11, 9f
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    ld      t0, L(sp)
    li      t1, GENESIS_EPOCH
    beq     t0, t1, 8f
    mv      a0, s1
    addi    a1, sp, (L + 8)
    call    lantern_get_previous_epoch
    li      s5, EFFECTIVE_BALANCE_INCREMENT
    ld      t0, CONFIG_INACTIVITY_SCORE_BIAS(s2)
    li      t1, FORK_INACTIVITY_PENALTY_QUOTIENT
    mul     s9, t0, t1                      # penalty_denominator
    PART    a0, a1, s1, BeaconState_validators
    PART    a2, t0, s1, BeaconState_previous_epoch_participation
    ld      t6, L(sp)                       # current
    ld      a7, (L + 8)(sp)                 # previous
    li      a3, 0                           # total active balance
    li      a4, 0                           # the source, target and head balances
    li      a5, 0
    li      a6, 0
    beqz    a1, 2f
1:  ld      t0, Validator_activation_epoch(a0)
    ld      t1, Validator_exit_epoch(a0)
    ld      t2, Validator_effective_balance(a0)
    bgtu    t0, t6, 3f                      # is_active_validator(validator, current)
    bgeu    t6, t1, 3f
    add     a3, a3, t2
3:  bgtu    t0, a7, 4f                      # active in previous and not slashed: its flags count
    bgeu    a7, t1, 4f
    lbu     t3, Validator_slashed(a0)
    bnez    t3, 4f
    lbu     t3, 0(a2)                       # previous_epoch_participation[index]
    srli    t4, t3, TIMELY_SOURCE_FLAG_INDEX
    andi    t4, t4, 1
    neg     t4, t4
    and     t4, t4, t2
    add     a4, a4, t4
    srli    t4, t3, TIMELY_TARGET_FLAG_INDEX
    andi    t4, t4, 1
    neg     t4, t4
    and     t4, t4, t2
    add     a5, a5, t4
    srli    t4, t3, TIMELY_HEAD_FLAG_INDEX
    andi    t4, t4, 1
    neg     t4, t4
    and     t4, t4, t2
    add     a6, a6, t4
4:  addi    a0, a0, Validator__mem
    addi    a2, a2, 1
    addi    a1, a1, -1
    bnez    a1, 1b
2:  bltu    s5, a3, 21f                     # get_total_balance: max(EFFECTIVE_BALANCE_INCREMENT, sum)
    mv      a3, s5
21: bltu    s5, a4, 22f
    mv      a4, s5
22: bltu    s5, a5, 23f
    mv      a5, s5
23: bltu    s5, a6, 24f
    mv      a6, s5
24: sd      a3, (L + 16)(sp)
    divu    t0, a4, s5                      # weight * unslashed_participating_increments
    li      t1, TIMELY_SOURCE_WEIGHT
    mul     s6, t0, t1
    divu    t0, a5, s5
    li      t1, TIMELY_TARGET_WEIGHT
    mul     s7, t0, t1
    divu    t0, a6, s5
    li      t1, TIMELY_HEAD_WEIGHT
    mul     s8, t0, t1
    mv      a0, s1
    addi    a1, sp, (L + 32)
    call    lantern_is_in_inactivity_leak
    ld      s10, (L + 32)(sp)
    addi    a0, sp, (L + 16)                # get_base_reward_per_increment
    addi    a1, sp, (L + 24)
    call    lantern_integer_squareroot
    PART    a0, a1, s1, BeaconState_validators
    PART    a2, t0, s1, BeaconState_previous_epoch_participation
    PART    a3, t0, s1, BeaconState_balances
    PART    a4, t0, s1, BeaconState_inactivity_scores
    ld      t0, (L + 24)(sp)
    li      a7, EFFECTIVE_BALANCE_INCREMENT * BASE_REWARD_FACTOR
    divu    a7, a7, t0
    ld      t0, (L + 16)(sp)                # active_increments * WEIGHT_DENOMINATOR
    divu    t6, t0, s5
    li      t1, WEIGHT_DENOMINATOR
    mul     t6, t6, t1
    ld      a5, (L + 8)(sp)                 # previous epoch, and it + 1
    addi    a6, a5, 1
    beqz    a1, 8f
5:  ld      t0, Validator_activation_epoch(a0)
    ld      t1, Validator_exit_epoch(a0)
    lbu     t2, 0(a2)                       # previous_epoch_participation[index]
    lbu     t3, Validator_slashed(a0)
    bgtu    t0, a5, 6f                      # is_active_validator(validator, previous)
    bgeu    a5, t1, 6f
    beqz    t3, 10f
    li      t2, 0                           # slashed: in no unslashed participating set
    j       10f
6:  beqz    t3, 7f                          # get_eligible_validator_indices: or slashed and
    ld      t1, Validator_withdrawable_epoch(a0)
    bgeu    a6, t1, 7f                      # previous_epoch + 1 < withdrawable_epoch
    li      t2, 0
10: ld      t3, Validator_effective_balance(a0)
    divu    t4, t3, s5                      # base_reward = get_base_reward(state, index)
    mul     t4, t4, a7
    ld      t5, 0(a3)                       # balances[index]
    andi    t0, t2, (1 << TIMELY_SOURCE_FLAG_INDEX)
    beqz    t0, 11f
    bnez    s10, 12f                        # participating: a reward unless leaking
    mul     t0, t4, s6
    divu    t0, t0, t6
    add     t5, t5, t0
    j       12f
11: li      t0, TIMELY_SOURCE_WEIGHT        # not participating: a penalty
    mul     t0, t4, t0
    srli    t0, t0, 6                       # // WEIGHT_DENOMINATOR, which is 64
    sltu    t1, t0, t5                      # decrease_balance: saturating_sub
    sub     t5, t5, t0
    neg     t1, t1
    and     t5, t5, t1
12: andi    t0, t2, (1 << TIMELY_TARGET_FLAG_INDEX)
    beqz    t0, 13f
    bnez    s10, 14f
    mul     t0, t4, s7
    divu    t0, t0, t6
    add     t5, t5, t0
    j       14f
13: li      t0, TIMELY_TARGET_WEIGHT
    mul     t0, t4, t0
    srli    t0, t0, 6
    sltu    t1, t0, t5                      # decrease_balance: saturating_sub
    sub     t5, t5, t0
    neg     t1, t1
    and     t5, t5, t1
14: andi    t0, t2, (1 << TIMELY_HEAD_FLAG_INDEX)   # no head penalty
    beqz    t0, 15f
    bnez    s10, 15f
    mul     t0, t4, s8
    divu    t0, t0, t6
    add     t5, t5, t0
15: andi    t0, t2, (1 << TIMELY_TARGET_FLAG_INDEX)   # get_inactivity_penalty_deltas
    bnez    t0, 16f
    ld      t0, 0(a4)
    mul     t0, t3, t0                      # penalty_numerator
    divu    t0, t0, s9
    sltu    t1, t0, t5                      # decrease_balance: saturating_sub
    sub     t5, t5, t0
    neg     t1, t1
    and     t5, t5, t1
16: sd      t5, 0(a3)
7:  addi    a0, a0, Validator__mem
    addi    a2, a2, 1
    addi    a3, a3, 8
    addi    a4, a4, 8
    addi    a1, a1, -1
    bnez    a1, 5b
8:  sd      zero, 0(s4)
    li      a0, LANTERN_OK
    LEAVE 48
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 48
SPEC_END process_rewards_and_penalties
.endif

/* ---------------------------------------------------------------- Registry */

.if FORK >= FORK_ELECTRA
/*
 * s1 state, s2 config, s3 scratch, s4 result, s5 validator, s6 index, s7 validator count.
 * Locals: L current epoch, L+8 activation epoch, L+16 predicate, L+24 index.
 */
SPEC_FUNCTION process_registry_updates
    ENTER 32
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    NEED_SCRATCH s3, s1, 1, 9f
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    addi    a0, sp, L
    addi    a1, sp, (L + 8)
    call    lantern_compute_activation_exit_epoch
    LDQ     s7, s1, BeaconState_validators + 8
    li      s6, 0
1:  bgeu    s6, s7, 8f
    PART    s5, t0, s1, BeaconState_validators
    slli    t0, s6, 7
    add     s5, s5, t0
    mv      a0, s5
    addi    a1, sp, (L + 16)
    call    lantern_is_eligible_for_activation_queue
    ld      t0, (L + 16)(sp)
    beqz    t0, 2f
    ld      t0, L(sp)                       # activation_eligibility_epoch = current_epoch + 1
    addi    t0, t0, 1
    sd      t0, Validator_activation_eligibility_epoch(s5)
    j       4f
2:  mv      a0, s5
    addi    a1, sp, L
    addi    a2, sp, (L + 16)
    call    lantern_is_active_validator
    ld      t0, (L + 16)(sp)
    beqz    t0, 3f
    ld      t0, Validator_effective_balance(s5)
    ld      t1, CONFIG_EJECTION_BALANCE(s2)
    bgtu    t0, t1, 3f
    sd      s6, (L + 24)(sp)                # initiate_validator_exit(state, index)
    mv      a0, s1
    addi    a1, sp, (L + 24)
    mv      a2, s2
    mv      a3, s3
    mv      a4, s4
    call    lantern_initiate_validator_exit
    bnez    a0, 7f
    ld      t0, 0(s4)
    bnez    t0, 7f
    j       4f
3:  mv      a0, s1
    mv      a1, s5
    addi    a2, sp, (L + 16)
    call    lantern_is_eligible_for_activation
    ld      t0, (L + 16)(sp)
    beqz    t0, 4f
    ld      t0, (L + 8)(sp)
    sd      t0, Validator_activation_epoch(s5)
4:  addi    s6, s6, 1
    j       1b
8:  sd      zero, 0(s4)
    li      a0, LANTERN_OK
7:  LEAVE 32
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 32
SPEC_END process_registry_updates

/* s1 state, s2 index, s3 config, s4 scratch, s5 validator, s6 result. Locals: L exit queue epoch. */
SPEC_FUNCTION initiate_validator_exit
    ENTER 16
    mv      s1, a0
    ld      s2, 0(a1)
    mv      s3, a2
    mv      s4, a3
    mv      s6, a4
    NEED_SCRATCH s4, s1, 1, 9f
    sd      zero, 0(s6)
    PART    s5, t0, s1, BeaconState_validators
    slli    t0, s2, 7
    add     s5, s5, t0
    ld      t0, Validator_exit_epoch(s5)
    li      t1, -1
    bne     t0, t1, 8f                      # already exiting
    mv      a0, s1
    addi    a1, s5, Validator_effective_balance
    mv      a2, s3
    mv      a3, s4
    addi    a4, sp, L
    mv      a5, s6
    call    lantern_compute_exit_epoch_and_update_churn
    bnez    a0, 7f
    ld      t0, 0(s6)
    bnez    t0, 8f
    ld      t0, L(sp)
    sd      t0, Validator_exit_epoch(s5)
    ld      t1, CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY(s3)
    add     t1, t0, t1                      # exit_epoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    bltu    t1, t0, 6f
    sd      t1, Validator_withdrawable_epoch(s5)
8:  li      a0, LANTERN_OK
7:  LEAVE 16
6:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(s6)
    li      a0, LANTERN_OK
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END initiate_validator_exit
.else
/*
 * Before electra. s1 state, s2 config, s3 scratch, s4 result, s5 validator, s6 index,
 * s7 validator count, s8 activations left, s9 the queue's next validator, s10 its key.
 * Locals: L current epoch, L+8 activation epoch, L+16 predicate, L+24 index, L+32 churn limit.
 */
SPEC_FUNCTION process_registry_updates
    ENTER 48
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    sd      zero, 0(s4)
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    addi    a0, sp, L
    addi    a1, sp, (L + 8)
    call    lantern_compute_activation_exit_epoch
    LDQ     s7, s1, BeaconState_validators + 8
    li      s6, 0
1:  bgeu    s6, s7, 4f                      # for index, validator in enumerate(state.validators)
    PART    s5, t0, s1, BeaconState_validators
    slli    t0, s6, 7
    add     s5, s5, t0
    mv      a0, s5
    addi    a1, sp, (L + 16)
    call    lantern_is_eligible_for_activation_queue
    ld      t0, (L + 16)(sp)
    beqz    t0, 2f
    ld      t0, L(sp)                       # activation_eligibility_epoch = current_epoch + 1
    addi    t0, t0, 1
    sd      t0, Validator_activation_eligibility_epoch(s5)
2:  mv      a0, s5
    addi    a1, sp, L
    addi    a2, sp, (L + 16)
    call    lantern_is_active_validator
    ld      t0, (L + 16)(sp)
    beqz    t0, 3f
    ld      t0, Validator_effective_balance(s5)
    ld      t1, CONFIG_EJECTION_BALANCE(s2)
    bgtu    t0, t1, 3f
    sd      s6, (L + 24)(sp)                # initiate_validator_exit(state, index)
    mv      a0, s1
    addi    a1, sp, (L + 24)
    mv      a2, s2
    mv      a3, s3
    mv      a4, s4
    call    lantern_initiate_validator_exit
    bnez    a0, 7f
    ld      t0, 0(s4)
    bnez    t0, 7f
3:  addi    s6, s6, 1
    j       1b
4:  mv      a0, s1                          # the churn limit
    mv      a1, s2
    addi    a2, sp, (L + 32)
.if FORK == FORK_DENEB
    call    lantern_get_validator_activation_churn_limit
.else
    call    lantern_get_validator_churn_limit
.endif
    ld      s8, (L + 32)(sp)
5:  beqz    s8, 8f                          # the queue, by (activation_eligibility_epoch, index):
    li      s9, -1                          # take its first validator, which activation then leaves out
    li      s10, -1
    li      s6, 0
51: bgeu    s6, s7, 54f
    PART    s5, t0, s1, BeaconState_validators
    slli    t0, s6, 7
    add     s5, s5, t0
    mv      a0, s1
    mv      a1, s5
    addi    a2, sp, (L + 16)
    call    lantern_is_eligible_for_activation
    ld      t0, (L + 16)(sp)
    beqz    t0, 53f
    ld      t0, Validator_activation_eligibility_epoch(s5)
    bgeu    t0, s10, 53f                    # the lowest epoch; in index order, the first wins a tie
    mv      s10, t0
    mv      s9, s6
53: addi    s6, s6, 1
    j       51b
54: li      t0, -1
    beq     s9, t0, 8f                      # the queue is empty
    PART    s5, t0, s1, BeaconState_validators
    slli    t0, s9, 7
    add     s5, s5, t0
    ld      t0, (L + 8)(sp)                 # activation_epoch = compute_activation_exit_epoch(get_current_epoch(state))
    sd      t0, Validator_activation_epoch(s5)
    addi    s8, s8, -1
    j       5b
8:  sd      zero, 0(s4)
    li      a0, LANTERN_OK
7:  LEAVE 48
SPEC_END process_registry_updates

/* Before electra. A leaf. */
SPEC_LEAF get_validator_churn_limit
    LDQ     a3, a0, BeaconState_slot
    srli    a3, a3, LOG2_SLOTS_PER_EPOCH    # the current epoch
    PART    a4, a5, a0, BeaconState_validators
    li      t0, 0                           # len(get_active_validator_indices(state, get_current_epoch(state)))
1:  beqz    a5, 3f
    ld      t1, Validator_activation_epoch(a4)
    ld      t2, Validator_exit_epoch(a4)
    bgtu    t1, a3, 2f
    bgeu    a3, t2, 2f
    addi    t0, t0, 1
2:  addi    a4, a4, Validator__mem
    addi    a5, a5, -1
    j       1b
3:  ld      t1, CONFIG_CHURN_LIMIT_QUOTIENT(a1)
    divu    t0, t0, t1
    ld      t1, CONFIG_MIN_PER_EPOCH_CHURN_LIMIT(a1)
    bgeu    t0, t1, 4f                      # max(MIN_PER_EPOCH_CHURN_LIMIT, ...)
    mv      t0, t1
4:  sd      t0, 0(a2)
    RETURN_OK
SPEC_END get_validator_churn_limit

.if FORK == FORK_DENEB
/* Locals: sp+0 config, sp+8 out, sp+16 churn limit. */
SPEC_FUNCTION get_validator_activation_churn_limit
    FRAME 32
    sd      a1, 0(sp)
    sd      a2, 8(sp)
    addi    a2, sp, 16
    call    lantern_get_validator_churn_limit
    ld      a1, 0(sp)
    ld      t0, 16(sp)
    ld      t1, CONFIG_MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT(a1)
    bleu    t0, t1, 1f                      # min(MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT, get_validator_churn_limit(state))
    mv      t0, t1
1:  ld      t1, 8(sp)
    sd      t0, 0(t1)
    li      a0, LANTERN_OK
    UNFRAME 32
SPEC_END get_validator_activation_churn_limit
.endif

/*
 * Before electra. s1 state, s2 index, s3 config, s5 validator, s6 result.
 * Locals: L current epoch, L+8 exit queue epoch, L+16 churn limit.
 */
SPEC_FUNCTION initiate_validator_exit
    ENTER 32
    mv      s1, a0
    ld      s2, 0(a1)
    mv      s3, a2
    mv      s6, a4
    sd      zero, 0(s6)
    PART    s5, t0, s1, BeaconState_validators
    slli    t0, s2, 7
    add     s5, s5, t0
    ld      t0, Validator_exit_epoch(s5)
    li      t1, -1
    bne     t0, t1, 8f                      # already exiting
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    addi    a0, sp, L
    addi    a1, sp, (L + 8)
    call    lantern_compute_activation_exit_epoch
    bnez    a0, 6f
    ld      t0, (L + 8)(sp)                 # exit_queue_epoch = max(exit_epochs + [compute_activation_exit_epoch(...)])
    PART    t1, t2, s1, BeaconState_validators
    li      t4, -1
1:  beqz    t2, 2f
    ld      t3, Validator_exit_epoch(t1)
    beq     t3, t4, 11f
    bleu    t3, t0, 11f
    mv      t0, t3
11: addi    t1, t1, Validator__mem
    addi    t2, t2, -1
    j       1b
2:  PART    t1, t2, s1, BeaconState_validators
    li      t5, 0                           # exit_queue_churn = len([v for v in validators if v.exit_epoch == exit_queue_epoch])
3:  beqz    t2, 4f
    ld      t3, Validator_exit_epoch(t1)
    bne     t3, t0, 31f
    addi    t5, t5, 1
31: addi    t1, t1, Validator__mem
    addi    t2, t2, -1
    j       3b
4:  sd      t0, (L + 8)(sp)
    sd      t5, L(sp)
    mv      a0, s1
    mv      a1, s3
    addi    a2, sp, (L + 16)
    call    lantern_get_validator_churn_limit
    ld      t0, (L + 8)(sp)
    ld      t5, L(sp)
    ld      t1, (L + 16)(sp)
    bltu    t5, t1, 5f                      # if exit_queue_churn >= get_validator_churn_limit(state): exit_queue_epoch += 1
    addi    t1, t0, 1
    bltu    t1, t0, 6f
    mv      t0, t1
5:  sd      t0, Validator_exit_epoch(s5)
    ld      t1, CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY(s3)
    add     t1, t0, t1                      # exit_epoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    bltu    t1, t0, 6f
    sd      t1, Validator_withdrawable_epoch(s5)
8:  li      a0, LANTERN_OK
    LEAVE 32
6:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(s6)
    li      a0, LANTERN_OK
    LEAVE 32
SPEC_END initiate_validator_exit
.endif

.if FORK >= FORK_ELECTRA
/* Store the queue and epoch only after every checked operation succeeds.
 * The limit helper validates scratch before producing the per-epoch rate.
 * A zero rate is an error only when the amount needs a later epoch.
 */
SPEC_FUNCTION compute_exit_epoch_and_update_churn
    .option push
    .option norvc
    FRAME 48
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a4, 16(sp)
    sd      a5, 24(sp)
    mv      a1, a2
    mv      a2, a3
    addi    a3, sp, 32
.if FORK >= FORK_GLOAS
    call    lantern_get_exit_churn_limit
.else
    call    lantern_get_activation_exit_churn_limit
.endif
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 9f
    ld      a5, 24(sp)
    bnez    a0, 6f
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    ld      a1, 0(a1)
    ld      a2, 32(sp)
    ld      a3, BeaconState_slot(a0)
    srli    a3, a3, LOG2_SLOTS_PER_EPOCH
    addi    a3, a3, (1 + MAX_SEED_LOOKAHEAD)
    li      t0, BeaconState_exit_balance_to_consume
    add     t0, a0, t0
    ld      a6, 0(t0)
    ld      a7, 8(t0)
    bgeu    a7, a3, 1f
    mv      a6, a2
    beq     zero, zero, 2f
1:  mv      a3, a7
2:  bleu    a1, a6, 3f
    beqz    a2, 6f
    sub     t1, a1, a6
    addi    t1, t1, -1
    divu    t1, t1, a2
    addi    t1, t1, 1
    add     t2, a3, t1
    bltu    t2, a3, 6f
    mv      a3, t2
    mul     t2, t1, a2
    mulhu   t3, t1, a2
    bnez    t3, 6f
    add     t3, a6, t2
    bltu    t3, a6, 6f
    mv      a6, t3
3:  sub     a6, a6, a1
    ld      a4, 16(sp)
    sd      a6, 0(t0)
    sd      a3, 8(t0)
    sd      a3, 0(a4)
    sd      zero, 0(a5)
    beq     zero, zero, 8f
6:  li      t1, LANTERN_INVALID_OVERFLOW
    sd      t1, 0(a5)
8:  li      a0, LANTERN_OK
9:  UNFRAME 48
    .option pop
SPEC_END compute_exit_epoch_and_update_churn
.endif

.if FORK >= FORK_ELECTRA
SPEC_FUNCTION get_balance_churn_limit
    FRAME 32
    sd      a1, 0(sp)                       # config
    sd      a3, 8(sp)                       # out
    mv      a1, a2
    addi    a2, sp, 16
    call    lantern_get_total_active_balance
    bnez    a0, 1f
    ld      a1, 0(sp)
    ld      a3, 8(sp)
    ld      t0, 16(sp)
    ld      t1, CONFIG_CHURN_LIMIT_QUOTIENT(a1)
    divu    t0, t0, t1
    ld      t1, CONFIG_MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA(a1)
    bgtu    t0, t1, 2f                      # churn = max(MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA, total // quotient)
    mv      t0, t1
2:  li      t1, EFFECTIVE_BALANCE_INCREMENT
    divu    t2, t0, t1
    mul     t0, t2, t1                      # churn - churn % EFFECTIVE_BALANCE_INCREMENT
    sd      t0, 0(a3)
    li      a0, LANTERN_OK
1:  UNFRAME 32
SPEC_END get_balance_churn_limit
.endif

.if FORK >= FORK_ELECTRA
SPEC_FUNCTION get_activation_exit_churn_limit
    FRAME 32
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a3, 16(sp)
    addi    a3, sp, 24
    call    lantern_get_balance_churn_limit
    bnez    a0, 1f
    ld      a1, 8(sp)
    ld      t0, 24(sp)
    ld      t1, CONFIG_MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT(a1)
    bltu    t0, t1, 2f
    mv      t0, t1
2:  ld      a3, 16(sp)
    sd      t0, 0(a3)
    li      a0, LANTERN_OK
1:  UNFRAME 32
SPEC_END get_activation_exit_churn_limit
.endif

.if FORK >= FORK_GLOAS
/* (state, config, scratch, out). Locals: F config, F+8 out, F+16 the balance. */
SPEC_FUNCTION get_exit_churn_limit
    FRAME 32
    sd      a1, F(sp)
    sd      a3, (F + 8)(sp)
    mv      a1, a2
    addi    a2, sp, (F + 16)
    call    lantern_get_total_active_balance
    bnez    a0, 1f
    ld      a1, F(sp)
    ld      t0, (F + 16)(sp)
    LDQ     t1, a1, CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS
    divu    t0, t0, t1
    LDQ     t1, a1, CONFIG_MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
    bgtu    t0, t1, 2f
    mv      t0, t1                          # churn = max(MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA, total // CHURN_LIMIT_QUOTIENT_GLOAS)
2:  li      t1, EFFECTIVE_BALANCE_INCREMENT
    divu    t2, t0, t1
    mul     t0, t2, t1                      # churn - churn % EFFECTIVE_BALANCE_INCREMENT
    ld      a3, (F + 8)(sp)
    sd      t0, 0(a3)
    li      a0, LANTERN_OK
1:  UNFRAME 32
SPEC_END get_exit_churn_limit

/* get_exit_churn_limit's churn, capped: the spec's steps compute the same rounded churn first. Locals as get_exit_churn_limit's. */
SPEC_FUNCTION get_activation_churn_limit
    FRAME 32
    sd      a1, F(sp)
    sd      a3, (F + 8)(sp)
    addi    a3, sp, (F + 16)
    call    lantern_get_exit_churn_limit
    bnez    a0, 1f
    ld      a1, F(sp)
    ld      t0, (F + 16)(sp)
    LDQ     t1, a1, CONFIG_MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS
    bltu    t0, t1, 2f
    mv      t0, t1                          # min(MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS, churn)
2:  ld      a3, (F + 8)(sp)
    sd      t0, 0(a3)
    li      a0, LANTERN_OK
1:  UNFRAME 32
SPEC_END get_activation_churn_limit
.endif

.if FORK >= FORK_ELECTRA
/* As for exits, publish only a fully checked epoch and remaining balance.
 * Place this routine next to its limit helper in every fork.
 */
SPEC_FUNCTION compute_consolidation_epoch_and_update_churn
    .option push
    .option norvc
    FRAME 48
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a4, 16(sp)
    sd      a5, 24(sp)
    mv      a1, a2
    mv      a2, a3
    addi    a3, sp, 32
    call    lantern_get_consolidation_churn_limit
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 9f
    ld      a5, 24(sp)
    bnez    a0, 6f
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    ld      a1, 0(a1)
    ld      a2, 32(sp)
    ld      a3, BeaconState_slot(a0)
    srli    a3, a3, LOG2_SLOTS_PER_EPOCH
    addi    a3, a3, (1 + MAX_SEED_LOOKAHEAD)
    li      t0, BeaconState_consolidation_balance_to_consume
    add     t0, a0, t0
    ld      a6, 0(t0)
    ld      a7, 8(t0)
    bgeu    a7, a3, 1f
    mv      a6, a2
    beq     zero, zero, 2f
1:  mv      a3, a7
2:  bleu    a1, a6, 3f
    beqz    a2, 6f
    sub     t1, a1, a6
    addi    t1, t1, -1
    divu    t1, t1, a2
    addi    t1, t1, 1
    add     t2, a3, t1
    bltu    t2, a3, 6f
    mv      a3, t2
    mul     t2, t1, a2
    mulhu   t3, t1, a2
    bnez    t3, 6f
    add     t3, a6, t2
    bltu    t3, a6, 6f
    mv      a6, t3
3:  sub     a6, a6, a1
    ld      a4, 16(sp)
    sd      a6, 0(t0)
    sd      a3, 8(t0)
    sd      a3, 0(a4)
    sd      zero, 0(a5)
    beq     zero, zero, 8f
6:  li      t1, LANTERN_INVALID_OVERFLOW
    sd      t1, 0(a5)
8:  li      a0, LANTERN_OK
9:  UNFRAME 48
    .option pop
SPEC_END compute_consolidation_epoch_and_update_churn
.endif

.if FORK >= FORK_GLOAS

/* Locals as get_exit_churn_limit's. */
SPEC_FUNCTION get_consolidation_churn_limit
    FRAME 32
    sd      a1, F(sp)
    sd      a3, (F + 8)(sp)
    mv      a1, a2
    addi    a2, sp, (F + 16)
    call    lantern_get_total_active_balance
    bnez    a0, 1f
    ld      a1, F(sp)
    ld      t0, (F + 16)(sp)
    LDQ     t1, a1, CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT
    divu    t0, t0, t1                      # churn = total // CONSOLIDATION_CHURN_LIMIT_QUOTIENT
    li      t1, EFFECTIVE_BALANCE_INCREMENT
    divu    t2, t0, t1
    mul     t0, t2, t1
    ld      a3, (F + 8)(sp)
    sd      t0, 0(a3)
    li      a0, LANTERN_OK
1:  UNFRAME 32
SPEC_END get_consolidation_churn_limit
.elseif FORK >= FORK_ELECTRA
SPEC_FUNCTION get_consolidation_churn_limit
    /* Reuse the full limit to subtract min(limit, cap) without rescanning validators. */
    FRAME 32
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a3, 16(sp)
    addi    a3, sp, 24
    call    lantern_get_balance_churn_limit
    bnez    a0, 1f
    ld      a1, 8(sp)
    ld      t0, 24(sp)
    ld      t1, CONFIG_MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT(a1)
    bltu    t1, t0, 2f
    mv      t1, t0
2:  sub     t0, t0, t1
    ld      a3, 16(sp)
    sd      t0, 0(a3)
    li      a0, LANTERN_OK
1:  UNFRAME 32
SPEC_END get_consolidation_churn_limit
.endif

/* ---------------------------------------------------------------- Slashings */

/* Sum active balances and the slashings vector with carry checks.
 * Use a zero divisor marker after computing the Electra penalty rate.
 * Only validators due at the half-window receive a saturating debit. */
.if BeaconState_balances != BeaconState_validators + 16 || Validator__mem != 128
.error "slashing layout"
.endif
.if EFFECTIVE_BALANCE_INCREMENT != 1000000000
.error "slashing increment"
.endif
.if FORK >= FORK_ELECTRA
.set .Lslash_electra, 1
.else
.set .Lslash_electra, 0
.endif
SPEC_LEAF process_slashings
    .option push
    .option norvc
    lui     t2, ((BeaconState_validators + 2048) >> 12)
    addi    t2, t2, (((BeaconState_validators + 2048) & 4095) - 2048)
    add     t2, a0, t2
    ld      a4, 8(t2)
    slli    t0, a4, 3
    addi    t0, t0, 32
    ld      a7, 0(a2)
    bltu    a7, t0, 9f
    ld      a1, 0(t2)
    add     a1, a0, a1
    ld      a2, BeaconState_slot(a0)
    srli    a2, a2, LOG2_SLOTS_PER_EPOCH
    li      a7, 0
1:  beqz    a4, 3f
    ld      t0, Validator_activation_epoch(a1)
    bltu    a2, t0, 2f
    ld      t0, Validator_exit_epoch(a1)
    bgeu    a2, t0, 2f
    ld      t0, Validator_effective_balance(a1)
    add     t1, a7, t0
    bltu    t1, a7, 8f
    mv      a7, t1
2:  addi    a1, a1, 128
    addi    a4, a4, -1
    j       1b
3:  lui     t0, ((EFFECTIVE_BALANCE_INCREMENT + 2048) >> 12)
    addi    t0, t0, (((EFFECTIVE_BALANCE_INCREMENT + 2048) & 4095) - 2048)
    bgeu    a7, t0, 31f
    mv      a7, t0
31: lui     a1, ((BeaconState_slashings + 2048) >> 12)
    addi    a1, a1, (((BeaconState_slashings + 2048) & 4095) - 2048)
    add     a1, a0, a1
    lui     a4, ((EPOCHS_PER_SLASHINGS_VECTOR + 2048) >> 12)
    addi    a4, a4, (((EPOCHS_PER_SLASHINGS_VECTOR + 2048) & 4095) - 2048)
    li      t0, 0
4:  ld      a5, 0(a1)
    add     t1, t0, a5
    bltu    t1, t0, 8f
    mv      t0, t1
    addi    a1, a1, 8
    addi    a4, a4, -1
    bnez    a4, 4b
    li      a6, FORK_PROPORTIONAL_SLASHING_MULTIPLIER
    mulhu   a2, t0, a6
    bnez    a2, 8f
    mul     t0, t0, a6
    bltu    t0, a7, 41f
    mv      t0, a7
41: mv      a6, t0
    lui     t3, ((EFFECTIVE_BALANCE_INCREMENT + 2048) >> 12)
    addi    t3, t3, (((EFFECTIVE_BALANCE_INCREMENT + 2048) & 4095) - 2048)
    li      a2, .Lslash_electra
    beqz    a2, 5f
    divu    a4, a7, t3
    divu    a6, a6, a4
    li      a7, 0
5:  ld      a1, 0(t2)
    add     a1, a0, a1
    ld      a4, 8(t2)
    ld      a5, 16(t2)
    add     a5, a0, a5
    ld      a0, BeaconState_slot(a0)
    srli    a0, a0, LOG2_SLOTS_PER_EPOCH
    lui     t0, (((EPOCHS_PER_SLASHINGS_VECTOR / 2) + 2048) >> 12)
    addi    t0, t0, ((((EPOCHS_PER_SLASHINGS_VECTOR / 2) + 2048) & 4095) - 2048)
    add     a0, a0, t0
6:  beqz    a4, 71f
    ld      t0, Validator_slashed(a1)
    slli    t0, t0, 56
    beqz    t0, 7f
    ld      t0, Validator_withdrawable_epoch(a1)
    bne     t0, a0, 7f
    ld      t0, Validator_effective_balance(a1)
    divu    t0, t0, t3
    mulhu   a2, t0, a6
    bnez    a2, 8f
    mul     t0, t0, a6
    beqz    a7, 61f
    divu    t0, t0, a7
    mulhu   a2, t0, t3
    bnez    a2, 8f
    mul     t0, t0, t3
61: ld      a2, 0(a5)
    bgeu    a2, t0, 62f
    mv      t0, a2
62: sub     a2, a2, t0
    sd      a2, 0(a5)
7:  addi    a1, a1, 128
    addi    a5, a5, 8
    addi    a4, a4, -1
    j       6b
71: sd      zero, 0(a3)
    li      a0, LANTERN_OK
    ret
8:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(a3)
    li      a0, LANTERN_OK
    ret
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
SPEC_END process_slashings

/* ---------------------------------------------------------------- Eth1 data, consolidations */

/* Section 9. Inline the current epoch from the slot. Both preset
 * moduli are powers of two, so the low bits give the circular index. */
SPEC_LEAF process_eth1_data_reset
.if (EPOCHS_PER_ETH1_VOTING_PERIOD & (EPOCHS_PER_ETH1_VOTING_PERIOD - 1)) != 0
    .error "epoch reset modulus must be a power of two"
.endif
    .option push
    .option norvc
    ld      t0, BeaconState_slot(a0)
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    addi    t0, t0, 1
    andi    t0, t0, (EPOCHS_PER_ETH1_VOTING_PERIOD - 1)
    bnez    t0, 1f
    STQ     zero, a0, (BeaconState_eth1_data_votes + 8)
1:  sd      zero, 0(a3)
    .option pop
    RETURN_OK
SPEC_END process_eth1_data_reset

.if FORK >= FORK_ELECTRA
/* Process the queue in order. A self-transfer leaves the balance intact.
 * For distinct indices check the credit before changing either balance.
 * Move the remaining entries forward only after completing the pass. */
.if BeaconState_balances != BeaconState_validators + 16 || PendingConsolidation__mem != 16 || Validator__mem != 128
.error "check consolidation layout"
.endif
SPEC_LEAF process_pending_consolidations
    .option push
    .option norvc
    ld      a4, BeaconState_slot(a0)
    srli    a4, a4, LOG2_SLOTS_PER_EPOCH
    addi    a4, a4, 1
    lui     t3, ((BeaconState_pending_consolidations + 2048) >> 12)
    addi    t3, t3, (((BeaconState_pending_consolidations + 2048) & 4095) - 2048)
    add     t3, a0, t3
    ld      a1, 0(t3)
    add     a1, a0, a1
    ld      a2, 8(t3)
    lui     t2, ((BeaconState_validators + 2048) >> 12)
    addi    t2, t2, (((BeaconState_validators + 2048) & 4095) - 2048)
    add     t2, a0, t2
1:  beqz    a2, 4f
    ld      a7, 0(a1)
    slli    t0, a7, 7
    ld      a6, 0(t2)
    add     a6, a0, a6
    add     t0, a6, t0
    lbu     a6, Validator_slashed(t0)
    bnez    a6, 3f
    ld      a6, Validator_withdrawable_epoch(t0)
    bltu    a4, a6, 4f
    ld      a5, 8(a1)
    beq     a7, a5, 3f
    ld      t0, Validator_effective_balance(t0)
    ld      a6, 16(t2)
    add     a6, a0, a6
    slli    a7, a7, 3
    add     a7, a6, a7
    slli    a5, a5, 3
    add     a5, a6, a5
    ld      a6, 0(a7)
    bgeu    a6, t0, 2f
    mv      t0, a6
2:  ld      a6, 0(a5)
    add     a6, a6, t0
    bltu    a6, t0, 9f
    sd      a6, 0(a5)
    ld      a6, 0(a7)
    sub     a6, a6, t0
    sd      a6, 0(a7)
3:  addi    a1, a1, PendingConsolidation__mem
    addi    a2, a2, -1
    j       1b
4:  ld      t0, 8(t3)
    beq     a2, t0, 8f
    sd      a2, 8(t3)
    ld      t0, 0(t3)
    add     a0, a0, t0
5:  beqz    a2, 8f
    ld      t0, 0(a1)
    sd      t0, 0(a0)
    ld      t0, 8(a1)
    sd      t0, 8(a0)
    addi    a1, a1, 16
    addi    a0, a0, 16
    addi    a2, a2, -1
    j       5b
8:  sd      zero, 0(a3)
    li      a0, LANTERN_OK
    ret
9:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(a3)
    li      a0, LANTERN_OK
    ret
    .option pop
SPEC_END process_pending_consolidations
.endif

/* ---------------------------------------------------------------- Effective balances */

/* Check the additions in ETHLIB order before the first state write.
 * The second pass revisits the same entries, writing only effective balances. */
.if (BeaconState_balances != BeaconState_validators+16) || (Validator__mem != 128) || (Validator_effective_balance != 80) || (Validator_withdrawal_credentials != 48)
.error "unexpected effective balance layout"
.endif
.if (EFFECTIVE_BALANCE_INCREMENT != 1000000000) || (HYSTERESIS_QUOTIENT != 4) || (HYSTERESIS_DOWNWARD_MULTIPLIER != 1) || (HYSTERESIS_UPWARD_MULTIPLIER != 5)
.error "unexpected hysteresis constants"
.endif
SPEC_LEAF process_effective_balance_updates
    .option push
    .option norvc
    .set EB_HIGH, ((BeaconState_validators+2048) >> 12)
    lui     a4, EB_HIGH
    addi    a4, a4, (BeaconState_validators - (EB_HIGH << 12))
    add     a4, a0, a4
    ld      a5, 0(a4)
    add     a5, a0, a5
    ld      a6, 16(a4)
    add     a6, a0, a6
    ld      a7, 8(a4)
    lui     t0, 61035
    addi    t0, t0, 640
    lui     t1, 305176
    addi    t1, t1, -896
    mv      t2, a5
    mv      t3, a6
    mv      t4, a7
1:  beq     t4, zero, 3f
    ld      a1, 0(t3)
    ld      a2, 80(t2)
    add     a4, a1, t0
    bltu    a4, a1, 9f
    bltu    a4, a2, 2f
    add     a4, a2, t1
    bltu    a4, a2, 9f
2:  addi    t2, t2, 128
    addi    t3, t3, 8
    addi    t4, t4, -1
    bgeu    zero, zero, 1b
3:
    lui     t2, 244141
    addi    t2, t2, -1536
    slli    t3, t2, 5
4:  beq     a7, zero, 8f
    ld      a1, 0(a6)
    ld      a2, 80(a5)
    add     a4, a1, t0
    bltu    a4, a2, 5f
    add     a4, a2, t1
    bgeu    a4, a1, 7f
5:  remu    a4, a1, t2
    sub     a4, a1, a4
    mv      a2, t3
.if FORK >= FORK_ELECTRA
    ld      a1, 48(a5)
    slli    a1, a1, 56
    srli    a1, a1, 56
    li      t4, 2
    bne     a1, t4, 6f
    slli    a2, t2, 11
.endif
6:  bgeu    a2, a4, 61f
    mv      a4, a2
61: sd      a4, 80(a5)
7:  addi    a5, a5, 128
    addi    a6, a6, 8
    addi    a7, a7, -1
    bgeu    zero, zero, 4b
8:  sd      zero, 0(a3)
    RETURN_OK
9:  li      a1, LANTERN_INVALID_OVERFLOW
    sd      a1, 0(a3)
    RETURN_OK
    .option pop
SPEC_END process_effective_balance_updates

/* ---------------------------------------------------------------- Resets and rotations */

/* Section 9. Inline the current epoch from the slot. Both preset
 * moduli are powers of two, so the low bits give the circular index. */
SPEC_LEAF process_slashings_reset
.if (EPOCHS_PER_SLASHINGS_VECTOR & (EPOCHS_PER_SLASHINGS_VECTOR - 1)) != 0
    .error "epoch reset modulus must be a power of two"
.endif
    .option push
    .option norvc
    ld      t0, BeaconState_slot(a0)
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    addi    t0, t0, 1
.if EPOCHS_PER_SLASHINGS_VECTOR == 8192
    slli    t0, t0, 51
    srli    t0, t0, 48
.elseif EPOCHS_PER_SLASHINGS_VECTOR == 64
    slli    t0, t0, 58
    srli    t0, t0, 55
.else
    .error "unknown slashings vector length"
.endif
    add     t0, a0, t0
    STQ     zero, t0, BeaconState_slashings
    sd      zero, 0(a3)
    .option pop
    RETURN_OK
SPEC_END process_slashings_reset

/* Section 9. Inline get_current_epoch and get_randao_mix. The two
 * adjacent entries wrap independently. Load every word before writing. */
SPEC_LEAF process_randao_mixes_reset
.if (EPOCHS_PER_HISTORICAL_VECTOR & (EPOCHS_PER_HISTORICAL_VECTOR - 1)) != 0
    .error "RANDAO ring length must be a power of two"
.endif
    .option push
    .option norvc
    ld      t0, BeaconState_slot(a0)
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    addi    t1, t0, 1
.if EPOCHS_PER_HISTORICAL_VECTOR == 65536
    slli    t0, t0, 48
    srli    t0, t0, 43
    slli    t1, t1, 48
    srli    t1, t1, 43
.elseif EPOCHS_PER_HISTORICAL_VECTOR == 64
    slli    t0, t0, 58
    srli    t0, t0, 53
    slli    t1, t1, 58
    srli    t1, t1, 53
.else
    .error "unknown RANDAO ring length"
.endif
    ADDQ    t2, a0, BeaconState_randao_mixes
    add     t0, t2, t0
    add     t1, t2, t1
    ld      a4, 0(t0)
    ld      a5, 8(t0)
    ld      a6, 16(t0)
    ld      a7, 24(t0)
    sd      a4, 0(t1)
    sd      a5, 8(t1)
    sd      a6, 16(t1)
    sd      a7, 24(t1)
    sd      zero, 0(a3)
    .option pop
    RETURN_OK
SPEC_END process_randao_mixes_reset

.if FORK <= FORK_BELLATRIX
.if BeaconState_state_roots != BeaconState_block_roots + BlockRoots__mem
.error "the state's block_roots and state_roots are not laid out as one HistoricalBatch"
.endif
/* s1 state, s2 scratch, s3 result, s4 the new entry. Locals: L epoch. */
SPEC_FUNCTION process_historical_roots_update
    ENTER 16
    mv      s1, a0
    mv      s2, a2
    mv      s3, a3
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    ld      t0, L(sp)                       # if next_epoch % (SLOTS_PER_HISTORICAL_ROOT // SLOTS_PER_EPOCH) == 0
    addi    t0, t0, 1
    li      t1, (SLOTS_PER_HISTORICAL_ROOT / SLOTS_PER_EPOCH - 1)
    and     t0, t0, t1
    bnez    t0, 8f
    ld      t0, 0(s2)                       # scratch for the root
    li      t1, SSZ_SCR_WORK + HistoricalBatch__work
    bltu    t0, t1, 9f
    LDQ     t0, s1, BeaconState_historical_roots
    LDQ     t1, s1, BeaconState_historical_roots + 8
    LDQ     t2, s1, BeaconState_eth1_data_votes     # the next part starts at its room's end
    sub     t2, t2, t0
    addi    t3, t1, 1
    slli    t3, t3, 5
    bltu    t2, t3, 9f
    add     s4, s1, t0
    slli    t1, t1, 5
    add     s4, s4, t1
    ADDRESS a0, lantern_type_HistoricalBatch    # historical_roots.append(hash_tree_root(HistoricalBatch(block_roots, state_roots)))
    ADDQ    a1, s1, BeaconState_block_roots
    mv      a2, s2
    mv      a3, s4
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
    LDQ     t1, s1, BeaconState_historical_roots + 8
    addi    t1, t1, 1
    STQ     t1, s1, BeaconState_historical_roots + 8
8:  sd      zero, 0(s3)
    li      a0, LANTERN_OK
7:  LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END process_historical_roots_update
.endif

.if FORK >= FORK_CAPELLA
/* s1 state, s2 scratch, s3 result, s4 the new summary. Locals: L epoch. */
SPEC_FUNCTION process_historical_summaries_update
    ENTER 16
    mv      s1, a0
    mv      s2, a2
    mv      s3, a3
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    ld      t0, L(sp)
    addi    t0, t0, 1
    li      t1, (SLOTS_PER_HISTORICAL_ROOT / SLOTS_PER_EPOCH - 1)
    and     t0, t0, t1
    bnez    t0, 8f
    ld      t0, 0(s2)                       # scratch for the roots
    li      t1, SSZ_SCR_WORK + BlockRoots__work
    bltu    t0, t1, 9f
    LDQ     t0, s1, BeaconState_historical_summaries
    LDQ     t1, s1, BeaconState_historical_summaries + 8
.if FORK >= FORK_ELECTRA
    LDQ     t2, s1, BeaconState_pending_deposits        # the next part starts its room's end
.else
    ld      t2, 0(s1)                       # the last part ends at the end of the value
.endif
    sub     t2, t2, t0
    addi    t3, t1, 1
    slli    t3, t3, 6                       # HistoricalSummary__mem is 64
    bltu    t2, t3, 9f
    add     s4, s1, t0
    slli    t1, t1, 6
    add     s4, s4, t1
    ADDRESS a0, lantern_type_BlockRoots     # block_summary_root = hash_tree_root(state.block_roots)
    ADDQ    a1, s1, BeaconState_block_roots
    mv      a2, s2
    addi    a3, s4, HistoricalSummary_block_summary_root
    CALL_GLOBAL ssz_hash_tree_root
    ADDRESS a0, lantern_type_BlockRoots     # state_summary_root = hash_tree_root(state.state_roots)
    ADDQ    a1, s1, BeaconState_state_roots
    mv      a2, s2
    addi    a3, s4, HistoricalSummary_state_summary_root
    CALL_GLOBAL ssz_hash_tree_root
    LDQ     t1, s1, BeaconState_historical_summaries + 8
    addi    t1, t1, 1
    STQ     t1, s1, BeaconState_historical_summaries + 8
8:  sd      zero, 0(s3)
    li      a0, LANTERN_OK
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END process_historical_summaries_update
.endif

.if FORK >= FORK_ALTAIR
/* Check both destinations against the next part before storing either count.
 * Epoch processing reserves space for validators added by pending deposits.
 * An aligned part ends at an aligned offset, so each final word fits. */
.if BeaconState_current_epoch_participation != BeaconState_previous_epoch_participation + 16 || BeaconState_inactivity_scores != BeaconState_previous_epoch_participation + 160
.error "unexpected participation layout"
.endif
.macro PARTICIPATION_ROOM state, extra, fail
    lui     a4, ((BeaconState_previous_epoch_participation + 2048) >> 12)
    add     a4, \state, a4
    ld      a5, PP_PREV(a4)
    ld      a6, PP_PREV+16(a4)
    ld      a7, PP_PREV+24(a4)
    sub     t0, a6, a5
.if \extra
    addi    t1, a7, \extra
    bltu    t0, t1, \fail
.else
    bltu    t0, a7, \fail
.endif
    lui     t1, ((BeaconState_validators+8) >> 12)
    add     t1, \state, t1
    ld      t1, ((BeaconState_validators+8) & 4095)(t1)
    ld      t0, PP_PREV+160(a4)
    sub     t0, t0, a6
.if \extra
    addi    t2, t1, \extra
    bltu    t0, t2, \fail
.else
    bltu    t0, t1, \fail
.endif
.endm
.set PP_PREV, ((BeaconState_previous_epoch_participation + 2048) & 4095) - 2048

SPEC_LEAF process_participation_flag_updates
    .option push
    .option norvc
    PARTICIPATION_ROOM a0, 0, 9f
    sd      a7, PP_PREV+8(a4)
    sd      t1, PP_PREV+24(a4)
    add     a5, a0, a5
    add     a6, a0, a6
    addi    a7, a7, 7
    srli    a7, a7, 3
    mv      t0, a6
    beqz    a7, 2f
1:  ld      t2, 0(t0)
    sd      t2, 0(a5)
    addi    a5, a5, 8
    addi    t0, t0, 8
    addi    a7, a7, -1
    bnez    a7, 1b
2:  addi    t1, t1, 7
    srli    t1, t1, 3
    beqz    t1, 4f
3:  sd      zero, 0(a6)
    addi    a6, a6, 8
    addi    t1, t1, -1
    bnez    t1, 3b
4:  sd      zero, 0(a3)
    li      a0, LANTERN_OK
    ret
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
SPEC_END process_participation_flag_updates
.endif

/* ---------------------------------------------------------------- Proposer lookahead */

.set LOOKAHEAD_LOCALS, (8 * SLOTS_PER_EPOCH + 8 + 15) / 16 * 16

.if FORK >= FORK_FULU
/* s1 state, s2 config, s3 scratch, s4 result. Locals: L the last epoch's proposers, then the epoch. */
SPEC_FUNCTION process_proposer_lookahead
    ENTER LOOKAHEAD_LOCALS
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    NEED_SCRATCH s3, s1, 2, 9f
    sd      zero, 0(s4)
    mv      a0, s1
    addi    a1, sp, (L + 8 * SLOTS_PER_EPOCH)
    call    lantern_get_current_epoch
    ld      t0, (L + 8 * SLOTS_PER_EPOCH)(sp)
    addi    t0, t0, (MIN_SEED_LOOKAHEAD + 1)
    sd      t0, (L + 8 * SLOTS_PER_EPOCH)(sp)
    mv      a0, s1                          # get_beacon_proposer_indices(state, current + MIN_SEED_LOOKAHEAD + 1)
    addi    a1, sp, (L + 8 * SLOTS_PER_EPOCH)
    mv      a2, s3
    addi    a3, sp, L
    call    lantern_get_beacon_proposer_indices
    CHECK_STATUS s4, 7f, 8f
    ADDQ    a0, s1, BeaconState_proposer_lookahead
    ADDQ    a1, s1, BeaconState_proposer_lookahead + 8 * SLOTS_PER_EPOCH
    li      a2, 8 * SLOTS_PER_EPOCH * MIN_SEED_LOOKAHEAD
    call    lantern_copy
    ADDQ    a0, s1, BeaconState_proposer_lookahead + 8 * SLOTS_PER_EPOCH * MIN_SEED_LOOKAHEAD
    addi    a1, sp, L
    li      a2, 8 * SLOTS_PER_EPOCH
    call    lantern_copy
8:  li      a0, LANTERN_OK
7:  LEAVE LOOKAHEAD_LOCALS
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE LOOKAHEAD_LOCALS
SPEC_END process_proposer_lookahead
.endif

.if FORK >= FORK_GLOAS
/* s1 state, s2 config, s3 scratch, s4 result, s5 slot, s6 slots left, s7 the window entry, s8 scratch size. Locals: L slot. */
SPEC_FUNCTION process_ptc_window
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    NEED_SCRATCH s3, s1, 4, 9f
    sd      zero, 0(s4)
    ld      s8, 0(s3)
    ADDQ    a0, s1, BeaconState_ptc_window  # ptc_window[:len - SLOTS_PER_EPOCH] = ptc_window[SLOTS_PER_EPOCH:]
    ADDQ    a1, s1, BeaconState_ptc_window + SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    li      a2, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    call    lantern_copy
    LDQ     s5, s1, BeaconState_slot
    srli    s5, s5, LOG2_SLOTS_PER_EPOCH
    addi    s5, s5, (MIN_SEED_LOOKAHEAD + 1)        # next_epoch = get_current_epoch(state) + MIN_SEED_LOOKAHEAD + 1
    slli    s5, s5, LOG2_SLOTS_PER_EPOCH            # start_slot = compute_start_slot_at_epoch(next_epoch)
    ADDQ    s7, s1, BeaconState_ptc_window + (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    li      s6, SLOTS_PER_EPOCH
1:  sd      s5, L(sp)                       # ptc_window[len - SLOTS_PER_EPOCH:] = [compute_ptc(state, slot) for each slot]
    sd      s8, 0(s3)
    mv      a0, s1
    addi    a1, sp, L
    LDQ     a2, s2, CONFIG_COMMITTEE_CACHE
    mv      a3, s3
    mv      a4, s7
    call    lantern_compute_ptc
    CHECK_STATUS s4, 7f, 8f
    addi    s5, s5, 1
    li      t0, PayloadTimelinessCommittee__mem
    add     s7, s7, t0
    addi    s6, s6, -1
    bnez    s6, 1b
8:  li      a0, LANTERN_OK
7:  LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END process_ptc_window
.endif

/* ---------------------------------------------------------------- The epoch */

.if FORK >= FORK_ELECTRA
.set EPOCH_LISTS, 11
.set EPOCH_EXTRA, SYNC_COMMITTEE_SCRATCH + SyncCommittee__mem + POSTPONE_BYTES
.elseif FORK >= FORK_ALTAIR
.set EPOCH_LISTS, 11
.set EPOCH_EXTRA, SYNC_COMMITTEE_SCRATCH + SyncCommittee__mem
.else
.set EPOCH_LISTS, 13
.set EPOCH_EXTRA, PENDING_REFS_BYTES
.endif

/* One step: stop at a failed status or a failed check. s1-s4 hold the arguments, s5 the scratch size. */
.macro EPOCH_STEP fn
    sd      s5, 0(s3)
    mv      a0, s1
    mv      a1, s2
    mv      a2, s3
    mv      a3, s4
    call    \fn
    bnez    a0, 7f
    ld      t0, 0(s4)
    bnez    t0, 8f
.endm

/* s1 state, s2 config, s3 scratch, s4 result, s5 scratch size. Locals: L epoch. */
SPEC_FUNCTION process_epoch
    ENTER 128
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    NEED_SCRATCH_B s3, s1, EPOCH_LISTS, EPOCH_EXTRA, 9f
.if FORK >= FORK_ELECTRA
    PARTICIPATION_ROOM s1, MAX_PENDING_DEPOSITS_PER_EPOCH, 9f
.elseif FORK >= FORK_ALTAIR
    PARTICIPATION_ROOM s1, 0, 9f
.endif
.if FORK >= FORK_ELECTRA
    mv      a0, s1                          # room for the deposits of the epoch
    VALIDATOR_CAPACITY (L + 0)
    li      t0, MAX_PENDING_DEPOSITS_PER_EPOCH
    bltu    a0, t0, 9f
.endif
.if FORK >= FORK_GLOAS
    LDQ     t0, s1, BeaconState_builder_pending_withdrawals    # room for a builder withdrawal of each payment
    LDQ     t1, s1, BeaconState_builder_pending_withdrawals + 8
    LDQ     t2, s1, BeaconState_latest_execution_payload_bid
    sub     t2, t2, t0
    li      t3, BuilderPendingWithdrawal__mem
    divu    t2, t2, t3
    sub     t2, t2, t1
    li      t3, SLOTS_PER_EPOCH
    bltu    t2, t3, 9f
.endif
.if FORK == FORK_PHASE0
    mv      a0, s1                          # room for the current epoch's attestations in the previous list
    CHECK_RECORD_ROOM
    bnez    a0, 9f
.endif
    mv      a0, s1                          # and for a historical batch root or summary when one is due
    addi    a1, sp, L
    call    lantern_get_current_epoch
    ld      t0, L(sp)
    addi    t0, t0, 1
    li      t1, (SLOTS_PER_HISTORICAL_ROOT / SLOTS_PER_EPOCH - 1)
    and     t0, t0, t1
    bnez    t0, 1f
.if FORK >= FORK_CAPELLA
    LDQ     t0, s1, BeaconState_historical_summaries
    LDQ     t1, s1, BeaconState_historical_summaries + 8
.if FORK >= FORK_ELECTRA
    LDQ     t2, s1, BeaconState_pending_deposits
.else
    ld      t2, 0(s1)                       # the last part ends at the end of the value
.endif
    sub     t2, t2, t0
    addi    t3, t1, 1
    slli    t3, t3, 6
.else
    LDQ     t0, s1, BeaconState_historical_roots
    LDQ     t1, s1, BeaconState_historical_roots + 8
    LDQ     t2, s1, BeaconState_eth1_data_votes
    sub     t2, t2, t0
    addi    t3, t1, 1
    slli    t3, t3, 5
.endif
    bltu    t2, t3, 9f
1:  ld      s5, 0(s3)
    EPOCH_STEP lantern_process_justification_and_finalization
.if FORK >= FORK_ALTAIR
    EPOCH_STEP lantern_process_inactivity_updates
.endif
    EPOCH_STEP lantern_process_rewards_and_penalties
    EPOCH_STEP lantern_process_registry_updates
    EPOCH_STEP lantern_process_slashings
    EPOCH_STEP lantern_process_eth1_data_reset
.if FORK >= FORK_ELECTRA
    EPOCH_STEP lantern_process_pending_deposits
    EPOCH_STEP lantern_process_pending_consolidations
.endif
.if FORK >= FORK_GLOAS
    EPOCH_STEP lantern_process_builder_pending_payments
.endif
    EPOCH_STEP lantern_process_effective_balance_updates
    EPOCH_STEP lantern_process_slashings_reset
    EPOCH_STEP lantern_process_randao_mixes_reset
.if FORK >= FORK_CAPELLA
    EPOCH_STEP lantern_process_historical_summaries_update
.else
    EPOCH_STEP lantern_process_historical_roots_update
.endif
.if FORK >= FORK_ALTAIR
    EPOCH_STEP lantern_process_participation_flag_updates
    EPOCH_STEP lantern_process_sync_committee_updates
.else
    EPOCH_STEP lantern_process_participation_record_updates
.endif
.if FORK >= FORK_FULU
    EPOCH_STEP lantern_process_proposer_lookahead
.endif
.if FORK >= FORK_GLOAS
    EPOCH_STEP lantern_process_ptc_window
.endif
8:  li      a0, LANTERN_OK
7:  LEAVE 128
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 128
SPEC_END process_epoch

.if FORK >= FORK_ELECTRA
.if PendingConsolidation__mem != 16
.error "lantern_process_pending_consolidations shifts by 4 for PendingConsolidation"
.endif
.endif

.if FORK >= FORK_CAPELLA
.if HistoricalSummary__mem != 64
.error "lantern_process_historical_summaries_update shifts by 6 for HistoricalSummary"
.endif
.endif
