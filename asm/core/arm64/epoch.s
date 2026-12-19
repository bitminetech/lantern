/*
 * Epoch processing, ARM64. Requirements: docs/reference/epoch-processing.md.
 * v1: each function follows its spec steps and calls the spec functions it
 * names. A call whose result the loop cannot change is made once, before the loop.
 */

/* ---------------------------------------------------------------- Justification and finalization */

.if FORK >= FORK_ALTAIR
/*
 * A candidate of ARCHITECTURE.md section 9: get_unslashed_participating_indices,
 * get_total_active_balance and get_total_balance inlined in one pass over the validators.
 * x19 state, x20 config, x21 scratch, x22 result. Locals: L current epoch, L+8 previous
 * epoch, L+16 total active balance, L+24 previous target balance, L+32 current target balance.
 */
SPEC_FUNCTION process_justification_and_finalization
    ENTER 48
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    NEED_SCRATCH x21, x19, 3, 9f
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    ldr     x9, [sp, #L]
    cmp     x9, #(GENESIS_EPOCH + 1)
    b.ls    8f
    mov     x0, x19
    add     x1, sp, #(L + 8)
    bl      lantern_get_previous_epoch
    PART    x0, x1, x19, BeaconState_validators
    PART    x2, x9, x19, BeaconState_previous_epoch_participation
    PART    x3, x9, x19, BeaconState_current_epoch_participation
    ldp     x8, x7, [sp, #L]                /* current, previous */
    mov     x4, #0                          /* total active balance */
    mov     x5, #0                          /* previous target balance */
    mov     x6, #0                          /* current target balance */
    cbz     x1, 2f
1:  ldr     x9, [x0, #Validator_activation_epoch]
    ldr     x10, [x0, #Validator_exit_epoch]
    ldr     x11, [x0, #Validator_effective_balance]
    ldrb    w12, [x0, #Validator_slashed]
    ldrb    w13, [x2], #1                   /* previous_epoch_participation[index] */
    ldrb    w14, [x3], #1                   /* current_epoch_participation[index] */
    cmp     x9, x8                          /* is_active_validator(validator, current) */
    ccmp    x8, x10, #2, ls
    csel    x15, x11, xzr, lo
    add     x4, x4, x15
    ccmp    w12, #0, #0, lo                 /* and not slashed, with the target flag */
    csel    w14, w14, wzr, eq
    tst     w14, #(1 << TIMELY_TARGET_FLAG_INDEX)
    csel    x15, x11, xzr, ne
    add     x6, x6, x15
    cmp     x9, x7                          /* the same in the previous epoch */
    ccmp    x7, x10, #2, ls
    ccmp    w12, #0, #0, lo
    csel    w13, w13, wzr, eq
    tst     w13, #(1 << TIMELY_TARGET_FLAG_INDEX)
    csel    x15, x11, xzr, ne
    add     x5, x5, x15
    add     x0, x0, #Validator__mem
    subs    x1, x1, #1
    b.ne    1b
2:  MOVQ    x9, EFFECTIVE_BALANCE_INCREMENT /* get_total_balance: max(EFFECTIVE_BALANCE_INCREMENT, sum) */
    cmp     x4, x9
    csel    x4, x4, x9, hi
    cmp     x5, x9
    csel    x5, x5, x9, hi
    cmp     x6, x9
    csel    x6, x6, x9, hi
    stp     x4, x5, [sp, #(L + 16)]
    str     x6, [sp, #(L + 32)]
    mov     x0, x19
    add     x1, sp, #(L + 16)
    add     x2, sp, #(L + 24)
    add     x3, sp, #(L + 32)
    mov     x4, x22
    bl      lantern_weigh_justification_and_finalization
    LEAVE 48
8:  str     xzr, [x22]
    mov     x0, #LANTERN_OK
    LEAVE 48
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 48
SPEC_END process_justification_and_finalization
.endif

/* The four justification bits occupy one padded word. Checkpoint
 * records follow immediately, in previous, current and finalized order. */
.if BeaconState_previous_justified_checkpoint != BeaconState_justification_bits + 8 || BeaconState_current_justified_checkpoint != BeaconState_justification_bits + 48 || BeaconState_finalized_checkpoint != BeaconState_justification_bits + 88 || Checkpoint__mem != 40
.error "justification layout"
.endif
SPEC_LEAF weigh_justification_and_finalization
    /* Compare checked weights in spec order. A nonzero selection stores epoch + 1. */
    ldr     x2, [x2]
    mov     x8, x2
    adds    x8, x8, x2
    b.hs    98f
    adds    x8, x8, x2
    b.hs    98f
    ldr     x1, [x1]
    adds    x1, x1, x1
    b.hs    98f
    ldr     x5, [x0, #BeaconState_slot]
    lsr     x5, x5, #LOG2_SLOTS_PER_EPOCH
    movz    x7, #(BeaconState_justification_bits & 0xffff)
    movk    x7, #(BeaconState_justification_bits >> 16), lsl #16
    add     x7, x7, x0
    ldr     x6, [x7]
    lsl     x6, x6, #1
    and     x6, x6, #14
    movz    x2, #0
    cmp     x8, x1
    b.lo    2f
    mov     x2, x5
    cmp     x2, #0
    b.eq    1f
    sub     x2, x2, #1
1:
    mov     x8, x2
    lsl     x8, x8, #LOG2_SLOTS_PER_EPOCH
    ldr     x9, [x0, #BeaconState_slot]
    cmp     x8, x9
    b.hs    97f
    movz    x9, #SLOTS_PER_HISTORICAL_ROOT
    adds    x8, x8, x9
    b.hs    98f
    add     x2, x2, #1
    orr     x6, x6, #2
2:
    ldr     x3, [x3]
    mov     x8, x3
    adds    x8, x8, x3
    b.hs    98f
    adds    x8, x8, x3
    b.hs    98f
    cmp     x8, x1
    b.lo    3f
    mov     x2, x5
    mov     x8, x2
    lsl     x8, x8, #LOG2_SLOTS_PER_EPOCH
    ldr     x9, [x0, #BeaconState_slot]
    cmp     x8, x9
    b.hs    97f
    movz    x9, #SLOTS_PER_HISTORICAL_ROOT
    adds    x8, x8, x9
    b.hs    98f
    add     x2, x2, #1
    orr     x6, x6, #1
3:
    /* Use the original checkpoints for all four rules. Later matches win. */
    movz    x1, #0
    mov     x8, x6
    and     x8, x8, #14
    cmp     x8, #14
    b.ne    4f
    ldr     x3, [x7, #8]
    adds    x3, x3, #3
    b.hs    98f
    cmp     x3, x5
    b.ne    4f
    mov     x1, x7
    add     x1, x1, #8
4:
    mov     x8, x6
    and     x8, x8, #6
    cmp     x8, #6
    b.ne    5f
    ldr     x3, [x7, #8]
    adds    x3, x3, #2
    b.hs    98f
    cmp     x3, x5
    b.ne    5f
    mov     x1, x7
    add     x1, x1, #8
5:
    mov     x8, x6
    and     x8, x8, #7
    cmp     x8, #7
    b.ne    6f
    ldr     x3, [x7, #48]
    adds    x3, x3, #2
    b.hs    98f
    cmp     x3, x5
    b.ne    6f
    mov     x1, x7
    add     x1, x1, #48
6:
    mov     x8, x6
    and     x8, x8, #3
    cmp     x8, #3
    b.ne    7f
    ldr     x3, [x7, #48]
    adds    x3, x3, #1
    b.hs    98f
    cmp     x3, x5
    b.ne    7f
    mov     x1, x7
    add     x1, x1, #48
7:
    /* All checks passed. Commit finalized before overwriting either source. */
    cmp     x1, #0
    b.eq    8f
    ldr     x8, [x1]
    str     x8, [x7, #88]
    ldr     x8, [x1, #8]
    str     x8, [x7, #96]
    ldr     x8, [x1, #16]
    str     x8, [x7, #104]
    ldr     x8, [x1, #24]
    str     x8, [x7, #112]
    ldr     x8, [x1, #32]
    str     x8, [x7, #120]
8:
    str     x6, [x7]
    ldr     x8, [x7, #48]
    str     x8, [x7, #8]
    ldr     x8, [x7, #56]
    str     x8, [x7, #16]
    ldr     x8, [x7, #64]
    str     x8, [x7, #24]
    ldr     x8, [x7, #72]
    str     x8, [x7, #32]
    ldr     x8, [x7, #80]
    str     x8, [x7, #40]
    cmp     x2, #0
    b.eq    9f
    sub     x2, x2, #1
    str     x2, [x7, #48]
    lsl     x2, x2, #LOG2_SLOTS_PER_EPOCH
    and     x2, x2, #(SLOTS_PER_HISTORICAL_ROOT - 1)
    lsl     x2, x2, #5
    add     x2, x2, x0
    ldr     x8, [x2, #(BeaconState_block_roots + 0)]
    str     x8, [x7, #56]
    ldr     x8, [x2, #(BeaconState_block_roots + 8)]
    str     x8, [x7, #64]
    ldr     x8, [x2, #(BeaconState_block_roots + 16)]
    str     x8, [x7, #72]
    ldr     x8, [x2, #(BeaconState_block_roots + 24)]
    str     x8, [x7, #80]
9:
    movz    x8, #LANTERN_VALID
    str     x8, [x4]
    movz    x0, #LANTERN_OK
    ret
97:
    movz    x8, #LANTERN_INVALID_BLOCK_ROOT_SLOT
    str     x8, [x4]
    movz    x0, #LANTERN_OK
    ret
98:
    movz    x8, #LANTERN_INVALID_OVERFLOW
    str     x8, [x4]
    movz    x0, #LANTERN_OK
    ret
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
    movz    x10, #(BeaconState_validators & 0xffff)
    movk    x10, #((BeaconState_validators >> 16) & 0xffff), lsl #16
    add     x10, x0, x10
    ldr     x7, [x10, #8]
    add     x8, x7, x7
    add     x8, x8, x7
    lsl     x8, x8, #3
    add     x8, x8, #(3*LIST_FIXED)
    add     x8, x8, #(LANTERN_SCRATCH_FIXED >> 12), lsl #12
    ldr     x9, [x2]
    cmp     x9, x8
    b.lo    90f
    ldr     x4, [x0, #BeaconState_slot]
    lsr     x4, x4, #LOG2_SLOTS_PER_EPOCH
    cbz     x4, 80f
    movz    x11, #(BeaconState_previous_epoch_participation & 0xffff)
    movk    x11, #((BeaconState_previous_epoch_participation >> 16) & 0xffff), lsl #16
    add     x11, x0, x11
    ldr     x8, [x11, #120]
    mov     x2, #0
    cmp     x8, x4
    b.lo    1f
    mov     x1, #0
    b       2f
1:  add     x1, x1, #CONFIG_INACTIVITY_SCORE_BIAS
    add     x8, x8, #(MIN_EPOCHS_TO_INACTIVITY_PENALTY+1)
    cmp     x8, x4
    b.lo    2f
    ldr     x2, [x1, #8]
2:  ldr     x5, [x11]
    add     x5, x0, x5
    ldr     x6, [x11, #160]
    add     x6, x0, x6
    ldr     x8, [x10]
    add     x0, x0, x8
3:  cbz     x7, 80f
    ldr     x8, [x0, #Validator_activation_epoch]
    cmp     x8, x4
    b.hs    4f
    ldr     x8, [x0, #Validator_exit_epoch]
    cmp     x8, x4
    b.lo    4f
    ldrb    w8, [x0, #Validator_slashed]
    cbnz    x8, 5f
    ldrb    w8, [x5]
    and     x8, x8, #2
    cbz     x8, 5f
    ldr     x8, [x6]
    cbz     x8, 6f
    sub     x8, x8, #1
    b       6f
4:  ldrb    w8, [x0, #Validator_slashed]
    cbz     x8, 8f
    ldr     x8, [x0, #Validator_withdrawable_epoch]
    cmp     x4, x8
    b.hs    8f
5:  cbz     x1, 91f
    ldr     x8, [x6]
    ldr     x9, [x1]
    add     x8, x8, x9
    cmp     x8, x9
    b.lo    91f
    b       7f
6:  cbz     x1, 91f
7:  cmp     x8, x2
    b.hs    71f
    mov     x8, #0
    b       72f
71: sub     x8, x8, x2
72: str     x8, [x6]
8:  add     x0, x0, #Validator__mem
    add     x5, x5, #1
    add     x6, x6, #8
    sub     x7, x7, #1
    b       3b
80: str     xzr, [x3]
    mov     x0, #LANTERN_OK
    ret
90: mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
91: mov     x8, #LANTERN_INVALID_OVERFLOW
    str     x8, [x3]
    mov     x0, #LANTERN_OK
    ret
SPEC_END process_inactivity_updates
.endif

/* ---------------------------------------------------------------- Rewards and penalties */

/* n points to a u64 entry count. list starts with an accurate accessible-size word. */
LOCAL_FUNCTION lantern_zero_deltas
    FRAME   16
    ldr     x2, [x0]
    mov     x3, #VALIDATOR_REGISTRY_LIMIT
    cmp     x3, x2
    b.lo    1f
    lsl     x3, x2, #3
    add     x4, x3, #LIST_FIXED
    ldr     x5, [x1, #LIST_SIZE]
    cmp     x5, x4
    b.lo    2f
    mov     x4, #LIST_FIXED
    stp     x4, x2, [x1, #LIST_OFFSET]
    str     x3, [sp, #16]
    add     x0, sp, #16
    add     x1, x1, #LIST_FIXED
    bl      lantern_zero
    b       3f
1:  mov     x0, #LANTERN_INVALID_INDEX
    b       3f
2:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
3:  UNFRAME 16
END_FUNCTION lantern_zero_deltas

.if FORK >= FORK_ALTAIR
/*
 * x19 state, x20 flag index, x21 scratch, x22 rewards, x23 penalties, x24 validator count,
 * x25 participating list, x26 eligible list, x27 eligible cursor, x28 participating cursor.
 * Locals: L previous epoch, L+8 participating balance, L+16 total active, L+24 leak,
 * L+32 eligible end, L+40 participating end, L+48 base reward, L+56 sub scratch,
 * L+64 callee result, L+72 index, L+80 weight, L+88 scratch size, L+96 base reward per increment.
 */
SPEC_FUNCTION get_flag_index_deltas
    ENTER 112
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    NEED_SCRATCH x21, x19, 3, 9f
    LDQ     x24, x19, BeaconState_validators + 8
    lsl     x9, x24, #3                     /* each output has room for every validator */
    add     x9, x9, #LIST_FIXED
    ldr     x10, [x22, #LIST_SIZE]
    cmp     x10, x9
    b.lo    9f
    ldr     x10, [x23, #LIST_SIZE]
    cmp     x10, x9
    b.lo    9f
    ADDQ    x0, x19, BeaconState_validators + 8
    mov     x1, x22
    bl      lantern_zero_deltas
    cbnz    x0, 8f
    ADDQ    x0, x19, BeaconState_validators + 8
    mov     x1, x23
    bl      lantern_zero_deltas
    cbnz    x0, 8f
    ldr     x9, [x21]
    str     x9, [sp, #(L + 88)]             /* the scratch size on entry */
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_previous_epoch
    ldr     x9, [sp, #(L + 88)]
    SCRATCH_LIST x25, x21, x9, 0, x24
    SCRATCH_LIST x26, x21, x9, 1, x24
    str     x21, [sp, #(L + 56)]
    SCRATCH_GIVE x21, x9, 2, x24
    mov     x9, x21
    mov     x0, x19
    mov     x1, x20
    add     x2, sp, #L
    mov     x3, x9
    mov     x4, x25
    bl      lantern_get_unslashed_participating_indices
    cbnz    x0, 8f
    ldr     x9, [x20]                       /* weight = PARTICIPATION_FLAG_WEIGHTS[flag_index] */
    mov     x10, #TIMELY_TARGET_WEIGHT
    mov     x11, #TIMELY_SOURCE_WEIGHT      /* the source and head weights are equal */
    cmp     x9, #TIMELY_TARGET_FLAG_INDEX
    csel    x10, x10, x11, eq
    str     x10, [sp, #(L + 80)]
    mov     x0, x19
    mov     x1, x25
    add     x2, sp, #(L + 8)
    bl      lantern_get_total_balance
    ldr     x9, [sp, #(L + 88)]
    SCRATCH_GIVE x21, x9, 2, x24
    mov     x0, x19
    ldr     x1, [sp, #(L + 56)]
    add     x2, sp, #(L + 16)
    bl      lantern_get_total_active_balance
    cbnz    x0, 8f
    mov     x0, x19
    mov     x1, x26
    bl      lantern_get_eligible_validator_indices
    cbnz    x0, 8f
    mov     x0, x19
    add     x1, sp, #(L + 24)
    bl      lantern_is_in_inactivity_leak
    ldr     x9, [sp, #(L + 88)]
    SCRATCH_GIVE x21, x9, 2, x24
    mov     x0, x19                         /* get_base_reward's factor, once for every index */
    ldr     x1, [sp, #(L + 56)]
    add     x2, sp, #(L + 96)
    bl      lantern_get_base_reward_per_increment
    cbnz    x0, 8f
    add     x27, x26, #LIST_FIXED
    ldr     x9, [x26, #LIST_COUNT]
    add     x9, x27, x9, lsl #3
    str     x9, [sp, #(L + 32)]
    add     x28, x25, #LIST_FIXED
    ldr     x9, [x25, #LIST_COUNT]
    add     x9, x28, x9, lsl #3
    str     x9, [sp, #(L + 40)]
1:  ldr     x9, [sp, #(L + 32)]
    cmp     x27, x9
    b.hs    7f
    ldr     x11, [x27], #8
    str     x11, [sp, #(L + 72)]
    PART    x9, x10, x19, BeaconState_validators
    add     x9, x9, x11, lsl #7             /* base_reward = get_base_reward(state, index): */
    ldr     x9, [x9, #Validator_effective_balance]
    MOVQ    x10, EFFECTIVE_BALANCE_INCREMENT
    udiv    x9, x9, x10                     /* increments * base_reward_per_increment */
    ldr     x10, [sp, #(L + 96)]
    mul     x9, x9, x10
    str     x9, [sp, #(L + 48)]
    ldr     x13, [sp, #(L + 40)]
    IN_SORTED x11, x28, x13
    b.ne    2f
    ldr     x9, [sp, #(L + 24)]             /* participating: a reward unless leaking */
    cbnz    x9, 1b
    ldr     x9, [sp, #(L + 48)]
    ldr     x10, [sp, #(L + 80)]
    mul     x9, x9, x10
    ldr     x10, [sp, #(L + 8)]
    MOVQ    x12, EFFECTIVE_BALANCE_INCREMENT
    udiv    x10, x10, x12                   /* unslashed_participating_increments */
    mul     x9, x9, x10
    ldr     x10, [sp, #(L + 16)]
    udiv    x10, x10, x12                   /* active_increments */
    mov     x12, #WEIGHT_DENOMINATOR
    mul     x10, x10, x12
    udiv    x9, x9, x10
    add     x10, x22, #LIST_FIXED
    add     x10, x10, x11, lsl #3
    ldr     x12, [x10]
    add     x12, x12, x9
    str     x12, [x10]
    b       1b
2:  ldr     x9, [x20]                       /* not participating: a penalty unless the flag is head */
    cmp     x9, #TIMELY_HEAD_FLAG_INDEX
    b.eq    1b
    ldr     x9, [sp, #(L + 48)]
    ldr     x10, [sp, #(L + 80)]
    mul     x9, x9, x10
    lsr     x9, x9, #6                      /* // WEIGHT_DENOMINATOR, which is 64 */
    add     x10, x23, #LIST_FIXED
    add     x10, x10, x11, lsl #3
    ldr     x12, [x10]
    add     x12, x12, x9
    str     x12, [x10]
    b       1b
7:  mov     x0, #LANTERN_OK
8:  LEAVE 112
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 112
SPEC_END get_flag_index_deltas
.endif

.if TIMELY_SOURCE_WEIGHT != TIMELY_HEAD_WEIGHT
.error "lantern_get_flag_index_deltas takes one weight for the source and head flags"
.endif

.if WEIGHT_DENOMINATOR != 64
.error "lantern_get_flag_index_deltas divides by WEIGHT_DENOMINATOR with a shift by 6"
.endif

.if FORK >= FORK_ALTAIR
/*
 * x19 state, x20 config, x21 scratch, x22 rewards, x23 penalties, x24 validator count,
 * x25 participating list, x26 eligible list, x27 eligible cursor, x28 participating cursor.
 * Locals: L previous epoch, L+8 flag index, L+16 callee result, L+24 eligible end, L+32 participating end.
 */
SPEC_FUNCTION get_inactivity_penalty_deltas
    ENTER 64
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    NEED_SCRATCH x21, x19, 3, 9f
    LDQ     x24, x19, BeaconState_validators + 8
    lsl     x9, x24, #3
    add     x9, x9, #LIST_FIXED
    ldr     x10, [x22, #LIST_SIZE]
    cmp     x10, x9
    b.lo    9f
    ldr     x10, [x23, #LIST_SIZE]
    cmp     x10, x9
    b.lo    9f
    ADDQ    x0, x19, BeaconState_validators + 8
    mov     x1, x22
    bl      lantern_zero_deltas
    cbnz    x0, 8f
    ADDQ    x0, x19, BeaconState_validators + 8
    mov     x1, x23
    bl      lantern_zero_deltas
    cbnz    x0, 8f
    ldr     x9, [x21]
    str     x9, [sp, #(L + 40)]             /* the scratch size on entry */
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_previous_epoch
    ldr     x9, [sp, #(L + 40)]
    SCRATCH_LIST x25, x21, x9, 0, x24
    SCRATCH_LIST x26, x21, x9, 1, x24
    SCRATCH_GIVE x21, x9, 2, x24
    mov     x3, x21
    mov     x9, #TIMELY_TARGET_FLAG_INDEX
    str     x9, [sp, #(L + 8)]
    mov     x0, x19
    add     x1, sp, #(L + 8)
    add     x2, sp, #L
    mov     x4, x25
    bl      lantern_get_unslashed_participating_indices
    cbnz    x0, 8f
    mov     x0, x19
    mov     x1, x26
    bl      lantern_get_eligible_validator_indices
    cbnz    x0, 8f
    add     x27, x26, #LIST_FIXED
    ldr     x9, [x26, #LIST_COUNT]
    add     x9, x27, x9, lsl #3
    str     x9, [sp, #(L + 24)]
    add     x28, x25, #LIST_FIXED
    ldr     x9, [x25, #LIST_COUNT]
    add     x9, x28, x9, lsl #3
    str     x9, [sp, #(L + 32)]
1:  ldr     x9, [sp, #(L + 24)]
    cmp     x27, x9
    b.hs    7f
    ldr     x11, [x27], #8
    ldr     x13, [sp, #(L + 32)]
    IN_SORTED x11, x28, x13
    b.eq    1b
    PART    x9, x10, x19, BeaconState_validators
    add     x9, x9, x11, lsl #7
    ldr     x9, [x9, #Validator_effective_balance]
    PART    x10, x12, x19, BeaconState_inactivity_scores
    ldr     x10, [x10, x11, lsl #3]
    mul     x9, x9, x10                     /* penalty_numerator */
    ldr     x10, [x20, #CONFIG_INACTIVITY_SCORE_BIAS]
    MOVQ    x12, FORK_INACTIVITY_PENALTY_QUOTIENT
    mul     x10, x10, x12                   /* penalty_denominator */
    udiv    x9, x9, x10
    add     x10, x23, #LIST_FIXED
    add     x10, x10, x11, lsl #3
    ldr     x12, [x10]
    add     x12, x12, x9
    str     x12, [x10]
    b       1b
7:  mov     x0, #LANTERN_OK
8:  LEAVE 64
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
SPEC_END get_inactivity_penalty_deltas
.endif

.if FORK >= FORK_ALTAIR
/*
 * A candidate of ARCHITECTURE.md section 9: get_flag_index_deltas and
 * get_inactivity_penalty_deltas inlined in two passes over the validators, with no lists.
 * Pass 1 sums the total active balance and each flag's unslashed participating balance;
 * pass 2 changes each eligible validator's balance by its deltas, in the spec's order.
 * x19 state, x20 config, x21 scratch, x22 result, x23 EFFECTIVE_BALANCE_INCREMENT,
 * x24-x26 weight * unslashed_participating_increments of the source, target and head
 * flags, x27 the inactivity penalty denominator, x28 leak. Locals: L current epoch,
 * L+8 previous epoch, L+16 total active balance, L+24 its square root, L+32 leak.
 */
SPEC_FUNCTION process_rewards_and_penalties
    ENTER 48
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    NEED_SCRATCH x21, x19, 11, 9f
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    ldr     x9, [sp, #L]
    cmp     x9, #GENESIS_EPOCH
    b.eq    8f
    mov     x0, x19
    add     x1, sp, #(L + 8)
    bl      lantern_get_previous_epoch
    MOVQ    x23, EFFECTIVE_BALANCE_INCREMENT
    ldp     x8, x7, [sp, #L]                /* current, previous */
    PART    x0, x1, x19, BeaconState_validators
    PART    x2, x9, x19, BeaconState_previous_epoch_participation
    mov     x3, #0                          /* total active balance */
    mov     x4, #0                          /* the source, target and head balances */
    mov     x5, #0
    mov     x6, #0
    cbz     x1, 2f
1:  ldr     x9, [x0, #Validator_activation_epoch]
    ldr     x10, [x0, #Validator_exit_epoch]
    ldr     x11, [x0, #Validator_effective_balance]
    ldrb    w12, [x0, #Validator_slashed]
    ldrb    w13, [x2], #1                   /* previous_epoch_participation[index] */
    cmp     x9, x8                          /* is_active_validator(validator, current) */
    ccmp    x8, x10, #2, ls
    csel    x14, x11, xzr, lo
    add     x3, x3, x14
    cmp     x9, x7                          /* active in previous and not slashed: its flags count */
    ccmp    x7, x10, #2, ls
    ccmp    w12, #0, #0, lo
    csel    w13, w13, wzr, eq
    tst     w13, #(1 << TIMELY_SOURCE_FLAG_INDEX)
    csel    x14, x11, xzr, ne
    add     x4, x4, x14
    tst     w13, #(1 << TIMELY_TARGET_FLAG_INDEX)
    csel    x14, x11, xzr, ne
    add     x5, x5, x14
    tst     w13, #(1 << TIMELY_HEAD_FLAG_INDEX)
    csel    x14, x11, xzr, ne
    add     x6, x6, x14
    add     x0, x0, #Validator__mem
    subs    x1, x1, #1
    b.ne    1b
2:  cmp     x3, x23                         /* get_total_balance: max(EFFECTIVE_BALANCE_INCREMENT, sum) */
    csel    x3, x3, x23, hi
    cmp     x4, x23
    csel    x4, x4, x23, hi
    cmp     x5, x23
    csel    x5, x5, x23, hi
    cmp     x6, x23
    csel    x6, x6, x23, hi
    str     x3, [sp, #(L + 16)]
    udiv    x9, x4, x23                     /* weight * unslashed_participating_increments */
    mov     x10, #TIMELY_SOURCE_WEIGHT
    mul     x24, x9, x10
    udiv    x9, x5, x23
    mov     x10, #TIMELY_TARGET_WEIGHT
    mul     x25, x9, x10
    udiv    x9, x6, x23
    mov     x10, #TIMELY_HEAD_WEIGHT
    mul     x26, x9, x10
    ldr     x9, [x20, #CONFIG_INACTIVITY_SCORE_BIAS]
    MOVQ    x10, FORK_INACTIVITY_PENALTY_QUOTIENT
    mul     x27, x9, x10                    /* penalty_denominator */
    mov     x0, x19
    add     x1, sp, #(L + 32)
    bl      lantern_is_in_inactivity_leak
    ldr     x28, [sp, #(L + 32)]
    add     x0, sp, #(L + 16)               /* get_base_reward_per_increment */
    add     x1, sp, #(L + 24)
    bl      lantern_integer_squareroot
    ldr     x9, [sp, #(L + 24)]
    MOVQ    x7, EFFECTIVE_BALANCE_INCREMENT * BASE_REWARD_FACTOR
    udiv    x7, x7, x9
    ldr     x9, [sp, #(L + 16)]             /* active_increments * WEIGHT_DENOMINATOR */
    udiv    x8, x9, x23
    mov     x9, #WEIGHT_DENOMINATOR
    mul     x8, x8, x9
    ldr     x5, [sp, #(L + 8)]              /* previous epoch, and it + 1 */
    add     x6, x5, #1
    PART    x0, x1, x19, BeaconState_validators
    PART    x2, x9, x19, BeaconState_previous_epoch_participation
    PART    x3, x9, x19, BeaconState_balances
    PART    x4, x9, x19, BeaconState_inactivity_scores
    cbz     x1, 8f
3:  ldr     x9, [x0, #Validator_activation_epoch]
    ldr     x10, [x0, #Validator_exit_epoch]
    ldrb    w11, [x2], #1                   /* previous_epoch_participation[index] */
    ldrb    w12, [x0, #Validator_slashed]
    cmp     x9, x5                          /* is_active_validator(validator, previous) */
    ccmp    x5, x10, #2, ls
    b.lo    4f
    cbz     w12, 7f                         /* get_eligible_validator_indices: or slashed and */
    ldr     x10, [x0, #Validator_withdrawable_epoch]
    cmp     x6, x10                         /* previous_epoch + 1 < withdrawable_epoch */
    b.hs    7f
4:  cmp     w12, #0                         /* slashed (each one not active in previous is): */
    csel    w11, w11, wzr, eq               /* in no unslashed participating set */
    ldr     x13, [x0, #Validator_effective_balance]
    udiv    x14, x13, x23                   /* base_reward = get_base_reward(state, index) */
    mul     x14, x14, x7
    ldr     x15, [x3]                       /* balances[index] */
    tbz     w11, #TIMELY_SOURCE_FLAG_INDEX, 10f
    cbnz    x28, 11f                        /* participating: a reward unless leaking */
    mul     x9, x14, x24
    udiv    x9, x9, x8
    add     x15, x15, x9
    b       11f
10: mov     x9, #TIMELY_SOURCE_WEIGHT       /* not participating: decrease_balance by the penalty */
    mul     x9, x14, x9
    lsr     x9, x9, #6                      /* // WEIGHT_DENOMINATOR, which is 64 */
    subs    x10, x15, x9
    csel    x15, x10, xzr, hi
11: tbz     w11, #TIMELY_TARGET_FLAG_INDEX, 12f
    cbnz    x28, 13f
    mul     x9, x14, x25
    udiv    x9, x9, x8
    add     x15, x15, x9
    b       13f
12: mov     x9, #TIMELY_TARGET_WEIGHT
    mul     x9, x14, x9
    lsr     x9, x9, #6
    subs    x10, x15, x9
    csel    x15, x10, xzr, hi
13: tbz     w11, #TIMELY_HEAD_FLAG_INDEX, 14f   /* no head penalty */
    cbnz    x28, 14f
    mul     x9, x14, x26
    udiv    x9, x9, x8
    add     x15, x15, x9
14: tbnz    w11, #TIMELY_TARGET_FLAG_INDEX, 15f /* get_inactivity_penalty_deltas */
    ldr     x9, [x4]
    mul     x9, x13, x9                     /* penalty_numerator */
    udiv    x9, x9, x27
    subs    x10, x15, x9
    csel    x15, x10, xzr, hi
15: str     x15, [x3]
7:  add     x0, x0, #Validator__mem
    add     x3, x3, #8
    add     x4, x4, #8
    subs    x1, x1, #1
    b.ne    3b
8:  str     xzr, [x22]
    mov     x0, #LANTERN_OK
    LEAVE 48
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 48
SPEC_END process_rewards_and_penalties
.endif

/* ---------------------------------------------------------------- Registry */

.if FORK >= FORK_ELECTRA
/*
 * x19 state, x20 config, x21 scratch, x22 result, x23 validator, x24 index,
 * x25 validator count. Locals: L current epoch, L+8 activation epoch, L+16 predicate, L+24 index.
 */
SPEC_FUNCTION process_registry_updates
    ENTER 32
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    NEED_SCRATCH x21, x19, 1, 9f
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    add     x0, sp, #L
    add     x1, sp, #(L + 8)
    bl      lantern_compute_activation_exit_epoch
    LDQ     x25, x19, BeaconState_validators + 8
    mov     x24, #0
1:  cmp     x24, x25
    b.hs    8f
    PART    x23, x9, x19, BeaconState_validators
    add     x23, x23, x24, lsl #7
    mov     x0, x23
    add     x1, sp, #(L + 16)
    bl      lantern_is_eligible_for_activation_queue
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 2f
    ldr     x9, [sp, #L]                    /* activation_eligibility_epoch = current_epoch + 1 */
    add     x9, x9, #1
    str     x9, [x23, #Validator_activation_eligibility_epoch]
    b       4f
2:  mov     x0, x23
    add     x1, sp, #L
    add     x2, sp, #(L + 16)
    bl      lantern_is_active_validator
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 3f
    ldr     x9, [x23, #Validator_effective_balance]
    ldr     x10, [x20, #CONFIG_EJECTION_BALANCE]
    cmp     x9, x10
    b.hi    3f
    str     x24, [sp, #(L + 24)]            /* initiate_validator_exit(state, index) */
    mov     x0, x19
    add     x1, sp, #(L + 24)
    mov     x2, x20
    mov     x3, x21
    mov     x4, x22
    bl      lantern_initiate_validator_exit
    cbnz    x0, 7f
    ldr     x9, [x22]
    cbnz    x9, 7f
    b       4f
3:  mov     x0, x19
    mov     x1, x23
    add     x2, sp, #(L + 16)
    bl      lantern_is_eligible_for_activation
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 4f
    ldr     x9, [sp, #(L + 8)]
    str     x9, [x23, #Validator_activation_epoch]
4:  add     x24, x24, #1
    b       1b
8:  str     xzr, [x22]
    mov     x0, #LANTERN_OK
7:  LEAVE 32
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 32
SPEC_END process_registry_updates

/* x19 state, x20 index, x21 config, x22 scratch, x23 validator, x24 result. Locals: L exit queue epoch. */
SPEC_FUNCTION initiate_validator_exit
    ENTER 16
    mov     x19, x0
    ldr     x20, [x1]
    mov     x21, x2
    mov     x22, x3
    mov     x24, x4
    NEED_SCRATCH x22, x19, 1, 9f
    str     xzr, [x24]
    PART    x23, x9, x19, BeaconState_validators
    add     x23, x23, x20, lsl #7
    ldr     x9, [x23, #Validator_exit_epoch]
    cmn     x9, #1
    b.ne    8f                              /* already exiting */
    mov     x0, x19
    add     x1, x23, #Validator_effective_balance
    mov     x2, x21
    mov     x3, x22
    add     x4, sp, #L
    mov     x5, x24
    bl      lantern_compute_exit_epoch_and_update_churn
    cbnz    x0, 7f
    ldr     x9, [x24]
    cbnz    x9, 8f
    ldr     x9, [sp, #L]
    str     x9, [x23, #Validator_exit_epoch]
    ldr     x10, [x21, #CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY]
    adds    x9, x9, x10                     /* exit_epoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY */
    b.cs    6f
    str     x9, [x23, #Validator_withdrawable_epoch]
8:  mov     x0, #LANTERN_OK
7:  LEAVE 16
6:  mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [x24]
    mov     x0, #LANTERN_OK
    LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END initiate_validator_exit
.else
/*
 * Before electra. x19 state, x20 config, x21 scratch, x22 result, x23 validator, x24 index,
 * x25 validator count, x26 activations left, x27 the queue's next validator, x28 its key.
 * Locals: L current epoch, L+8 activation epoch, L+16 predicate, L+24 index, L+32 churn limit.
 */
SPEC_FUNCTION process_registry_updates
    ENTER 48
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    str     xzr, [x22]
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    add     x0, sp, #L
    add     x1, sp, #(L + 8)
    bl      lantern_compute_activation_exit_epoch
    LDQ     x25, x19, BeaconState_validators + 8
    mov     x24, #0
1:  cmp     x24, x25                        /* for index, validator in enumerate(state.validators) */
    b.hs    4f
    PART    x23, x9, x19, BeaconState_validators
    add     x23, x23, x24, lsl #7
    mov     x0, x23
    add     x1, sp, #(L + 16)
    bl      lantern_is_eligible_for_activation_queue
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 2f
    ldr     x9, [sp, #L]                    /* activation_eligibility_epoch = current_epoch + 1 */
    add     x9, x9, #1
    str     x9, [x23, #Validator_activation_eligibility_epoch]
2:  mov     x0, x23
    add     x1, sp, #L
    add     x2, sp, #(L + 16)
    bl      lantern_is_active_validator
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 3f
    ldr     x9, [x23, #Validator_effective_balance]
    ldr     x10, [x20, #CONFIG_EJECTION_BALANCE]
    cmp     x9, x10
    b.hi    3f
    str     x24, [sp, #(L + 24)]            /* initiate_validator_exit(state, index) */
    mov     x0, x19
    add     x1, sp, #(L + 24)
    mov     x2, x20
    mov     x3, x21
    mov     x4, x22
    bl      lantern_initiate_validator_exit
    cbnz    x0, 7f
    ldr     x9, [x22]
    cbnz    x9, 7f
3:  add     x24, x24, #1
    b       1b
4:  mov     x0, x19                         /* the churn limit */
    mov     x1, x20
    add     x2, sp, #(L + 32)
.if FORK == FORK_DENEB
    bl      lantern_get_validator_activation_churn_limit
.else
    bl      lantern_get_validator_churn_limit
.endif
    ldr     x26, [sp, #(L + 32)]
5:  cbz     x26, 8f                         /* the queue, by (activation_eligibility_epoch, index): */
    mov     x27, #-1                        /* take its first validator, which activation then leaves out */
    mov     x28, #-1
    mov     x24, #0
51: cmp     x24, x25
    b.hs    54f
    PART    x23, x9, x19, BeaconState_validators
    add     x23, x23, x24, lsl #7
    mov     x0, x19
    mov     x1, x23
    add     x2, sp, #(L + 16)
    bl      lantern_is_eligible_for_activation
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 53f
    ldr     x9, [x23, #Validator_activation_eligibility_epoch]
    cmp     x9, x28                         /* the lowest epoch; in index order, the first wins a tie */
    b.hs    53f
    mov     x28, x9
    mov     x27, x24
53: add     x24, x24, #1
    b       51b
54: cmn     x27, #1
    b.eq    8f                              /* the queue is empty */
    PART    x23, x9, x19, BeaconState_validators
    add     x23, x23, x27, lsl #7
    ldr     x9, [sp, #(L + 8)]              /* activation_epoch = compute_activation_exit_epoch(get_current_epoch(state)) */
    str     x9, [x23, #Validator_activation_epoch]
    sub     x26, x26, #1
    b       5b
8:  str     xzr, [x22]
    mov     x0, #LANTERN_OK
7:  LEAVE 48
SPEC_END process_registry_updates

/* Before electra. Locals: none. Uses x0-x6, x9-x12. A leaf. */
SPEC_LEAF get_validator_churn_limit
    LDQ     x3, x0, BeaconState_slot
    lsr     x3, x3, #LOG2_SLOTS_PER_EPOCH   /* the current epoch */
    PART    x4, x5, x0, BeaconState_validators
    mov     x6, #0                          /* len(get_active_validator_indices(state, get_current_epoch(state))) */
1:  cbz     x5, 2f
    ldr     x9, [x4, #Validator_activation_epoch]
    ldr     x10, [x4, #Validator_exit_epoch]
    cmp     x9, x3
    ccmp    x3, x10, #2, ls
    cinc    x6, x6, lo
    add     x4, x4, #Validator__mem
    sub     x5, x5, #1
    b       1b
2:  ldr     x9, [x1, #CONFIG_CHURN_LIMIT_QUOTIENT]
    udiv    x6, x6, x9
    ldr     x9, [x1, #CONFIG_MIN_PER_EPOCH_CHURN_LIMIT]
    cmp     x6, x9
    csel    x6, x6, x9, hi                  /* max(MIN_PER_EPOCH_CHURN_LIMIT, ...) */
    str     x6, [x2]
    RETURN_OK
SPEC_END get_validator_churn_limit

.if FORK == FORK_DENEB
/* Locals: sp+16 config, sp+24 out, sp+32 churn limit. */
SPEC_FUNCTION get_validator_activation_churn_limit
    FRAME 32
    stp     x1, x2, [sp, #16]
    add     x2, sp, #32
    bl      lantern_get_validator_churn_limit
    ldp     x1, x2, [sp, #16]
    ldr     x9, [sp, #32]
    ldr     x10, [x1, #CONFIG_MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT]
    cmp     x9, x10
    csel    x9, x9, x10, lo                 /* min(MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT, get_validator_churn_limit(state)) */
    str     x9, [x2]
    mov     x0, #LANTERN_OK
    UNFRAME 32
SPEC_END get_validator_activation_churn_limit
.endif

/*
 * Before electra. x19 state, x20 index, x21 config, x23 validator, x24 result.
 * Locals: L current epoch, L+8 exit queue epoch, L+16 churn limit.
 */
SPEC_FUNCTION initiate_validator_exit
    ENTER 32
    mov     x19, x0
    ldr     x20, [x1]
    mov     x21, x2
    mov     x24, x4
    str     xzr, [x24]
    PART    x23, x9, x19, BeaconState_validators
    add     x23, x23, x20, lsl #7
    ldr     x9, [x23, #Validator_exit_epoch]
    cmn     x9, #1
    b.ne    8f                              /* already exiting */
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    add     x0, sp, #L
    add     x1, sp, #(L + 8)
    bl      lantern_compute_activation_exit_epoch
    cbnz    x0, 6f
    ldr     x9, [sp, #(L + 8)]              /* exit_queue_epoch = max(exit_epochs + [compute_activation_exit_epoch(...)]) */
    PART    x10, x11, x19, BeaconState_validators
1:  cbz     x11, 2f
    ldr     x12, [x10, #Validator_exit_epoch]
    cmn     x12, #1
    b.eq    11f
    cmp     x12, x9
    csel    x9, x12, x9, hi
11: add     x10, x10, #Validator__mem
    sub     x11, x11, #1
    b       1b
2:  PART    x10, x11, x19, BeaconState_validators
    mov     x12, #0                         /* exit_queue_churn = len([v for v in validators if v.exit_epoch == exit_queue_epoch]) */
3:  cbz     x11, 4f
    ldr     x13, [x10, #Validator_exit_epoch]
    cmp     x13, x9
    cinc    x12, x12, eq
    add     x10, x10, #Validator__mem
    sub     x11, x11, #1
    b       3b
4:  str     x9, [sp, #(L + 8)]
    str     x12, [sp, #L]
    mov     x0, x19
    mov     x1, x21
    add     x2, sp, #(L + 16)
    bl      lantern_get_validator_churn_limit
    ldr     x9, [sp, #(L + 8)]
    ldr     x12, [sp, #L]
    ldr     x13, [sp, #(L + 16)]
    cmp     x12, x13                        /* if exit_queue_churn >= get_validator_churn_limit(state): exit_queue_epoch += 1 */
    b.lo    5f
    adds    x9, x9, #1
    b.cs    6f
5:  str     x9, [x23, #Validator_exit_epoch]
    ldr     x10, [x21, #CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY]
    adds    x9, x9, x10                     /* exit_epoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY */
    b.cs    6f
    str     x9, [x23, #Validator_withdrawable_epoch]
8:  mov     x0, #LANTERN_OK
    LEAVE 32
6:  mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [x24]
    mov     x0, #LANTERN_OK
    LEAVE 32
SPEC_END initiate_validator_exit
.endif

.if FORK >= FORK_ELECTRA
/* Store the queue and epoch only after every checked operation succeeds.
 * The limit helper validates scratch before producing the per-epoch rate.
 * A zero rate is an error only when the amount needs a later epoch.
 */
SPEC_FUNCTION compute_exit_epoch_and_update_churn
    FRAME 48
    stp     x0, x1, [sp, #16]
    stp     x4, x5, [sp, #32]
    mov     x1, x2
    mov     x2, x3
    add     x3, sp, #48
.if FORK >= FORK_GLOAS
    bl      lantern_get_exit_churn_limit
.else
    bl      lantern_get_activation_exit_churn_limit
.endif
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    9f
    ldp     x4, x5, [sp, #32]
    cbnz    x0, 6f
    ldp     x0, x1, [sp, #16]
    ldr     x1, [x1]
    ldr     x2, [sp, #48]
    ldr     x3, [x0, #BeaconState_slot]
    lsr     x3, x3, #LOG2_SLOTS_PER_EPOCH
    add     x3, x3, #(1 + MAX_SEED_LOOKAHEAD)
    movz    x9, #(BeaconState_exit_balance_to_consume & 65535)
    movk    x9, #(BeaconState_exit_balance_to_consume >> 16), lsl #16
    add     x9, x0, x9
    ldp     x6, x7, [x9]
    cmp     x7, x3
    csel    x3, x7, x3, hs
    csel    x6, x2, x6, lo
    cmp     x1, x6
    b.ls    3f
    cbz     x2, 6f
    sub     x10, x1, x6
    sub     x10, x10, #1
    udiv    x10, x10, x2
    add     x10, x10, #1
    adds    x3, x3, x10
    b.cs    6f
    mul     x11, x10, x2
    umulh   x12, x10, x2
    cbnz    x12, 6f
    adds    x6, x6, x11
    b.cs    6f
3:  sub     x6, x6, x1
    stp     x6, x3, [x9]
    str     x3, [x4]
    str     xzr, [x5]
    b       8f
6:  mov     x10, #LANTERN_INVALID_OVERFLOW
    str     x10, [x5]
8:  mov     x0, #LANTERN_OK
9:  UNFRAME 48
SPEC_END compute_exit_epoch_and_update_churn
.endif

.if FORK >= FORK_ELECTRA
SPEC_FUNCTION get_balance_churn_limit
    FRAME 32
    stp     x1, x3, [sp, #16]               /* config, out */
    mov     x1, x2
    add     x2, sp, #32
    bl      lantern_get_total_active_balance
    cbnz    x0, 1f
    ldp     x1, x3, [sp, #16]
    ldr     x9, [sp, #32]
    ldr     x10, [x1, #CONFIG_CHURN_LIMIT_QUOTIENT]
    udiv    x9, x9, x10
    ldr     x10, [x1, #CONFIG_MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA]
    cmp     x9, x10
    csel    x9, x9, x10, hi                 /* churn = max(MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA, total // quotient) */
    MOVQ    x10, EFFECTIVE_BALANCE_INCREMENT
    udiv    x11, x9, x10
    mul     x9, x11, x10                    /* churn - churn % EFFECTIVE_BALANCE_INCREMENT */
    str     x9, [x3]
    mov     x0, #LANTERN_OK
1:  UNFRAME 32
SPEC_END get_balance_churn_limit
.endif

.if FORK >= FORK_ELECTRA
SPEC_FUNCTION get_activation_exit_churn_limit
    FRAME 32
    stp     x0, x1, [sp, #16]
    str     x3, [sp, #32]
    add     x3, sp, #40
    bl      lantern_get_balance_churn_limit
    cbnz    x0, 1f
    ldp     x0, x1, [sp, #16]
    ldr     x9, [sp, #40]
    ldr     x10, [x1, #CONFIG_MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT]
    cmp     x9, x10
    csel    x9, x9, x10, lo
    ldr     x3, [sp, #32]
    str     x9, [x3]
    mov     x0, #LANTERN_OK
1:  UNFRAME 32
SPEC_END get_activation_exit_churn_limit
.endif

.if FORK >= FORK_GLOAS
/* (state, config, scratch, out). */
SPEC_FUNCTION get_exit_churn_limit
    FRAME 32
    stp     x1, x3, [sp, #16]               /* config, out */
    mov     x1, x2
    add     x2, sp, #32
    bl      lantern_get_total_active_balance
    cbnz    x0, 1f
    ldp     x1, x3, [sp, #16]
    ldr     x9, [sp, #32]
    ldr     x10, [x1, #CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS]
    udiv    x9, x9, x10
    ldr     x10, [x1, #CONFIG_MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA]
    cmp     x9, x10
    csel    x9, x9, x10, hi                 /* churn = max(MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA, total // CHURN_LIMIT_QUOTIENT_GLOAS) */
    MOVQ    x10, EFFECTIVE_BALANCE_INCREMENT
    udiv    x11, x9, x10
    mul     x9, x11, x10                    /* churn - churn % EFFECTIVE_BALANCE_INCREMENT */
    str     x9, [x3]
    mov     x0, #LANTERN_OK
1:  UNFRAME 32
SPEC_END get_exit_churn_limit

/* get_exit_churn_limit's churn, capped: the spec's steps compute the same rounded churn first. */
SPEC_FUNCTION get_activation_churn_limit
    FRAME 32
    stp     x1, x3, [sp, #16]
    add     x3, sp, #32
    bl      lantern_get_exit_churn_limit
    cbnz    x0, 1f
    ldp     x1, x3, [sp, #16]
    ldr     x9, [sp, #32]
    ldr     x10, [x1, #CONFIG_MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS]
    cmp     x9, x10
    csel    x9, x9, x10, lo                 /* min(MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS, churn) */
    str     x9, [x3]
    mov     x0, #LANTERN_OK
1:  UNFRAME 32
SPEC_END get_activation_churn_limit
.endif

.if FORK >= FORK_ELECTRA
/* As for exits, publish only a fully checked epoch and remaining balance.
 * Place this routine next to its limit helper in every fork.
 */
SPEC_FUNCTION compute_consolidation_epoch_and_update_churn
    FRAME 48
    stp     x0, x1, [sp, #16]
    stp     x4, x5, [sp, #32]
    mov     x1, x2
    mov     x2, x3
    add     x3, sp, #48
    bl      lantern_get_consolidation_churn_limit
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    9f
    ldp     x4, x5, [sp, #32]
    cbnz    x0, 6f
    ldp     x0, x1, [sp, #16]
    ldr     x1, [x1]
    ldr     x2, [sp, #48]
    ldr     x3, [x0, #BeaconState_slot]
    lsr     x3, x3, #LOG2_SLOTS_PER_EPOCH
    add     x3, x3, #(1 + MAX_SEED_LOOKAHEAD)
    movz    x9, #(BeaconState_consolidation_balance_to_consume & 65535)
    movk    x9, #(BeaconState_consolidation_balance_to_consume >> 16), lsl #16
    add     x9, x0, x9
    ldp     x6, x7, [x9]
    cmp     x7, x3
    csel    x3, x7, x3, hs
    csel    x6, x2, x6, lo
    cmp     x1, x6
    b.ls    3f
    cbz     x2, 6f
    sub     x10, x1, x6
    sub     x10, x10, #1
    udiv    x10, x10, x2
    add     x10, x10, #1
    adds    x3, x3, x10
    b.cs    6f
    mul     x11, x10, x2
    umulh   x12, x10, x2
    cbnz    x12, 6f
    adds    x6, x6, x11
    b.cs    6f
3:  sub     x6, x6, x1
    stp     x6, x3, [x9]
    str     x3, [x4]
    str     xzr, [x5]
    b       8f
6:  mov     x10, #LANTERN_INVALID_OVERFLOW
    str     x10, [x5]
8:  mov     x0, #LANTERN_OK
9:  UNFRAME 48
SPEC_END compute_consolidation_epoch_and_update_churn
.endif

.if FORK >= FORK_GLOAS

SPEC_FUNCTION get_consolidation_churn_limit
    FRAME 32
    stp     x1, x3, [sp, #16]
    mov     x1, x2
    add     x2, sp, #32
    bl      lantern_get_total_active_balance
    cbnz    x0, 1f
    ldp     x1, x3, [sp, #16]
    ldr     x9, [sp, #32]
    ldr     x10, [x1, #CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT]
    udiv    x9, x9, x10                     /* churn = total // CONSOLIDATION_CHURN_LIMIT_QUOTIENT */
    MOVQ    x10, EFFECTIVE_BALANCE_INCREMENT
    udiv    x11, x9, x10
    mul     x9, x11, x10
    str     x9, [x3]
    mov     x0, #LANTERN_OK
1:  UNFRAME 32
SPEC_END get_consolidation_churn_limit
.elseif FORK >= FORK_ELECTRA
SPEC_FUNCTION get_consolidation_churn_limit
    /* Reuse the full limit to subtract min(limit, cap) without rescanning validators. */
    FRAME 32
    stp     x0, x1, [sp, #16]
    str     x3, [sp, #32]
    add     x3, sp, #40
    bl      lantern_get_balance_churn_limit
    cbnz    x0, 1f
    ldp     x0, x1, [sp, #16]
    ldr     x9, [sp, #40]
    ldr     x10, [x1, #CONFIG_MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT]
    cmp     x9, x10
    csel    x10, x9, x10, lo
    sub     x9, x9, x10
    ldr     x3, [sp, #32]
    str     x9, [x3]
    mov     x0, #LANTERN_OK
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
    movz    x10, #(BeaconState_validators & 0xffff)
    movk    x10, #((BeaconState_validators >> 16) & 0xffff), lsl #16
    add     x10, x0, x10
    ldr     x4, [x10, #8]
    lsl     x8, x4, #3
    add     x8, x8, #32
    ldr     x7, [x2]
    cmp     x7, x8
    b.lo    9f
    ldr     x1, [x10]
    add     x1, x0, x1
    ldr     x2, [x0, #BeaconState_slot]
    lsr     x2, x2, #LOG2_SLOTS_PER_EPOCH
    movz    x7, #0
1:  cbz     x4, 3f
    ldr     x8, [x1, #Validator_activation_epoch]
    cmp     x2, x8
    b.lo    2f
    ldr     x8, [x1, #Validator_exit_epoch]
    cmp     x2, x8
    b.hs    2f
    ldr     x8, [x1, #Validator_effective_balance]
    adds    x7, x7, x8
    b.hs    8f
2:  add     x1, x1, #128
    sub     x4, x4, #1
    b       1b
3:  movz    x8, #(EFFECTIVE_BALANCE_INCREMENT & 0xffff)
    movk    x8, #(EFFECTIVE_BALANCE_INCREMENT >> 16), lsl #16
    cmp     x7, x8
    b.hs    31f
    mov     x7, x8
31: movz    x1, #(BeaconState_slashings & 0xffff)
    movk    x1, #((BeaconState_slashings >> 16) & 0xffff), lsl #16
    add     x1, x0, x1
    movz    x4, #EPOCHS_PER_SLASHINGS_VECTOR
    movz    x8, #0
4:  ldr     x5, [x1]
    adds    x8, x8, x5
    b.hs    8f
    add     x1, x1, #8
    sub     x4, x4, #1
    cbnz    x4, 4b
    movz    x6, #FORK_PROPORTIONAL_SLASHING_MULTIPLIER
    umulh   x2, x8, x6
    cbnz    x2, 8f
    mul     x8, x8, x6
    cmp     x8, x7
    b.lo    41f
    mov     x8, x7
41: mov     x6, x8
    movz    x11, #(EFFECTIVE_BALANCE_INCREMENT & 0xffff)
    movk    x11, #(EFFECTIVE_BALANCE_INCREMENT >> 16), lsl #16
    movz    x2, #.Lslash_electra
    cbz     x2, 5f
    udiv    x4, x7, x11
    udiv    x6, x6, x4
    movz    x7, #0
5:  ldr     x1, [x10]
    add     x1, x0, x1
    ldr     x4, [x10, #8]
    ldr     x5, [x10, #16]
    add     x5, x0, x5
    ldr     x0, [x0, #BeaconState_slot]
    lsr     x0, x0, #LOG2_SLOTS_PER_EPOCH
    movz    x8, #(EPOCHS_PER_SLASHINGS_VECTOR / 2)
    add     x0, x0, x8
6:  cbz     x4, 71f
    ldr     x8, [x1, #Validator_slashed]
    lsl     x8, x8, #56
    cbz     x8, 7f
    ldr     x8, [x1, #Validator_withdrawable_epoch]
    cmp     x8, x0
    b.ne    7f
    ldr     x8, [x1, #Validator_effective_balance]
    udiv    x8, x8, x11
    umulh   x2, x8, x6
    cbnz    x2, 8f
    mul     x8, x8, x6
    cbz     x7, 61f
    udiv    x8, x8, x7
    umulh   x2, x8, x11
    cbnz    x2, 8f
    mul     x8, x8, x11
61: ldr     x2, [x5]
    cmp     x2, x8
    b.hs    62f
    mov     x8, x2
62: sub     x2, x2, x8
    str     x2, [x5]
7:  add     x1, x1, #128
    add     x5, x5, #8
    sub     x4, x4, #1
    b       6b
71: str     xzr, [x3]
    movz    x0, #LANTERN_OK
    ret
8:  movz    x8, #LANTERN_INVALID_OVERFLOW
    str     x8, [x3]
    movz    x0, #LANTERN_OK
    ret
9:  movz    x0, #LANTERN_BUFFER_TOO_SMALL
    ret
SPEC_END process_slashings

/* ---------------------------------------------------------------- Eth1 data, consolidations */

/* Section 9. Inline the current epoch from the slot. Both preset
 * moduli are powers of two, so the low bits give the circular index. */
SPEC_LEAF process_eth1_data_reset
.if (EPOCHS_PER_ETH1_VOTING_PERIOD & (EPOCHS_PER_ETH1_VOTING_PERIOD - 1)) != 0
    .error "epoch reset modulus must be a power of two"
.endif
    ldr     x9, [x0, #BeaconState_slot]
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    add     x9, x9, #1
    and     x9, x9, #(EPOCHS_PER_ETH1_VOTING_PERIOD - 1)
    cbnz    x9, 1f
    add     x10, x0, #((BeaconState_eth1_data_votes + 8) >> 12), lsl #12
    str     xzr, [x10, #((BeaconState_eth1_data_votes + 8) & 4095)]
1:  str     xzr, [x3]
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
    ldr     x4, [x0, #BeaconState_slot]
    lsr     x4, x4, #LOG2_SLOTS_PER_EPOCH
    add     x4, x4, #1
    movz    x11, #(BeaconState_pending_consolidations & 0xffff)
    movk    x11, #((BeaconState_pending_consolidations >> 16) & 0xffff), lsl #16
    add     x11, x0, x11
    ldr     x1, [x11]
    add     x1, x0, x1
    ldr     x2, [x11, #8]
    movz    x10, #(BeaconState_validators & 0xffff)
    movk    x10, #((BeaconState_validators >> 16) & 0xffff), lsl #16
    add     x10, x0, x10
1:  cbz     x2, 4f
    ldr     x7, [x1]
    lsl     x8, x7, #7
    ldr     x6, [x10]
    add     x6, x0, x6
    add     x8, x6, x8
    ldrb    w6, [x8, #Validator_slashed]
    cbnz    x6, 3f
    ldr     x6, [x8, #Validator_withdrawable_epoch]
    cmp     x4, x6
    b.lo    4f
    ldr     x5, [x1, #8]
    cmp     x7, x5
    b.eq    3f
    ldr     x8, [x8, #Validator_effective_balance]
    ldr     x6, [x10, #16]
    add     x6, x0, x6
    lsl     x7, x7, #3
    add     x7, x6, x7
    lsl     x5, x5, #3
    add     x5, x6, x5
    ldr     x6, [x7]
    cmp     x6, x8
    b.hs    2f
    add     x8, x6, #0
2:  ldr     x6, [x5]
    add     x6, x6, x8
    cmp     x6, x8
    b.lo    9f
    str     x6, [x5]
    ldr     x6, [x7]
    sub     x6, x6, x8
    str     x6, [x7]
3:  add     x1, x1, #PendingConsolidation__mem
    sub     x2, x2, #1
    b       1b
4:  ldr     x8, [x11, #8]
    cmp     x2, x8
    b.eq    8f
    str     x2, [x11, #8]
    ldr     x8, [x11]
    add     x0, x0, x8
5:  cbz     x2, 8f
    ldr     x8, [x1]
    str     x8, [x0]
    ldr     x8, [x1, #8]
    str     x8, [x0, #8]
    add     x1, x1, #16
    add     x0, x0, #16
    sub     x2, x2, #1
    b       5b
8:  str     xzr, [x3]
    mov     x0, #LANTERN_OK
    ret
9:  mov     x8, #LANTERN_INVALID_OVERFLOW
    str     x8, [x3]
    mov     x0, #LANTERN_OK
    ret
SPEC_END process_pending_consolidations
.endif

.if FORK >= FORK_ELECTRA
.if PendingConsolidation__mem != 16
.error "lantern_process_pending_consolidations shifts by 4 for PendingConsolidation"
.endif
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
    mov     x4, #(BeaconState_validators & 0xffff)
    movk    x4, #(BeaconState_validators >> 16), lsl #16
    add     x4, x0, x4
    ldr     x5, [x4]
    add     x5, x0, x5
    ldr     x6, [x4, #16]
    add     x6, x0, x6
    ldr     x7, [x4, #8]
    movz    x8, #45696
    movk    x8, #3814, lsl #16
    movz    x9, #31872
    movk    x9, #19073, lsl #16
    movz    x10, #51712
    movk    x10, #15258, lsl #16
    movz    x11, #16384
    movk    x11, #29529, lsl #16
    movk    x11, #7, lsl #32
.if FORK >= FORK_ELECTRA
    movz    x12, #0
    movk    x12, #54864, lsl #16
    movk    x12, #476, lsl #32
.endif
    mov     x13, x5
    mov     x14, x6
    mov     x15, x7
1:  cbz     x15, 4f
    ldr     x1, [x14]
    ldr     x2, [x13, #80]
    add     x4, x1, x8
    cmp     x4, x1
    b.lo    9f
    cmp     x4, x2
    b.lo    2f
    add     x4, x2, x9
    cmp     x4, x2
    b.lo    9f
2:  add     x13, x13, #128
    add     x14, x14, #8
    sub     x15, x15, #1
    b       1b
4:  cbz     x7, 8f
    ldr     x1, [x6]
    ldr     x2, [x5, #80]
    add     x4, x1, x8
    cmp     x4, x2
    b.lo    5f
    add     x4, x2, x9
    cmp     x4, x1
    b.hs    7f
5:  udiv    x4, x1, x10
    mul     x4, x4, x10
    mov     x2, x11
.if FORK >= FORK_ELECTRA
    ldr     x1, [x5, #48]
    and     x1, x1, #255
    mov     x13, #2
    cmp     x1, x13
    b.ne    6f
    mov     x2, x12
.endif
6:  cmp     x2, x4
    b.hs    61f
    mov     x4, x2
61: str     x4, [x5, #80]
7:  add     x5, x5, #128
    add     x6, x6, #8
    sub     x7, x7, #1
    b       4b
8:  mov     x1, #0
    str     x1, [x3]
    RETURN_OK
9:  mov     x1, #LANTERN_INVALID_OVERFLOW
    str     x1, [x3]
    RETURN_OK
SPEC_END process_effective_balance_updates

/* ---------------------------------------------------------------- Resets and rotations */

/* Section 9. Inline the current epoch from the slot. Both preset
 * moduli are powers of two, so the low bits give the circular index. */
SPEC_LEAF process_slashings_reset
.if (EPOCHS_PER_SLASHINGS_VECTOR & (EPOCHS_PER_SLASHINGS_VECTOR - 1)) != 0
    .error "epoch reset modulus must be a power of two"
.endif
    ldr     x9, [x0, #BeaconState_slot]
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    add     x9, x9, #1
    and     x9, x9, #(EPOCHS_PER_SLASHINGS_VECTOR - 1)
    add     x10, x0, x9, lsl #3
    add     x10, x10, #(BeaconState_slashings >> 12), lsl #12
    str     xzr, [x10, #(BeaconState_slashings & 4095)]
    str     xzr, [x3]
    RETURN_OK
SPEC_END process_slashings_reset

/* Section 9. Inline get_current_epoch and get_randao_mix. The two
 * adjacent entries wrap independently. Load every word before writing. */
SPEC_LEAF process_randao_mixes_reset
.if (EPOCHS_PER_HISTORICAL_VECTOR & (EPOCHS_PER_HISTORICAL_VECTOR - 1)) != 0
    .error "RANDAO ring length must be a power of two"
.endif
    ldr     x9, [x0, #BeaconState_slot]
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    add     x10, x9, #1
    and     x9, x9, #(EPOCHS_PER_HISTORICAL_VECTOR - 1)
    and     x10, x10, #(EPOCHS_PER_HISTORICAL_VECTOR - 1)
    add     x11, x0, #(BeaconState_randao_mixes >> 12), lsl #12
    add     x9, x11, x9, lsl #5
    add     x10, x11, x10, lsl #5
    ldr     x12, [x9, #((BeaconState_randao_mixes & 4095) + 0)]
    ldr     x13, [x9, #((BeaconState_randao_mixes & 4095) + 8)]
    ldr     x14, [x9, #((BeaconState_randao_mixes & 4095) + 16)]
    ldr     x15, [x9, #((BeaconState_randao_mixes & 4095) + 24)]
    str     x12, [x10, #((BeaconState_randao_mixes & 4095) + 0)]
    str     x13, [x10, #((BeaconState_randao_mixes & 4095) + 8)]
    str     x14, [x10, #((BeaconState_randao_mixes & 4095) + 16)]
    str     x15, [x10, #((BeaconState_randao_mixes & 4095) + 24)]
    str     xzr, [x3]
    RETURN_OK
SPEC_END process_randao_mixes_reset

.if FORK <= FORK_BELLATRIX
.if BeaconState_state_roots != BeaconState_block_roots + BlockRoots__mem
.error "the state's block_roots and state_roots are not laid out as one HistoricalBatch"
.endif
/* x19 state, x20 scratch, x21 result, x22 the new entry. Locals: L epoch. */
SPEC_FUNCTION process_historical_roots_update
    ENTER 16
    mov     x19, x0
    mov     x20, x2
    mov     x21, x3
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    ldr     x9, [sp, #L]                    /* if next_epoch % (SLOTS_PER_HISTORICAL_ROOT // SLOTS_PER_EPOCH) == 0 */
    add     x9, x9, #1
    and     x9, x9, #(SLOTS_PER_HISTORICAL_ROOT / SLOTS_PER_EPOCH - 1)
    cbnz    x9, 8f
    ldr     x9, [x20]                       /* scratch for the root */
    MOVQ    x10, SSZ_SCR_WORK + HistoricalBatch__work
    cmp     x9, x10
    b.lo    9f
    LDQ     x9, x19, BeaconState_historical_roots
    LDQ     x10, x19, BeaconState_historical_roots + 8
    LDQ     x11, x19, BeaconState_eth1_data_votes       /* the next part starts at its room's end */
    sub     x11, x11, x9
    add     x12, x10, #1
    lsl     x12, x12, #5
    cmp     x11, x12
    b.lo    9f
    add     x22, x19, x9
    add     x22, x22, x10, lsl #5
    ADDRESS x0, lantern_type_HistoricalBatch    /* historical_roots.append(hash_tree_root(HistoricalBatch(block_roots, state_roots))) */
    ADDQ    x1, x19, BeaconState_block_roots
    mov     x2, x20
    mov     x3, x22
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
    LDQ     x10, x19, BeaconState_historical_roots + 8
    add     x10, x10, #1
    STQ     x10, x19, BeaconState_historical_roots + 8
8:  str     xzr, [x21]
    mov     x0, #LANTERN_OK
7:  LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END process_historical_roots_update
.endif

.if FORK >= FORK_CAPELLA
/* x19 state, x20 scratch, x21 result, x22 the new summary. Locals: L epoch. */
SPEC_FUNCTION process_historical_summaries_update
    ENTER 16
    mov     x19, x0
    mov     x20, x2
    mov     x21, x3
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    ldr     x9, [sp, #L]
    add     x9, x9, #1
    and     x9, x9, #(SLOTS_PER_HISTORICAL_ROOT / SLOTS_PER_EPOCH - 1)
    cbnz    x9, 8f
    ldr     x9, [x20]                       /* scratch for the roots */
    MOVQ    x10, SSZ_SCR_WORK + BlockRoots__work
    cmp     x9, x10
    b.lo    9f
    LDQ     x9, x19, BeaconState_historical_summaries
    LDQ     x10, x19, BeaconState_historical_summaries + 8
.if FORK >= FORK_ELECTRA
    LDQ     x11, x19, BeaconState_pending_deposits      /* the next part starts its room's end */
.else
    ldr     x11, [x19]                      /* the last part ends at the end of the value */
.endif
    sub     x11, x11, x9
    add     x12, x10, #1
    lsl     x12, x12, #6                    /* HistoricalSummary__mem is 64 */
    cmp     x11, x12
    b.lo    9f
    add     x22, x19, x9
    add     x22, x22, x10, lsl #6
    ADDRESS x0, lantern_type_BlockRoots     /* block_summary_root = hash_tree_root(state.block_roots) */
    ADDQ    x1, x19, BeaconState_block_roots
    mov     x2, x20
    add     x3, x22, #HistoricalSummary_block_summary_root
    CALL_GLOBAL ssz_hash_tree_root
    ADDRESS x0, lantern_type_BlockRoots     /* state_summary_root = hash_tree_root(state.state_roots) */
    ADDQ    x1, x19, BeaconState_state_roots
    mov     x2, x20
    add     x3, x22, #HistoricalSummary_state_summary_root
    CALL_GLOBAL ssz_hash_tree_root
    LDQ     x10, x19, BeaconState_historical_summaries + 8
    add     x10, x10, #1
    STQ     x10, x19, BeaconState_historical_summaries + 8
8:  str     xzr, [x21]
    mov     x0, #LANTERN_OK
    LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END process_historical_summaries_update
.endif

.if FORK >= FORK_CAPELLA
.if HistoricalSummary__mem != 64
.error "lantern_process_historical_summaries_update shifts by 6 for HistoricalSummary"
.endif
.endif

.if FORK >= FORK_ALTAIR
/* Check both destinations against the next part before storing either count.
 * Epoch processing reserves space for validators added by pending deposits.
 * An aligned part ends at an aligned offset, so each final word fits. */
.if BeaconState_current_epoch_participation != BeaconState_previous_epoch_participation + 16 || BeaconState_inactivity_scores != BeaconState_previous_epoch_participation + 160
.error "unexpected participation layout"
.endif
.macro PARTICIPATION_ROOM state, extra, fail
    add     x4, \state, #(BeaconState_previous_epoch_participation >> 12), lsl #12
    ldr     x5, [x4, #(BeaconState_previous_epoch_participation & 4095)]
    ldr     x6, [x4, #(BeaconState_current_epoch_participation & 4095)]
    ldr     x7, [x4, #((BeaconState_current_epoch_participation+8) & 4095)]
    sub     x8, x6, x5
.if \extra
    add     x9, x7, #\extra
    cmp     x8, x9
.else
    cmp     x8, x7
.endif
    b.lo    \fail
    add     x9, \state, #((BeaconState_validators+8) >> 12), lsl #12
    ldr     x9, [x9, #((BeaconState_validators+8) & 4095)]
    ldr     x8, [x4, #(BeaconState_inactivity_scores & 4095)]
    sub     x8, x8, x6
.if \extra
    add     x10, x9, #\extra
    cmp     x8, x10
.else
    cmp     x8, x9
.endif
    b.lo    \fail
.endm

SPEC_LEAF process_participation_flag_updates
    PARTICIPATION_ROOM x0, 0, 9f
    str     x7, [x4, #((BeaconState_previous_epoch_participation+8) & 4095)]
    str     x9, [x4, #((BeaconState_current_epoch_participation+8) & 4095)]
    add     x5, x0, x5
    add     x6, x0, x6
    add     x7, x7, #7
    lsr     x7, x7, #3
    mov     x8, x6
    cbz     x7, 2f
1:  ldr     x10, [x8]
    str     x10, [x5]
    add     x5, x5, #8
    add     x8, x8, #8
    sub     x7, x7, #1
    cbnz    x7, 1b
2:  add     x9, x9, #7
    lsr     x9, x9, #3
    cbz     x9, 4f
3:  str     xzr, [x6]
    add     x6, x6, #8
    sub     x9, x9, #1
    cbnz    x9, 3b
4:  str     xzr, [x3]
    mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
SPEC_END process_participation_flag_updates
.endif

/* ---------------------------------------------------------------- Proposer lookahead */

.set LOOKAHEAD_LOCALS, (8 * SLOTS_PER_EPOCH + 8 + 15) / 16 * 16

.if FORK >= FORK_FULU
/* x19 state, x20 config, x21 scratch, x22 result. Locals: L the last epoch's proposers, then the epoch. */
SPEC_FUNCTION process_proposer_lookahead
    ENTER LOOKAHEAD_LOCALS
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    NEED_SCRATCH x21, x19, 2, 9f
    str     xzr, [x22]
    mov     x0, x19
    add     x1, sp, #(L + 8 * SLOTS_PER_EPOCH)
    bl      lantern_get_current_epoch
    ldr     x9, [sp, #(L + 8 * SLOTS_PER_EPOCH)]
    add     x9, x9, #(MIN_SEED_LOOKAHEAD + 1)
    str     x9, [sp, #(L + 8 * SLOTS_PER_EPOCH)]
    mov     x0, x19                         /* get_beacon_proposer_indices(state, current + MIN_SEED_LOOKAHEAD + 1) */
    add     x1, sp, #(L + 8 * SLOTS_PER_EPOCH)
    mov     x2, x21
    add     x3, sp, #L
    bl      lantern_get_beacon_proposer_indices
    CHECK_STATUS x22, 7f, 8f
    ADDQ    x0, x19, BeaconState_proposer_lookahead   /* proposer_lookahead[:last_epoch_start] = proposer_lookahead[SLOTS_PER_EPOCH:] */
    ADDQ    x1, x19, BeaconState_proposer_lookahead + 8 * SLOTS_PER_EPOCH
    MOVQ    x2, 8 * SLOTS_PER_EPOCH * MIN_SEED_LOOKAHEAD
    bl      lantern_copy
    ADDQ    x0, x19, BeaconState_proposer_lookahead + 8 * SLOTS_PER_EPOCH * MIN_SEED_LOOKAHEAD
    add     x1, sp, #L
    MOVQ    x2, 8 * SLOTS_PER_EPOCH
    bl      lantern_copy
8:  mov     x0, #LANTERN_OK
7:  LEAVE LOOKAHEAD_LOCALS
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE LOOKAHEAD_LOCALS
SPEC_END process_proposer_lookahead
.endif

.if FORK >= FORK_GLOAS
/* x19 state, x20 config, x21 scratch, x22 result, x23 slot, x24 slots left, x25 the window entry, x26 scratch size. Locals: L slot. */
SPEC_FUNCTION process_ptc_window
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    NEED_SCRATCH x21, x19, 4, 9f
    str     xzr, [x22]
    ldr     x26, [x21]
    ADDQ    x0, x19, BeaconState_ptc_window /* ptc_window[:len - SLOTS_PER_EPOCH] = ptc_window[SLOTS_PER_EPOCH:] */
    ADDQ    x1, x19, BeaconState_ptc_window + SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    MOVQ    x2, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    bl      lantern_copy
    LDQ     x23, x19, BeaconState_slot
    lsr     x23, x23, #LOG2_SLOTS_PER_EPOCH
    add     x23, x23, #(MIN_SEED_LOOKAHEAD + 1)     /* next_epoch = get_current_epoch(state) + MIN_SEED_LOOKAHEAD + 1 */
    lsl     x23, x23, #LOG2_SLOTS_PER_EPOCH         /* start_slot = compute_start_slot_at_epoch(next_epoch) */
    ADDQ    x25, x19, BeaconState_ptc_window + (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    mov     x24, #SLOTS_PER_EPOCH
1:  str     x23, [sp, #L]                   /* ptc_window[len - SLOTS_PER_EPOCH:] = [compute_ptc(state, slot) for each slot] */
    str     x26, [x21]
    mov     x0, x19
    add     x1, sp, #L
    ldr     x2, [x20, #CONFIG_COMMITTEE_CACHE]
    mov     x3, x21
    mov     x4, x25
    bl      lantern_compute_ptc
    CHECK_STATUS x22, 7f, 8f
    add     x23, x23, #1
    MOVQ    x9, PayloadTimelinessCommittee__mem
    add     x25, x25, x9
    subs    x24, x24, #1
    b.ne    1b
8:  mov     x0, #LANTERN_OK
7:  LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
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

/* One step: stop at a failed status or a failed check. x19-x22 hold the arguments, x23 the scratch size. */
.macro EPOCH_STEP fn
    str     x23, [x21]
    mov     x0, x19
    mov     x1, x20
    mov     x2, x21
    mov     x3, x22
    bl      \fn
    cbnz    x0, 7f
    ldr     x9, [x22]
    cbnz    x9, 8f
.endm

/* x19 state, x20 config, x21 scratch, x22 result, x23 scratch size. Locals: L epoch. */
SPEC_FUNCTION process_epoch
    ENTER 128
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    NEED_SCRATCH_B x21, x19, EPOCH_LISTS, EPOCH_EXTRA, 9f
.if FORK >= FORK_ELECTRA
    PARTICIPATION_ROOM x19, MAX_PENDING_DEPOSITS_PER_EPOCH, 9f
.elseif FORK >= FORK_ALTAIR
    PARTICIPATION_ROOM x19, 0, 9f
.endif
.if FORK >= FORK_ELECTRA
    mov     x0, x19                         /* room for the deposits of the epoch */
    VALIDATOR_CAPACITY (L + 0)
    cmp     x0, #MAX_PENDING_DEPOSITS_PER_EPOCH
    b.lo    9f
.endif
.if FORK >= FORK_GLOAS
    LDQ     x9, x19, BeaconState_builder_pending_withdrawals    /* room for a builder withdrawal of each payment */
    LDQ     x10, x19, BeaconState_builder_pending_withdrawals + 8
    LDQ     x11, x19, BeaconState_latest_execution_payload_bid
    sub     x11, x11, x9
    mov     x12, #BuilderPendingWithdrawal__mem
    udiv    x11, x11, x12
    sub     x11, x11, x10
    cmp     x11, #SLOTS_PER_EPOCH
    b.lo    9f
.endif
.if FORK == FORK_PHASE0
    mov     x0, x19                         /* room for the current epoch's attestations in the previous list */
    CHECK_RECORD_ROOM
    cbnz    x0, 9f
.endif
    mov     x0, x19                         /* and for a historical batch root or summary when one is due */
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    ldr     x9, [sp, #L]
    add     x9, x9, #1
    and     x9, x9, #(SLOTS_PER_HISTORICAL_ROOT / SLOTS_PER_EPOCH - 1)
    cbnz    x9, 1f
.if FORK >= FORK_CAPELLA
    LDQ     x9, x19, BeaconState_historical_summaries
    LDQ     x10, x19, BeaconState_historical_summaries + 8
.if FORK >= FORK_ELECTRA
    LDQ     x11, x19, BeaconState_pending_deposits
.else
    ldr     x11, [x19]                      /* the last part ends at the end of the value */
.endif
    sub     x11, x11, x9
    add     x12, x10, #1
    lsl     x12, x12, #6
.else
    LDQ     x9, x19, BeaconState_historical_roots
    LDQ     x10, x19, BeaconState_historical_roots + 8
    LDQ     x11, x19, BeaconState_eth1_data_votes
    sub     x11, x11, x9
    add     x12, x10, #1
    lsl     x12, x12, #5
.endif
    cmp     x11, x12
    b.lo    9f
1:  ldr     x23, [x21]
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
8:  mov     x0, #LANTERN_OK
7:  LEAVE 128
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 128
SPEC_END process_epoch
