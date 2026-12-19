/*
 * Withdrawals, ARM64. Requirements: docs/reference/block-processing.md.
 */

.set WLIST_BYTES, LIST_FIXED + MAX_WITHDRAWALS_PER_PAYLOAD * Withdrawal__mem   /* a Withdrawals value */
.set SWEEP_BYTES, 16 + WLIST_BYTES                                              /* a WithdrawalsSweep */
.set SWEEP_SCRATCH, 8 + WLIST_BYTES                 /* scratch of get_pending_partial_withdrawals and of the sweep */
.set EXPECTED_SCRATCH, 8 + 2 * SWEEP_BYTES + WLIST_BYTES    /* scratch of get_expected_withdrawals */
.if FORK >= FORK_GLOAS
.set EXPECTED_BYTES, SWEEP_BYTES + 16       /* an ExpectedWithdrawals: gloas adds the two builder counts after the list */
.else
.set EXPECTED_BYTES, SWEEP_BYTES            /* an ExpectedWithdrawals */
.endif
.set EXPECTED_BUILDERS, SWEEP_BYTES         /* processed_builder_withdrawals_count, then processed_builders_sweep_count */

.if Withdrawal__mem != 48
.error "the withdrawal code takes 48 bytes per Withdrawal"
.endif

/* ---------------------------------------------------------------- Credentials and eligibility */

SPEC_LEAF has_eth1_withdrawal_credential
    ldrb    w2, [x0, #Validator_withdrawal_credentials]
    cmp     w2, #ETH1_ADDRESS_WITHDRAWAL_PREFIX
    cset    x2, eq
    str     x2, [x1]
    RETURN_OK
SPEC_END has_eth1_withdrawal_credential

.if FORK >= FORK_ELECTRA
SPEC_FUNCTION has_execution_withdrawal_credential
    FRAME 32
    stp     x0, x1, [sp, #16]
    add     x1, sp, #32
    bl      lantern_has_eth1_withdrawal_credential
    ldr     x9, [sp, #32]
    cbnz    x9, 1f
    ldp     x0, x1, [sp, #16]
    bl      lantern_has_compounding_withdrawal_credential
    UNFRAME 32
1:  ldr     x1, [sp, #24]
    str     x9, [x1]
    mov     x0, #LANTERN_OK
    UNFRAME 32
SPEC_END has_execution_withdrawal_credential
.endif

/* Before electra the two predicates take has_eth1_withdrawal_credential and MAX_EFFECTIVE_BALANCE. */
.if FORK >= FORK_ELECTRA
.macro WITHDRAWAL_CREDENTIAL
    bl      lantern_has_execution_withdrawal_credential
.endm
.else
.macro WITHDRAWAL_CREDENTIAL
    bl      lantern_has_eth1_withdrawal_credential
.endm
.endif

SPEC_FUNCTION is_fully_withdrawable_validator
    FRAME 48
    stp     x0, x1, [sp, #16]
    stp     x2, x3, [sp, #32]
    add     x1, sp, #48
    WITHDRAWAL_CREDENTIAL
    ldp     x0, x1, [sp, #16]
    ldp     x2, x3, [sp, #32]
    ldr     x9, [sp, #48]
    ldr     x10, [x0, #Validator_withdrawable_epoch]
    ldr     x11, [x2]
    cmp     x10, x11                        /* withdrawable_epoch <= epoch */
    csel    x9, x9, xzr, ls
    ldr     x10, [x1]
    cmp     x10, #0                         /* and balance > 0 */
    csel    x9, x9, xzr, ne
    str     x9, [x3]
    mov     x0, #LANTERN_OK
    UNFRAME 48
SPEC_END is_fully_withdrawable_validator

SPEC_FUNCTION is_partially_withdrawable_validator
    FRAME 48
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
.if FORK >= FORK_ELECTRA
    add     x1, sp, #40
    bl      lantern_get_max_effective_balance
.else
    MOVQ    x9, MAX_EFFECTIVE_BALANCE
    str     x9, [sp, #40]
.endif
    ldr     x0, [sp, #16]
    add     x1, sp, #48
    WITHDRAWAL_CREDENTIAL
    ldp     x0, x1, [sp, #16]
    ldr     x9, [sp, #48]                   /* has_execution_withdrawal_credential */
    ldr     x10, [sp, #40]                  /* max_effective_balance */
    ldr     x11, [x0, #Validator_effective_balance]
    cmp     x11, x10                        /* has_max_effective_balance */
    csel    x9, x9, xzr, eq
    ldr     x11, [x1]
    cmp     x11, x10                        /* has_excess_balance */
    csel    x9, x9, xzr, hi
    ldr     x2, [sp, #32]
    str     x9, [x2]
    mov     x0, #LANTERN_OK
    UNFRAME 48
SPEC_END is_partially_withdrawable_validator

.if FORK >= FORK_ELECTRA
SPEC_LEAF is_eligible_for_partial_withdrawals
    ldr     x3, [x0, #Validator_exit_epoch]
    ldr     x4, [x0, #Validator_effective_balance]
    ldr     x5, [x1]
    MOVQ    x6, MIN_ACTIVATION_BALANCE
    cmn     x3, #1                          /* exit_epoch == FAR_FUTURE_EPOCH */
    ccmp    x4, x6, #0, eq                  /* and effective_balance >= MIN_ACTIVATION_BALANCE */
    ccmp    x5, x6, #0, hs                  /* and balance > MIN_ACTIVATION_BALANCE */
    cset    x7, hi
    str     x7, [x2]
    RETURN_OK
SPEC_END is_eligible_for_partial_withdrawals

SPEC_LEAF get_pending_balance_to_withdraw
    ldr     x3, [x1]
    PART    x4, x5, x0, BeaconState_pending_partial_withdrawals
    mov     x6, #0
1:  cbz     x5, 3f
    ldr     x7, [x4, #PendingPartialWithdrawal_validator_index]
    cmp     x7, x3
    b.ne    2f
    ldr     x7, [x4, #PendingPartialWithdrawal_amount]
    adds    x6, x6, x7
    b.cs    4f
2:  add     x4, x4, #PendingPartialWithdrawal__mem
    sub     x5, x5, #1
    b       1b
3:  str     x6, [x2]
    RETURN_OK
4:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_pending_balance_to_withdraw
.endif

/* ---------------------------------------------------------------- Expected withdrawals */

SPEC_LEAF get_balance_after_withdrawals
    ldr     x4, [x1]                        /* validator_index */
    ldr     x5, [x2, #LIST_COUNT]
    add     x6, x2, #LIST_FIXED
    mov     x7, #0                          /* withdrawn */
1:  cbz     x5, 3f
    ldr     x8, [x6, #Withdrawal_validator_index]
    cmp     x8, x4
    b.ne    2f
    ldr     x8, [x6, #Withdrawal_amount]
    adds    x7, x7, x8
    b.cs    4f
2:  add     x6, x6, #Withdrawal__mem
    sub     x5, x5, #1
    b       1b
3:  PART    x8, x9, x0, BeaconState_balances
    ldr     x8, [x8, x4, lsl #3]
    subs    x8, x8, x7                      /* state.balances[validator_index] - withdrawn */
    b.lo    4f
    str     x8, [x3]
    RETURN_OK
4:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_balance_after_withdrawals

/* Construct all = prior ++ new in a separate WLIST_BYTES buffer.
 * Copy a complete Withdrawal at a time, including its layout padding. */
LOCAL_FUNCTION lantern_concat_withdrawals
    UNWIND_END_PROLOGUE
    mov     x9, #WLIST_BYTES
    str     x9, [x2, #LIST_SIZE]
    mov     x9, #LIST_FIXED
    str     x9, [x2, #LIST_OFFSET]
    ldr     x11, [x0, #LIST_COUNT]
    ldr     x10, [x1, #LIST_COUNT]
    add     x9, x11, x10
    str     x9, [x2, #LIST_COUNT]
    add     x12, x2, #LIST_FIXED
    add     x13, x0, #LIST_FIXED
    cbz     x11, 2f
1:  ldr     x14, [x13, #0]
    str     x14, [x12, #0]
    ldr     x14, [x13, #8]
    str     x14, [x12, #8]
    ldr     x14, [x13, #16]
    str     x14, [x12, #16]
    ldr     x14, [x13, #24]
    str     x14, [x12, #24]
    ldr     x14, [x13, #32]
    str     x14, [x12, #32]
    ldr     x14, [x13, #40]
    str     x14, [x12, #40]
    add     x13, x13, #Withdrawal__mem
    add     x12, x12, #Withdrawal__mem
    sub     x11, x11, #1
    cbnz    x11, 1b
2:  ldr     x11, [x1, #LIST_COUNT]
    add     x13, x1, #LIST_FIXED
    cbz     x11, 4f
3:  ldr     x14, [x13, #0]
    str     x14, [x12, #0]
    ldr     x14, [x13, #8]
    str     x14, [x12, #8]
    ldr     x14, [x13, #16]
    str     x14, [x12, #16]
    ldr     x14, [x13, #24]
    str     x14, [x12, #24]
    ldr     x14, [x13, #32]
    str     x14, [x12, #32]
    ldr     x14, [x13, #40]
    str     x14, [x12, #40]
    add     x13, x13, #Withdrawal__mem
    add     x12, x12, #Withdrawal__mem
    sub     x11, x11, #1
    cbnz    x11, 3b
4:  RETURN_OK
END_FUNCTION lantern_concat_withdrawals

/* The expected list already owns its prefix. Append only the new sweep
 * instead of passing the same buffer as both input and output. */
.macro EXTEND_EXPECTED_LIST sweep
    ldr     x9, [x21, #(16 + LIST_COUNT)]
    ldr     x10, [\sweep, #(16 + LIST_COUNT)]
    cbz     x10, 92f
    add     x11, x9, x10
    str     x11, [x21, #(16 + LIST_COUNT)]
    mov     x11, #Withdrawal__mem
    madd    x12, x9, x11, x21
    add     x12, x12, #(16 + LIST_FIXED)
    add     x13, \sweep, #(16 + LIST_FIXED)
91: ldp     x9, x11, [x13]
    stp     x9, x11, [x12]
    ldp     x9, x11, [x13, #16]
    stp     x9, x11, [x12, #16]
    ldp     x9, x11, [x13, #32]
    stp     x9, x11, [x12, #32]
    add     x13, x13, #Withdrawal__mem
    add     x12, x12, #Withdrawal__mem
    subs    x10, x10, #1
    b.ne    91b
92:
.endm

/* Pointers to withdrawals, withdrawal index, validator index, validator and amount.
 * Fail before writing if ETHLIB cannot advance the withdrawal index. */
LOCAL_FUNCTION lantern_append_withdrawal
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    add     x10, x9, #1
    cbz     x10, 8f
    ldr     x10, [x0, #LIST_COUNT]
    add     x11, x10, x10
    add     x11, x11, x10
    lsl     x11, x11, #4
    add     x11, x0, x11
    str     x9, [x11, #(LIST_FIXED + Withdrawal_index)]
    ldr     x9, [x2]
    str     x9, [x11, #(LIST_FIXED + Withdrawal_validator_index)]
    ldur    x9, [x3, #(Validator_withdrawal_credentials + 12)]
    str     x9, [x11, #(LIST_FIXED + Withdrawal_address)]
    ldur    x9, [x3, #(Validator_withdrawal_credentials + 12 + 8)]
    str     x9, [x11, #(LIST_FIXED + Withdrawal_address + 8)]
    ldr     w9, [x3, #(Validator_withdrawal_credentials + 12 + 16)]
    str     x9, [x11, #(LIST_FIXED + Withdrawal_address + 16)]
    ldr     x9, [x4]
    str     x9, [x11, #(LIST_FIXED + Withdrawal_amount)]
    add     x10, x10, #1
    str     x10, [x0, #LIST_COUNT]
    mov     x0, #LANTERN_OK
    ret
8:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_append_withdrawal

.if FORK >= FORK_GLOAS
/* Pointers to withdrawals, withdrawal index, validator index, 20-byte execution address and amount.
 * Fail before writing if ETHLIB cannot advance the withdrawal index. */
LOCAL_FUNCTION lantern_append_address_withdrawal
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    add     x10, x9, #1
    cbz     x10, 8f
    ldr     x10, [x0, #LIST_COUNT]
    add     x11, x10, x10
    add     x11, x11, x10
    lsl     x11, x11, #4
    add     x11, x0, x11
    str     x9, [x11, #(LIST_FIXED + Withdrawal_index)]
    ldr     x9, [x2]
    str     x9, [x11, #(LIST_FIXED + Withdrawal_validator_index)]
    ldur    x9, [x3, #(0)]
    str     x9, [x11, #(LIST_FIXED + Withdrawal_address)]
    ldur    x9, [x3, #(0 + 8)]
    str     x9, [x11, #(LIST_FIXED + Withdrawal_address + 8)]
    ldr     w9, [x3, #(0 + 16)]
    str     x9, [x11, #(LIST_FIXED + Withdrawal_address + 16)]
    ldr     x9, [x4]
    str     x9, [x11, #(LIST_FIXED + Withdrawal_amount)]
    add     x10, x10, #1
    str     x10, [x0, #LIST_COUNT]
    mov     x0, #LANTERN_OK
    ret
8:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_append_address_withdrawal

/* An empty Withdrawals value at x9. Uses x10. */
.macro EMPTY_WLIST
    MOVQ    x10, WLIST_BYTES
    str     x10, [x9, #LIST_SIZE]
    mov     x10, #LIST_FIXED
    str     x10, [x9, #LIST_OFFSET]
    str     xzr, [x9, #LIST_COUNT]
.endm

/* (state, withdrawal_index, prior_withdrawals, out). Check the limit and the
 * final index before publishing. Emit only the 20 fee recipient bytes and
 * clear the four padding bytes in each Withdrawal. */
.if (BuilderPendingWithdrawal_fee_recipient != 0) || (BuilderPendingWithdrawal_amount != 24) || (BuilderPendingWithdrawal_builder_index != 32) || (BuilderPendingWithdrawal__mem != 40)
.error "recheck the pending builder withdrawal layout"
.endif
.if (Withdrawal_index != 0) || (Withdrawal_validator_index != 8) || (Withdrawal_address != 16) || (Withdrawal_amount != 40) || (Withdrawal__mem != 48) || (LIST_FIXED != 24)
.error "recheck the withdrawal list layout"
.endif
SPEC_LEAF get_builder_withdrawals
    ldr     x4, [x2, #LIST_COUNT]
    mov     x2, #(MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    cmp     x2, x4
    b.lo    8f
    sub     x2, x2, x4
    movz    x5, #(BeaconState_builder_pending_withdrawals & 0xffff)
    movk    x5, #((BeaconState_builder_pending_withdrawals >> 16) & 0xffff), lsl #16
    add     x5, x0, x5
    ldr     x4, [x5, #8]
    cmp     x2, x4
    b.lo    1f
    mov     x2, x4
1:  ldr     x1, [x1]
    mov     x4, #-1
    sub     x4, x4, x1
    cmp     x4, x2
    b.lo    9f
    ldr     x4, [x5]
    add     x0, x0, x4
    add     x4, x1, x2
    str     x4, [x3]
    str     x2, [x3, #8]
    mov     x4, #WLIST_BYTES
    str     x4, [x3, #16]
    mov     x4, #LIST_FIXED
    str     x4, [x3, #24]
    str     x2, [x3, #32]
2:  cbz     x2, 3f
    str     x1, [x3, #40]
    ldr     x4, [x0, #32]
    orr     x4, x4, #BUILDER_INDEX_FLAG
    str     x4, [x3, #48]
    ldr     x4, [x0]
    str     x4, [x3, #56]
    ldr     x4, [x0, #8]
    str     x4, [x3, #64]
    ldr     w4, [x0, #16]
    str     x4, [x3, #72]
    ldr     x4, [x0, #24]
    str     x4, [x3, #80]
    add     x0, x0, #40
    add     x3, x3, #48
    add     x1, x1, #1
    sub     x2, x2, #1
    b       2b
3:  mov     x0, #0
    ret
8:  mov     x0, #LANTERN_INVALID_WITHDRAWALS_LIMIT
    ret
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_builder_withdrawals

/* (state, builder_index, withdrawals, out). */
SPEC_LEAF get_builder_balance_after_withdrawals
    ldr     x4, [x1]
    PART    x5, x6, x0, BeaconState_builders
    cmp     x4, x6
    b.hs    5f
    mov     x6, #Builder__mem
    madd    x5, x4, x6, x5
    orr     x4, x4, #BUILDER_INDEX_FLAG     /* validator_index = convert_builder_index_to_validator_index(builder_index) */
    ldr     x6, [x2, #LIST_COUNT]
    add     x7, x2, #LIST_FIXED
    mov     x8, #0                          /* withdrawn */
1:  cbz     x6, 3f
    ldr     x9, [x7, #Withdrawal_validator_index]
    cmp     x9, x4
    b.ne    2f
    ldr     x9, [x7, #Withdrawal_amount]
    adds    x8, x8, x9
    b.cs    4f
2:  add     x7, x7, #Withdrawal__mem
    sub     x6, x6, #1
    b       1b
3:  ldr     x9, [x5, #Builder_balance]      /* saturating_sub(state.builders[builder_index].balance, withdrawn) */
    subs    x9, x9, x8
    csel    x9, x9, xzr, hs
    str     x9, [x3]
    RETURN_OK
4:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
5:  mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    ret
SPEC_END get_builder_balance_after_withdrawals

/* (state, withdrawal_index, prior_withdrawals, scratch, out).
 * Validate scratch and the prior count before initializing the output.
 * Scan prior and emitted rows in sequence, checking the sum even for a
 * builder not yet due. Wrap the cursor after each completed visit. */
.if (Builder__mem != 96) || (Builder_execution_address != 49) || (Builder_balance != 72) || (Builder_withdrawable_epoch != 88)
.error "recheck builder sweep fields"
.endif
.if (BeaconState_next_withdrawal_builder_index != BeaconState_builders + 16) || (BeaconState_slot != 48)
.error "recheck sweep state layout"
.endif
SPEC_LEAF get_builders_sweep_withdrawals
    ldr     x8, [x3]
    cmp     x8, #SWEEP_SCRATCH
    b.lo    91f
    ldr     x11, [x2, #LIST_COUNT]
    cmp     x11, #(MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    b.hi    92f
    ldr     x8, [x1]
    str     x8, [x4]
    str     xzr, [x4, #8]
    mov     x8, #WLIST_BYTES
    str     x8, [x4, #16]
    mov     x8, #LIST_FIXED
    str     x8, [x4, #24]
    str     xzr, [x4, #32]
    movz    x9, #(BeaconState_builders & 0xffff)
    movk    x9, #((BeaconState_builders >> 16) & 0xffff), lsl #16
    add     x9, x0, x9
    ldr     x5, [x9, #16]
    ldr     x10, [x9, #8]
    mov     x12, #MAX_BUILDERS_PER_WITHDRAWALS_SWEEP
    ldr     x13, [x0, #BeaconState_slot]
    lsr     x13, x13, #LOG2_SLOTS_PER_EPOCH
1:  ldr     x8, [x4, #8]
    cmp     x8, x12
    b.hs    90f
    cmp     x8, x10
    b.hs    90f
    ldr     x8, [x4, #32]
    add     x8, x8, x11
    cmp     x8, #(MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    b.hs    90f
    cmp     x5, x10
    b.hs    93f
    orr     x7, x5, #BUILDER_INDEX_FLAG
    mov     x1, #0
    mov     x3, x2
    mov     x6, x11
2:  cbz     x6, 3f
    ldr     x8, [x3, #32]
    cmp     x8, x7
    b.ne    21f
    ldr     x8, [x3, #64]
    add     x1, x1, x8
    cmp     x1, x8
    b.lo    94f
21: add     x3, x3, #48
    sub     x6, x6, #1
    b       2b
3:  ldr     x6, [x4, #32]
    mov     x3, x4
4:  cbz     x6, 5f
    ldr     x8, [x3, #48]
    cmp     x8, x7
    b.ne    41f
    ldr     x8, [x3, #80]
    add     x1, x1, x8
    cmp     x1, x8
    b.lo    94f
41: add     x3, x3, #48
    sub     x6, x6, #1
    b       4b
5:  ldr     x3, [x9]
    add     x3, x0, x3
    lsl     x8, x5, #5
    add     x3, x3, x8
    add     x8, x8, x8
    add     x3, x3, x8
    ldr     x8, [x3, #Builder_withdrawable_epoch]
    cmp     x13, x8
    b.lo    7f
    ldr     x8, [x3, #Builder_balance]
    cmp     x1, x8
    b.hs    7f
    sub     x1, x8, x1
    ldr     x8, [x4, #32]
    lsl     x8, x8, #4
    add     x6, x4, x8
    add     x8, x8, x8
    add     x6, x6, x8
    ldr     x8, [x4]
    mov     x14, #-1
    cmp     x8, x14
    b.eq    94f
    str     x8, [x6, #40]
    add     x8, x8, #1
    str     x8, [x4]
    str     x7, [x6, #48]
    str     x1, [x6, #80]
    str     xzr, [x6, #72]
    .irp b, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    ldrb    w8, [x3, #(49 + \b)]
    strb    w8, [x6, #(56 + \b)]
    .endr
    ldr     x8, [x4, #32]
    add     x8, x8, #1
    str     x8, [x4, #32]
7:  add     x5, x5, #1
    cmp     x5, x10
    b.lo    8f
    mov     x5, #0
8:  ldr     x8, [x4, #8]
    add     x8, x8, #1
    str     x8, [x4, #8]
    b       1b
90: mov     x0, #0
    ret
91: mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
92: mov     x0, #LANTERN_INVALID_WITHDRAWALS_LIMIT
    ret
93: mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    ret
94: mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_builders_sweep_withdrawals
.endif

.if FORK >= FORK_ELECTRA
/* (state, withdrawal_index, prior_withdrawals, scratch, out).
 * Walk the pending queue in order. Check both withdrawal lists in place
 * before testing eligibility and capping the payment by the requested amount. */
.if (PendingPartialWithdrawal__mem != 24) || (PendingPartialWithdrawal_validator_index != 0) || (PendingPartialWithdrawal_amount != 8) || (PendingPartialWithdrawal_withdrawable_epoch != 16)
.error "recheck pending partial withdrawal layout"
.endif
.if (Validator__mem != 128) || (Validator_withdrawal_credentials != 48) || (Validator_effective_balance != 80) || (Validator_exit_epoch != 112)
.error "recheck validator sweep fields"
.endif
.if (BeaconState_balances != BeaconState_validators + 16) || (BeaconState_slot != 48)
.error "recheck validator sweep state layout"
.endif
.if MIN_ACTIVATION_BALANCE != 32000000000
.error "recheck pending withdrawal minimum"
.endif
SPEC_LEAF get_pending_partial_withdrawals
    ldr     x8, [x3]
    cmp     x8, #SWEEP_SCRATCH
    b.lo    91f
    ldr     x11, [x2, #LIST_COUNT]
    cmp     x11, #(MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    b.hi    92f
    ldr     x8, [x1]
    str     x8, [x4]
    str     xzr, [x4, #8]
    mov     x8, #WLIST_BYTES
    str     x8, [x4, #16]
    mov     x8, #LIST_FIXED
    str     x8, [x4, #24]
    str     xzr, [x4, #32]
    movz    x9, #(BeaconState_validators & 0xffff)
    movk    x9, #((BeaconState_validators >> 16) & 0xffff), lsl #16
    add     x9, x0, x9
    movz    x5, #(BeaconState_pending_partial_withdrawals & 0xffff)
    movk    x5, #((BeaconState_pending_partial_withdrawals >> 16) & 0xffff), lsl #16
    add     x5, x0, x5
    ldr     x12, [x5, #8]
    ldr     x5, [x5]
    add     x5, x0, x5
    ldr     x10, [x9, #8]
    ldr     x13, [x0, #BeaconState_slot]
    lsr     x13, x13, #LOG2_SLOTS_PER_EPOCH
1:  ldr     x8, [x4, #8]
    cmp     x8, x12
    b.hs    90f
    ldr     x8, [x4, #32]
    cmp     x8, #MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP
    b.hs    90f
    add     x8, x8, x11
    cmp     x8, #(MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    b.hs    90f
    ldr     x8, [x5, #PendingPartialWithdrawal_withdrawable_epoch]
    cmp     x13, x8
    b.lo    90f
    ldr     x7, [x5, #PendingPartialWithdrawal_validator_index]
    cmp     x7, x10
    b.hs    93f
    mov     x1, #0
    mov     x3, x2
    mov     x6, x11
2:  cbz     x6, 3f
    ldr     x8, [x3, #32]
    cmp     x8, x7
    b.ne    21f
    ldr     x8, [x3, #64]
    add     x1, x1, x8
    cmp     x1, x8
    b.lo    94f
21: add     x3, x3, #48
    sub     x6, x6, #1
    b       2b
3:  ldr     x6, [x4, #32]
    mov     x3, x4
4:  cbz     x6, 5f
    ldr     x8, [x3, #48]
    cmp     x8, x7
    b.ne    41f
    ldr     x8, [x3, #80]
    add     x1, x1, x8
    cmp     x1, x8
    b.lo    94f
41: add     x3, x3, #48
    sub     x6, x6, #1
    b       4b
5:  ldr     x3, [x9, #16]
    add     x3, x0, x3
    lsl     x8, x7, #3
    add     x3, x3, x8
    ldr     x8, [x3]
    cmp     x8, x1
    b.lo    94f
    sub     x1, x8, x1
    ldr     x3, [x9]
    add     x3, x0, x3
    lsl     x8, x7, #7
    add     x3, x3, x8
    ldr     x8, [x3, #Validator_exit_epoch]
    mov     x6, #-1
    cmp     x8, x6
    b.ne    7f
    movz    x6, #0x4000
    movk    x6, #0x7359, lsl #16
    movk    x6, #7, lsl #32
    ldr     x8, [x3, #Validator_effective_balance]
    cmp     x8, x6
    b.lo    7f
    cmp     x6, x1
    b.hs    7f
    sub     x1, x1, x6
    ldr     x8, [x5, #PendingPartialWithdrawal_amount]
    cmp     x8, x1
    b.hs    53f
    mov     x1, x8
53: ldr     x8, [x4, #32]
    lsl     x8, x8, #4
    add     x6, x4, x8
    add     x8, x8, x8
    add     x6, x6, x8
    ldr     x8, [x4]
    mov     x14, #-1
    cmp     x8, x14
    b.eq    94f
    str     x8, [x6, #40]
    add     x8, x8, #1
    str     x8, [x4]
    str     x7, [x6, #48]
    str     x1, [x6, #80]
    str     xzr, [x6, #72]
    .irp b, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    ldrb    w8, [x3, #(60 + \b)]
    strb    w8, [x6, #(56 + \b)]
    .endr
    ldr     x8, [x4, #32]
    add     x8, x8, #1
    str     x8, [x4, #32]
7:  add     x5, x5, #24
    ldr     x8, [x4, #8]
    add     x8, x8, #1
    str     x8, [x4, #8]
    b       1b
90: mov     x0, #0
    ret
91: mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
92: mov     x0, #LANTERN_INVALID_WITHDRAWALS_LIMIT
    ret
93: mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    ret
94: mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_pending_partial_withdrawals
.endif

/* (state, withdrawal_index, prior_withdrawals, scratch, out).
 * Traverse the prior and new lists without materializing their concatenation.
 * Subtract checked withdrawals before considering the credential prefix.
 * A full withdrawal takes precedence over a partial withdrawal. */
.if (Validator__mem != 128) || (Validator_withdrawal_credentials != 48) || (Validator_effective_balance != 80) || (Validator_withdrawable_epoch != 120)
.error "recheck validator sweep fields"
.endif
.if (BeaconState_balances != BeaconState_validators + 16) || (BeaconState_slot != 48)
.error "recheck validator sweep state layout"
.endif
.if FORK >= FORK_ELECTRA
.set SWEEP_LAST_PREFIX, 2
.if (MIN_ACTIVATION_BALANCE != 32000000000) || (MAX_EFFECTIVE_BALANCE_ELECTRA != 2048000000000)
.error "recheck validator sweep balance limits"
.endif
.else
.set SWEEP_LAST_PREFIX, 1
.if MAX_EFFECTIVE_BALANCE != 32000000000
.error "recheck validator sweep balance limit"
.endif
.endif
SPEC_LEAF get_validators_sweep_withdrawals
    ldr     x8, [x3]
    cmp     x8, #SWEEP_SCRATCH
    b.lo    91f
    ldr     x11, [x2, #LIST_COUNT]
    cmp     x11, #(MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    b.hi    92f
    ldr     x8, [x1]
    str     x8, [x4]
    str     xzr, [x4, #8]
    mov     x8, #WLIST_BYTES
    str     x8, [x4, #16]
    mov     x8, #LIST_FIXED
    str     x8, [x4, #24]
    str     xzr, [x4, #32]
    movz    x9, #(BeaconState_validators & 0xffff)
    movk    x9, #((BeaconState_validators >> 16) & 0xffff), lsl #16
    add     x9, x0, x9
    movz    x5, #(BeaconState_next_withdrawal_validator_index & 0xffff)
    movk    x5, #((BeaconState_next_withdrawal_validator_index >> 16) & 0xffff), lsl #16
    add     x5, x0, x5
    ldr     x5, [x5]
    ldr     x10, [x9, #8]
    mov     x12, #MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP
    ldr     x13, [x0, #BeaconState_slot]
    lsr     x13, x13, #LOG2_SLOTS_PER_EPOCH
1:  ldr     x8, [x4, #8]
    cmp     x8, x12
    b.hs    90f
    cmp     x8, x10
    b.hs    90f
    ldr     x8, [x4, #32]
    add     x8, x8, x11
    cmp     x8, #MAX_WITHDRAWALS_PER_PAYLOAD
    b.hs    90f
    cmp     x5, x10
    b.hs    93f
    mov     x7, x5
    mov     x1, #0
    mov     x3, x2
    mov     x6, x11
2:  cbz     x6, 3f
    ldr     x8, [x3, #32]
    cmp     x8, x7
    b.ne    21f
    ldr     x8, [x3, #64]
    add     x1, x1, x8
    cmp     x1, x8
    b.lo    94f
21: add     x3, x3, #48
    sub     x6, x6, #1
    b       2b
3:  ldr     x6, [x4, #32]
    mov     x3, x4
4:  cbz     x6, 5f
    ldr     x8, [x3, #48]
    cmp     x8, x7
    b.ne    41f
    ldr     x8, [x3, #80]
    add     x1, x1, x8
    cmp     x1, x8
    b.lo    94f
41: add     x3, x3, #48
    sub     x6, x6, #1
    b       4b
5:  ldr     x3, [x9, #16]
    add     x3, x0, x3
    lsl     x8, x5, #3
    add     x3, x3, x8
    ldr     x8, [x3]
    cmp     x8, x1
    b.lo    94f
    sub     x1, x8, x1
    ldr     x3, [x9]
    add     x3, x0, x3
    lsl     x8, x5, #7
    add     x3, x3, x8
    ldrb    w8, [x3, #Validator_withdrawal_credentials]
    cmp     x8, #1
    b.eq    51f
    cmp     x8, #SWEEP_LAST_PREFIX
    b.ne    7f
51: ldr     x8, [x3, #Validator_withdrawable_epoch]
    cmp     x13, x8
    b.lo    52f
    cbz     x1, 7f
    b       53f
52: movz    x6, #0x4000
    movk    x6, #0x7359, lsl #16
    movk    x6, #7, lsl #32
    ldrb    w8, [x3, #Validator_withdrawal_credentials]
    cmp     x8, #1
    b.eq    54f
    lsl     x6, x6, #6
54: ldr     x8, [x3, #Validator_effective_balance]
    cmp     x6, x8
    b.ne    7f
    cmp     x6, x1
    b.hs    7f
    sub     x1, x1, x6
53: ldr     x8, [x4, #32]
    lsl     x8, x8, #4
    add     x6, x4, x8
    add     x8, x8, x8
    add     x6, x6, x8
    ldr     x8, [x4]
    mov     x14, #-1
    cmp     x8, x14
    b.eq    94f
    str     x8, [x6, #40]
    add     x8, x8, #1
    str     x8, [x4]
    str     x7, [x6, #48]
    str     x1, [x6, #80]
    str     xzr, [x6, #72]
    .irp b, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    ldrb    w8, [x3, #(60 + \b)]
    strb    w8, [x6, #(56 + \b)]
    .endr
    ldr     x8, [x4, #32]
    add     x8, x8, #1
    str     x8, [x4, #32]
7:  add     x5, x5, #1
    cmp     x5, x10
    b.lo    8f
    mov     x5, #0
8:  ldr     x8, [x4, #8]
    add     x8, x8, #1
    str     x8, [x4, #8]
    b       1b
90: mov     x0, #0
    ret
91: mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
92: mov     x0, #LANTERN_INVALID_WITHDRAWALS_LIMIT
    ret
93: mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    ret
94: mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_validators_sweep_withdrawals

.if FORK >= FORK_GLOAS
/*
 * x19 state, x20 scratch, x21 out, x22 scratch size, x23 sweep A (builder withdrawals, then the
 * builders sweep), x24 sweep B (partial withdrawals, then the validators sweep). Each next call
 * takes the withdrawal index the one before returns. Locals: L withdrawal index.
 */
SPEC_FUNCTION get_expected_withdrawals
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x22, [x20]
    MOVQ    x9, EXPECTED_SCRATCH
    cmp     x22, x9
    b.lo    9f
    MOVQ    x9, SWEEP_BYTES
    sub     x10, x22, x9
    add     x23, x20, x10
    sub     x10, x10, x9
    add     x24, x20, x10
    add     x9, x21, #16                    /* withdrawals = [] */
    EMPTY_WLIST
    LDQ     x9, x19, BeaconState_next_withdrawal_index
    str     x9, [sp, #L]
    mov     x0, x19                         /* get_builder_withdrawals(state, withdrawal_index, withdrawals) */
    add     x1, sp, #L
    add     x2, x21, #16
    mov     x3, x23
    bl      lantern_get_builder_withdrawals
    cbnz    x0, 7f
    ldr     x9, [x23, #8]
    STQ     x9, x21, EXPECTED_BUILDERS      /* processed_builder_withdrawals_count */
    EXTEND_EXPECTED_LIST x23
    MOVQ    x9, 2 * SWEEP_BYTES
    sub     x9, x22, x9
    str     x9, [x20]
    mov     x0, x19                         /* get_pending_partial_withdrawals(state, withdrawal_index, withdrawals) */
    mov     x1, x23
    add     x2, x21, #16
    mov     x3, x20
    mov     x4, x24
    bl      lantern_get_pending_partial_withdrawals
    cbnz    x0, 7f
    ldr     x9, [x24, #8]
    str     x9, [x21]                       /* processed_partial_withdrawals_count */
    EXTEND_EXPECTED_LIST x24
    MOVQ    x9, 2 * SWEEP_BYTES
    sub     x9, x22, x9
    str     x9, [x20]
    mov     x0, x19                         /* get_builders_sweep_withdrawals(state, withdrawal_index, withdrawals) */
    mov     x1, x24
    add     x2, x21, #16
    mov     x3, x20
    mov     x4, x23
    bl      lantern_get_builders_sweep_withdrawals
    cbnz    x0, 7f
    ldr     x9, [x23, #8]
    STQ     x9, x21, EXPECTED_BUILDERS + 8  /* processed_builders_sweep_count */
    EXTEND_EXPECTED_LIST x23
    MOVQ    x9, 2 * SWEEP_BYTES
    sub     x9, x22, x9
    str     x9, [x20]
    mov     x0, x19                         /* get_validators_sweep_withdrawals(state, withdrawal_index, withdrawals) */
    mov     x1, x23
    add     x2, x21, #16
    mov     x3, x20
    mov     x4, x24
    bl      lantern_get_validators_sweep_withdrawals
    cbnz    x0, 7f
    ldr     x9, [x24, #8]
    str     x9, [x21, #8]                   /* processed_validators_sweep_count */
    EXTEND_EXPECTED_LIST x24
    mov     x0, #LANTERN_OK
7:  str     x22, [x20]
    LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END get_expected_withdrawals
.else
/* x19 state, x20 scratch, x21 out, x22 scratch size, x23 the partial sweep, x24 the validator sweep. Locals: L withdrawal index. */
SPEC_FUNCTION get_expected_withdrawals
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x22, [x20]
    MOVQ    x9, EXPECTED_SCRATCH
    cmp     x22, x9
    b.lo    9f
    MOVQ    x9, SWEEP_BYTES
    sub     x10, x22, x9
    add     x23, x20, x10
    sub     x10, x10, x9
    add     x24, x20, x10
    add     x9, x21, #16                    /* withdrawals = [] */
    MOVQ    x10, WLIST_BYTES
    str     x10, [x9, #LIST_SIZE]
    mov     x10, #LIST_FIXED
    str     x10, [x9, #LIST_OFFSET]
    str     xzr, [x9, #LIST_COUNT]
    LDQ     x9, x19, BeaconState_next_withdrawal_index
    str     x9, [sp, #L]
.if FORK >= FORK_ELECTRA
    MOVQ    x9, 2 * SWEEP_BYTES
    sub     x9, x22, x9
    str     x9, [x20]
    mov     x0, x19                         /* get_pending_partial_withdrawals(state, withdrawal_index, withdrawals) */
    add     x1, sp, #L
    add     x2, x21, #16
    mov     x3, x20
    mov     x4, x23
    bl      lantern_get_pending_partial_withdrawals
    cbnz    x0, 7f
    EXTEND_EXPECTED_LIST x23
.else
    str     xzr, [x23, #8]                  /* no partial withdrawals before electra */
.endif
    MOVQ    x9, 2 * SWEEP_BYTES
    sub     x9, x22, x9
    str     x9, [x20]
    mov     x0, x19                         /* get_validators_sweep_withdrawals(state, withdrawal_index, withdrawals) */
.if FORK >= FORK_ELECTRA
    mov     x1, x23
.else
    add     x1, sp, #L
.endif
    add     x2, x21, #16
    mov     x3, x20
    mov     x4, x24
    bl      lantern_get_validators_sweep_withdrawals
    cbnz    x0, 7f
    EXTEND_EXPECTED_LIST x24
    ldr     x9, [x23, #8]
    str     x9, [x21]                       /* processed_partial_withdrawals_count */
    ldr     x9, [x24, #8]
    str     x9, [x21, #8]                   /* processed_sweep_withdrawals_count */
    mov     x0, #LANTERN_OK
7:  LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END get_expected_withdrawals
.endif

/* ---------------------------------------------------------------- Applying withdrawals */

/* Validate every target before writing any balance. Apply in list order
 * so repeated targets see the result of the preceding withdrawal. */
.if (Withdrawal_validator_index != 8) || (Withdrawal_amount != 40) || (LIST_FIXED != 24)
.error "unexpected withdrawal layout"
.endif
.if FORK >= FORK_GLOAS
.if (Builder__mem != 96) || (Builder_balance != 72) || (BUILDER_INDEX_FLAG != 1 << 40)
.error "unexpected builder layout"
.endif
.endif
SPEC_LEAF apply_withdrawals
    ldr     x2, [x1, #LIST_COUNT]
    cbz     x2, 8f
    add     x5, x0, #(BeaconState_balances >> 12), lsl #12
    ldr     x8, [x5, #((BeaconState_balances+8) & 4095)]
    ldr     x9, [x5, #(BeaconState_balances & 4095)]
    add     x9, x0, x9
.if FORK >= FORK_GLOAS
    add     x5, x0, #(BeaconState_builders >> 12), lsl #12
    ldr     x12, [x5, #((BeaconState_builders+8) & 4095)]
    ldr     x11, [x5, #(BeaconState_builders & 4095)]
    add     x11, x0, x11
    add     x11, x11, #Builder_balance
    mov     x10, #BUILDER_INDEX_FLAG
    mov     x14, #Builder__mem
.endif
    mov     x3, x1
1:  ldr     x6, [x3, #(LIST_FIXED+Withdrawal_validator_index)]
.if FORK >= FORK_GLOAS
    and     x7, x6, x10
    cbnz    x7, 6f
.endif
    cmp     x6, x8
    b.hs    9f
2:  add     x3, x3, #Withdrawal__mem
    sub     x2, x2, #1
    cbnz    x2, 1b
    ldr     x2, [x1, #LIST_COUNT]
3:  ldr     x6, [x1, #(LIST_FIXED+Withdrawal_validator_index)]
.if FORK >= FORK_GLOAS
    and     x7, x6, x10
    cbnz    x7, 7f
.endif
    add     x6, x9, x6, lsl #3
4:  ldr     x7, [x6]
    ldr     x13, [x1, #(LIST_FIXED+Withdrawal_amount)]
    subs    x7, x7, x13
    csel    x7, x7, xzr, hs
    str     x7, [x6]
    add     x1, x1, #Withdrawal__mem
    sub     x2, x2, #1
    cbnz    x2, 3b
8:  mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    ret
.if FORK >= FORK_GLOAS
6:  sub     x6, x6, x10
    cmp     x6, x12
    b.lo    2b
    b       9b
7:  sub     x6, x6, x10
    madd    x6, x6, x14, x11
    b       4b
.endif
SPEC_END apply_withdrawals

SPEC_LEAF update_next_withdrawal_index
    ldr     x2, [x1, #LIST_COUNT]
    cbz     x2, 1f
    sub     x2, x2, #1
    mov     x3, #Withdrawal__mem
    madd    x3, x2, x3, x1
    ldr     x3, [x3, #(LIST_FIXED + Withdrawal_index)]
    add     x3, x3, #1
    STQ     x3, x0, BeaconState_next_withdrawal_index
1:  RETURN_OK
SPEC_END update_next_withdrawal_index

.if FORK >= FORK_ELECTRA
/* Drop at most the live count, exactly as ETHLIB Array.extract does.
 * The suffix moves left, so reading in increasing address order is safe. */
SPEC_LEAF update_pending_partial_withdrawals
    ldr     x9, [x1]
    cbz     x9, 3f
    add     x10, x0, #(BeaconState_pending_partial_withdrawals >> 12), lsl #12
    ldr     x11, [x10, #((BeaconState_pending_partial_withdrawals & 4095) + 8)]
    cmp     x9, x11
    b.hs    2f
    sub     x11, x11, x9
    str     x11, [x10, #((BeaconState_pending_partial_withdrawals & 4095) + 8)]
    ldr     x12, [x10, #(BeaconState_pending_partial_withdrawals & 4095)]
    add     x12, x0, x12
    mov     x13, #PendingPartialWithdrawal__mem
    madd    x13, x9, x13, x12
1:  ldr     x14, [x13, #0]
    str     x14, [x12, #0]
    ldr     x14, [x13, #8]
    str     x14, [x12, #8]
    ldr     x14, [x13, #16]
    str     x14, [x12, #16]
    add     x13, x13, #PendingPartialWithdrawal__mem
    add     x12, x12, #PendingPartialWithdrawal__mem
    sub     x11, x11, #1
    cbnz    x11, 1b
    RETURN_OK
2:  str     xzr, [x10, #((BeaconState_pending_partial_withdrawals & 4095) + 8)]
3:  RETURN_OK
SPEC_END update_pending_partial_withdrawals
.endif

.if FORK >= FORK_GLOAS
/* x0 = LANTERN_BUFFER_TOO_SMALL when the state's part has no room for the withdrawals. */
SPEC_LEAF update_payload_expected_withdrawals
    add     x4, x0, #(BeaconState_payload_expected_withdrawals >> 12), lsl #12
    ldr     x5, [x4, #(BeaconState_payload_expected_withdrawals & 4095)]
    ldr     x6, [x0]
    ldr     x9, [x1, #LIST_COUNT]
    sub     x8, x6, x5
    mov     x7, #Withdrawal__mem
    mul     x7, x9, x7
    cmp     x8, x7
    b.lo    9f
    str     x9, [x4, #((BeaconState_payload_expected_withdrawals+8) & 4095)]
    add     x5, x0, x5
    add     x8, x1, #LIST_FIXED
    lsr     x7, x7, #3
    cbz     x7, 2f
1:  ldr     x10, [x8]
    str     x10, [x5]
    add     x5, x5, #8
    add     x8, x8, #8
    sub     x7, x7, #1
    cbnz    x7, 1b
2:  mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
SPEC_END update_payload_expected_withdrawals

/* Drop at most the live count, exactly as ETHLIB Array.extract does.
 * The suffix moves left, so reading in increasing address order is safe. */
SPEC_LEAF update_builder_pending_withdrawals
    ldr     x9, [x1]
    cbz     x9, 3f
    add     x10, x0, #(BeaconState_builder_pending_withdrawals >> 12), lsl #12
    ldr     x11, [x10, #((BeaconState_builder_pending_withdrawals & 4095) + 8)]
    cmp     x9, x11
    b.hs    2f
    sub     x11, x11, x9
    str     x11, [x10, #((BeaconState_builder_pending_withdrawals & 4095) + 8)]
    ldr     x12, [x10, #(BeaconState_builder_pending_withdrawals & 4095)]
    add     x12, x0, x12
    mov     x13, #BuilderPendingWithdrawal__mem
    madd    x13, x9, x13, x12
1:  ldr     x14, [x13, #0]
    str     x14, [x12, #0]
    ldr     x14, [x13, #8]
    str     x14, [x12, #8]
    ldr     x14, [x13, #16]
    str     x14, [x12, #16]
    ldr     x14, [x13, #24]
    str     x14, [x12, #24]
    ldr     x14, [x13, #32]
    str     x14, [x12, #32]
    add     x13, x13, #BuilderPendingWithdrawal__mem
    add     x12, x12, #BuilderPendingWithdrawal__mem
    sub     x11, x11, #1
    cbnz    x11, 1b
    RETURN_OK
2:  str     xzr, [x10, #((BeaconState_builder_pending_withdrawals & 4095) + 8)]
3:  RETURN_OK
SPEC_END update_builder_pending_withdrawals

SPEC_LEAF update_next_withdrawal_builder_index
    LDQ     x4, x0, BeaconState_builders + 8
    cbz     x4, 1f                          /* if len(state.builders) > 0: */
    LDQ     x3, x0, BeaconState_next_withdrawal_builder_index
    ldr     x5, [x1]
    adds    x3, x3, x5                      /* next_index = state.next_withdrawal_builder_index + processed_builders_sweep_count */
    b.cs    9f
    udiv    x5, x3, x4
    msub    x3, x5, x4, x3
    STQ     x3, x0, BeaconState_next_withdrawal_builder_index
1:  RETURN_OK
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END update_next_withdrawal_builder_index
.endif

SPEC_LEAF update_next_withdrawal_validator_index
    LDQ     x4, x0, BeaconState_validators + 8
    ldr     x2, [x1, #LIST_COUNT]
    cmp     x2, #MAX_WITHDRAWALS_PER_PAYLOAD
    b.ne    1f
    sub     x2, x2, #1                      /* (withdrawals[-1].validator_index + 1) % len(state.validators) */
    mov     x3, #Withdrawal__mem
    madd    x3, x2, x3, x1
    ldr     x3, [x3, #(LIST_FIXED + Withdrawal_validator_index)]
    add     x3, x3, #1
    b       2f
1:  LDQ     x3, x0, BeaconState_next_withdrawal_validator_index
    MOVQ    x5, MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP
    add     x3, x3, x5
2:  udiv    x5, x3, x4
    msub    x3, x5, x4, x3
    STQ     x3, x0, BeaconState_next_withdrawal_validator_index
    RETURN_OK
SPEC_END update_next_withdrawal_validator_index

/* ---------------------------------------------------------------- process_withdrawals */

.if FORK >= FORK_GLOAS
/*
 * (state, config, scratch, result). x19 state, x21 scratch, x22 result, x23 expected, x24 scratch size.
 * update_payload_expected_withdrawals runs before apply_withdrawals: it reads only the expected
 * list, so the order gives the same state, and its room check comes before any change.
 */
SPEC_FUNCTION process_withdrawals
    ENTER 16
    mov     x19, x0
    mov     x21, x2
    mov     x22, x3
    ldr     x24, [x21]
    MOVQ    x9, EXPECTED_SCRATCH + EXPECTED_BYTES
    cmp     x24, x9
    b.lo    9f
    str     xzr, [x22]
    ADDQ    x14, x19, BeaconState_latest_block_hash /* the parent block is empty: return */
    PART    x15, x11, x19, BeaconState_latest_execution_payload_bid
    add     x15, x15, #ExecutionPayloadBid_block_hash
    NE32    x14, x15, 8f
    MOVQ    x9, EXPECTED_BYTES
    sub     x9, x24, x9
    add     x23, x21, x9
    str     x9, [x21]
    mov     x0, x19                         /* expected = get_expected_withdrawals(state) */
    mov     x1, x21
    mov     x2, x23
    bl      lantern_get_expected_withdrawals
    CHECK_STATUS x22, 7f, 8f
    mov     x0, x19                         /* update_payload_expected_withdrawals(state, expected.withdrawals) */
    add     x1, x23, #16
    bl      lantern_update_payload_expected_withdrawals
    cbnz    x0, 7f
    mov     x0, x19                         /* apply_withdrawals(state, expected.withdrawals) */
    add     x1, x23, #16
    bl      lantern_apply_withdrawals
    CHECK_STATUS x22, 7f, 8f
    mov     x0, x19
    add     x1, x23, #16
    bl      lantern_update_next_withdrawal_index
    mov     x0, x19
    ADDQ    x1, x23, EXPECTED_BUILDERS      /* processed_builder_withdrawals_count */
    bl      lantern_update_builder_pending_withdrawals
    mov     x0, x19
    mov     x1, x23                         /* processed_partial_withdrawals_count */
    bl      lantern_update_pending_partial_withdrawals
    mov     x0, x19
    ADDQ    x1, x23, EXPECTED_BUILDERS + 8  /* processed_builders_sweep_count */
    bl      lantern_update_next_withdrawal_builder_index
    CHECK_STATUS x22, 7f, 8f
    mov     x0, x19
    add     x1, x23, #16
    bl      lantern_update_next_withdrawal_validator_index
8:  mov     x0, #LANTERN_OK
7:  str     x24, [x21]
    LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END process_withdrawals
.else
/* x19 state, x20 payload, x21 scratch, x22 result, x23 expected, x24 scratch size. */
SPEC_FUNCTION process_withdrawals
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x3
    mov     x22, x4
    ldr     x24, [x21]
    MOVQ    x9, EXPECTED_SCRATCH + SWEEP_BYTES
    cmp     x24, x9
    b.lo    9f
    MOVQ    x9, SWEEP_BYTES
    sub     x9, x24, x9
    add     x23, x21, x9
    str     x9, [x21]
    mov     x0, x19                         /* expected = get_expected_withdrawals(state) */
    mov     x1, x21
    mov     x2, x23
    bl      lantern_get_expected_withdrawals
    CHECK_STATUS x22, 7f, 8f
    PART    x9, x10, x20, ExecutionPayload_withdrawals  /* assert list(payload.withdrawals) == expected.withdrawals */
    ldr     x11, [x23, #(16 + LIST_COUNT)]
    cmp     x10, x11
    b.ne    6f
    add     x12, x23, #(16 + LIST_FIXED)
1:  cbz     x10, 2f
    ldp     x13, x14, [x9]                  /* index, validator_index */
    ldp     x15, x16, [x12]
    cmp     x13, x15
    ccmp    x14, x16, #0, eq
    b.ne    6f
    ldp     x13, x14, [x9, #Withdrawal_address]     /* address: 20 bytes */
    ldp     x15, x16, [x12, #Withdrawal_address]
    cmp     x13, x15
    ccmp    x14, x16, #0, eq
    b.ne    6f
    ldr     w13, [x9, #(Withdrawal_address + 16)]
    ldr     w15, [x12, #(Withdrawal_address + 16)]
    cmp     w13, w15
    b.ne    6f
    ldr     x13, [x9, #Withdrawal_amount]
    ldr     x15, [x12, #Withdrawal_amount]
    cmp     x13, x15
    b.ne    6f
    add     x9, x9, #Withdrawal__mem
    add     x12, x12, #Withdrawal__mem
    sub     x10, x10, #1
    b       1b
2:  mov     x0, x19
    add     x1, x23, #16
    bl      lantern_apply_withdrawals
    CHECK_STATUS x22, 7f, 8f
    mov     x0, x19
    add     x1, x23, #16
    bl      lantern_update_next_withdrawal_index
.if FORK >= FORK_ELECTRA
    mov     x0, x19
    mov     x1, x23                         /* processed_partial_withdrawals_count */
    bl      lantern_update_pending_partial_withdrawals
.endif
    mov     x0, x19
    add     x1, x23, #16
    bl      lantern_update_next_withdrawal_validator_index
    str     xzr, [x22]
8:  mov     x0, #LANTERN_OK
7:  LEAVE 16
6:  mov     x9, #LANTERN_INVALID_WITHDRAWALS
    str     x9, [x22]
    mov     x0, #LANTERN_OK
    LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END process_withdrawals
.endif
