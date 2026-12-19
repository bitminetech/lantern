/*
 * Withdrawals, RISC-V. Requirements: docs/reference/block-processing.md.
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
    lbu     a2, Validator_withdrawal_credentials(a0)
    addi    a2, a2, -ETH1_ADDRESS_WITHDRAWAL_PREFIX
    seqz    a2, a2
    sd      a2, 0(a1)
    RETURN_OK
SPEC_END has_eth1_withdrawal_credential

.if FORK >= FORK_ELECTRA
/* Locals: sp+0 validator, sp+8 out, sp+16 the eth1 flag. */
SPEC_FUNCTION has_execution_withdrawal_credential
    FRAME 32
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    addi    a1, sp, 16
    call    lantern_has_eth1_withdrawal_credential
    ld      t0, 16(sp)
    bnez    t0, 1f
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    call    lantern_has_compounding_withdrawal_credential
    UNFRAME 32
1:  ld      a1, 8(sp)
    sd      t0, 0(a1)
    li      a0, LANTERN_OK
    UNFRAME 32
SPEC_END has_execution_withdrawal_credential
.endif

/* Before electra the two predicates take has_eth1_withdrawal_credential and MAX_EFFECTIVE_BALANCE. */
.if FORK >= FORK_ELECTRA
.macro WITHDRAWAL_CREDENTIAL
    call    lantern_has_execution_withdrawal_credential
.endm
.else
.macro WITHDRAWAL_CREDENTIAL
    call    lantern_has_eth1_withdrawal_credential
.endm
.endif

/* Locals: sp+0 validator, sp+8 balance, sp+16 epoch, sp+24 out, sp+32 the credential flag. */
SPEC_FUNCTION is_fully_withdrawable_validator
    FRAME 48
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    sd      a3, 24(sp)
    addi    a1, sp, 32
    WITHDRAWAL_CREDENTIAL
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    ld      a2, 16(sp)
    ld      a3, 24(sp)
    ld      t0, 32(sp)
    ld      t1, Validator_withdrawable_epoch(a0)
    ld      t2, 0(a2)
    bleu    t1, t2, 1f                      # withdrawable_epoch <= epoch
    li      t0, 0
1:  ld      t1, 0(a1)
    bnez    t1, 2f                          # and balance > 0
    li      t0, 0
2:  sd      t0, 0(a3)
    li      a0, LANTERN_OK
    UNFRAME 48
SPEC_END is_fully_withdrawable_validator

/* Locals: sp+0 validator, sp+8 balance, sp+16 out, sp+24 max effective balance, sp+32 the credential flag. */
SPEC_FUNCTION is_partially_withdrawable_validator
    FRAME 48
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
.if FORK >= FORK_ELECTRA
    addi    a1, sp, 24
    call    lantern_get_max_effective_balance
.else
    li      t0, MAX_EFFECTIVE_BALANCE
    sd      t0, 24(sp)
.endif
    ld      a0, 0(sp)
    addi    a1, sp, 32
    WITHDRAWAL_CREDENTIAL
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    ld      t0, 32(sp)                      # has_execution_withdrawal_credential
    ld      t1, 24(sp)                      # max_effective_balance
    ld      t2, Validator_effective_balance(a0)
    beq     t2, t1, 1f                      # has_max_effective_balance
    li      t0, 0
1:  ld      t2, 0(a1)
    bgtu    t2, t1, 2f                      # has_excess_balance
    li      t0, 0
2:  ld      a2, 16(sp)
    sd      t0, 0(a2)
    li      a0, LANTERN_OK
    UNFRAME 48
SPEC_END is_partially_withdrawable_validator

.if FORK >= FORK_ELECTRA
SPEC_LEAF is_eligible_for_partial_withdrawals
    ld      a3, Validator_exit_epoch(a0)
    ld      a4, Validator_effective_balance(a0)
    ld      a5, 0(a1)
    li      a6, MIN_ACTIVATION_BALANCE
    li      t0, 0
    addi    a3, a3, 1                       # exit_epoch == FAR_FUTURE_EPOCH
    bnez    a3, 1f
    bltu    a4, a6, 1f                      # and effective_balance >= MIN_ACTIVATION_BALANCE
    sltu    t0, a6, a5                      # and balance > MIN_ACTIVATION_BALANCE
1:  sd      t0, 0(a2)
    RETURN_OK
SPEC_END is_eligible_for_partial_withdrawals

SPEC_LEAF get_pending_balance_to_withdraw
    ld      a3, 0(a1)
    PART    a4, a5, a0, BeaconState_pending_partial_withdrawals
    li      a6, 0
1:  beqz    a5, 3f
    ld      t0, PendingPartialWithdrawal_validator_index(a4)
    bne     t0, a3, 2f
    ld      t0, PendingPartialWithdrawal_amount(a4)
    add     t1, a6, t0
    bltu    t1, a6, 4f
    mv      a6, t1
2:  addi    a4, a4, PendingPartialWithdrawal__mem
    addi    a5, a5, -1
    j       1b
3:  sd      a6, 0(a2)
    RETURN_OK
4:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_pending_balance_to_withdraw
.endif

/* ---------------------------------------------------------------- Expected withdrawals */

SPEC_LEAF get_balance_after_withdrawals
    ld      a4, 0(a1)                       # validator_index
    ld      a5, LIST_COUNT(a2)
    addi    a6, a2, LIST_FIXED
    li      t0, 0                           # withdrawn
1:  beqz    a5, 3f
    ld      t1, Withdrawal_validator_index(a6)
    bne     t1, a4, 2f
    ld      t1, Withdrawal_amount(a6)
    add     t2, t0, t1
    bltu    t2, t0, 4f
    mv      t0, t2
2:  addi    a6, a6, Withdrawal__mem
    addi    a5, a5, -1
    j       1b
3:  PART    t1, t2, a0, BeaconState_balances
    slli    t2, a4, 3
    add     t1, t1, t2
    ld      t1, 0(t1)
    bltu    t1, t0, 4f                      # state.balances[validator_index] - withdrawn
    sub     t1, t1, t0
    sd      t1, 0(a3)
    RETURN_OK
4:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_balance_after_withdrawals

/* Construct all = prior ++ new in a separate WLIST_BYTES buffer.
 * Copy a complete Withdrawal at a time, including its layout padding. */
LOCAL_FUNCTION lantern_concat_withdrawals
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    li      t0, WLIST_BYTES
    sd      t0, LIST_SIZE(a2)
    li      t0, LIST_FIXED
    sd      t0, LIST_OFFSET(a2)
    ld      t2, LIST_COUNT(a0)
    ld      t1, LIST_COUNT(a1)
    add     t0, t2, t1
    sd      t0, LIST_COUNT(a2)
    addi    a4, a2, LIST_FIXED
    addi    a5, a0, LIST_FIXED
    beqz    t2, 2f
1:  ld      t1, 0(a5)
    sd      t1, 0(a4)
    ld      t1, 8(a5)
    sd      t1, 8(a4)
    ld      t1, 16(a5)
    sd      t1, 16(a4)
    ld      t1, 24(a5)
    sd      t1, 24(a4)
    ld      t1, 32(a5)
    sd      t1, 32(a4)
    ld      t1, 40(a5)
    sd      t1, 40(a4)
    addi    a5, a5, Withdrawal__mem
    addi    a4, a4, Withdrawal__mem
    addi    t2, t2, -1
    bnez    t2, 1b
2:  ld      t2, LIST_COUNT(a1)
    addi    a5, a1, LIST_FIXED
    beqz    t2, 4f
3:  ld      t1, 0(a5)
    sd      t1, 0(a4)
    ld      t1, 8(a5)
    sd      t1, 8(a4)
    ld      t1, 16(a5)
    sd      t1, 16(a4)
    ld      t1, 24(a5)
    sd      t1, 24(a4)
    ld      t1, 32(a5)
    sd      t1, 32(a4)
    ld      t1, 40(a5)
    sd      t1, 40(a4)
    addi    a5, a5, Withdrawal__mem
    addi    a4, a4, Withdrawal__mem
    addi    t2, t2, -1
    bnez    t2, 3b
4:  li      a0, LANTERN_OK
    ret
    .option pop
END_FUNCTION lantern_concat_withdrawals

/* The expected list already owns its prefix. Append only the new sweep
 * instead of passing the same buffer as both input and output. */
.macro EXTEND_EXPECTED_LIST sweep
    ld      t0, (16 + LIST_COUNT)(s3)
    ld      t1, (16 + LIST_COUNT)(\sweep)
    beqz    t1, 92f
    add     t2, t0, t1
    sd      t2, (16 + LIST_COUNT)(s3)
    li      t2, Withdrawal__mem
    mul     t0, t0, t2
    add     t0, t0, s3
    addi    t0, t0, (16 + LIST_FIXED)
    addi    t2, \sweep, (16 + LIST_FIXED)
91: ld      t3, 0(t2)
    sd      t3, 0(t0)
    ld      t3, 8(t2)
    sd      t3, 8(t0)
    ld      t3, 16(t2)
    sd      t3, 16(t0)
    ld      t3, 24(t2)
    sd      t3, 24(t0)
    ld      t3, 32(t2)
    sd      t3, 32(t0)
    ld      t3, 40(t2)
    sd      t3, 40(t0)
    addi    t2, t2, Withdrawal__mem
    addi    t0, t0, Withdrawal__mem
    addi    t1, t1, -1
    bnez    t1, 91b
92:
.endm

/* Pointers to withdrawals, withdrawal index, validator index, validator and amount.
 * Fail before writing if ETHLIB cannot advance the withdrawal index. */
LOCAL_FUNCTION lantern_append_withdrawal
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, 0(a1)
    addi    t1, t0, 1
    beq     t1, zero, 8f
    ld      t1, LIST_COUNT(a0)
    add     t2, t1, t1
    add     t2, t2, t1
    slli    t2, t2, 4
    add     t2, a0, t2
    sd      t0, (LIST_FIXED + Withdrawal_index)(t2)
    ld      t0, 0(a2)
    sd      t0, (LIST_FIXED + Withdrawal_validator_index)(t2)
    sd      zero, (LIST_FIXED + Withdrawal_address + 16)(t2)
    .irp off, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19
    lbu     t0, (Validator_withdrawal_credentials + 12 + \off)(a3)
    sb      t0, (LIST_FIXED + Withdrawal_address + \off)(t2)
    .endr
    ld      t0, 0(a4)
    sd      t0, (LIST_FIXED + Withdrawal_amount)(t2)
    addi    t1, t1, 1
    sd      t1, LIST_COUNT(a0)
    .option pop
    li      a0, LANTERN_OK
    ret
8:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_append_withdrawal

.if FORK >= FORK_GLOAS
/* Pointers to withdrawals, withdrawal index, validator index, 20-byte execution address and amount.
 * Fail before writing if ETHLIB cannot advance the withdrawal index. */
LOCAL_FUNCTION lantern_append_address_withdrawal
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, 0(a1)
    addi    t1, t0, 1
    beq     t1, zero, 8f
    ld      t1, LIST_COUNT(a0)
    add     t2, t1, t1
    add     t2, t2, t1
    slli    t2, t2, 4
    add     t2, a0, t2
    sd      t0, (LIST_FIXED + Withdrawal_index)(t2)
    ld      t0, 0(a2)
    sd      t0, (LIST_FIXED + Withdrawal_validator_index)(t2)
    sd      zero, (LIST_FIXED + Withdrawal_address + 16)(t2)
    .irp off, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19
    lbu     t0, (0 + \off)(a3)
    sb      t0, (LIST_FIXED + Withdrawal_address + \off)(t2)
    .endr
    ld      t0, 0(a4)
    sd      t0, (LIST_FIXED + Withdrawal_amount)(t2)
    addi    t1, t1, 1
    sd      t1, LIST_COUNT(a0)
    .option pop
    li      a0, LANTERN_OK
    ret
8:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_append_address_withdrawal

/* An empty Withdrawals value at reg. Uses t1. */
.macro EMPTY_WLIST reg
    li      t1, WLIST_BYTES
    sd      t1, LIST_SIZE(\reg)
    li      t1, LIST_FIXED
    sd      t1, LIST_OFFSET(\reg)
    sd      zero, LIST_COUNT(\reg)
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
    .option push
    .option norvc
    ld      a4, LIST_COUNT(a2)
    addi    a2, zero, (MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    bltu    a2, a4, 8f
    sub     a2, a2, a4
    lui     a5, ((BeaconState_builder_pending_withdrawals + 2048) >> 12)
    addi    a5, a5, (((BeaconState_builder_pending_withdrawals + 2048) & 4095) - 2048)
    add     a5, a0, a5
    ld      a4, 8(a5)
    bltu    a2, a4, 1f
    addi    a2, a4, 0
1:  ld      a1, 0(a1)
    addi    a4, zero, -1
    sub     a4, a4, a1
    bltu    a4, a2, 9f
    ld      a4, 0(a5)
    add     a0, a0, a4
    add     a4, a1, a2
    sd      a4, 0(a3)
    sd      a2, 8(a3)
    addi    a4, zero, WLIST_BYTES
    sd      a4, 16(a3)
    addi    a4, zero, LIST_FIXED
    sd      a4, 24(a3)
    sd      a2, 32(a3)
    addi    a5, zero, 1
    slli    a5, a5, 40
2:  beqz    a2, 3f
    sd      a1, 40(a3)
    ld      a4, 32(a0)
    or      a4, a4, a5
    sd      a4, 48(a3)
    ld      a4, 0(a0)
    sd      a4, 56(a3)
    ld      a4, 8(a0)
    sd      a4, 64(a3)
    lwu     a4, 16(a0)
    sd      a4, 72(a3)
    ld      a4, 24(a0)
    sd      a4, 80(a3)
    addi    a0, a0, 40
    addi    a3, a3, 48
    addi    a1, a1, 1
    addi    a2, a2, -1
    j       2b
3:  li      a0, 0
    ret
8:  li      a0, LANTERN_INVALID_WITHDRAWALS_LIMIT
    ret
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
    .option pop
SPEC_END get_builder_withdrawals

/* (state, builder_index, withdrawals, out). */
SPEC_LEAF get_builder_balance_after_withdrawals
    ld      a4, 0(a1)
    PART    a5, a6, a0, BeaconState_builders
    bgeu    a4, a6, 5f
    li      a6, Builder__mem
    mul     a6, a4, a6
    add     a5, a5, a6
    li      t0, BUILDER_INDEX_FLAG
    or      a4, a4, t0                      # validator_index = convert_builder_index_to_validator_index(builder_index)
    ld      a6, LIST_COUNT(a2)
    addi    a7, a2, LIST_FIXED
    li      t0, 0                           # withdrawn
1:  beqz    a6, 3f
    ld      t1, Withdrawal_validator_index(a7)
    bne     t1, a4, 2f
    ld      t1, Withdrawal_amount(a7)
    add     t2, t0, t1
    bltu    t2, t0, 4f
    mv      t0, t2
2:  addi    a7, a7, Withdrawal__mem
    addi    a6, a6, -1
    j       1b
3:  ld      t1, Builder_balance(a5)         # saturating_sub(state.builders[builder_index].balance, withdrawn)
    sub     t2, t1, t0
    bgeu    t1, t0, 31f
    li      t2, 0
31: sd      t2, 0(a3)
    RETURN_OK
4:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
5:  li      a0, LANTERN_INVALID_VALIDATOR_INDEX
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
    .option push
    .option norvc
    ld      t0, 0(a3)
    addi    t6, zero, SWEEP_SCRATCH
    bltu    t0, t6, 91f
    ld      t3, LIST_COUNT(a2)
    addi    t6, zero, (MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    bltu    t6, t3, 92f
    ld      t0, 0(a1)
    sd      t0, 0(a4)
    sd      zero, 8(a4)
    addi    t0, zero, WLIST_BYTES
    sd      t0, 16(a4)
    addi    t0, zero, LIST_FIXED
    sd      t0, 24(a4)
    sd      zero, 32(a4)
    lui     t1, ((BeaconState_builders + 2048) >> 12)
    addi    t1, t1, (((BeaconState_builders + 2048) & 4095) - 2048)
    add     t1, a0, t1
    ld      a5, 16(t1)
    ld      t2, 8(t1)
    li      t4, MAX_BUILDERS_PER_WITHDRAWALS_SWEEP
    ld      t5, BeaconState_slot(a0)
    srli    t5, t5, LOG2_SLOTS_PER_EPOCH
1:  ld      t0, 8(a4)
    bgeu    t0, t4, 90f
    bgeu    t0, t2, 90f
    ld      t0, 32(a4)
    add     t0, t0, t3
    bgeu    t0, t6, 90f
    bgeu    a5, t2, 93f
    addi    a7, zero, 1
    slli    a7, a7, 40
    or      a7, a5, a7
    li      a1, 0
    mv      a3, a2
    mv      a6, t3
2:  beqz    a6, 3f
    ld      t0, 32(a3)
    bne     t0, a7, 21f
    ld      t0, 64(a3)
    add     a1, a1, t0
    bltu    a1, t0, 94f
21: addi    a3, a3, 48
    addi    a6, a6, -1
    j       2b
3:  ld      a6, 32(a4)
    mv      a3, a4
4:  beqz    a6, 5f
    ld      t0, 48(a3)
    bne     t0, a7, 41f
    ld      t0, 80(a3)
    add     a1, a1, t0
    bltu    a1, t0, 94f
41: addi    a3, a3, 48
    addi    a6, a6, -1
    j       4b
5:  ld      a3, 0(t1)
    add     a3, a0, a3
    slli    t0, a5, 5
    add     a3, a3, t0
    add     t0, t0, t0
    add     a3, a3, t0
    ld      t0, Builder_withdrawable_epoch(a3)
    bltu    t5, t0, 7f
    ld      t0, Builder_balance(a3)
    bgeu    a1, t0, 7f
    sub     a1, t0, a1
    ld      t0, 32(a4)
    slli    t0, t0, 4
    add     a6, a4, t0
    add     t0, t0, t0
    add     a6, a6, t0
    ld      t0, 0(a4)
    addi    t0, t0, 1
    beqz    t0, 94f
    addi    t0, t0, -1
    sd      t0, 40(a6)
    addi    t0, t0, 1
    sd      t0, 0(a4)
    sd      a7, 48(a6)
    sd      a1, 80(a6)
    sd      zero, 72(a6)
    .irp b, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    lbu     t0, (49 + \b)(a3)
    sb      t0, (56 + \b)(a6)
    .endr
    ld      t0, 32(a4)
    addi    t0, t0, 1
    sd      t0, 32(a4)
7:  addi    a5, a5, 1
    bltu    a5, t2, 8f
    li      a5, 0
8:  ld      t0, 8(a4)
    addi    t0, t0, 1
    sd      t0, 8(a4)
    j       1b
90: li      a0, 0
    ret
91: li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
92: li      a0, LANTERN_INVALID_WITHDRAWALS_LIMIT
    ret
93: li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    ret
94: li      a0, LANTERN_INVALID_OVERFLOW
    ret
    .option pop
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
    .option push
    .option norvc
    ld      t0, 0(a3)
    addi    t6, zero, SWEEP_SCRATCH
    bltu    t0, t6, 91f
    ld      t3, LIST_COUNT(a2)
    addi    t6, zero, (MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    bltu    t6, t3, 92f
    ld      t0, 0(a1)
    sd      t0, 0(a4)
    sd      zero, 8(a4)
    addi    t0, zero, WLIST_BYTES
    sd      t0, 16(a4)
    addi    t0, zero, LIST_FIXED
    sd      t0, 24(a4)
    sd      zero, 32(a4)
    lui     t1, ((BeaconState_validators + 2048) >> 12)
    addi    t1, t1, (((BeaconState_validators + 2048) & 4095) - 2048)
    add     t1, a0, t1
    lui     a5, ((BeaconState_pending_partial_withdrawals + 2048) >> 12)
    addi    a5, a5, (((BeaconState_pending_partial_withdrawals + 2048) & 4095) - 2048)
    add     a5, a0, a5
    ld      t4, 8(a5)
    ld      a5, 0(a5)
    add     a5, a0, a5
    ld      t2, 8(t1)
    ld      t5, BeaconState_slot(a0)
    srli    t5, t5, LOG2_SLOTS_PER_EPOCH
1:  ld      t0, 8(a4)
    bgeu    t0, t4, 90f
    ld      t0, 32(a4)
    li      a6, MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP
    bgeu    t0, a6, 90f
    add     t0, t0, t3
    bgeu    t0, t6, 90f
    ld      t0, PendingPartialWithdrawal_withdrawable_epoch(a5)
    bltu    t5, t0, 90f
    ld      a7, PendingPartialWithdrawal_validator_index(a5)
    bgeu    a7, t2, 93f
    li      a1, 0
    mv      a3, a2
    mv      a6, t3
2:  beqz    a6, 3f
    ld      t0, 32(a3)
    bne     t0, a7, 21f
    ld      t0, 64(a3)
    add     a1, a1, t0
    bltu    a1, t0, 94f
21: addi    a3, a3, 48
    addi    a6, a6, -1
    j       2b
3:  ld      a6, 32(a4)
    mv      a3, a4
4:  beqz    a6, 5f
    ld      t0, 48(a3)
    bne     t0, a7, 41f
    ld      t0, 80(a3)
    add     a1, a1, t0
    bltu    a1, t0, 94f
41: addi    a3, a3, 48
    addi    a6, a6, -1
    j       4b
5:  ld      a3, 16(t1)
    add     a3, a0, a3
    slli    t0, a7, 3
    add     a3, a3, t0
    ld      t0, 0(a3)
    bltu    t0, a1, 94f
    sub     a1, t0, a1
    ld      a3, 0(t1)
    add     a3, a0, a3
    slli    t0, a7, 7
    add     a3, a3, t0
    ld      t0, Validator_exit_epoch(a3)
    li      a6, -1
    bne     t0, a6, 7f
    lui     a6, 477
    addi    a6, a6, -667
    slli    a6, a6, 14
    ld      t0, Validator_effective_balance(a3)
    bltu    t0, a6, 7f
    bgeu    a6, a1, 7f
    sub     a1, a1, a6
    ld      t0, PendingPartialWithdrawal_amount(a5)
    bgeu    t0, a1, 53f
    mv      a1, t0
53: ld      t0, 32(a4)
    slli    t0, t0, 4
    add     a6, a4, t0
    add     t0, t0, t0
    add     a6, a6, t0
    ld      t0, 0(a4)
    addi    t0, t0, 1
    beqz    t0, 94f
    addi    t0, t0, -1
    sd      t0, 40(a6)
    addi    t0, t0, 1
    sd      t0, 0(a4)
    sd      a7, 48(a6)
    sd      a1, 80(a6)
    sd      zero, 72(a6)
    .irp b, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    lbu     t0, (60 + \b)(a3)
    sb      t0, (56 + \b)(a6)
    .endr
    ld      t0, 32(a4)
    addi    t0, t0, 1
    sd      t0, 32(a4)
7:  addi    a5, a5, 24
    ld      t0, 8(a4)
    addi    t0, t0, 1
    sd      t0, 8(a4)
    j       1b
90: li      a0, 0
    ret
91: li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
92: li      a0, LANTERN_INVALID_WITHDRAWALS_LIMIT
    ret
93: li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    ret
94: li      a0, LANTERN_INVALID_OVERFLOW
    ret
    .option pop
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
    .option push
    .option norvc
    ld      t0, 0(a3)
    addi    t6, zero, SWEEP_SCRATCH
    bltu    t0, t6, 91f
    ld      t3, LIST_COUNT(a2)
    addi    t6, zero, (MAX_WITHDRAWALS_PER_PAYLOAD - 1)
    bltu    t6, t3, 92f
    ld      t0, 0(a1)
    sd      t0, 0(a4)
    sd      zero, 8(a4)
    addi    t0, zero, WLIST_BYTES
    sd      t0, 16(a4)
    addi    t0, zero, LIST_FIXED
    sd      t0, 24(a4)
    sd      zero, 32(a4)
    lui     t1, ((BeaconState_validators + 2048) >> 12)
    addi    t1, t1, (((BeaconState_validators + 2048) & 4095) - 2048)
    add     t1, a0, t1
    lui     a5, ((BeaconState_next_withdrawal_validator_index + 2048) >> 12)
    addi    a5, a5, (((BeaconState_next_withdrawal_validator_index + 2048) & 4095) - 2048)
    add     a5, a0, a5
    ld      a5, 0(a5)
    addi    t6, zero, MAX_WITHDRAWALS_PER_PAYLOAD
    ld      t2, 8(t1)
    li      t4, MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP
    ld      t5, BeaconState_slot(a0)
    srli    t5, t5, LOG2_SLOTS_PER_EPOCH
1:  ld      t0, 8(a4)
    bgeu    t0, t4, 90f
    bgeu    t0, t2, 90f
    ld      t0, 32(a4)
    add     t0, t0, t3
    bgeu    t0, t6, 90f
    bgeu    a5, t2, 93f
    mv      a7, a5
    li      a1, 0
    mv      a3, a2
    mv      a6, t3
2:  beqz    a6, 3f
    ld      t0, 32(a3)
    bne     t0, a7, 21f
    ld      t0, 64(a3)
    add     a1, a1, t0
    bltu    a1, t0, 94f
21: addi    a3, a3, 48
    addi    a6, a6, -1
    j       2b
3:  ld      a6, 32(a4)
    mv      a3, a4
4:  beqz    a6, 5f
    ld      t0, 48(a3)
    bne     t0, a7, 41f
    ld      t0, 80(a3)
    add     a1, a1, t0
    bltu    a1, t0, 94f
41: addi    a3, a3, 48
    addi    a6, a6, -1
    j       4b
5:  ld      a3, 16(t1)
    add     a3, a0, a3
    slli    t0, a5, 3
    add     a3, a3, t0
    ld      t0, 0(a3)
    bltu    t0, a1, 94f
    sub     a1, t0, a1
    ld      a3, 0(t1)
    add     a3, a0, a3
    slli    t0, a5, 7
    add     a3, a3, t0
    lbu     t0, Validator_withdrawal_credentials(a3)
    li      a6, 1
    beq     t0, a6, 51f
    li      a6, SWEEP_LAST_PREFIX
    bne     t0, a6, 7f
51: ld      t0, Validator_withdrawable_epoch(a3)
    bltu    t5, t0, 52f
    beqz    a1, 7f
    j       53f
52: lui     a6, 477
    addi    a6, a6, -667
    slli    a6, a6, 14
    lbu     t0, Validator_withdrawal_credentials(a3)
    addi    t0, t0, -1
    beqz    t0, 54f
    slli    a6, a6, 6
54: ld      t0, Validator_effective_balance(a3)
    bne     a6, t0, 7f
    bgeu    a6, a1, 7f
    sub     a1, a1, a6
53: ld      t0, 32(a4)
    slli    t0, t0, 4
    add     a6, a4, t0
    add     t0, t0, t0
    add     a6, a6, t0
    ld      t0, 0(a4)
    addi    t0, t0, 1
    beqz    t0, 94f
    addi    t0, t0, -1
    sd      t0, 40(a6)
    addi    t0, t0, 1
    sd      t0, 0(a4)
    sd      a7, 48(a6)
    sd      a1, 80(a6)
    sd      zero, 72(a6)
    .irp b, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    lbu     t0, (60 + \b)(a3)
    sb      t0, (56 + \b)(a6)
    .endr
    ld      t0, 32(a4)
    addi    t0, t0, 1
    sd      t0, 32(a4)
7:  addi    a5, a5, 1
    bltu    a5, t2, 8f
    li      a5, 0
8:  ld      t0, 8(a4)
    addi    t0, t0, 1
    sd      t0, 8(a4)
    j       1b
90: li      a0, 0
    ret
91: li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
92: li      a0, LANTERN_INVALID_WITHDRAWALS_LIMIT
    ret
93: li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    ret
94: li      a0, LANTERN_INVALID_OVERFLOW
    ret
    .option pop
SPEC_END get_validators_sweep_withdrawals

.if FORK >= FORK_GLOAS
/*
 * s1 state, s2 scratch, s3 out, s4 scratch size, s5 sweep A (builder withdrawals, then the
 * builders sweep), s6 sweep B (partial withdrawals, then the validators sweep). Each next call
 * takes the withdrawal index the one before returns. Locals: L withdrawal index.
 */
SPEC_FUNCTION get_expected_withdrawals
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    ld      s4, 0(s2)
    li      t0, EXPECTED_SCRATCH
    bltu    s4, t0, 9f
    li      t0, SWEEP_BYTES
    sub     t1, s4, t0
    add     s5, s2, t1
    sub     t1, t1, t0
    add     s6, s2, t1
    addi    t0, s3, 16                      # withdrawals = []
    EMPTY_WLIST t0
    LDQ     t0, s1, BeaconState_next_withdrawal_index
    sd      t0, L(sp)
    mv      a0, s1                          # get_builder_withdrawals(state, withdrawal_index, withdrawals)
    addi    a1, sp, L
    addi    a2, s3, 16
    mv      a3, s5
    call    lantern_get_builder_withdrawals
    bnez    a0, 7f
    ld      t0, 8(s5)
    STQ     t0, s3, EXPECTED_BUILDERS       # processed_builder_withdrawals_count
    EXTEND_EXPECTED_LIST s5
    li      t0, 2 * SWEEP_BYTES
    sub     t0, s4, t0
    sd      t0, 0(s2)
    mv      a0, s1                          # get_pending_partial_withdrawals(state, withdrawal_index, withdrawals)
    mv      a1, s5
    addi    a2, s3, 16
    mv      a3, s2
    mv      a4, s6
    call    lantern_get_pending_partial_withdrawals
    bnez    a0, 7f
    ld      t0, 8(s6)
    sd      t0, 0(s3)                       # processed_partial_withdrawals_count
    EXTEND_EXPECTED_LIST s6
    li      t0, 2 * SWEEP_BYTES
    sub     t0, s4, t0
    sd      t0, 0(s2)
    mv      a0, s1                          # get_builders_sweep_withdrawals(state, withdrawal_index, withdrawals)
    mv      a1, s6
    addi    a2, s3, 16
    mv      a3, s2
    mv      a4, s5
    call    lantern_get_builders_sweep_withdrawals
    bnez    a0, 7f
    ld      t0, 8(s5)
    STQ     t0, s3, EXPECTED_BUILDERS + 8   # processed_builders_sweep_count
    EXTEND_EXPECTED_LIST s5
    li      t0, 2 * SWEEP_BYTES
    sub     t0, s4, t0
    sd      t0, 0(s2)
    mv      a0, s1                          # get_validators_sweep_withdrawals(state, withdrawal_index, withdrawals)
    mv      a1, s5
    addi    a2, s3, 16
    mv      a3, s2
    mv      a4, s6
    call    lantern_get_validators_sweep_withdrawals
    bnez    a0, 7f
    ld      t0, 8(s6)
    sd      t0, 8(s3)                       # processed_validators_sweep_count
    EXTEND_EXPECTED_LIST s6
    li      a0, LANTERN_OK
7:  sd      s4, 0(s2)
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END get_expected_withdrawals
.else
/* s1 state, s2 scratch, s3 out, s4 scratch size, s5 the partial sweep, s6 the validator sweep. Locals: L withdrawal index. */
SPEC_FUNCTION get_expected_withdrawals
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    ld      s4, 0(s2)
    li      t0, EXPECTED_SCRATCH
    bltu    s4, t0, 9f
    li      t0, SWEEP_BYTES
    sub     t1, s4, t0
    add     s5, s2, t1
    sub     t1, t1, t0
    add     s6, s2, t1
    addi    t0, s3, 16                      # withdrawals = []
    li      t1, WLIST_BYTES
    sd      t1, LIST_SIZE(t0)
    li      t1, LIST_FIXED
    sd      t1, LIST_OFFSET(t0)
    sd      zero, LIST_COUNT(t0)
    LDQ     t0, s1, BeaconState_next_withdrawal_index
    sd      t0, L(sp)
.if FORK >= FORK_ELECTRA
    li      t0, 2 * SWEEP_BYTES
    sub     t0, s4, t0
    sd      t0, 0(s2)
    mv      a0, s1                          # get_pending_partial_withdrawals(state, withdrawal_index, withdrawals)
    addi    a1, sp, L
    addi    a2, s3, 16
    mv      a3, s2
    mv      a4, s5
    call    lantern_get_pending_partial_withdrawals
    bnez    a0, 7f
    EXTEND_EXPECTED_LIST s5
.else
    sd      zero, 8(s5)                     # no partial withdrawals before electra
.endif
    li      t0, 2 * SWEEP_BYTES
    sub     t0, s4, t0
    sd      t0, 0(s2)
    mv      a0, s1                          # get_validators_sweep_withdrawals(state, withdrawal_index, withdrawals)
.if FORK >= FORK_ELECTRA
    mv      a1, s5
.else
    addi    a1, sp, L
.endif
    addi    a2, s3, 16
    mv      a3, s2
    mv      a4, s6
    call    lantern_get_validators_sweep_withdrawals
    bnez    a0, 7f
    EXTEND_EXPECTED_LIST s6
    ld      t0, 8(s5)
    sd      t0, 0(s3)                       # processed_partial_withdrawals_count
    ld      t0, 8(s6)
    sd      t0, 8(s3)                       # processed_sweep_withdrawals_count
    li      a0, LANTERN_OK
7:  LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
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
    .option push
    .option norvc
    .set AW_VAL, (BeaconState_balances & 4095)
    ld      a7, LIST_COUNT(a1)
    beqz    a7, 8f
    lui     t0, (BeaconState_balances >> 12)
    add     t0, a0, t0
    ld      a3, AW_VAL+8(t0)
    ld      a5, AW_VAL(t0)
    add     a5, a0, a5
.if FORK >= FORK_GLOAS
    .set AW_BUILD, BeaconState_builders - (((BeaconState_builders+2048) >> 12) << 12)
    lui     t0, ((BeaconState_builders+2048) >> 12)
    add     t0, a0, t0
    ld      t3, AW_BUILD+8(t0)
    ld      a4, AW_BUILD(t0)
    add     a4, a0, a4
    addi    a4, a4, Builder_balance
    li      a2, 1
    slli    a2, a2, 40
.endif
    mv      t4, a1
1:  ld      a6, (LIST_FIXED+Withdrawal_validator_index)(t4)
.if FORK >= FORK_GLOAS
    and     t0, a6, a2
    bnez    t0, 6f
.endif
    bgeu    a6, a3, 9f
2:  addi    t4, t4, Withdrawal__mem
    addi    a7, a7, -1
    bnez    a7, 1b
    ld      a7, LIST_COUNT(a1)
3:  ld      a6, (LIST_FIXED+Withdrawal_validator_index)(a1)
.if FORK >= FORK_GLOAS
    and     t0, a6, a2
    bnez    t0, 7f
.endif
    slli    a6, a6, 3
    add     a6, a5, a6
4:  ld      t1, 0(a6)
    ld      t2, (LIST_FIXED+Withdrawal_amount)(a1)
    sub     t0, t1, t2
    bgeu    t1, t2, 5f
    li      t0, 0
5:  sd      t0, 0(a6)
    addi    a1, a1, Withdrawal__mem
    addi    a7, a7, -1
    bnez    a7, 3b
8:  li      a0, LANTERN_OK
    ret
9:  li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    ret
.if FORK >= FORK_GLOAS
6:  sub     a6, a6, a2
    bltu    a6, t3, 2b
    bgeu    zero, zero, 9b
7:  sub     a6, a6, a2
    li      t0, Builder__mem
    mul     a6, a6, t0
    add     a6, a4, a6
    bgeu    zero, zero, 4b
.endif
    .option pop
SPEC_END apply_withdrawals

SPEC_LEAF update_next_withdrawal_index
    ld      a2, LIST_COUNT(a1)
    beqz    a2, 1f
    addi    a2, a2, -1
    li      a3, Withdrawal__mem
    mul     a3, a2, a3
    add     a3, a3, a1
    ld      a3, (LIST_FIXED + Withdrawal_index)(a3)
    addi    a3, a3, 1
    STQ     a3, a0, BeaconState_next_withdrawal_index
1:  RETURN_OK
SPEC_END update_next_withdrawal_index

.if FORK >= FORK_ELECTRA
/* Drop at most the live count, exactly as ETHLIB Array.extract does.
 * The suffix moves left, so reading in increasing address order is safe. */
SPEC_LEAF update_pending_partial_withdrawals
    .option push
    .option norvc
    ld      t1, 0(a1)
    beqz    t1, 3f
    ADDQ    t0, a0, BeaconState_pending_partial_withdrawals
    ld      t2, 8(t0)
    bgeu    t1, t2, 2f
    sub     t2, t2, t1
    sd      t2, 8(t0)
    ld      a4, 0(t0)
    add     a4, a0, a4
    li      a5, PendingPartialWithdrawal__mem
    mul     a5, t1, a5
    add     a5, a4, a5
1:  ld      t1, 0(a5)
    sd      t1, 0(a4)
    ld      t1, 8(a5)
    sd      t1, 8(a4)
    ld      t1, 16(a5)
    sd      t1, 16(a4)
    addi    a5, a5, PendingPartialWithdrawal__mem
    addi    a4, a4, PendingPartialWithdrawal__mem
    addi    t2, t2, -1
    bnez    t2, 1b
    li      a0, LANTERN_OK
    ret
2:  sd      zero, 8(t0)
3:  li      a0, LANTERN_OK
    ret
    .option pop
SPEC_END update_pending_partial_withdrawals
.endif

.if FORK >= FORK_GLOAS
/* a0 = LANTERN_BUFFER_TOO_SMALL when the state's part has no room for the withdrawals. */
SPEC_LEAF update_payload_expected_withdrawals
    .option push
    .option norvc
    .set UW_PART, ((BeaconState_payload_expected_withdrawals + 2048) & 4095) - 2048
    lui     a4, ((BeaconState_payload_expected_withdrawals + 2048) >> 12)
    add     a4, a0, a4
    ld      a5, UW_PART(a4)
    ld      a6, 0(a0)
    ld      t1, LIST_COUNT(a1)
    sub     t0, a6, a5
    li      a7, Withdrawal__mem
    mul     a7, t1, a7
    bltu    t0, a7, 9f
    sd      t1, UW_PART+8(a4)
    add     a5, a0, a5
    addi    t0, a1, LIST_FIXED
    srli    a7, a7, 3
    beqz    a7, 2f
1:  ld      t2, 0(t0)
    sd      t2, 0(a5)
    addi    a5, a5, 8
    addi    t0, t0, 8
    addi    a7, a7, -1
    bnez    a7, 1b
2:  li      a0, LANTERN_OK
    ret
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
SPEC_END update_payload_expected_withdrawals

/* Drop at most the live count, exactly as ETHLIB Array.extract does.
 * The suffix moves left, so reading in increasing address order is safe. */
SPEC_LEAF update_builder_pending_withdrawals
    .option push
    .option norvc
    ld      t1, 0(a1)
    beqz    t1, 3f
    ADDQ    t0, a0, BeaconState_builder_pending_withdrawals
    ld      t2, 8(t0)
    bgeu    t1, t2, 2f
    sub     t2, t2, t1
    sd      t2, 8(t0)
    ld      a4, 0(t0)
    add     a4, a0, a4
    li      a5, BuilderPendingWithdrawal__mem
    mul     a5, t1, a5
    add     a5, a4, a5
1:  ld      t1, 0(a5)
    sd      t1, 0(a4)
    ld      t1, 8(a5)
    sd      t1, 8(a4)
    ld      t1, 16(a5)
    sd      t1, 16(a4)
    ld      t1, 24(a5)
    sd      t1, 24(a4)
    ld      t1, 32(a5)
    sd      t1, 32(a4)
    addi    a5, a5, BuilderPendingWithdrawal__mem
    addi    a4, a4, BuilderPendingWithdrawal__mem
    addi    t2, t2, -1
    bnez    t2, 1b
    li      a0, LANTERN_OK
    ret
2:  sd      zero, 8(t0)
3:  li      a0, LANTERN_OK
    ret
    .option pop
SPEC_END update_builder_pending_withdrawals

SPEC_LEAF update_next_withdrawal_builder_index
    LDQ     a4, a0, BeaconState_builders + 8
    beqz    a4, 1f                          # if len(state.builders) > 0:
    LDQ     a3, a0, BeaconState_next_withdrawal_builder_index
    ld      a5, 0(a1)
    add     a2, a3, a5                      # next_index = state.next_withdrawal_builder_index + processed_builders_sweep_count
    bltu    a2, a3, 9f
    remu    a2, a2, a4
    STQ     a2, a0, BeaconState_next_withdrawal_builder_index
1:  RETURN_OK
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
SPEC_END update_next_withdrawal_builder_index
.endif

SPEC_LEAF update_next_withdrawal_validator_index
    LDQ     a4, a0, BeaconState_validators + 8
    ld      a2, LIST_COUNT(a1)
    li      a5, MAX_WITHDRAWALS_PER_PAYLOAD
    bne     a2, a5, 1f
    addi    a2, a2, -1                      # (withdrawals[-1].validator_index + 1) % len(state.validators)
    li      a3, Withdrawal__mem
    mul     a3, a2, a3
    add     a3, a3, a1
    ld      a3, (LIST_FIXED + Withdrawal_validator_index)(a3)
    addi    a3, a3, 1
    j       2f
1:  LDQ     a3, a0, BeaconState_next_withdrawal_validator_index
    li      a5, MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP
    add     a3, a3, a5
2:  remu    a3, a3, a4
    STQ     a3, a0, BeaconState_next_withdrawal_validator_index
    RETURN_OK
SPEC_END update_next_withdrawal_validator_index

/* ---------------------------------------------------------------- process_withdrawals */

.if FORK >= FORK_GLOAS
/*
 * (state, config, scratch, result). s1 state, s3 scratch, s4 result, s5 expected, s6 scratch size.
 * update_payload_expected_withdrawals runs before apply_withdrawals: it reads only the expected
 * list, so the order gives the same state, and its room check comes before any change.
 */
SPEC_FUNCTION process_withdrawals
    ENTER 16
    mv      s1, a0
    mv      s3, a2
    mv      s4, a3
    ld      s6, 0(s3)
    li      t0, EXPECTED_SCRATCH + EXPECTED_BYTES
    bltu    s6, t0, 9f
    sd      zero, 0(s4)
    ADDQ    t0, s1, BeaconState_latest_block_hash   # the parent block is empty: return
    PART    t1, t2, s1, BeaconState_latest_execution_payload_bid
    addi    t1, t1, ExecutionPayloadBid_block_hash
    NE32    t0, t1, 8f
    li      t0, EXPECTED_BYTES
    sub     t0, s6, t0
    add     s5, s3, t0
    sd      t0, 0(s3)
    mv      a0, s1                          # expected = get_expected_withdrawals(state)
    mv      a1, s3
    mv      a2, s5
    call    lantern_get_expected_withdrawals
    CHECK_STATUS s4, 7f, 8f
    mv      a0, s1                          # update_payload_expected_withdrawals(state, expected.withdrawals)
    addi    a1, s5, 16
    call    lantern_update_payload_expected_withdrawals
    bnez    a0, 7f
    mv      a0, s1                          # apply_withdrawals(state, expected.withdrawals)
    addi    a1, s5, 16
    call    lantern_apply_withdrawals
    CHECK_STATUS s4, 7f, 8f
    mv      a0, s1
    addi    a1, s5, 16
    call    lantern_update_next_withdrawal_index
    mv      a0, s1
    ADDQ    a1, s5, EXPECTED_BUILDERS       # processed_builder_withdrawals_count
    call    lantern_update_builder_pending_withdrawals
    mv      a0, s1
    mv      a1, s5                          # processed_partial_withdrawals_count
    call    lantern_update_pending_partial_withdrawals
    mv      a0, s1
    ADDQ    a1, s5, EXPECTED_BUILDERS + 8   # processed_builders_sweep_count
    call    lantern_update_next_withdrawal_builder_index
    CHECK_STATUS s4, 7f, 8f
    mv      a0, s1
    addi    a1, s5, 16
    call    lantern_update_next_withdrawal_validator_index
8:  li      a0, LANTERN_OK
7:  sd      s6, 0(s3)
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END process_withdrawals
.else
/* s1 state, s2 payload, s3 scratch, s4 result, s5 expected, s6 scratch size. */
SPEC_FUNCTION process_withdrawals
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a3
    mv      s4, a4
    ld      s6, 0(s3)
    li      t0, EXPECTED_SCRATCH + SWEEP_BYTES
    bltu    s6, t0, 9f
    li      t0, SWEEP_BYTES
    sub     t0, s6, t0
    add     s5, s3, t0
    sd      t0, 0(s3)
    mv      a0, s1                          # expected = get_expected_withdrawals(state)
    mv      a1, s3
    mv      a2, s5
    call    lantern_get_expected_withdrawals
    CHECK_STATUS s4, 7f, 8f
    PART    t0, t1, s2, ExecutionPayload_withdrawals   # assert list(payload.withdrawals) == expected.withdrawals
    ld      t2, (16 + LIST_COUNT)(s5)
    bne     t1, t2, 6f
    addi    t2, s5, (16 + LIST_FIXED)
1:  beqz    t1, 2f
    .irp off, Withdrawal_index, Withdrawal_validator_index, Withdrawal_address, (Withdrawal_address+8), Withdrawal_amount
    ld      t3, (\off)(t0)
    ld      t4, (\off)(t2)
    bne     t3, t4, 6f
    .endr
    lwu     t3, (Withdrawal_address + 16)(t0)  # the last 4 bytes of the address
    lwu     t4, (Withdrawal_address + 16)(t2)
    bne     t3, t4, 6f
    addi    t0, t0, Withdrawal__mem
    addi    t2, t2, Withdrawal__mem
    addi    t1, t1, -1
    j       1b
2:  mv      a0, s1
    addi    a1, s5, 16
    call    lantern_apply_withdrawals
    CHECK_STATUS s4, 7f, 8f
    mv      a0, s1
    addi    a1, s5, 16
    call    lantern_update_next_withdrawal_index
.if FORK >= FORK_ELECTRA
    mv      a0, s1
    mv      a1, s5                          # processed_partial_withdrawals_count
    call    lantern_update_pending_partial_withdrawals
.endif
    mv      a0, s1
    addi    a1, s5, 16
    call    lantern_update_next_withdrawal_validator_index
    sd      zero, 0(s4)
8:  li      a0, LANTERN_OK
7:  LEAVE 16
6:  li      t0, LANTERN_INVALID_WITHDRAWALS
    sd      t0, 0(s4)
    li      a0, LANTERN_OK
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END process_withdrawals
.endif
