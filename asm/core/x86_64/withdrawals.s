/*
 * Withdrawals, x86-64. Requirements: docs/reference/block-processing.md.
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
    xor     %eax, %eax
    cmpb    $ETH1_ADDRESS_WITHDRAWAL_PREFIX, Validator_withdrawal_credentials(%rdi)
    sete    %al
    mov     %rax, (%rsi)
    RETURN_OK
SPEC_END has_eth1_withdrawal_credential

.if FORK >= FORK_ELECTRA
/* Locals: rsp+0 validator, rsp+8 out, rsp+16 the eth1 flag. */
SPEC_FUNCTION has_execution_withdrawal_credential
    FRAME 32
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    lea     16(%rsp), %rsi
    call    lantern_has_eth1_withdrawal_credential
    mov     16(%rsp), %rax
    test    %rax, %rax
    jnz     1f
    mov     0(%rsp), %rdi
    mov     8(%rsp), %rsi
    call    lantern_has_compounding_withdrawal_credential
    UNFRAME 32
1:  mov     8(%rsp), %rsi
    mov     %rax, (%rsi)
    xor     %eax, %eax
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

/* Locals: rsp+0 validator, rsp+8 balance, rsp+16 epoch, rsp+24 out, rsp+32 the credential flag. */
SPEC_FUNCTION is_fully_withdrawable_validator
    FRAME 48
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rcx, 24(%rsp)
    lea     32(%rsp), %rsi
    WITHDRAWAL_CREDENTIAL
    mov     0(%rsp), %rdi
    mov     32(%rsp), %rax
    mov     16(%rsp), %rdx
    mov     (%rdx), %rdx
    xor     %ecx, %ecx
    cmp     %rdx, Validator_withdrawable_epoch(%rdi)   # withdrawable_epoch <= epoch
    cmova   %rcx, %rax
    mov     8(%rsp), %rsi
    cmpq    $0, (%rsi)                      # and balance > 0
    cmove   %rcx, %rax
    mov     24(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
    UNFRAME 48
SPEC_END is_fully_withdrawable_validator

/* Locals: rsp+0 validator, rsp+8 balance, rsp+16 out, rsp+24 max effective balance, rsp+32 the credential flag. */
SPEC_FUNCTION is_partially_withdrawable_validator
    FRAME 48
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
.if FORK >= FORK_ELECTRA
    lea     24(%rsp), %rsi
    call    lantern_get_max_effective_balance
.else
    MOVQ    %rax, MAX_EFFECTIVE_BALANCE
    mov     %rax, 24(%rsp)
.endif
    mov     0(%rsp), %rdi
    lea     32(%rsp), %rsi
    WITHDRAWAL_CREDENTIAL
    mov     0(%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     32(%rsp), %rax                  # has_execution_withdrawal_credential
    mov     24(%rsp), %rdx                  # max_effective_balance
    xor     %ecx, %ecx
    cmp     %rdx, Validator_effective_balance(%rdi)    # has_max_effective_balance
    cmovne  %rcx, %rax
    cmp     %rdx, (%rsi)                    # has_excess_balance
    cmovbe  %rcx, %rax
    mov     16(%rsp), %rdx
    mov     %rax, (%rdx)
    xor     %eax, %eax
    UNFRAME 48
SPEC_END is_partially_withdrawable_validator

.if FORK >= FORK_ELECTRA
SPEC_LEAF is_eligible_for_partial_withdrawals
    xor     %eax, %eax
    cmpq    $-1, Validator_exit_epoch(%rdi) # exit_epoch == FAR_FUTURE_EPOCH
    jne     1f
    MOVQ    %rcx, MIN_ACTIVATION_BALANCE
    cmp     %rcx, Validator_effective_balance(%rdi)    # and effective_balance >= MIN_ACTIVATION_BALANCE
    jb      1f
    cmp     %rcx, (%rsi)                    # and balance > MIN_ACTIVATION_BALANCE
    seta    %al
1:  mov     %rax, (%rdx)
    RETURN_OK
SPEC_END is_eligible_for_partial_withdrawals

SPEC_LEAF get_pending_balance_to_withdraw
    mov     (%rsi), %rsi
    PART    %r8, %rcx, %rdi, BeaconState_pending_partial_withdrawals
    xor     %eax, %eax
1:  test    %rcx, %rcx
    jz      3f
    cmp     PendingPartialWithdrawal_validator_index(%r8), %rsi
    jne     2f
    add     PendingPartialWithdrawal_amount(%r8), %rax
    jc      4f
2:  add     $PendingPartialWithdrawal__mem, %r8
    dec     %rcx
    jmp     1b
3:  mov     %rax, (%rdx)
    RETURN_OK
4:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END get_pending_balance_to_withdraw
.endif

/* ---------------------------------------------------------------- Expected withdrawals */

SPEC_LEAF get_balance_after_withdrawals
    mov     (%rsi), %rsi                    # validator_index
    mov     LIST_COUNT(%rdx), %r8
    lea     LIST_FIXED(%rdx), %r9
    xor     %eax, %eax                      # withdrawn
1:  test    %r8, %r8
    jz      3f
    cmp     Withdrawal_validator_index(%r9), %rsi
    jne     2f
    add     Withdrawal_amount(%r9), %rax
    jc      4f
2:  add     $Withdrawal__mem, %r9
    dec     %r8
    jmp     1b
3:  mov     BeaconState_balances(%rdi), %r8
    add     %rdi, %r8
    mov     (%r8,%rsi,8), %r8
    sub     %rax, %r8                       # state.balances[validator_index] - withdrawn
    jb      4f
    mov     %r8, (%rcx)
    RETURN_OK
4:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END get_balance_after_withdrawals

/* Construct all = prior ++ new in a separate WLIST_BYTES buffer.
 * Copy a complete Withdrawal at a time, including its layout padding. */
LOCAL_FUNCTION lantern_concat_withdrawals
    UNWIND_END_PROLOGUE
    movq    $WLIST_BYTES, LIST_SIZE(%rdx)
    movq    $LIST_FIXED, LIST_OFFSET(%rdx)
    mov     LIST_COUNT(%rdi), %rcx
    mov     LIST_COUNT(%rsi), %rax
    add     %rcx, %rax
    mov     %rax, LIST_COUNT(%rdx)
    mov     %rdx, %r8
    add     $LIST_FIXED, %r8
    add     $LIST_FIXED, %rdi
    test    %rcx, %rcx
    jz      2f
1:  mov     0(%rdi), %rax
    mov     %rax, 0(%r8)
    mov     8(%rdi), %rax
    mov     %rax, 8(%r8)
    mov     16(%rdi), %rax
    mov     %rax, 16(%r8)
    mov     24(%rdi), %rax
    mov     %rax, 24(%r8)
    mov     32(%rdi), %rax
    mov     %rax, 32(%r8)
    mov     40(%rdi), %rax
    mov     %rax, 40(%r8)
    add     $Withdrawal__mem, %rdi
    add     $Withdrawal__mem, %r8
    sub     $1, %rcx
    jne     1b
2:  mov     LIST_COUNT(%rsi), %rcx
    mov     %rsi, %rdi
    add     $LIST_FIXED, %rdi
    test    %rcx, %rcx
    jz      4f
3:  mov     0(%rdi), %rax
    mov     %rax, 0(%r8)
    mov     8(%rdi), %rax
    mov     %rax, 8(%r8)
    mov     16(%rdi), %rax
    mov     %rax, 16(%r8)
    mov     24(%rdi), %rax
    mov     %rax, 24(%r8)
    mov     32(%rdi), %rax
    mov     %rax, 32(%r8)
    mov     40(%rdi), %rax
    mov     %rax, 40(%r8)
    add     $Withdrawal__mem, %rdi
    add     $Withdrawal__mem, %r8
    sub     $1, %rcx
    jne     3b
4:  RETURN_OK
END_FUNCTION lantern_concat_withdrawals

/* The expected list already owns its prefix. Append only the new sweep
 * instead of passing the same buffer as both input and output. */
.macro EXTEND_EXPECTED_LIST sweep
    mov     (16 + LIST_COUNT)(%r12), %rax
    mov     (16 + LIST_COUNT)(\sweep), %rcx
    add     %rcx, (16 + LIST_COUNT)(%r12)
    imul    $Withdrawal__mem, %rax, %rdi
    lea     (16 + LIST_FIXED)(%r12,%rdi), %rdi
    lea     (16 + LIST_FIXED)(\sweep), %rsi
    imul    $(Withdrawal__mem / 8), %rcx, %rcx
    rep movsq
.endm

/* Pointers to withdrawals, withdrawal index, validator index, validator and amount.
 * Fail before writing if ETHLIB cannot advance the withdrawal index. */
LOCAL_FUNCTION lantern_append_withdrawal
    UNWIND_END_PROLOGUE
    mov     (%rsi), %r9
    cmp     $-1, %r9
    je      8f
    mov     LIST_COUNT(%rdi), %r10
    mov     %r10, %rax
    add     %r10, %rax
    add     %r10, %rax
    shl     $4, %rax
    add     %rdi, %rax
    mov     %r9, (LIST_FIXED + Withdrawal_index)(%rax)
    mov     (%rdx), %r9
    mov     %r9, (LIST_FIXED + Withdrawal_validator_index)(%rax)
    mov     (Validator_withdrawal_credentials + 12)(%rcx), %r9
    mov     %r9, (LIST_FIXED + Withdrawal_address)(%rax)
    mov     (Validator_withdrawal_credentials + 12 + 8)(%rcx), %r9
    mov     %r9, (LIST_FIXED + Withdrawal_address + 8)(%rax)
    mov     (Validator_withdrawal_credentials + 12 + 16)(%rcx), %r9d
    mov     %r9, (LIST_FIXED + Withdrawal_address + 16)(%rax)
    mov     (%r8), %r9
    mov     %r9, (LIST_FIXED + Withdrawal_amount)(%rax)
    add     $1, %r10
    mov     %r10, LIST_COUNT(%rdi)
    xor     %eax, %eax
    ret
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_append_withdrawal

.if FORK >= FORK_GLOAS
/* Pointers to withdrawals, withdrawal index, validator index, 20-byte execution address and amount.
 * Fail before writing if ETHLIB cannot advance the withdrawal index. */
LOCAL_FUNCTION lantern_append_address_withdrawal
    UNWIND_END_PROLOGUE
    mov     (%rsi), %r9
    cmp     $-1, %r9
    je      8f
    mov     LIST_COUNT(%rdi), %r10
    mov     %r10, %rax
    add     %r10, %rax
    add     %r10, %rax
    shl     $4, %rax
    add     %rdi, %rax
    mov     %r9, (LIST_FIXED + Withdrawal_index)(%rax)
    mov     (%rdx), %r9
    mov     %r9, (LIST_FIXED + Withdrawal_validator_index)(%rax)
    mov     (0)(%rcx), %r9
    mov     %r9, (LIST_FIXED + Withdrawal_address)(%rax)
    mov     (0 + 8)(%rcx), %r9
    mov     %r9, (LIST_FIXED + Withdrawal_address + 8)(%rax)
    mov     (0 + 16)(%rcx), %r9d
    mov     %r9, (LIST_FIXED + Withdrawal_address + 16)(%rax)
    mov     (%r8), %r9
    mov     %r9, (LIST_FIXED + Withdrawal_amount)(%rax)
    add     $1, %r10
    mov     %r10, LIST_COUNT(%rdi)
    xor     %eax, %eax
    ret
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_append_address_withdrawal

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
    mov     LIST_COUNT(%rdx), %r8
    mov     $(MAX_WITHDRAWALS_PER_PAYLOAD - 1), %rdx
    cmp     %r8, %rdx
    jb      8f
    sub     %r8, %rdx
    mov     (BeaconState_builder_pending_withdrawals + 8)(%rdi), %r8
    cmp     %r8, %rdx
    jb      1f
    mov     %r8, %rdx
1:  mov     (%rsi), %rsi
    mov     $-1, %r8
    sub     %rsi, %r8
    cmp     %rdx, %r8
    jb      9f
    mov     BeaconState_builder_pending_withdrawals(%rdi), %r8
    add     %r8, %rdi
    mov     %rsi, %r8
    add     %rdx, %r8
    mov     %r8, (%rcx)
    mov     %rdx, 8(%rcx)
    movq    $WLIST_BYTES, 16(%rcx)
    movq    $LIST_FIXED, 24(%rcx)
    mov     %rdx, 32(%rcx)
    movabs  $BUILDER_INDEX_FLAG, %r9
2:  test    %rdx, %rdx
    jz      3f
    mov     %rsi, 40(%rcx)
    mov     32(%rdi), %r8
    or      %r9, %r8
    mov     %r8, 48(%rcx)
    mov     (%rdi), %r8
    mov     %r8, 56(%rcx)
    mov     8(%rdi), %r8
    mov     %r8, 64(%rcx)
    mov     16(%rdi), %r8d
    mov     %r8, 72(%rcx)
    mov     24(%rdi), %r8
    mov     %r8, 80(%rcx)
    add     $40, %rdi
    add     $48, %rcx
    add     $1, %rsi
    sub     $1, %rdx
    jmp     2b
3:  xor     %eax, %eax
    ret
8:  mov     $LANTERN_INVALID_WITHDRAWALS_LIMIT, %eax
    ret
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END get_builder_withdrawals

/* (state, builder_index, withdrawals, out). */
SPEC_LEAF get_builder_balance_after_withdrawals
    mov     (%rsi), %rsi
    cmp     (BeaconState_builders + 8)(%rdi), %rsi
    jae     5f
    imul    $Builder__mem, %rsi, %r10
    add     BeaconState_builders(%rdi), %r10
    add     %rdi, %r10
    bts     $40, %rsi                       # validator_index = convert_builder_index_to_validator_index(builder_index)
    mov     LIST_COUNT(%rdx), %r8
    lea     LIST_FIXED(%rdx), %r9
    xor     %eax, %eax                      # withdrawn
1:  test    %r8, %r8
    jz      3f
    cmp     Withdrawal_validator_index(%r9), %rsi
    jne     2f
    add     Withdrawal_amount(%r9), %rax
    jc      4f
2:  add     $Withdrawal__mem, %r9
    dec     %r8
    jmp     1b
3:  mov     Builder_balance(%r10), %r8      # saturating_sub(state.builders[builder_index].balance, withdrawn)
    sub     %rax, %r8
    jae     31f
    xor     %r8d, %r8d
31: mov     %r8, (%rcx)
    RETURN_OK
4:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
5:  mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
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
    mov     (%rcx), %rax
    cmp     $SWEEP_SCRATCH, %rax
    jb      91f
    mov     LIST_COUNT(%rdx), %rax
    cmp     $(MAX_WITHDRAWALS_PER_PAYLOAD - 1), %rax
    ja      92f
    mov     (%rsi), %rax
    mov     %rax, (%r8)
    movq    $0, 8(%r8)
    movq    $WLIST_BYTES, 16(%r8)
    movq    $LIST_FIXED, 24(%r8)
    movq    $0, 32(%r8)
    mov     BeaconState_next_withdrawal_builder_index(%rdi), %r9
1:  mov     8(%r8), %rax
    mov     $MAX_BUILDERS_PER_WITHDRAWALS_SWEEP, %r10d
    cmp     %r10, %rax
    jae     90f
    cmp     (BeaconState_builders + 8)(%rdi), %rax
    jae     90f
    mov     LIST_COUNT(%rdx), %r10
    mov     32(%r8), %rax
    add     %r10, %rax
    cmp     $(MAX_WITHDRAWALS_PER_PAYLOAD - 1), %rax
    jae     90f
    cmp     (BeaconState_builders + 8)(%rdi), %r9
    jae     93f
    movabs  $BUILDER_INDEX_FLAG, %r11
    or      %r9, %r11
    xor     %esi, %esi
    mov     %rdx, %rcx
2:  test    %r10, %r10
    jz      3f
    mov     32(%rcx), %rax
    cmp     %r11, %rax
    jne     21f
    mov     64(%rcx), %rax
    add     %rax, %rsi
    jb      94f
21: add     $48, %rcx
    sub     $1, %r10
    jmp     2b
3:  mov     32(%r8), %r10
    mov     %r8, %rcx
4:  test    %r10, %r10
    jz      5f
    mov     48(%rcx), %rax
    cmp     %r11, %rax
    jne     41f
    mov     80(%rcx), %rax
    add     %rax, %rsi
    jb      94f
41: add     $48, %rcx
    sub     $1, %r10
    jmp     4b
5:  mov     BeaconState_builders(%rdi), %rcx
    add     %rdi, %rcx
    mov     %r9, %rax
    shl     $5, %rax
    add     %rax, %rcx
    add     %rax, %rax
    add     %rax, %rcx
    mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     Builder_withdrawable_epoch(%rcx), %rax
    jb      7f
    mov     Builder_balance(%rcx), %rax
    cmp     %rax, %rsi
    jae     7f
    sub     %rsi, %rax
    mov     %rax, %rsi
    mov     32(%r8), %rax
    shl     $4, %rax
    mov     %r8, %r10
    add     %rax, %r10
    add     %rax, %rax
    add     %rax, %r10
    mov     (%r8), %rax
    cmp     $-1, %rax
    je      94f
    mov     %rax, 40(%r10)
    add     $1, %rax
    mov     %rax, (%r8)
    mov     %r11, 48(%r10)
    mov     %rsi, 80(%r10)
    mov     49(%rcx), %rax
    mov     %rax, 56(%r10)
    mov     57(%rcx), %rax
    mov     %rax, 64(%r10)
    mov     65(%rcx), %eax
    mov     %rax, 72(%r10)
    mov     32(%r8), %rax
    add     $1, %rax
    mov     %rax, 32(%r8)
7:  add     $1, %r9
    cmp     (BeaconState_builders + 8)(%rdi), %r9
    jb      8f
    xor     %r9d, %r9d
8:  mov     8(%r8), %rax
    add     $1, %rax
    mov     %rax, 8(%r8)
    jmp     1b
90: xor     %eax, %eax
    ret
91: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
92: mov     $LANTERN_INVALID_WITHDRAWALS_LIMIT, %eax
    ret
93: mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    ret
94: mov     $LANTERN_INVALID_OVERFLOW, %eax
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
    mov     (%rcx), %rax
    cmp     $SWEEP_SCRATCH, %rax
    jb      91f
    mov     LIST_COUNT(%rdx), %rax
    cmp     $(MAX_WITHDRAWALS_PER_PAYLOAD - 1), %rax
    ja      92f
    mov     (%rsi), %rax
    mov     %rax, (%r8)
    movq    $0, 8(%r8)
    movq    $WLIST_BYTES, 16(%r8)
    movq    $LIST_FIXED, 24(%r8)
    movq    $0, 32(%r8)
    mov     BeaconState_pending_partial_withdrawals(%rdi), %r9
    add     %rdi, %r9
1:  mov     8(%r8), %rax
    cmp     (BeaconState_pending_partial_withdrawals + 8)(%rdi), %rax
    jae     90f
    mov     32(%r8), %rax
    cmp     $MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP, %rax
    jae     90f
    mov     LIST_COUNT(%rdx), %r10
    add     %r10, %rax
    cmp     $(MAX_WITHDRAWALS_PER_PAYLOAD - 1), %rax
    jae     90f
    mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     PendingPartialWithdrawal_withdrawable_epoch(%r9), %rax
    jb      90f
    mov     PendingPartialWithdrawal_validator_index(%r9), %r11
    cmp     (BeaconState_validators + 8)(%rdi), %r11
    jae     93f
    xor     %esi, %esi
    mov     %rdx, %rcx
2:  test    %r10, %r10
    jz      3f
    mov     32(%rcx), %rax
    cmp     %r11, %rax
    jne     21f
    mov     64(%rcx), %rax
    add     %rax, %rsi
    jb      94f
21: add     $48, %rcx
    sub     $1, %r10
    jmp     2b
3:  mov     32(%r8), %r10
    mov     %r8, %rcx
4:  test    %r10, %r10
    jz      5f
    mov     48(%rcx), %rax
    cmp     %r11, %rax
    jne     41f
    mov     80(%rcx), %rax
    add     %rax, %rsi
    jb      94f
41: add     $48, %rcx
    sub     $1, %r10
    jmp     4b
5:  mov     BeaconState_balances(%rdi), %rcx
    add     %rdi, %rcx
    mov     %r11, %rax
    shl     $3, %rax
    add     %rax, %rcx
    mov     (%rcx), %rax
    cmp     %rsi, %rax
    jb      94f
    sub     %rsi, %rax
    mov     %rax, %rsi
    mov     BeaconState_validators(%rdi), %rcx
    add     %rdi, %rcx
    mov     %r11, %rax
    shl     $7, %rax
    add     %rax, %rcx
    mov     Validator_exit_epoch(%rcx), %rax
    cmp     $-1, %rax
    jne     7f
    movabs  $32000000000, %r10
    mov     Validator_effective_balance(%rcx), %rax
    cmp     %r10, %rax
    jb      7f
    cmp     %rsi, %r10
    jae     7f
    sub     %r10, %rsi
    mov     PendingPartialWithdrawal_amount(%r9), %rax
    cmp     %rsi, %rax
    jae     53f
    mov     %rax, %rsi
53: mov     32(%r8), %rax
    shl     $4, %rax
    mov     %r8, %r10
    add     %rax, %r10
    add     %rax, %rax
    add     %rax, %r10
    mov     (%r8), %rax
    cmp     $-1, %rax
    je      94f
    mov     %rax, 40(%r10)
    add     $1, %rax
    mov     %rax, (%r8)
    mov     %r11, 48(%r10)
    mov     %rsi, 80(%r10)
    mov     60(%rcx), %rax
    mov     %rax, 56(%r10)
    mov     68(%rcx), %rax
    mov     %rax, 64(%r10)
    mov     76(%rcx), %eax
    mov     %rax, 72(%r10)
    mov     32(%r8), %rax
    add     $1, %rax
    mov     %rax, 32(%r8)
7:  add     $24, %r9
    mov     8(%r8), %rax
    add     $1, %rax
    mov     %rax, 8(%r8)
    jmp     1b
90: xor     %eax, %eax
    ret
91: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
92: mov     $LANTERN_INVALID_WITHDRAWALS_LIMIT, %eax
    ret
93: mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    ret
94: mov     $LANTERN_INVALID_OVERFLOW, %eax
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
    mov     (%rcx), %rax
    cmp     $SWEEP_SCRATCH, %rax
    jb      91f
    mov     LIST_COUNT(%rdx), %rax
    cmp     $(MAX_WITHDRAWALS_PER_PAYLOAD - 1), %rax
    ja      92f
    mov     (%rsi), %rax
    mov     %rax, (%r8)
    movq    $0, 8(%r8)
    movq    $WLIST_BYTES, 16(%r8)
    movq    $LIST_FIXED, 24(%r8)
    movq    $0, 32(%r8)
    mov     BeaconState_next_withdrawal_validator_index(%rdi), %r9
1:  mov     8(%r8), %rax
    mov     $MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP, %r10d
    cmp     %r10, %rax
    jae     90f
    cmp     (BeaconState_validators + 8)(%rdi), %rax
    jae     90f
    mov     LIST_COUNT(%rdx), %r10
    mov     32(%r8), %rax
    add     %r10, %rax
    cmp     $MAX_WITHDRAWALS_PER_PAYLOAD, %rax
    jae     90f
    cmp     (BeaconState_validators + 8)(%rdi), %r9
    jae     93f
    mov     %r9, %r11
    xor     %esi, %esi
    mov     %rdx, %rcx
2:  test    %r10, %r10
    jz      3f
    mov     32(%rcx), %rax
    cmp     %r11, %rax
    jne     21f
    mov     64(%rcx), %rax
    add     %rax, %rsi
    jb      94f
21: add     $48, %rcx
    sub     $1, %r10
    jmp     2b
3:  mov     32(%r8), %r10
    mov     %r8, %rcx
4:  test    %r10, %r10
    jz      5f
    mov     48(%rcx), %rax
    cmp     %r11, %rax
    jne     41f
    mov     80(%rcx), %rax
    add     %rax, %rsi
    jb      94f
41: add     $48, %rcx
    sub     $1, %r10
    jmp     4b
5:  mov     BeaconState_balances(%rdi), %rcx
    add     %rdi, %rcx
    mov     %r9, %rax
    shl     $3, %rax
    add     %rax, %rcx
    mov     (%rcx), %rax
    cmp     %rsi, %rax
    jb      94f
    sub     %rsi, %rax
    mov     %rax, %rsi
    mov     BeaconState_validators(%rdi), %rcx
    add     %rdi, %rcx
    mov     %r9, %rax
    shl     $7, %rax
    add     %rax, %rcx
    movzbl  Validator_withdrawal_credentials(%rcx), %eax
    cmp     $1, %rax
    je      51f
    cmp     $SWEEP_LAST_PREFIX, %rax
    jne     7f
51: mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     Validator_withdrawable_epoch(%rcx), %rax
    jb      52f
    test    %rsi, %rsi
    jz      7f
    jmp     53f
52: movabs  $32000000000, %r10
    movzbl  Validator_withdrawal_credentials(%rcx), %eax
    cmp     $1, %rax
    je      54f
    shl     $6, %r10
54: cmp     Validator_effective_balance(%rcx), %r10
    jne     7f
    cmp     %rsi, %r10
    jae     7f
    sub     %r10, %rsi
53: mov     32(%r8), %rax
    shl     $4, %rax
    mov     %r8, %r10
    add     %rax, %r10
    add     %rax, %rax
    add     %rax, %r10
    mov     (%r8), %rax
    cmp     $-1, %rax
    je      94f
    mov     %rax, 40(%r10)
    add     $1, %rax
    mov     %rax, (%r8)
    mov     %r11, 48(%r10)
    mov     %rsi, 80(%r10)
    mov     60(%rcx), %rax
    mov     %rax, 56(%r10)
    mov     68(%rcx), %rax
    mov     %rax, 64(%r10)
    mov     76(%rcx), %eax
    mov     %rax, 72(%r10)
    mov     32(%r8), %rax
    add     $1, %rax
    mov     %rax, 32(%r8)
7:  add     $1, %r9
    cmp     (BeaconState_validators + 8)(%rdi), %r9
    jb      8f
    xor     %r9d, %r9d
8:  mov     8(%r8), %rax
    add     $1, %rax
    mov     %rax, 8(%r8)
    jmp     1b
90: xor     %eax, %eax
    ret
91: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
92: mov     $LANTERN_INVALID_WITHDRAWALS_LIMIT, %eax
    ret
93: mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    ret
94: mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END get_validators_sweep_withdrawals

.if FORK >= FORK_GLOAS
/*
 * rbx state, rbp scratch, r12 out, r13 scratch size, r14 sweep A (builder withdrawals, then the
 * builders sweep), r15 sweep B (partial withdrawals, then the validators sweep). Each next call
 * takes the withdrawal index the one before returns. Locals: L withdrawal index.
 */
SPEC_FUNCTION get_expected_withdrawals
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     (%rbp), %r13
    cmp     $EXPECTED_SCRATCH, %r13
    jb      9f
    mov     %r13, %rax
    sub     $SWEEP_BYTES, %rax
    lea     (%rbp,%rax), %r14
    sub     $SWEEP_BYTES, %rax
    lea     (%rbp,%rax), %r15
    movq    $WLIST_BYTES, (16 + LIST_SIZE)(%r12)    # withdrawals = []
    movq    $LIST_FIXED, (16 + LIST_OFFSET)(%r12)
    movq    $0, (16 + LIST_COUNT)(%r12)
    mov     BeaconState_next_withdrawal_index(%rbx), %rax
    mov     %rax, L(%rsp)
    mov     %rbx, %rdi                      # get_builder_withdrawals(state, withdrawal_index, withdrawals)
    lea     L(%rsp), %rsi
    lea     16(%r12), %rdx
    mov     %r14, %rcx
    call    lantern_get_builder_withdrawals
    test    %rax, %rax
    jnz     7f
    mov     8(%r14), %rax
    mov     %rax, EXPECTED_BUILDERS(%r12)   # processed_builder_withdrawals_count
    EXTEND_EXPECTED_LIST %r14
    lea     -(2 * SWEEP_BYTES)(%r13), %rax
    mov     %rax, (%rbp)
    mov     %rbx, %rdi                      # get_pending_partial_withdrawals(state, withdrawal_index, withdrawals)
    mov     %r14, %rsi
    lea     16(%r12), %rdx
    mov     %rbp, %rcx
    mov     %r15, %r8
    call    lantern_get_pending_partial_withdrawals
    test    %rax, %rax
    jnz     7f
    mov     8(%r15), %rax
    mov     %rax, (%r12)                    # processed_partial_withdrawals_count
    EXTEND_EXPECTED_LIST %r15
    lea     -(2 * SWEEP_BYTES)(%r13), %rax
    mov     %rax, (%rbp)
    mov     %rbx, %rdi                      # get_builders_sweep_withdrawals(state, withdrawal_index, withdrawals)
    mov     %r15, %rsi
    lea     16(%r12), %rdx
    mov     %rbp, %rcx
    mov     %r14, %r8
    call    lantern_get_builders_sweep_withdrawals
    test    %rax, %rax
    jnz     7f
    mov     8(%r14), %rax
    mov     %rax, (EXPECTED_BUILDERS + 8)(%r12) # processed_builders_sweep_count
    EXTEND_EXPECTED_LIST %r14
    lea     -(2 * SWEEP_BYTES)(%r13), %rax
    mov     %rax, (%rbp)
    mov     %rbx, %rdi                      # get_validators_sweep_withdrawals(state, withdrawal_index, withdrawals)
    mov     %r14, %rsi
    lea     16(%r12), %rdx
    mov     %rbp, %rcx
    mov     %r15, %r8
    call    lantern_get_validators_sweep_withdrawals
    test    %rax, %rax
    jnz     7f
    mov     8(%r15), %rax
    mov     %rax, 8(%r12)                   # processed_validators_sweep_count
    EXTEND_EXPECTED_LIST %r15
    xor     %eax, %eax
7:  mov     %r13, (%rbp)
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END get_expected_withdrawals
.else
/* rbx state, rbp scratch, r12 out, r13 scratch size, r14 the partial sweep, r15 the validator sweep. Locals: L withdrawal index. */
SPEC_FUNCTION get_expected_withdrawals
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     (%rbp), %r13
    cmp     $EXPECTED_SCRATCH, %r13
    jb      9f
    mov     %r13, %rax
    sub     $SWEEP_BYTES, %rax
    lea     (%rbp,%rax), %r14
    sub     $SWEEP_BYTES, %rax
    lea     (%rbp,%rax), %r15
    movq    $WLIST_BYTES, (16 + LIST_SIZE)(%r12)    # withdrawals = []
    movq    $LIST_FIXED, (16 + LIST_OFFSET)(%r12)
    movq    $0, (16 + LIST_COUNT)(%r12)
    mov     BeaconState_next_withdrawal_index(%rbx), %rax
    mov     %rax, L(%rsp)
.if FORK >= FORK_ELECTRA
    lea     -(2 * SWEEP_BYTES)(%r13), %rax
    mov     %rax, (%rbp)
    mov     %rbx, %rdi                      # get_pending_partial_withdrawals(state, withdrawal_index, withdrawals)
    lea     L(%rsp), %rsi
    lea     16(%r12), %rdx
    mov     %rbp, %rcx
    mov     %r14, %r8
    call    lantern_get_pending_partial_withdrawals
    test    %rax, %rax
    jnz     7f
    EXTEND_EXPECTED_LIST %r14
.else
    movq    $0, 8(%r14)                     # no partial withdrawals before electra
.endif
    lea     -(2 * SWEEP_BYTES)(%r13), %rax
    mov     %rax, (%rbp)
    mov     %rbx, %rdi                      # get_validators_sweep_withdrawals(state, withdrawal_index, withdrawals)
.if FORK >= FORK_ELECTRA
    mov     %r14, %rsi
.else
    lea     L(%rsp), %rsi
.endif
    lea     16(%r12), %rdx
    mov     %rbp, %rcx
    mov     %r15, %r8
    call    lantern_get_validators_sweep_withdrawals
    test    %rax, %rax
    jnz     7f
    EXTEND_EXPECTED_LIST %r15
    mov     8(%r14), %rax
    mov     %rax, (%r12)                    # processed_partial_withdrawals_count
    mov     8(%r15), %rax
    mov     %rax, 8(%r12)                   # processed_sweep_withdrawals_count
    xor     %eax, %eax
7:  LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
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
    mov     LIST_COUNT(%rsi), %rcx
    test    %rcx, %rcx
    jz      8f
    mov     (BeaconState_balances+8)(%rdi), %r8
    mov     BeaconState_balances(%rdi), %r9
    add     %rdi, %r9
.if FORK >= FORK_GLOAS
    mov     $BUILDER_INDEX_FLAG, %r10
.endif
    mov     %rsi, %rdx
1:  mov     (LIST_FIXED+Withdrawal_validator_index)(%rdx), %rax
.if FORK >= FORK_GLOAS
    test    %r10, %rax
    jnz     6f
.endif
    cmp     %r8, %rax
    jae     9f
2:  add     $Withdrawal__mem, %rdx
    sub     $1, %rcx
    jnz     1b
    mov     LIST_COUNT(%rsi), %rcx
3:  mov     (LIST_FIXED+Withdrawal_validator_index)(%rsi), %rax
.if FORK >= FORK_GLOAS
    test    %r10, %rax
    jnz     7f
.endif
    lea     (%r9,%rax,8), %rax
4:  mov     (%rax), %rdx
    sub     (LIST_FIXED+Withdrawal_amount)(%rsi), %rdx
    jae     5f
    xor     %edx, %edx
5:  mov     %rdx, (%rax)
    add     $Withdrawal__mem, %rsi
    sub     $1, %rcx
    jnz     3b
8:  xor     %eax, %eax
    ret
9:  mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    ret
.if FORK >= FORK_GLOAS
6:  sub     %r10, %rax
    cmp     (BeaconState_builders+8)(%rdi), %rax
    jb      2b
    jmp     9b
7:  sub     %r10, %rax
    imul    $Builder__mem, %rax, %rax
    add     BeaconState_builders(%rdi), %rax
    lea     Builder_balance(%rdi,%rax), %rax
    jmp     4b
.endif
SPEC_END apply_withdrawals

SPEC_LEAF update_next_withdrawal_index
    mov     LIST_COUNT(%rsi), %rax
    test    %rax, %rax
    jz      1f
    dec     %rax
    imul    $Withdrawal__mem, %rax, %rax
    mov     (LIST_FIXED + Withdrawal_index)(%rsi,%rax), %rax
    inc     %rax
    mov     %rax, BeaconState_next_withdrawal_index(%rdi)
1:  RETURN_OK
SPEC_END update_next_withdrawal_index

.if FORK >= FORK_ELECTRA
/* Drop at most the live count, exactly as ETHLIB Array.extract does.
 * The suffix moves left, so reading in increasing address order is safe. */
SPEC_LEAF update_pending_partial_withdrawals
    mov     (%rsi), %rax
    test    %rax, %rax
    jz      3f
    mov     (BeaconState_pending_partial_withdrawals + 8)(%rdi), %rcx
    cmp     %rcx, %rax
    jae     2f
    sub     %rax, %rcx
    mov     %rcx, (BeaconState_pending_partial_withdrawals + 8)(%rdi)
    mov     BeaconState_pending_partial_withdrawals(%rdi), %r8
    add     %rdi, %r8
    imul    $PendingPartialWithdrawal__mem, %rax, %rsi
    add     %r8, %rsi
1:  mov     0(%rsi), %rax
    mov     %rax, 0(%r8)
    mov     8(%rsi), %rax
    mov     %rax, 8(%r8)
    mov     16(%rsi), %rax
    mov     %rax, 16(%r8)
    add     $PendingPartialWithdrawal__mem, %rsi
    add     $PendingPartialWithdrawal__mem, %r8
    sub     $1, %rcx
    jne     1b
    RETURN_OK
2:  movq    $0, (BeaconState_pending_partial_withdrawals + 8)(%rdi)
3:  RETURN_OK
SPEC_END update_pending_partial_withdrawals
.endif

.if FORK >= FORK_GLOAS
/* rax = LANTERN_BUFFER_TOO_SMALL when the state's part has no room for the withdrawals. */
SPEC_LEAF update_payload_expected_withdrawals
    mov     LIST_COUNT(%rsi), %r9
    mov     BeaconState_payload_expected_withdrawals(%rdi), %r8
    mov     (%rdi), %rdx
    sub     %r8, %rdx
    imul    $Withdrawal__mem, %r9, %rcx
    cmp     %rcx, %rdx
    jb      9f
    mov     %r9, (BeaconState_payload_expected_withdrawals+8)(%rdi)
    add     %r8, %rdi
    add     $LIST_FIXED, %rsi
    rep movsb
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
SPEC_END update_payload_expected_withdrawals

/* Drop at most the live count, exactly as ETHLIB Array.extract does.
 * The suffix moves left, so reading in increasing address order is safe. */
SPEC_LEAF update_builder_pending_withdrawals
    mov     (%rsi), %rax
    test    %rax, %rax
    jz      3f
    mov     (BeaconState_builder_pending_withdrawals + 8)(%rdi), %rcx
    cmp     %rcx, %rax
    jae     2f
    sub     %rax, %rcx
    mov     %rcx, (BeaconState_builder_pending_withdrawals + 8)(%rdi)
    mov     BeaconState_builder_pending_withdrawals(%rdi), %r8
    add     %rdi, %r8
    imul    $BuilderPendingWithdrawal__mem, %rax, %rsi
    add     %r8, %rsi
1:  mov     0(%rsi), %rax
    mov     %rax, 0(%r8)
    mov     8(%rsi), %rax
    mov     %rax, 8(%r8)
    mov     16(%rsi), %rax
    mov     %rax, 16(%r8)
    mov     24(%rsi), %rax
    mov     %rax, 24(%r8)
    mov     32(%rsi), %rax
    mov     %rax, 32(%r8)
    add     $BuilderPendingWithdrawal__mem, %rsi
    add     $BuilderPendingWithdrawal__mem, %r8
    sub     $1, %rcx
    jne     1b
    RETURN_OK
2:  movq    $0, (BeaconState_builder_pending_withdrawals + 8)(%rdi)
3:  RETURN_OK
SPEC_END update_builder_pending_withdrawals

SPEC_LEAF update_next_withdrawal_builder_index
    mov     (BeaconState_builders + 8)(%rdi), %rcx
    test    %rcx, %rcx                      # if len(state.builders) > 0:
    jz      1f
    mov     BeaconState_next_withdrawal_builder_index(%rdi), %rax
    add     (%rsi), %rax                    # next_index = state.next_withdrawal_builder_index + processed_builders_sweep_count
    jc      9f
    xor     %edx, %edx
    div     %rcx
    mov     %rdx, BeaconState_next_withdrawal_builder_index(%rdi)
1:  RETURN_OK
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END update_next_withdrawal_builder_index
.endif

SPEC_LEAF update_next_withdrawal_validator_index
    mov     LIST_COUNT(%rsi), %rax
    cmp     $MAX_WITHDRAWALS_PER_PAYLOAD, %rax
    jne     1f
    dec     %rax                            # (withdrawals[-1].validator_index + 1) % len(state.validators)
    imul    $Withdrawal__mem, %rax, %rax
    mov     (LIST_FIXED + Withdrawal_validator_index)(%rsi,%rax), %rax
    inc     %rax
    jmp     2f
1:  mov     BeaconState_next_withdrawal_validator_index(%rdi), %rax
    add     $MAX_VALIDATORS_PER_WITHDRAWALS_SWEEP, %rax
2:  xor     %edx, %edx
    divq    (BeaconState_validators + 8)(%rdi)
    mov     %rdx, BeaconState_next_withdrawal_validator_index(%rdi)
    RETURN_OK
SPEC_END update_next_withdrawal_validator_index

/* ---------------------------------------------------------------- process_withdrawals */

.if FORK >= FORK_GLOAS
/*
 * (state, config, scratch, result). rbx state, r12 scratch, r13 result, r14 expected, r15 scratch size.
 * update_payload_expected_withdrawals runs before apply_withdrawals: it reads only the expected
 * list, so the order gives the same state, and its room check comes before any change.
 */
SPEC_FUNCTION process_withdrawals
    ENTER 16
    mov     %rdi, %rbx
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     (%r12), %r15
    cmp     $(EXPECTED_SCRATCH + EXPECTED_BYTES), %r15
    jb      9f
    movq    $0, (%r13)
    lea     BeaconState_latest_block_hash(%rbx), %rax   # the parent block is empty: return
    mov     BeaconState_latest_execution_payload_bid(%rbx), %rcx
    lea     ExecutionPayloadBid_block_hash(%rbx,%rcx), %rcx
    NE32    %rax, %rcx, 8f
    lea     -EXPECTED_BYTES(%r15), %rax
    lea     (%r12,%rax), %r14
    mov     %rax, (%r12)
    mov     %rbx, %rdi                      # expected = get_expected_withdrawals(state)
    mov     %r12, %rsi
    mov     %r14, %rdx
    call    lantern_get_expected_withdrawals
    CHECK_STATUS %r13, 7f, 8f
    mov     %rbx, %rdi                      # update_payload_expected_withdrawals(state, expected.withdrawals)
    lea     16(%r14), %rsi
    call    lantern_update_payload_expected_withdrawals
    test    %rax, %rax
    jnz     7f
    mov     %rbx, %rdi                      # apply_withdrawals(state, expected.withdrawals)
    lea     16(%r14), %rsi
    call    lantern_apply_withdrawals
    CHECK_STATUS %r13, 7f, 8f
    mov     %rbx, %rdi
    lea     16(%r14), %rsi
    call    lantern_update_next_withdrawal_index
    mov     %rbx, %rdi
    lea     EXPECTED_BUILDERS(%r14), %rsi   # processed_builder_withdrawals_count
    call    lantern_update_builder_pending_withdrawals
    mov     %rbx, %rdi
    mov     %r14, %rsi                      # processed_partial_withdrawals_count
    call    lantern_update_pending_partial_withdrawals
    mov     %rbx, %rdi
    lea     (EXPECTED_BUILDERS + 8)(%r14), %rsi # processed_builders_sweep_count
    call    lantern_update_next_withdrawal_builder_index
    CHECK_STATUS %r13, 7f, 8f
    mov     %rbx, %rdi
    lea     16(%r14), %rsi
    call    lantern_update_next_withdrawal_validator_index
8:  xor     %eax, %eax
7:  mov     %r15, (%r12)
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END process_withdrawals
.else
/* rbx state, rbp payload, r12 scratch, r13 result, r14 expected, r15 scratch size. */
SPEC_FUNCTION process_withdrawals
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     (%r12), %r15
    cmp     $(EXPECTED_SCRATCH + SWEEP_BYTES), %r15
    jb      9f
    lea     -SWEEP_BYTES(%r15), %rax
    lea     (%r12,%rax), %r14
    mov     %rax, (%r12)
    mov     %rbx, %rdi                      # expected = get_expected_withdrawals(state)
    mov     %r12, %rsi
    mov     %r14, %rdx
    call    lantern_get_expected_withdrawals
    CHECK_STATUS %r13, 7f, 8f
    PART    %rsi, %rcx, %rbp, ExecutionPayload_withdrawals  # assert list(payload.withdrawals) == expected.withdrawals
    cmp     (16 + LIST_COUNT)(%r14), %rcx
    jne     6f
    lea     (16 + LIST_FIXED)(%r14), %rdx
1:  test    %rcx, %rcx
    jz      2f
    mov     Withdrawal_index(%rsi), %rax
    cmp     Withdrawal_index(%rdx), %rax
    jne     6f
    mov     Withdrawal_validator_index(%rsi), %rax
    cmp     Withdrawal_validator_index(%rdx), %rax
    jne     6f
    mov     Withdrawal_address(%rsi), %rax  # address: 20 bytes
    cmp     Withdrawal_address(%rdx), %rax
    jne     6f
    mov     (Withdrawal_address + 8)(%rsi), %rax
    cmp     (Withdrawal_address + 8)(%rdx), %rax
    jne     6f
    mov     (Withdrawal_address + 16)(%rsi), %eax
    cmp     (Withdrawal_address + 16)(%rdx), %eax
    jne     6f
    mov     Withdrawal_amount(%rsi), %rax
    cmp     Withdrawal_amount(%rdx), %rax
    jne     6f
    add     $Withdrawal__mem, %rsi
    add     $Withdrawal__mem, %rdx
    dec     %rcx
    jmp     1b
2:  mov     %rbx, %rdi
    lea     16(%r14), %rsi
    call    lantern_apply_withdrawals
    CHECK_STATUS %r13, 7f, 8f
    mov     %rbx, %rdi
    lea     16(%r14), %rsi
    call    lantern_update_next_withdrawal_index
.if FORK >= FORK_ELECTRA
    mov     %rbx, %rdi
    mov     %r14, %rsi                      # processed_partial_withdrawals_count
    call    lantern_update_pending_partial_withdrawals
.endif
    mov     %rbx, %rdi
    lea     16(%r14), %rsi
    call    lantern_update_next_withdrawal_validator_index
    movq    $0, (%r13)
8:  xor     %eax, %eax
7:  LEAVE 16
6:  movq    $LANTERN_INVALID_WITHDRAWALS, (%r13)
    xor     %eax, %eax
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END process_withdrawals
.endif
