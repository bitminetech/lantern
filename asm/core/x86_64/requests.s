/*
 * Exits, credential changes and execution layer requests, x86-64.
 * Requirements: docs/reference/block-processing.md.
 */

.if FORK >= FORK_ELECTRA
/* The live entries fit on entry. Subtract the occupied bytes before testing for a
 * complete free slot so the size of a hypothetical larger list cannot wrap. */
.if (PendingDeposit__mem != 192) || (BeaconState_pending_partial_withdrawals != BeaconState_pending_deposits + 16)
.error "pending deposit layout"
.endif
LOCAL_FUNCTION lantern_append_pending_deposit
    UNWIND_END_PROLOGUE
    mov     BeaconState_pending_deposits(%rdi), %rax
    mov     (BeaconState_pending_deposits + 8)(%rdi), %rcx
    mov     BeaconState_pending_partial_withdrawals(%rdi), %rdx
.if FORK < FORK_GLOAS
    cmp     $PENDING_DEPOSITS_LIMIT, %rcx
    jae     9f
.endif
    imul    $PendingDeposit__mem, %rcx, %r8
    add     %r8, %rax
    sub     %rax, %rdx
    cmp     $PendingDeposit__mem, %rdx
    jb      9f
    add     $1, %rcx
    mov     %rcx, (BeaconState_pending_deposits + 8)(%rdi)
    add     %rax, %rdi
    mov     $PendingDeposit__mem, %ecx
    rep movsb
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION lantern_append_pending_deposit
.endif

/* ---------------------------------------------------------------- Voluntary exits and credential changes */

/*
 * rbx state, rbp signed exit, r12 config, r13 scratch, r14 result, r15 validator.
 * Locals: L epoch, L+8 predicate, L+16 domain type, L+24 domain (32), L+56 signing root as a ByteList (24 + 32), L+112 pending.
 */
SPEC_FUNCTION process_voluntary_exit
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    NEED_SCRATCH %r13, %rbx, 1, 9f
    mov     (SignedVoluntaryExit_message + VoluntaryExit_validator_index)(%rbp), %rcx
    mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax  # state.validators[voluntary_exit.validator_index]
    cmp     (BeaconState_validators + 8)(%rbx), %rcx
    jae     6f
    VALIDATOR %r15, %rbx, %rcx
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     %r15, %rdi                      # assert is_active_validator(validator, current epoch)
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_is_active_validator
    mov     $LANTERN_INVALID_VOLUNTARY_EXIT, %eax
    cmpq    $0, (L + 8)(%rsp)
    je      6f
    cmpq    $-1, Validator_exit_epoch(%r15) # assert validator.exit_epoch == FAR_FUTURE_EPOCH
    jne     6f
    mov     L(%rsp), %rcx                   # assert current epoch >= voluntary_exit.epoch
    cmp     (SignedVoluntaryExit_message + VoluntaryExit_epoch)(%rbp), %rcx
    jb      6f
    mov     Validator_activation_epoch(%r15), %rdx  # assert current epoch >= activation_epoch + SHARD_COMMITTEE_PERIOD
    add     CONFIG_SHARD_COMMITTEE_PERIOD(%r12), %rdx
    jc      5f
    cmp     %rdx, %rcx
    jb      6f
.if FORK >= FORK_ELECTRA
    mov     %rbx, %rdi                      # assert get_pending_balance_to_withdraw(state, index) == 0
    lea     (SignedVoluntaryExit_message + VoluntaryExit_validator_index)(%rbp), %rsi
    lea     (L + 112)(%rsp), %rdx
    call    lantern_get_pending_balance_to_withdraw
    CHECK_STATUS %r14, 7f, 8f
    mov     $LANTERN_INVALID_VOLUNTARY_EXIT, %eax
    cmpq    $0, (L + 112)(%rsp)
    jne     6f
.endif
    movl    $DOMAIN_VOLUNTARY_EXIT, (L + 16)(%rsp)
.if FORK >= FORK_DENEB
    lea     (L + 16)(%rsp), %rdi            # domain = compute_domain(DOMAIN_VOLUNTARY_EXIT, CAPELLA_FORK_VERSION, gvr)
    lea     CONFIG_CAPELLA_FORK_VERSION(%r12), %rsi
    lea     BeaconState_genesis_validators_root(%rbx), %rdx
    mov     %r13, %rcx
    lea     (L + 24)(%rsp), %r8
    call    lantern_compute_domain
.else
    mov     %rbx, %rdi                      # domain = get_domain(state, DOMAIN_VOLUNTARY_EXIT, voluntary_exit.epoch)
    lea     (L + 16)(%rsp), %rsi
    lea     (SignedVoluntaryExit_message + VoluntaryExit_epoch)(%rbp), %rdx
    mov     %r13, %rcx
    lea     (L + 24)(%rsp), %r8
    call    lantern_get_domain
.endif
    test    %rax, %rax
    jnz     7f
    ADDRESS %rdi, lantern_type_VoluntaryExit
    lea     SignedVoluntaryExit_message(%rbp), %rsi
    lea     (L + 24)(%rsp), %rdx
    mov     %r13, %rcx
    lea     (L + 80)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     7f
    lea     Validator_pubkey(%r15), %rdi    # bls.Verify(validator.pubkey, signing_root, signature)
    lea     SignedVoluntaryExit_signature(%rbp), %rsi
    lea     (L + 56)(%rsp), %rdx
    mov     %r13, %rcx
    call    lantern_verify_root_signature
    test    %rax, %rax
    jnz     7f
    mov     $LANTERN_INVALID_VOLUNTARY_EXIT, %eax
    test    %rdx, %rdx
    jz      6f
    mov     %rbx, %rdi                      # initiate_validator_exit(state, voluntary_exit.validator_index)
    lea     (SignedVoluntaryExit_message + VoluntaryExit_validator_index)(%rbp), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    lantern_initiate_validator_exit
    jmp     7f
8:  xor     %eax, %eax
7:  LEAVE 128
5:  mov     $LANTERN_INVALID_OVERFLOW, %eax
6:  mov     %rax, (%r14)
    xor     %eax, %eax
    LEAVE 128
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 128
SPEC_END process_voluntary_exit

/*
 * Verify a BLS signature over a signing root. rdi public key, rsi signature,
 * rdx a 56-byte buffer whose last 32 bytes hold the root (its first 24 become a
 * ByteList header), rcx scratch. Returns rax status, rdx valid. Locals: rsp+0 valid.
 */
LOCAL_FUNCTION lantern_verify_root_signature
    FRAME 16
    movq    $56, (%rdx)
    movq    $24, 8(%rdx)
    movq    $32, 16(%rdx)
    mov     %rsi, %rax
    mov     %rdx, %rsi
    mov     %rax, %rdx
    mov     %rsp, %r8
    CALL_GLOBAL crypto_bls_verify           # bls.Verify(public_key, signing_root, signature)
    mov     0(%rsp), %rdx
    UNFRAME 16
END_FUNCTION lantern_verify_root_signature

.if FORK >= FORK_CAPELLA
/*
 * rbx state, rbp signed change, r12 config, r13 scratch, r14 result, r15 validator.
 * Locals: L digest (32), L+56 ByteList header (24), L+80 signing root (32),
 * L+112 domain type, L+128 domain (32).
 */
SPEC_FUNCTION process_bls_to_execution_change
    ENTER 176
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    NEED_SCRATCH %r13, %rbx, 0, 9f
    mov     (SignedBLSToExecutionChange_message + BLSToExecutionChange_validator_index)(%rbp), %rcx
    mov     $LANTERN_INVALID_BLS_CHANGE, %eax   # assert address_change.validator_index < len(state.validators)
    cmp     (BeaconState_validators + 8)(%rbx), %rcx
    jae     6f
    VALIDATOR %r15, %rbx, %rcx
    cmpb    $BLS_WITHDRAWAL_PREFIX, Validator_withdrawal_credentials(%r15)  # assert prefix == BLS_WITHDRAWAL_PREFIX
    jne     6f
    lea     (SignedBLSToExecutionChange_message + BLSToExecutionChange_from_bls_pubkey)(%rbp), %rdi
    ADDRESS %rsi, .Lsha256_length_48
    lea     L(%rsp), %rdx
    call    lantern_sha256_short                    # assert withdrawal_credentials[1:] == sha256(from_bls_pubkey)[1:]
    movb    $BLS_WITHDRAWAL_PREFIX, L(%rsp) # the digest with its first byte set to the prefix just checked
    lea     Validator_withdrawal_credentials(%r15), %rcx
    lea     L(%rsp), %rdx
    mov     $LANTERN_INVALID_BLS_CHANGE, %eax
    NE32    %rcx, %rdx, 6f
    movl    $DOMAIN_BLS_TO_EXECUTION_CHANGE, (L + 112)(%rsp)   # compute_domain(DOMAIN_BLS_TO_EXECUTION_CHANGE, GENESIS_FORK_VERSION, gvr)
    lea     (L + 112)(%rsp), %rdi
    lea     CONFIG_GENESIS_FORK_VERSION(%r12), %rsi
    lea     BeaconState_genesis_validators_root(%rbx), %rdx
    mov     %r13, %rcx
    lea     (L + 128)(%rsp), %r8
    call    lantern_compute_domain
    test    %rax, %rax
    jnz     7f
    ADDRESS %rdi, lantern_type_BLSToExecutionChange
    lea     SignedBLSToExecutionChange_message(%rbp), %rsi
    lea     (L + 128)(%rsp), %rdx
    mov     %r13, %rcx
    lea     (L + 80)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     7f
    lea     (SignedBLSToExecutionChange_message + BLSToExecutionChange_from_bls_pubkey)(%rbp), %rdi
    lea     SignedBLSToExecutionChange_signature(%rbp), %rsi
    lea     (L + 56)(%rsp), %rdx
    mov     %r13, %rcx
    call    lantern_verify_root_signature
    test    %rax, %rax
    jnz     7f
    mov     $LANTERN_INVALID_BLS_CHANGE, %eax
    test    %rdx, %rdx
    jz      6f
    lea     Validator_withdrawal_credentials(%r15), %rcx    # 0x01, 11 zero bytes, to_execution_address
    movq    $ETH1_ADDRESS_WITHDRAWAL_PREFIX, (%rcx)
    movl    $0, 8(%rcx)
    lea     (SignedBLSToExecutionChange_message + BLSToExecutionChange_to_execution_address)(%rbp), %rdx
    movdqu  (%rdx), %xmm0
    movdqu  %xmm0, 12(%rcx)
    mov     16(%rdx), %eax
    mov     %eax, 28(%rcx)
    movq    $0, (%r14)
    xor     %eax, %eax
7:  LEAVE 176
6:  mov     %rax, (%r14)
    xor     %eax, %eax
    LEAVE 176
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 176
SPEC_END process_bls_to_execution_change
.endif

/* ---------------------------------------------------------------- Execution layer requests */

.if FORK >= FORK_ELECTRA
/* rbx state, rbp result. Locals: L the PendingDeposit. */
/* One destination pass. The live list fits on entry, so even a progressive
 * list cannot have bit 63 set in the count. Check both limits before writing. */
.if (PENDING_DEPOSITS_LIMIT != (1 << 27)) || (BeaconState_pending_deposits - BeaconState_deposit_requests_start_index != 48) || (DepositRequest_index != 184)
.error "deposit request layout"
.endif
.if FORK < FORK_GLOAS
    .set DR_SHIFT, 27
.else
    .set DR_SHIFT, 63
.endif
SPEC_LEAF process_deposit_request
    mov     BeaconState_pending_deposits(%rdi), %rax
    mov     (BeaconState_pending_deposits+8)(%rdi), %rcx
    mov     BeaconState_pending_partial_withdrawals(%rdi), %rdx
    mov     %rcx, %r10
    shr     $DR_SHIFT, %r10
    jnz     9f
    imul    $PendingDeposit__mem, %rcx, %r10
    add     %r10, %rax
    sub     %rax, %rdx
    cmp     $PendingDeposit__mem, %rdx
    jae     1f
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
1:  add     $1, %rcx
    mov     %rcx, (BeaconState_pending_deposits+8)(%rdi)
    mov     BeaconState_slot(%rdi), %r11
.if FORK == FORK_ELECTRA
    mov     BeaconState_deposit_requests_start_index(%rdi), %rdx
    add     $1, %rdx
    jnz     2f
    mov     DepositRequest_index(%rsi), %rdx
    mov     %rdx, BeaconState_deposit_requests_start_index(%rdi)
.endif
2:  add     %rax, %rdi
    mov     $PendingDeposit_slot, %ecx
    rep movsb
    mov     %r11, (%rdi)
    xor     %eax, %eax
    mov     %rax, (%r8)
    ret
SPEC_END process_deposit_request
.endif

.if FORK >= FORK_ELECTRA
.if (DepositRequest_pubkey != PendingDeposit_pubkey) || (DepositRequest_withdrawal_credentials != PendingDeposit_withdrawal_credentials) || (DepositRequest_amount != PendingDeposit_amount) || (DepositRequest_signature != PendingDeposit_signature) || (PendingDeposit_slot != DepositRequest_signature + 96) || (PendingDeposit__mem > 192)
.error "process_deposit_request copies a DepositRequest's first fields into a PendingDeposit"
.endif
.endif

/* Branch to label when the 20 bytes at addr differ from credentials[12:] of validator. Uses r11. */
.macro DIFF_ADDRESS addr, validator, label
    mov     (\addr), %r11
    cmp     (Validator_withdrawal_credentials + 12)(\validator), %r11
    jne     \label
    mov     8(\addr), %r11
    cmp     (Validator_withdrawal_credentials + 20)(\validator), %r11
    jne     \label
    mov     16(\addr), %r11d
    cmp     (Validator_withdrawal_credentials + 28)(\validator), %r11d
    jne     \label
.endm

/* Branch to label when the 48 bytes at a and at b differ. Uses xmm0-xmm2, r11. */
.macro NE48 a, b, label
    NE32    \a, \b, \label
    mov     32(\a), %r11
    cmp     32(\b), %r11
    jne     \label
    mov     40(\a), %r11
    cmp     40(\b), %r11
    jne     \label
.endm

/* Branch to fail when state rbx has no room for one more pending deposit. */
.macro DEPOSIT_ROOM fail
    mov     BeaconState_pending_deposits(%rbx), %rax
    mov     (BeaconState_pending_deposits + 8)(%rbx), %rcx
    mov     BeaconState_pending_partial_withdrawals(%rbx), %rdx
    sub     %rax, %rdx
    inc     %rcx
    imul    $PendingDeposit__mem, %rcx, %rcx
    cmp     %rdx, %rcx
    ja      \fail
.endm

.if FORK >= FORK_ELECTRA
/*
 * rbx state, rbp request, r12 config, r13 scratch, r14 result, r15 validator,
 * S8 amount, S9 pending balance. Locals: L epoch, L+8 predicate, L+16 index, L+24 pending,
 * L+32 to_withdraw, L+40 exit queue epoch.
 */
SPEC_FUNCTION process_withdrawal_request
    ENTER 160
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    NEED_SCRATCH %r13, %rbx, 1, 9f
    mov     BeaconState_pending_partial_withdrawals(%rbx), %rax    # room for one pending partial withdrawal
    mov     (BeaconState_pending_partial_withdrawals + 8)(%rbx), %rcx
    mov     BeaconState_pending_consolidations(%rbx), %rdx
    sub     %rax, %rdx
    inc     %rcx
    imul    $PendingPartialWithdrawal__mem, %rcx, %rcx
    cmp     %rdx, %rcx
    ja      9f
    movq    $0, (%r14)
    mov     WithdrawalRequest_amount(%rbp), %rax
    mov     %rax, S8(%rsp)
    MOVQ    %rcx, PENDING_PARTIAL_WITHDRAWALS_LIMIT
    cmp     %rcx, (BeaconState_pending_partial_withdrawals + 8)(%rbx)  # queue full, and not a full exit
    jne     1f
    cmp     $FULL_EXIT_REQUEST_AMOUNT, %rax
    jne     8f
1:  mov     %rbx, %rdi
    lea     WithdrawalRequest_validator_pubkey(%rbp), %rsi
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 80)
    cmp     $-1, %rax
    je      8f
    mov     %rax, (L + 16)(%rsp)
    VALIDATOR %r15, %rbx, %rax
    mov     %r15, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_has_execution_withdrawal_credential
    cmpq    $0, (L + 8)(%rsp)
    je      8f
    lea     WithdrawalRequest_source_address(%rbp), %rax
    DIFF_ADDRESS %rax, %r15, 8f
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     %r15, %rdi
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_is_active_validator
    cmpq    $0, (L + 8)(%rsp)
    je      8f
    cmpq    $-1, Validator_exit_epoch(%r15)
    jne     8f
    mov     Validator_activation_epoch(%r15), %rax
    add     CONFIG_SHARD_COMMITTEE_PERIOD(%r12), %rax
    jc      5f
    cmp     %rax, L(%rsp)
    jb      8f
    mov     %rbx, %rdi
    lea     (L + 16)(%rsp), %rsi
    lea     (L + 24)(%rsp), %rdx
    call    lantern_get_pending_balance_to_withdraw
    CHECK_STATUS %r14, 7f, 8f
    mov     (L + 24)(%rsp), %rax
    mov     %rax, S9(%rsp)
    cmpq    $0, S8(%rsp)
    jne     2f
    test    %rax, %rax                      # a full exit, when nothing is pending
    jnz     8f
    mov     %rbx, %rdi
    lea     (L + 16)(%rsp), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    lantern_initiate_validator_exit
    jmp     7f
2:  mov     %r15, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_has_compounding_withdrawal_credential
    cmpq    $0, (L + 8)(%rsp)
    je      8f
    MOVQ    %rcx, MIN_ACTIVATION_BALANCE
    cmp     %rcx, Validator_effective_balance(%r15)    # has_sufficient_effective_balance
    jb      8f
    mov     BeaconState_balances(%rbx), %rdx
    add     %rbx, %rdx
    mov     (L + 16)(%rsp), %rax
    mov     (%rdx,%rax,8), %rdx             # balance
    add     S9(%rsp), %rcx                  # has_excess_balance: balance > MIN_ACTIVATION_BALANCE + pending
    jc      5f
    cmp     %rcx, %rdx
    jbe     8f
    sub     %rcx, %rdx                      # to_withdraw = min(balance - MIN_ACTIVATION_BALANCE - pending, amount)
    mov     S8(%rsp), %rax
    cmp     %rax, %rdx
    cmovae  %rax, %rdx
    mov     %rdx, (L + 32)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 32)(%rsp), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    lea     (L + 40)(%rsp), %r8
    mov     %r14, %r9
    call    lantern_compute_exit_epoch_and_update_churn
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r14)
    jne     8f
    mov     (L + 40)(%rsp), %rax            # withdrawable_epoch = exit_queue_epoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    add     CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY(%r12), %rax
    jc      5f
    PART    %rdx, %rcx, %rbx, BeaconState_pending_partial_withdrawals
    imul    $PendingPartialWithdrawal__mem, %rcx, %rsi
    add     %rsi, %rdx
    mov     (L + 16)(%rsp), %rsi
    mov     %rsi, PendingPartialWithdrawal_validator_index(%rdx)
    mov     (L + 32)(%rsp), %rsi
    mov     %rsi, PendingPartialWithdrawal_amount(%rdx)
    mov     %rax, PendingPartialWithdrawal_withdrawable_epoch(%rdx)
    inc     %rcx
    mov     %rcx, (BeaconState_pending_partial_withdrawals + 8)(%rbx)
8:  xor     %eax, %eax
7:  LEAVE 160
5:  movq    $LANTERN_INVALID_OVERFLOW, (%r14)
    xor     %eax, %eax
    LEAVE 160
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 160
SPEC_END process_withdrawal_request
.endif

.if FORK >= FORK_ELECTRA
/* Compare both keys, then stop at the first validator with that key.
 * Only a matching address, ETH1 prefix, active epoch and no exit qualify. */
.if (ConsolidationRequest__mem != 116) || (ConsolidationRequest_source_pubkey != 20) || (ConsolidationRequest_target_pubkey != 68)
.error "unexpected consolidation request layout"
.endif
.if (Validator__mem != 128) || (Validator_withdrawal_credentials != 48) || (Validator_activation_epoch != 104) || (Validator_exit_epoch != 112)
.error "unexpected validator layout"
.endif
SPEC_LEAF is_valid_switch_to_compounding_request
    .irp k,0,8,16,24,32,40
    mov     (20+\k)(%rsi), %rax
    cmp     (68+\k)(%rsi), %rax
    jne     8f
    .endr
    mov     BeaconState_validators(%rdi), %r8
    add     %rdi, %r8
    mov     (BeaconState_validators+8)(%rdi), %rcx
    xor     %r9d, %r9d
1:  cmp     %rcx, %r9
    jae     8f
    .irp k,0,8,16,24,32,40
    mov     (20+\k)(%rsi), %rax
    cmp     \k(%r8), %rax
    jne     2f
    .endr
    cmpb    $1, Validator_withdrawal_credentials(%r8)
    jne     8f
    .irp k,0,8
    mov     \k(%rsi), %rax
    cmp     (60+\k)(%r8), %rax
    jne     8f
    .endr
    mov     16(%rsi), %eax
    cmp     76(%r8), %eax
    jne     8f
    mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     Validator_activation_epoch(%r8), %rax
    jb      8f
    cmpq    $-1, Validator_exit_epoch(%r8)
    jne     8f
    movq    $1, (%rdx)
    RETURN_OK
2:  add     $128, %r8
    add     $1, %r9
    jmp     1b
8:  movq    $0, (%rdx)
    RETURN_OK
SPEC_END is_valid_switch_to_compounding_request
.endif

.if FORK >= FORK_ELECTRA
/* Check both deposit limits before the first write, then construct the
 * PendingDeposit in its final slot. The signature is c0 followed by zeros. */
.if (Validator__mem != 128) || (Validator_pubkey != 0) || (PendingDeposit_pubkey != 0) || (PendingDeposit_amount != 80) || (PendingDeposit_signature != 88) || (PendingDeposit_slot != 184) || (PendingDeposit__mem != 192) || (GENESIS_SLOT != 0)
.error "excess deposit layout"
.endif
.set QE_SIG, 0xc0
.macro QE_FINISH
    add     %rax, %rdi
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72
    mov     \k(%rsi), %rax
    mov     %rax, \k(%rdi)
    .endr
    mov     %r9, PendingDeposit_amount(%rdi)
    movq    $QE_SIG, PendingDeposit_signature(%rdi)
    xor     %eax, %eax
    .irp k, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184
    mov     %rax, \k(%rdi)
    .endr
    ret
.endm
SPEC_LEAF queue_excess_active_balance
    mov     (%rsi), %rsi
    mov     BeaconState_balances(%rdi), %r8
    add     %rdi, %r8
    lea     (%r8,%rsi,8), %r8
    mov     (%r8), %r9
    MOVQ    %r11, MIN_ACTIVATION_BALANCE
    cmp     %r11, %r9
    ja      3f
    RETURN_OK
3:  mov     BeaconState_pending_deposits(%rdi), %rax
    mov     (BeaconState_pending_deposits+8)(%rdi), %rcx
    mov     BeaconState_pending_partial_withdrawals(%rdi), %rdx
    mov     %rcx, %r10
    shr     $DR_SHIFT, %r10
    jnz     9f
    imul    $PendingDeposit__mem, %rcx, %r10
    add     %r10, %rax
    sub     %rax, %rdx
    cmp     $PendingDeposit__mem, %rdx
    jae     1f
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
1:  add     $1, %rcx
    mov     %rcx, (BeaconState_pending_deposits+8)(%rdi)
    mov     %r11, (%r8)
    sub     %r11, %r9
    imul    $Validator__mem, %rsi, %rsi
    add     BeaconState_validators(%rdi), %rsi
    add     %rdi, %rsi
    QE_FINISH
SPEC_END queue_excess_active_balance
.endif

.if FORK >= FORK_ELECTRA
.if (Validator_withdrawal_credentials != Validator_pubkey + 48) || (PendingDeposit_withdrawal_credentials != PendingDeposit_pubkey + 48)
.error "lantern_queue_excess_active_balance copies pubkey and credentials together"
.endif
.endif

.if FORK >= FORK_ELECTRA
/* Reserve space even if there is no excess. Only after both checks may
 * we set the prefix, so a failure always leaves the validator unchanged. */
.if (Validator_withdrawal_credentials != 48) || (COMPOUNDING_WITHDRAWAL_PREFIX != 2)
.error "compounding credential layout"
.endif
SPEC_LEAF switch_to_compounding_validator
    mov     (%rsi), %rsi
    mov     BeaconState_balances(%rdi), %r8
    add     %rdi, %r8
    lea     (%r8,%rsi,8), %r8
    mov     (%r8), %r9
    MOVQ    %r11, MIN_ACTIVATION_BALANCE
    mov     BeaconState_pending_deposits(%rdi), %rax
    mov     (BeaconState_pending_deposits+8)(%rdi), %rcx
    mov     BeaconState_pending_partial_withdrawals(%rdi), %rdx
    mov     %rcx, %r10
    shr     $DR_SHIFT, %r10
    jnz     9f
    imul    $PendingDeposit__mem, %rcx, %r10
    add     %r10, %rax
    sub     %rax, %rdx
    cmp     $PendingDeposit__mem, %rdx
    jae     1f
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
1:  imul    $Validator__mem, %rsi, %rsi
    add     BeaconState_validators(%rdi), %rsi
    add     %rdi, %rsi
    movb    $COMPOUNDING_WITHDRAWAL_PREFIX, Validator_withdrawal_credentials(%rsi)
    cmp     %r11, %r9
    ja      3f
    RETURN_OK
3:  add     $1, %rcx
    mov     %rcx, (BeaconState_pending_deposits+8)(%rdi)
    mov     %r11, (%r8)
    sub     %r11, %r9
    QE_FINISH
SPEC_END switch_to_compounding_validator
.endif

.if FORK >= FORK_ELECTRA
/*
 * rbx state, rbp balance, r12 config, r13 scratch, r14 out, r15 result, S7 earliest.
 * Locals: L current epoch, L+8 activation exit epoch, L+16 churn.
 */
SPEC_FUNCTION compute_consolidation_epoch_and_update_churn
    ENTER 32
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    NEED_SCRATCH %r13, %rbx, 1, 9f
    movq    $0, (%r15)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    lea     L(%rsp), %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_compute_activation_exit_epoch
    mov     BeaconState_earliest_consolidation_epoch(%rbx), %rax
    mov     (L + 8)(%rsp), %rcx
    cmp     %rcx, %rax
    cmovb   %rcx, %rax
    mov     %rax, S7(%rsp)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    mov     %r13, %rdx
    lea     (L + 16)(%rsp), %rcx
    call    lantern_get_consolidation_churn_limit
    test    %rax, %rax
    jnz     7f
    mov     S7(%rsp), %rsi                  # earliest_consolidation_epoch
    mov     (L + 16)(%rsp), %rdi            # per_epoch_consolidation_churn
    mov     BeaconState_consolidation_balance_to_consume(%rbx), %r8
    cmp     %rsi, BeaconState_earliest_consolidation_epoch(%rbx)
    jae     2f
    mov     %rdi, %r8
2:  cmp     %r8, %rbp
    jbe     3f
    test    %rdi, %rdi                      # the spec divides by the churn
    jz      6f
    mov     %rbp, %rax
    sub     %r8, %rax
    dec     %rax
    xor     %edx, %edx
    div     %rdi
    inc     %rax
    add     %rax, %rsi
    jc      6f
    mul     %rdi
    test    %rdx, %rdx
    jnz     6f
    add     %rax, %r8
    jc      6f
3:  sub     %rbp, %r8
    mov     %r8, BeaconState_consolidation_balance_to_consume(%rbx)
    mov     %rsi, BeaconState_earliest_consolidation_epoch(%rbx)
    mov     %rsi, (%r14)
    xor     %eax, %eax
7:  LEAVE 32
6:  movq    $LANTERN_INVALID_OVERFLOW, (%r15)
    xor     %eax, %eax
    LEAVE 32
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 32
SPEC_END compute_consolidation_epoch_and_update_churn
.endif

.if FORK >= FORK_ELECTRA
/*
 * rbx state, rbp request, r12 config, r13 scratch, r14 result, r15 source,
 * S7 target, S8 source index, S9 target index. Locals: L predicate, L+8 epoch, L+16 churn,
 * L+24 pending, L+32 index, L+40 exit epoch.
 */
SPEC_FUNCTION process_consolidation_request
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    NEED_SCRATCH %r13, %rbx, 1, 9f
    DEPOSIT_ROOM 9f                         # room: one pending deposit or one pending consolidation
    mov     BeaconState_pending_consolidations(%rbx), %rax
    mov     (BeaconState_pending_consolidations + 8)(%rbx), %rcx
    mov     (%rbx), %rdx
    sub     %rax, %rdx
    inc     %rcx
    shl     $4, %rcx
    cmp     %rdx, %rcx
    ja      9f
    movq    $0, (%r14)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    lea     L(%rsp), %rdx
    call    lantern_is_valid_switch_to_compounding_request
    cmpq    $0, L(%rsp)
    je      1f
    mov     %rbx, %rdi                      # switch_to_compounding_validator(state, source_index)
    lea     ConsolidationRequest_source_pubkey(%rbp), %rsi
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 48)
    mov     %rax, (L + 32)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 32)(%rsp), %rsi
    call    lantern_switch_to_compounding_validator
    jmp     7f
1:  lea     ConsolidationRequest_source_pubkey(%rbp), %rax  # source_pubkey == target_pubkey: return
    lea     ConsolidationRequest_target_pubkey(%rbp), %rcx
    NE48    %rax, %rcx, 2f
    jmp     8f
2:  MOVQ    %rcx, PENDING_CONSOLIDATIONS_LIMIT
    cmp     %rcx, (BeaconState_pending_consolidations + 8)(%rbx)
    je      8f
    mov     %rbx, %rdi                      # get_consolidation_churn_limit(state) <= MIN_ACTIVATION_BALANCE: return
    mov     %r12, %rsi
    mov     %r13, %rdx
    lea     (L + 16)(%rsp), %rcx
    call    lantern_get_consolidation_churn_limit
    test    %rax, %rax
    jnz     7f
    MOVQ    %rcx, MIN_ACTIVATION_BALANCE
    cmp     %rcx, (L + 16)(%rsp)
    jbe     8f
    mov     %rbx, %rdi
    lea     ConsolidationRequest_source_pubkey(%rbp), %rsi
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 48)
    cmp     $-1, %rax
    je      8f
    mov     %rax, S8(%rsp)
    mov     %rbx, %rdi
    lea     ConsolidationRequest_target_pubkey(%rbp), %rsi
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 48)
    cmp     $-1, %rax
    je      8f
    mov     %rax, S9(%rsp)
    VALIDATOR %rcx, %rbx, %rax
    mov     %rcx, S7(%rsp)
    VALIDATOR %r15, %rbx, S8(%rsp)
    mov     %r15, %rdi
    lea     L(%rsp), %rsi
    call    lantern_has_execution_withdrawal_credential
    cmpq    $0, L(%rsp)
    je      8f
    lea     ConsolidationRequest_source_address(%rbp), %rax
    DIFF_ADDRESS %rax, %r15, 8f
    mov     S7(%rsp), %rdi
    lea     L(%rsp), %rsi
    call    lantern_has_compounding_withdrawal_credential
    cmpq    $0, L(%rsp)
    je      8f
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     %r15, %rdi
    lea     (L + 8)(%rsp), %rsi
    lea     L(%rsp), %rdx
    call    lantern_is_active_validator
    cmpq    $0, L(%rsp)
    je      8f
    mov     S7(%rsp), %rdi
    lea     (L + 8)(%rsp), %rsi
    lea     L(%rsp), %rdx
    call    lantern_is_active_validator
    cmpq    $0, L(%rsp)
    je      8f
    cmpq    $-1, Validator_exit_epoch(%r15)
    jne     8f
    mov     S7(%rsp), %rax
    cmpq    $-1, Validator_exit_epoch(%rax)
    jne     8f
    mov     Validator_activation_epoch(%r15), %rax
    add     CONFIG_SHARD_COMMITTEE_PERIOD(%r12), %rax
    jc      5f
    cmp     %rax, (L + 8)(%rsp)
    jb      8f
    mov     S8(%rsp), %rax
    mov     %rax, (L + 32)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 32)(%rsp), %rsi
    lea     (L + 24)(%rsp), %rdx
    call    lantern_get_pending_balance_to_withdraw
    CHECK_STATUS %r14, 7f, 8f
    cmpq    $0, (L + 24)(%rsp)
    jne     8f
    mov     %rbx, %rdi                      # source.exit_epoch = compute_consolidation_epoch_and_update_churn(...)
    lea     Validator_effective_balance(%r15), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    lea     (L + 40)(%rsp), %r8
    mov     %r14, %r9
    call    lantern_compute_consolidation_epoch_and_update_churn
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r14)
    jne     8f
    mov     (L + 40)(%rsp), %rax
    mov     %rax, Validator_exit_epoch(%r15)
    add     CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY(%r12), %rax
    jc      5f
    mov     %rax, Validator_withdrawable_epoch(%r15)
    PART    %rdx, %rcx, %rbx, BeaconState_pending_consolidations
    mov     %rcx, %rax
    shl     $4, %rax
    add     %rax, %rdx
    mov     S8(%rsp), %rax
    mov     %rax, PendingConsolidation_source_index(%rdx)
    mov     S9(%rsp), %rax
    mov     %rax, PendingConsolidation_target_index(%rdx)
    inc     %rcx
    mov     %rcx, (BeaconState_pending_consolidations + 8)(%rbx)
8:  xor     %eax, %eax
7:  LEAVE 128
5:  movq    $LANTERN_INVALID_OVERFLOW, (%r14)
    xor     %eax, %eax
    LEAVE 128
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 128
SPEC_END process_consolidation_request
.endif

/* ---------------------------------------------------------------- get_execution_requests_list */

/* The SSZ bytes of one request of each kind. */
.set DEPOSIT_REQUEST_SSZ, 48 + 32 + 8 + 96 + 8
.set WITHDRAWAL_REQUEST_SSZ, 20 + 48 + 8
.set CONSOLIDATION_REQUEST_SSZ, 20 + 48 + 48
.set BUILDER_DEPOSIT_REQUEST_SSZ, 48 + 32 + 8 + 96
.set BUILDER_EXIT_REQUEST_SSZ, 20 + 48

.if FORK >= FORK_ELECTRA
.if DepositRequest_pubkey != 0 || DepositRequest_withdrawal_credentials != 48 || DepositRequest_amount != 80 || DepositRequest_signature != 88 || DepositRequest_index != 184 || DepositRequest__mem != DEPOSIT_REQUEST_SSZ
.error "a DepositRequest value is its SSZ bytes"
.endif
.if ConsolidationRequest_source_address != 0 || ConsolidationRequest_source_pubkey != 20 || ConsolidationRequest_target_pubkey != 68 || ConsolidationRequest__mem != CONSOLIDATION_REQUEST_SSZ
.error "a ConsolidationRequest value is its SSZ bytes"
.endif
.if WithdrawalRequest_source_address != 0 || WithdrawalRequest_validator_pubkey != 20
.error "a WithdrawalRequest value starts with its first 68 SSZ bytes"
.endif
.if DEPOSIT_REQUEST_TYPE != 0 || WITHDRAWAL_REQUEST_TYPE != 1 || CONSOLIDATION_REQUEST_TYPE != 2
.error "get_execution_requests_list writes the kind's position as its type"
.endif
.if FORK >= FORK_GLOAS
.if BuilderDepositRequest_pubkey != 0 || BuilderDepositRequest_withdrawal_credentials != 48 || BuilderDepositRequest_amount != 80 || BuilderDepositRequest_signature != 88 || BuilderDepositRequest__mem != BUILDER_DEPOSIT_REQUEST_SSZ
.error "a BuilderDepositRequest value is its SSZ bytes"
.endif
.if BuilderExitRequest_source_address != 0 || BuilderExitRequest_pubkey != 20
.error "a BuilderExitRequest value starts with its 68 SSZ bytes"
.endif
.if BUILDER_DEPOSIT_REQUEST_TYPE != 3 || BUILDER_EXIT_REQUEST_TYPE != 4
.error "get_execution_requests_list writes the kind's position as its type"
.endif
.set REQUEST_KINDS, 5
.else
.set REQUEST_KINDS, 3
.endif

/*
 * (execution_requests, out): rbx the requests, rbp out, r12 the write position, r13 the type,
 * r14 the entries, r15 their count, S7 the SSZ bytes of one, S8 the bytes of its value, S9 the bytes
 * of the value that are SSZ bytes.
 */
SPEC_FUNCTION get_execution_requests_list
    ENTER 0
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     24(%rbp), %r12
    xor     %r13d, %r13d
1:  cmp     $REQUEST_KINDS, %r13            # each kind, in type order
    jae     9f
    test    %r13, %r13
    jz      10f
    cmp     $2, %r13
    jb      11f
    je      12f
.if FORK >= FORK_GLOAS
    cmp     $3, %r13
    je      13f
    PART    %r14, %r15, %rbx, ExecutionRequests_builder_exits
    movq    $BUILDER_EXIT_REQUEST_SSZ, S7(%rsp)
    movq    $BuilderExitRequest__mem, S8(%rsp)
    movq    $BUILDER_EXIT_REQUEST_SSZ, S9(%rsp)
    jmp     4f
13: PART    %r14, %r15, %rbx, ExecutionRequests_builder_deposits
    movq    $BUILDER_DEPOSIT_REQUEST_SSZ, S7(%rsp)
    movq    $BuilderDepositRequest__mem, S8(%rsp)
    movq    $BUILDER_DEPOSIT_REQUEST_SSZ, S9(%rsp)
    jmp     4f
.endif
10: PART    %r14, %r15, %rbx, ExecutionRequests_deposits
    movq    $DEPOSIT_REQUEST_SSZ, S7(%rsp)
    movq    $DepositRequest__mem, S8(%rsp)
    movq    $DEPOSIT_REQUEST_SSZ, S9(%rsp)
    jmp     4f
11: PART    %r14, %r15, %rbx, ExecutionRequests_withdrawals
    movq    $WITHDRAWAL_REQUEST_SSZ, S7(%rsp)
    movq    $WithdrawalRequest__mem, S8(%rsp)
    movq    $(20 + 48), S9(%rsp)
    jmp     4f
12: PART    %r14, %r15, %rbx, ExecutionRequests_consolidations
    movq    $CONSOLIDATION_REQUEST_SSZ, S7(%rsp)
    movq    $ConsolidationRequest__mem, S8(%rsp)
    movq    $CONSOLIDATION_REQUEST_SSZ, S9(%rsp)
4:  test    %r15, %r15                      # an empty list: no element
    jz      8f
    mov     S7(%rsp), %rax                  # the element: its length, the type, the requests
    imul    %r15, %rax
    inc     %rax
    mov     (%rbp), %rcx                    # room: 8 + the element
    add     %rbp, %rcx
    sub     %r12, %rcx
    lea     8(%rax), %rdx
    cmp     %rdx, %rcx
    jb      7f
    mov     %rax, (%r12)
    mov     %r13b, 8(%r12)
    add     $9, %r12
5:  mov     %r12, %rdi                      # each request's SSZ bytes
    mov     %r14, %rsi
    mov     S9(%rsp), %rcx
    rep movsb
    cmp     $1, %r13                        # a withdrawal request: its amount after a pad of its value
    jne     6f
    mov     WithdrawalRequest_amount(%r14), %rax
    mov     %rax, (%rdi)
6:  add     S7(%rsp), %r12
    add     S8(%rsp), %r14
    dec     %r15
    jnz     5b
8:  inc     %r13
    jmp     1b
9:  lea     24(%rbp), %rax
    mov     %r12, %rcx
    sub     %rax, %rcx
    movq    $24, 8(%rbp)
    mov     %rcx, 16(%rbp)
    xor     %eax, %eax
    LEAVE 0
7:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 0
SPEC_END get_execution_requests_list
.endif
