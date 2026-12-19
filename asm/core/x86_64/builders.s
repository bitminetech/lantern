/*
 * Builders, gloas, x86-64. Requirements: docs/reference/block-processing.md and
 * docs/reference/epoch-processing.md.
 */

.if (BuilderDepositRequest_pubkey != DepositData_pubkey) || (BuilderDepositRequest_withdrawal_credentials != DepositData_withdrawal_credentials) || (BuilderDepositRequest_amount != DepositData_amount) || (BuilderDepositRequest_signature != DepositData_signature)
.error "BuilderDepositRequest does not have the DepositData layout"
.endif
.if (BUILDER_INDEX_FLAG != (1 << 40)) || (BUILDER_WITHDRAWAL_PREFIX != 0xb0)
.error "the builder code tests bit 40 and the prefix 0xb0"
.endif
.if FAR_FUTURE_EPOCH != 0xffffffffffffffff
.error "the builder code writes and compares FAR_FUTURE_EPOCH as -1"
.endif

/* The builder lists, as PartSpecs: PartRef, next PartRef, stride. */
    RODATA
    .p2align 3
part_builders:
    .quad BeaconState_builders, BeaconState_builder_pending_withdrawals, Builder__mem
part_builder_pending_withdrawals:
    .quad BeaconState_builder_pending_withdrawals, BeaconState_latest_execution_payload_bid, BuilderPendingWithdrawal__mem
    .text

/* ---------------------------------------------------------------- Predicates and conversions */

SPEC_LEAF is_builder_index
    mov     (%rdi), %rax
    shr     $40, %rax
    and     $1, %eax                        # validator_index & BUILDER_INDEX_FLAG != 0
    mov     %rax, (%rsi)
    RETURN_OK
SPEC_END is_builder_index

SPEC_LEAF convert_builder_index_to_validator_index
    mov     (%rdi), %rax
    bts     $40, %rax
    mov     %rax, (%rsi)
    RETURN_OK
SPEC_END convert_builder_index_to_validator_index

SPEC_LEAF convert_validator_index_to_builder_index
    mov     (%rdi), %rax
    btr     $40, %rax
    mov     %rax, (%rsi)
    RETURN_OK
SPEC_END convert_validator_index_to_builder_index

SPEC_LEAF is_builder_withdrawal_credential
    xor     %eax, %eax
    cmpb    $BUILDER_WITHDRAWAL_PREFIX, (%rdi)  # withdrawal_credentials[:1] == BUILDER_WITHDRAWAL_PREFIX
    sete    %al
    mov     %rax, (%rsi)
    RETURN_OK
SPEC_END is_builder_withdrawal_credential

/* r9 = the Builder of state rdi at index rsi (a value); else branch to fail. Uses r9. */
.macro BUILDER_AT fail
    cmp     (BeaconState_builders + 8)(%rdi), %rsi
    jae     \fail
    imul    $Builder__mem, %rsi, %r9
    add     BeaconState_builders(%rdi), %r9
    add     %rdi, %r9
.endm

SPEC_LEAF is_active_builder
    mov     (%rsi), %rsi
    BUILDER_AT 9f
    movq    $0, (%rdx)
    mov     Builder_deposit_epoch(%r9), %rax    # builder.deposit_epoch < state.finalized_checkpoint.epoch
    cmp     (BeaconState_finalized_checkpoint + Checkpoint_epoch)(%rdi), %rax
    jae     1f
    xor     %eax, %eax
    cmpq    $-1, Builder_withdrawable_epoch(%r9)    # and builder.withdrawable_epoch == FAR_FUTURE_EPOCH
    sete    %al
    mov     %rax, (%rdx)
1:  RETURN_OK
9:  mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    ret
SPEC_END is_active_builder

/* ---------------------------------------------------------------- Balances */

SPEC_LEAF get_pending_balance_to_withdraw_for_builder
    mov     (%rsi), %rsi
    xor     %eax, %eax                      # balance
    PART    %r8, %rcx, %rdi, BeaconState_builder_pending_withdrawals
1:  test    %rcx, %rcx                      # for withdrawal in state.builder_pending_withdrawals
    jz      2f
    cmp     BuilderPendingWithdrawal_builder_index(%r8), %rsi
    jne     11f
    add     BuilderPendingWithdrawal_amount(%r8), %rax
    jc      9f
11: add     $BuilderPendingWithdrawal__mem, %r8
    dec     %rcx
    jmp     1b
2:  lea     BeaconState_builder_pending_payments(%rdi), %r8
    mov     $(2 * SLOTS_PER_EPOCH), %ecx    # for payment in state.builder_pending_payments
3:  cmp     (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_builder_index)(%r8), %rsi
    jne     31f
    add     (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_amount)(%r8), %rax
    jc      9f
31: add     $BuilderPendingPayment__mem, %r8
    dec     %rcx
    jnz     3b
    mov     %rax, (%rdx)
    RETURN_OK
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END get_pending_balance_to_withdraw_for_builder

/* rbx state, rbp builder index pointer, r12 bid amount pointer, r13 out. Locals: L pending withdrawals amount. */
SPEC_FUNCTION can_builder_cover_bid
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    movq    $0, (%r13)
    mov     (%rbp), %rsi
    BUILDER_AT 6f
    mov     %rbx, %rdi                      # pending_withdrawals_amount
    mov     %rbp, %rsi
    lea     L(%rsp), %rdx
    call    lantern_get_pending_balance_to_withdraw_for_builder
    test    %rax, %rax
    jnz     7f
    mov     %rbx, %rdi
    mov     (%rbp), %rsi
    BUILDER_AT 6f
    mov     Builder_balance(%r9), %rcx      # builder_balance
    MOVQ    %rax, MIN_DEPOSIT_AMOUNT
    add     L(%rsp), %rax                   # min_balance = MIN_DEPOSIT_AMOUNT + pending_withdrawals_amount
    jc      5f
    cmp     %rax, %rcx
    jb      8f                              # builder_balance < min_balance: False
    sub     %rax, %rcx
    xor     %eax, %eax
    cmp     (%r12), %rcx                    # builder_balance - min_balance >= bid_amount
    setae   %al
    mov     %rax, (%r13)
8:  xor     %eax, %eax
7:  LEAVE 16
5:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 16
6:  mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    LEAVE 16
SPEC_END can_builder_cover_bid

/* rbx out. Locals: L total active balance. */
SPEC_FUNCTION get_builder_payment_quorum_threshold
    ENTER 16
    mov     %rdx, %rbx
    lea     L(%rsp), %rdx
    call    lantern_get_total_active_balance
    test    %rax, %rax
    jnz     7f
    mov     L(%rsp), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # per_slot_balance = get_total_active_balance(state) // SLOTS_PER_EPOCH
    mov     $BUILDER_PAYMENT_THRESHOLD_NUMERATOR, %ecx
    mul     %rcx                            # quorum = per_slot_balance * BUILDER_PAYMENT_THRESHOLD_NUMERATOR
    test    %rdx, %rdx
    jnz     6f
    mov     $BUILDER_PAYMENT_THRESHOLD_DENOMINATOR, %ecx
    div     %rcx
    mov     %rax, (%rbx)
    xor     %eax, %eax
7:  LEAVE 16
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 16
SPEC_END get_builder_payment_quorum_threshold

/* ---------------------------------------------------------------- Mutators */

/* (state, builder_index, config, result). */
SPEC_LEAF initiate_builder_exit
    movq    $0, (%rcx)
    mov     (%rsi), %rsi
    BUILDER_AT 9f
    mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    add     CONFIG_MIN_BUILDER_WITHDRAWABILITY_DELAY(%rdx), %rax   # get_current_epoch(state) + MIN_BUILDER_WITHDRAWABILITY_DELAY
    jc      8f
    mov     %rax, Builder_withdrawable_epoch(%r9)
    RETURN_OK
8:  movq    $LANTERN_INVALID_OVERFLOW, (%rcx)
    RETURN_OK
9:  movq    $LANTERN_INVALID_VALIDATOR_INDEX, (%rcx)
    RETURN_OK
SPEC_END initiate_builder_exit

/* Settle one Gloas payment. The queue ends at the execution payload bid.
 * Test the remaining space before the first write, including for a full queue. */
.if BuilderPendingWithdrawal__mem != 40 || BuilderPendingPayment__mem != 56
.error "unexpected builder payment layout"
.endif
.if BuilderPendingPayment_withdrawal != 8 || BuilderPendingWithdrawal_amount != 24
.error "unexpected withdrawal layout"
.endif
.if BeaconState_latest_execution_payload_bid != (BeaconState_builder_pending_withdrawals + 16)
.error "unexpected pending withdrawals boundary"
.endif
SPEC_LEAF settle_builder_payment
    mov     (%rsi), %rax
    cmp     $(2 * SLOTS_PER_EPOCH), %rax
    jae     6f
    imul    $56, %rax, %rax
    lea     BeaconState_builder_pending_payments(%rdi,%rax), %rsi
    cmpq    $0, 32(%rsi)
    je      1f
    lea     BeaconState_builder_pending_withdrawals(%rdi), %rcx
    mov     8(%rcx), %rdx
    imul    $40, %rdx, %rax
    add     (%rcx), %rax
    mov     16(%rcx), %r8
    sub     %rax, %r8
    cmp     $40, %r8
    jb      9f
    inc     %rdx
    mov     %rdx, 8(%rcx)
    add     %rax, %rdi
    .irp k, 0, 8, 16, 24, 32
    mov     (8 + \k)(%rsi), %rax
    mov     %rax, \k(%rdi)
    .endr
1:  xor     %eax, %eax
    .irp k, 0, 8, 16, 24, 32, 40, 48
    mov     %rax, \k(%rsi)
    .endr
    ret
6:  mov     $LANTERN_INVALID_INDEX, %eax
    ret
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
SPEC_END settle_builder_payment

/* ---------------------------------------------------------------- Builder deposit requests */

/*
 * (request, config, scratch, valid). rbx request, rbp config, r12 scratch, r13 out. Locals: L domain
 * type, L+8 the zero root (32), L+40 domain (32), L+72 message (24 + 32, the signing root at L+96).
 */
SPEC_FUNCTION is_valid_builder_deposit_signature
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    movl    $DOMAIN_BUILDER_DEPOSIT, L(%rsp)
    pxor    %xmm0, %xmm0
    movdqu  %xmm0, (L + 8)(%rsp)
    movdqu  %xmm0, (L + 24)(%rsp)
    lea     L(%rsp), %rdi                   # domain = compute_domain(DOMAIN_BUILDER_DEPOSIT)
    lea     CONFIG_GENESIS_FORK_VERSION(%rbp), %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 40)(%rsp), %r8
    call    lantern_compute_domain
    test    %rax, %rax
    jnz     7f
    ADDRESS %rdi, lantern_type_DepositMessage   # signing_root = compute_signing_root(deposit_message, domain)
    mov     %rbx, %rsi
    lea     (L + 40)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 96)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     7f
    movq    $56, (L + 72)(%rsp)
    movq    $24, (L + 80)(%rsp)
    movq    $32, (L + 88)(%rsp)
    lea     BuilderDepositRequest_pubkey(%rbx), %rdi    # bls.Verify(request.pubkey, signing_root, request.signature)
    lea     (L + 72)(%rsp), %rsi
    lea     BuilderDepositRequest_signature(%rbx), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 128
SPEC_END is_valid_builder_deposit_signature

/*
 * (pending_deposits, count, pubkey, config, scratch, out). rbx the deposit, rbp deposits left, r12 pubkey,
 * r13 config, r14 scratch, r15 out, S7 scratch size.
 */
SPEC_FUNCTION is_pending_validator
    ENTER 16
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    movq    $0, (%r15)
    mov     (%r14), %rax
    mov     %rax, S7(%rsp)
1:  test    %rbp, %rbp                      # for pending_deposit in pending_deposits
    jz      8f
    .irp o, 0, 8, 16, 24, 32, 40
    mov     (PendingDeposit_pubkey + \o)(%rbx), %rax    # pending_deposit.pubkey != pubkey: continue
    cmp     \o(%r12), %rax
    jne     2f
    .endr
    mov     S7(%rsp), %rax
    mov     %rax, (%r14)
    mov     %rbx, %rdi                      # is_valid_deposit_signature(pubkey, withdrawal_credentials, amount, signature): True
    mov     %r13, %rsi
    mov     %r14, %rdx
    mov     %r15, %rcx
    call    lantern_is_valid_deposit_signature
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r15)
    jne     8f
2:  add     $PendingDeposit__mem, %rbx
    dec     %rbp
    jmp     1b
8:  xor     %eax, %eax
7:  mov     S7(%rsp), %rcx
    mov     %rcx, (%r14)
    LEAVE 16
SPEC_END is_pending_validator

/* Public-key rows, aligned query and output index. */
LOCAL_FUNCTION lantern_builder_find
    UNWIND_END_PROLOGUE
    PUBKEY_LOOKUP
END_FUNCTION lantern_builder_find

SPEC_LEAF get_index_for_new_builder
    mov     BeaconState_slot(%rdi), %r8
    shr     $LOG2_SLOTS_PER_EPOCH, %r8      # get_current_epoch(state)
    PART    %rdx, %rcx, %rdi, BeaconState_builders
    xor     %eax, %eax
1:  cmp     %rcx, %rax
    jae     2f
    cmp     %r8, Builder_withdrawable_epoch(%rdx)   # builder.withdrawable_epoch <= get_current_epoch(state)
    ja      11f
    cmpq    $0, Builder_balance(%rdx)       # and builder.balance == 0
    je      2f
11: add     $Builder__mem, %rdx
    inc     %rax
    jmp     1b
2:  mov     %rax, (%rsi)                    # else len(state.builders)
    RETURN_OK
SPEC_END get_index_for_new_builder

/* Scan in index order, reusing the first withdrawn zero-balance entry.
 * Append only when the next part leaves enough room. The address starts
 * at an odd byte in Builder, so copy its 20 bytes without overreading. */
.if Builder__mem != 96 || Builder_version != 48 || Builder_execution_address != 49 || Builder_balance != 72
.error "recheck Builder field packing"
.endif
.if BeaconState_builder_pending_withdrawals != BeaconState_builders + 24 + SLOTS_PER_HISTORICAL_ROOT / 8 + 2 * SLOTS_PER_EPOCH * 56
.error "recheck builders capacity"
.endif
SPEC_LEAF add_builder_to_registry
    mov     BeaconState_slot(%rdi), %r11
    shr     $LOG2_SLOTS_PER_EPOCH, %r11
    mov     BeaconState_builders(%rdi), %rax
    add     %rdi, %rax
    mov     (BeaconState_builders + 8)(%rdi), %r10
1:  test    %r10, %r10
    jz      3f
    cmp     %r11, Builder_withdrawable_epoch(%rax)
    ja      2f
    cmpq    $0, Builder_balance(%rax)
    je      4f
2:  add     $Builder__mem, %rax
    sub     $1, %r10
    jmp     1b
3:  mov     BeaconState_builder_pending_withdrawals(%rdi), %r11
    add     %rdi, %r11
    sub     %rax, %r11
    cmp     $Builder__mem, %r11
    jb      9f
    mov     (BeaconState_builders + 8)(%rdi), %r10
    add     $1, %r10
    mov     %r10, (BeaconState_builders + 8)(%rdi)
4:
    .irp i, 0, 8, 16, 24, 32, 40
    mov     \i(%rsi), %r10
    mov     %r10, \i(%rax)
    .endr
    movzbl  (%rdx), %r10d
    mov     %r10, Builder_version(%rax)
    movq    $0, 64(%rax)
    .irp i, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    movzbl  \i(%rcx), %r10d
    mov     %r10b, (Builder_execution_address + \i)(%rax)
    .endr
    mov     (%r8), %r10
    mov     %r10, Builder_balance(%rax)
    mov     (%r9), %r10
    shr     $LOG2_SLOTS_PER_EPOCH, %r10
    mov     %r10, Builder_deposit_epoch(%rax)
    movq    $-1, Builder_withdrawable_epoch(%rax)
    RETURN_OK
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
SPEC_END add_builder_to_registry

/*
 * rbx state, rbp request, r12 config, r13 scratch, r14 result, r15 the builder.
 * Locals: L valid, L+8 PAYLOAD_BUILDER_VERSION.
 */
SPEC_FUNCTION process_builder_deposit_request
    ENTER 96
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    movq    $0, (%r14)
    lea     BuilderDepositRequest_withdrawal_credentials(%rbp), %rdi
    lea     L(%rsp), %rsi
    call    lantern_is_builder_withdrawal_credential
    cmpq    $0, L(%rsp)
    je      8f                              # an unexpected prefix: ignored
    mov     %rbx, %rdi                      # request.pubkey in builder_pubkeys
    lea     BuilderDepositRequest_pubkey(%rbp), %rsi
    FIND_PUBKEY_INDEX lantern_builder_find, BeaconState_builders, Builder__mem, (L + 16)
    cmp     (BeaconState_builders + 8)(%rbx), %rax
    jb      2f
    mov     %rbp, %rdi                      # if is_valid_builder_deposit_signature(request):
    mov     %r12, %rsi
    mov     %r13, %rdx
    lea     L(%rsp), %rcx
    call    lantern_is_valid_builder_deposit_signature
    test    %rax, %rax
    jnz     7f
    cmpq    $0, L(%rsp)
    je      8f
    movq    $PAYLOAD_BUILDER_VERSION, (L + 8)(%rsp)
    mov     %rbx, %rdi                      # add_builder_to_registry(state, pubkey, PAYLOAD_BUILDER_VERSION, withdrawal_credentials[12:], amount, state.slot)
    lea     BuilderDepositRequest_pubkey(%rbp), %rsi
    lea     (L + 8)(%rsp), %rdx
    lea     (BuilderDepositRequest_withdrawal_credentials + 12)(%rbp), %rcx
    lea     BuilderDepositRequest_amount(%rbp), %r8
    mov     BeaconState_slot(%rbx), %rax
    mov     %rax, L(%rsp)
    lea     L(%rsp), %r9
    call    lantern_add_builder_to_registry
    jmp     7f
2:  imul    $Builder__mem, %rax, %r15       # builder = state.builders[builder_pubkeys.index(request.pubkey)]
    add     BeaconState_builders(%rbx), %r15
    add     %rbx, %r15
    cmpq    $-1, Builder_withdrawable_epoch(%r15)
    je      3f
    cmpq    $0, Builder_balance(%r15)
    jne     3f                              # exited and swept:
    mov     BeaconState_slot(%rbx), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    add     CONFIG_MIN_BUILDER_WITHDRAWABILITY_DELAY(%r12), %rax   # builder.withdrawable_epoch = epoch + MIN_BUILDER_WITHDRAWABILITY_DELAY
    jc      5f
    mov     %rax, Builder_withdrawable_epoch(%r15)
3:  mov     Builder_balance(%r15), %rax     # builder.balance += request.amount
    add     BuilderDepositRequest_amount(%rbp), %rax
    jc      5f
    mov     %rax, Builder_balance(%r15)
8:  xor     %eax, %eax
7:  LEAVE 96
5:  movq    $LANTERN_INVALID_OVERFLOW, (%r14)
    xor     %eax, %eax
    LEAVE 96
SPEC_END process_builder_deposit_request

/* ---------------------------------------------------------------- Builder exit requests */

/* Find the first key in registry order. Compare exactly 48 key bytes and
 * 20 address bytes, including the unaligned address starting at byte 49.
 * Accumulate both sources of pending balance before committing an exit. */
.if BuilderExitRequest_pubkey != 20 || BuilderExitRequest_source_address != 0 || Builder_execution_address != 49
.error "unexpected builder exit request layout"
.endif
.if Builder_deposit_epoch != 80 || Builder_withdrawable_epoch != 88 || Builder__mem != 96
.error "unexpected builder layout"
.endif
SPEC_LEAF process_builder_exit_request
    mov     BeaconState_builders(%rdi), %r9
    add     %rdi, %r9
    mov     (BeaconState_builders+8)(%rdi), %rcx
    xor     %r10d, %r10d
1:  test    %rcx, %rcx
    jz      8f
    xor     %r11d, %r11d
2:  mov     (%r9,%r11), %eax
    cmp     BuilderExitRequest_pubkey(%rsi,%r11), %eax
    jne     3f
    add     $4, %r11
    cmp     $48, %r11
    jne     2b
    jmp     4f
3:  add     $96, %r9
    add     $1, %r10
    sub     $1, %rcx
    jmp     1b
4:  mov     80(%r9), %rax
    cmp     BeaconState_finalized_checkpoint(%rdi), %rax
    jae     8f
    cmpq    $-1, 88(%r9)
    jne     8f
    xor     %r11d, %r11d
5:  movzbl  49(%r9,%r11), %eax
    cmp     (%rsi,%r11), %al
    jne     8f
    add     $1, %r11
    cmp     $20, %r11
    jne     5b
    xor     %r11d, %r11d
    mov     BeaconState_builder_pending_withdrawals(%rdi), %rsi
    add     %rdi, %rsi
    mov     (BeaconState_builder_pending_withdrawals+8)(%rdi), %rcx
6:  test    %rcx, %rcx
    jz      7f
    cmp     32(%rsi), %r10
    jne     61f
    add     24(%rsi), %r11
    jc      9f
61: add     $40, %rsi
    sub     $1, %rcx
    jmp     6b
7:  lea     BeaconState_builder_pending_payments(%rdi), %rsi
    mov     $(2*SLOTS_PER_EPOCH), %ecx
71: cmp     40(%rsi), %r10
    jne     72f
    add     32(%rsi), %r11
    jc      9f
72: add     $56, %rsi
    sub     $1, %rcx
    jne     71b
    test    %r11, %r11
    jnz     8f
    mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    add     CONFIG_MIN_BUILDER_WITHDRAWABILITY_DELAY(%rdx), %rax
    jc      9f
    mov     %rax, 88(%r9)
8:  xor     %eax, %eax
    mov     %rax, (%r8)
    ret
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    mov     %rax, (%r8)
    xor     %eax, %eax
    ret
SPEC_END process_builder_exit_request

/* ---------------------------------------------------------------- Epoch processing */

/* Test room before updating state. Sum active balances with carry checks,
 * then release qualifying withdrawals in order. Rotate the two payment
 * windows one word at a time, clearing each consumed word. */
.if BeaconState_latest_execution_payload_bid != BeaconState_builder_pending_withdrawals + 16
.error "builder withdrawal bounds"
.endif
.if BuilderPendingPayment__mem != 56 || BuilderPendingPayment_withdrawal != 8 || BuilderPendingWithdrawal__mem != 40 || Validator__mem != 128
.error "builder payment layout"
.endif
.if BUILDER_PAYMENT_THRESHOLD_NUMERATOR != 6 || BUILDER_PAYMENT_THRESHOLD_DENOMINATOR != 10
.error "builder payment quorum"
.endif
SPEC_LEAF process_builder_pending_payments
    mov     BeaconState_builder_pending_withdrawals(%rdi), %r9
    mov     (BeaconState_builder_pending_withdrawals+8)(%rdi), %r10
    mov     BeaconState_latest_execution_payload_bid(%rdi), %r8
    mov     %r10, %rax
    shl     $5, %rax
    add     %rax, %r9
    mov     %r10, %rax
    shl     $3, %rax
    add     %rax, %r9
    sub     %r9, %r8
    mov     $(SLOTS_PER_EPOCH * 40), %eax
    cmp     %rax, %r8
    jb      9f
    add     %rdi, %r9
    mov     (BeaconState_validators+8)(%rdi), %r8
    mov     %r8, %rax
    shl     $3, %rax
    add     $32, %rax
    mov     (%rdx), %r11
    cmp     %rax, %r11
    jb      9f
    mov     BeaconState_validators(%rdi), %rsi
    add     %rdi, %rsi
    mov     BeaconState_slot(%rdi), %rdx
    shr     $LOG2_SLOTS_PER_EPOCH, %rdx
    xor     %r11d, %r11d
1:  test    %r8, %r8
    je      3f
    mov     Validator_activation_epoch(%rsi), %rax
    cmp     %rax, %rdx
    jb      2f
    mov     Validator_exit_epoch(%rsi), %rax
    cmp     %rax, %rdx
    jae     2f
    mov     Validator_effective_balance(%rsi), %rax
    add     %rax, %r11
    jb      8f
2:  add     $128, %rsi
    sub     $1, %r8
    jmp     1b
3:  mov     $EFFECTIVE_BALANCE_INCREMENT, %eax
    cmp     %rax, %r11
    jae     31f
    mov     %rax, %r11
31: shr     $LOG2_SLOTS_PER_EPOCH, %r11
    mov     %r11, %rax
    shl     $1, %rax
    shl     $2, %r11
    add     %r11, %rax
    xor     %edx, %edx
    mov     $10, %r8d
    div     %r8
    mov     %rax, %r8
    mov     $BeaconState_builder_pending_payments, %esi
    add     %rdi, %rsi
    mov     $SLOTS_PER_EPOCH, %edx
4:  mov     (%rsi), %rax
    cmp     %r8, %rax
    jb      5f
    .irp k, 0, 8, 16, 24, 32
    mov     (8+\k)(%rsi), %rax
    mov     %rax, \k(%r9)
    .endr
    add     $40, %r9
    add     $1, %r10
5:  add     $56, %rsi
    sub     $1, %rdx
    test    %rdx, %rdx
    jne     4b
    mov     %r10, (BeaconState_builder_pending_withdrawals+8)(%rdi)
    mov     $BeaconState_builder_pending_payments, %eax
    add     %rax, %rdi
    mov     $(SLOTS_PER_EPOCH * 7), %edx
    xor     %r8d, %r8d
6:  mov     (%rsi), %rax
    mov     %rax, (%rdi)
    mov     %r8, (%rsi)
    add     $8, %rsi
    add     $8, %rdi
    sub     $1, %rdx
    test    %rdx, %rdx
    jne     6b
    mov     %r8, (%rcx)
    xor     %eax, %eax
    ret
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
SPEC_END process_builder_pending_payments
