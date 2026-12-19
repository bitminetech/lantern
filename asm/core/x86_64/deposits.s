/*
 * Deposits and the validator registry, x86-64. Requirements: docs/reference/block-processing.md
 * and docs/reference/epoch-processing.md.
 */

.if FORK >= FORK_ELECTRA
.if (PendingDeposit_pubkey != DepositData_pubkey) || (PendingDeposit_withdrawal_credentials != DepositData_withdrawal_credentials) || (PendingDeposit_amount != DepositData_amount) || (PendingDeposit_signature != DepositData_signature)
.error "PendingDeposit does not start with the DepositData layout"
.endif
.endif
.if (DepositMessage_pubkey != DepositData_pubkey) || (DepositMessage_withdrawal_credentials != DepositData_withdrawal_credentials) || (DepositMessage_amount != DepositData_amount)
.error "DepositData does not start with the DepositMessage layout"
.endif

/*
 * The lists that grow with each validator, as PartSpecs: PartRef, next PartRef (0: the
 * part ends at the end of the value), stride.
 */
.if FORK >= FORK_GLOAS
.set INACTIVITY_SCORES_NEXT, BeaconState_historical_summaries
.elseif FORK >= FORK_BELLATRIX
.set INACTIVITY_SCORES_NEXT, BeaconState_latest_execution_payload_header
.else
.set INACTIVITY_SCORES_NEXT, 0
.endif
.macro VALIDATOR_LISTS m
    \m part_validators, BeaconState_validators, BeaconState_balances, Validator__mem
.if FORK == FORK_PHASE0
    \m part_balances, BeaconState_balances, BeaconState_previous_epoch_attestations, 8
.else
    \m part_balances, BeaconState_balances, BeaconState_previous_epoch_participation, 8
    \m part_previous_epoch_participation, BeaconState_previous_epoch_participation, BeaconState_current_epoch_participation, 1
    \m part_current_epoch_participation, BeaconState_current_epoch_participation, BeaconState_inactivity_scores, 1
    \m part_inactivity_scores, BeaconState_inactivity_scores, INACTIVITY_SCORES_NEXT, 8
.endif
.endm

.macro PART_SPEC label, ref, next, stride
\label:
    .quad \ref, \next, \stride
.endm

    RODATA
    .p2align 3
VALIDATOR_LISTS PART_SPEC

/* r9 = min(r9, free entries of one list of state rdi). A next of 0 reads the value's size, where the last part ends. Uses rax, rcx, rdx. */
.macro LIST_ROOM label, ref, next, stride
    mov     (\next)(%rdi), %rax
    sub     (\ref)(%rdi), %rax
    .if \stride == 128
    shr     $7, %rax
    .elseif \stride == 8
    shr     $3, %rax
    .elseif \stride > 1
    mov     $(\stride), %ecx
    xor     %edx, %edx
    div     %rcx
    .endif
    sub     ((\ref) + 8)(%rdi), %rax
    cmp     %r9, %rax
    cmovb   %rax, %r9
.endm

/*
 * Minimum number of free entries. The running minimum is below 2^57.
 * Subtract the difference only if neither the candidate nor the difference
 * has bit 63 set. This also handles participation spans above 2^63.
 */
LOCAL_FUNCTION lantern_validator_room
    UNWIND_END_PROLOGUE
    /* Validators. */
    mov     (%rdi), %rcx
    mov     16(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $7, %rdx
    mov     8(%rdi), %rcx
    sub     %rcx, %rdx
    mov     %rdx, %rax
    /* Balances. */
    mov     24(%rdi), %rcx
    mov     40(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     32(%rdi), %rcx
    sub     %rcx, %rdx
    mov     %rax, %rcx
    sub     %rdx, %rcx
    or      %rcx, %rdx
    shr     $63, %rdx
    sub     $1, %rdx
    and     %rdx, %rcx
    sub     %rcx, %rax
    /* Previous participation. */
    mov     48(%rdi), %rcx
    mov     64(%rdi), %rdx
    sub     %rcx, %rdx
    mov     56(%rdi), %rcx
    sub     %rcx, %rdx
    mov     %rax, %rcx
    sub     %rdx, %rcx
    or      %rcx, %rdx
    shr     $63, %rdx
    sub     $1, %rdx
    and     %rdx, %rcx
    sub     %rcx, %rax
    /* Current participation. */
    mov     72(%rdi), %rcx
    mov     88(%rdi), %rdx
    sub     %rcx, %rdx
    mov     80(%rdi), %rcx
    sub     %rcx, %rdx
    mov     %rax, %rcx
    sub     %rdx, %rcx
    or      %rcx, %rdx
    shr     $63, %rdx
    sub     $1, %rdx
    and     %rdx, %rcx
    sub     %rcx, %rax
    /* Inactivity scores. */
    mov     96(%rdi), %rcx
    mov     112(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     104(%rdi), %rcx
    sub     %rcx, %rdx
    mov     %rax, %rcx
    sub     %rdx, %rcx
    or      %rcx, %rdx
    shr     $63, %rdx
    sub     $1, %rdx
    and     %rdx, %rcx
    sub     %rcx, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_validator_room

.if Validator__mem != 128
.error "unexpected Validator stride"
.endif

/* Five (offset, count, end) triples and one output word. In Phase 0 the
 * repeated validator span at smaller strides cannot lower the minimum. */
.macro VALIDATOR_CAPACITY base
    mov     (BeaconState_validators)(%rdi), %rax
    mov     %rax, (\base + 0)(%rsp)
    mov     (BeaconState_validators + 8)(%rdi), %rax
    mov     %rax, (\base + 8)(%rsp)
    mov     (BeaconState_balances)(%rdi), %rax
    mov     %rax, (\base + 16)(%rsp)
.if FORK == FORK_PHASE0
    mov     (BeaconState_balances)(%rdi), %rax
    mov     %rax, (\base + 24)(%rsp)
    mov     (BeaconState_balances + 8)(%rdi), %rax
    mov     %rax, (\base + 32)(%rsp)
    mov     (BeaconState_previous_epoch_attestations)(%rdi), %rax
    mov     %rax, (\base + 40)(%rsp)
    mov     (BeaconState_validators)(%rdi), %rax
    mov     %rax, (\base + 48)(%rsp)
    mov     (BeaconState_validators + 8)(%rdi), %rax
    mov     %rax, (\base + 56)(%rsp)
    mov     (BeaconState_balances)(%rdi), %rax
    mov     %rax, (\base + 64)(%rsp)
    mov     (BeaconState_validators)(%rdi), %rax
    mov     %rax, (\base + 72)(%rsp)
    mov     (BeaconState_validators + 8)(%rdi), %rax
    mov     %rax, (\base + 80)(%rsp)
    mov     (BeaconState_balances)(%rdi), %rax
    mov     %rax, (\base + 88)(%rsp)
    mov     (BeaconState_validators)(%rdi), %rax
    mov     %rax, (\base + 96)(%rsp)
    mov     (BeaconState_validators + 8)(%rdi), %rax
    mov     %rax, (\base + 104)(%rsp)
    mov     (BeaconState_balances)(%rdi), %rax
    mov     %rax, (\base + 112)(%rsp)
.else
    mov     (BeaconState_balances)(%rdi), %rax
    mov     %rax, (\base + 24)(%rsp)
    mov     (BeaconState_balances + 8)(%rdi), %rax
    mov     %rax, (\base + 32)(%rsp)
    mov     (BeaconState_previous_epoch_participation)(%rdi), %rax
    mov     %rax, (\base + 40)(%rsp)
    mov     (BeaconState_previous_epoch_participation)(%rdi), %rax
    mov     %rax, (\base + 48)(%rsp)
    mov     (BeaconState_previous_epoch_participation + 8)(%rdi), %rax
    mov     %rax, (\base + 56)(%rsp)
    mov     (BeaconState_current_epoch_participation)(%rdi), %rax
    mov     %rax, (\base + 64)(%rsp)
    mov     (BeaconState_current_epoch_participation)(%rdi), %rax
    mov     %rax, (\base + 72)(%rsp)
    mov     (BeaconState_current_epoch_participation + 8)(%rdi), %rax
    mov     %rax, (\base + 80)(%rsp)
    mov     (BeaconState_inactivity_scores)(%rdi), %rax
    mov     %rax, (\base + 88)(%rsp)
    mov     (BeaconState_inactivity_scores)(%rdi), %rax
    mov     %rax, (\base + 96)(%rsp)
    mov     (BeaconState_inactivity_scores + 8)(%rdi), %rax
    mov     %rax, (\base + 104)(%rsp)
    mov     (INACTIVITY_SCORES_NEXT)(%rdi), %rax
    mov     %rax, (\base + 112)(%rsp)
.endif
    lea     (\base)(%rsp), %rdi
    lea     (\base + 120)(%rsp), %rsi
    call    lantern_validator_room
    mov     (\base + 120)(%rsp), %rax
.endm

/* Public-key rows, aligned query and output index. */
LOCAL_FUNCTION lantern_find_pubkey
    UNWIND_END_PROLOGUE
    PUBKEY_LOOKUP
END_FUNCTION lantern_find_pubkey

/*
 * rbx deposit, rbp config, r12 scratch, r13 out. Locals: L domain type, L+8 zero root,
 * L+40 domain, L+72 the signing root as a ByteList (header 24, then 32 bytes).
 */
SPEC_FUNCTION_FROM FORK_ELECTRA, is_valid_deposit_signature
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    movl    $DOMAIN_DEPOSIT, L(%rsp)
    pxor    %xmm0, %xmm0
    movdqu  %xmm0, (L + 8)(%rsp)
    movdqu  %xmm0, (L + 24)(%rsp)
    lea     L(%rsp), %rdi                   # domain = compute_domain(DOMAIN_DEPOSIT)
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
    lea     DepositData_pubkey(%rbx), %rdi  # bls.Verify(pubkey, signing_root, signature)
    lea     (L + 72)(%rsp), %rsi
    lea     DepositData_signature(%rbx), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 128
SPEC_END_FROM FORK_ELECTRA, is_valid_deposit_signature

/* Compute the cap in whole increments before multiplying back to Gwei. */
.set VD_DEFAULT, MAX_EFFECTIVE_BALANCE / EFFECTIVE_BALANCE_INCREMENT
.if FORK >= FORK_ELECTRA
.set VD_COMPOUNDING, MAX_EFFECTIVE_BALANCE_ELECTRA / EFFECTIVE_BALANCE_INCREMENT
.else
.set VD_COMPOUNDING, VD_DEFAULT
.endif
.if VD_DEFAULT != 32 || EFFECTIVE_BALANCE_INCREMENT != 1000000000
.error "unexpected effective balance units"
.endif
.if FORK >= FORK_ELECTRA
.if VD_COMPOUNDING != 2048 || COMPOUNDING_WITHDRAWAL_PREFIX != 2 || MIN_ACTIVATION_BALANCE != MAX_EFFECTIVE_BALANCE
.error "unexpected compounding cap or credential"
.endif
.endif
.macro DEPOSIT_VALIDATOR_BODY
    mov     (%rdx), %rax
    xor     %edx, %edx
    mov     $EFFECTIVE_BALANCE_INCREMENT, %r8d
    div     %r8
    mov     $VD_DEFAULT, %r9d
    mov     $VD_COMPOUNDING, %r10d
    cmpb    $(2), (%rsi)
    cmove   %r10, %r9
    cmp     %r9, %rax
    cmovae  %r9, %rax
    imul    $EFFECTIVE_BALANCE_INCREMENT, %rax, %rax
    .irp k, 0, 8, 16, 24, 32, 40
    mov     \k(%rdi), %r8
    mov     %r8, (Validator_pubkey + \k)(%rcx)
    .endr
    .irp k, 0, 8, 16, 24
    mov     \k(%rsi), %r8
    mov     %r8, (Validator_withdrawal_credentials + \k)(%rcx)
    .endr
    mov     %rax, Validator_effective_balance(%rcx)
    xor     %eax, %eax
    mov     %rax, Validator_slashed(%rcx)
    mov     $-1, %rdx
    .irp k, 0, 8, 16, 24
    mov     %rdx, (Validator_activation_eligibility_epoch + \k)(%rcx)
    .endr
    ret
.endm

SPEC_LEAF get_validator_from_deposit
    DEPOSIT_VALIDATOR_BODY
SPEC_END get_validator_from_deposit

.if Validator_slashed != 88 || Validator_activation_eligibility_epoch != 96
.error "lantern_get_validator_from_deposit zeroes slashed and its padding with one 8-byte store"
.endif
.if FAR_FUTURE_EPOCH != 0xffffffffffffffff
.error "lantern_get_validator_from_deposit writes FAR_FUTURE_EPOCH as -1"
.endif

SPEC_LEAF_FROM FORK_ALTAIR, get_index_for_new_validator
    mov     (BeaconState_validators + 8)(%rdi), %rax
    mov     %rax, (%rsi)
    RETURN_OK
SPEC_END_FROM FORK_ALTAIR, get_index_for_new_validator

/* PartSpec.next = 0 selects the size field. Subtract the occupied offset before
 * comparing free bytes so that an attempted append cannot wrap the end offset.
 * The pre-Gloas lists all have VALIDATOR_REGISTRY_LIMIT entries. */
SPEC_LEAF_FROM FORK_ALTAIR, set_or_append_list
    mov     (%rdx), %rdx
    mov     (%rsi), %r8
    add     %rdi, %r8
    mov     (%r8), %r9
    mov     8(%r8), %r10
    mov     16(%rsi), %r11
    mov     %rdx, %rax
    imul    %r11, %rax
    add     %rax, %r9
    cmp     %r10, %rdx
    jne     1f
.if FORK < FORK_GLOAS
    movabs  $VALIDATOR_REGISTRY_LIMIT, %rax
.else
    movabs  $-1, %rax
.endif
    cmp     %rax, %rdx
    jae     9f
    mov     8(%rsi), %rax
    mov     (%rdi,%rax), %rax
    sub     %r9, %rax
    cmp     %r11, %rax
    jb      9f
    add     $1, %rdx
    mov     %rdx, 8(%r8)
1:  add     %r9, %rdi
    mov     %rcx, %rsi
    mov     %r11, %rcx
    rep movsb
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
SPEC_END_FROM FORK_ALTAIR, set_or_append_list

/* Every active list has the registry count. Check the SSZ bound and
 * every physical capacity before modifying any list. After Gloas the
 * byte extent alone bounds the count below 2^63 (128-byte records). */
.if VALIDATOR_REGISTRY_LIMIT != (1 << 40) || Validator__mem != 128 || BeaconState_balances != BeaconState_validators + 16
.error "unexpected validator registry layout"
.endif
.if FORK >= FORK_GLOAS
.set AV_SHIFT, 63
.else
.set AV_SHIFT, 40
.endif
.if FORK == FORK_PHASE0
.set AV_FLAGS, 0
.set AV_PREV, BeaconState_previous_epoch_attestations
.else
.set AV_FLAGS, 1
.set AV_PREV, BeaconState_previous_epoch_participation
.if BeaconState_current_epoch_participation != AV_PREV + 16 || BeaconState_inactivity_scores != AV_PREV + 160
.error "unexpected participation layout"
.endif
.endif

SPEC_LEAF add_validator_to_registry
    mov     (BeaconState_validators + 8)(%rdi), %r8
    mov     %r8, %rax
    shr     $AV_SHIFT, %rax
    test    %rax, %rax
    jne     9f
    mov     BeaconState_balances(%rdi), %rax
    sub     BeaconState_validators(%rdi), %rax
    shr     $7, %rax
    cmp     %rax, %r8
    jae     9f
    mov     AV_PREV(%rdi), %rax
    sub     BeaconState_balances(%rdi), %rax
    shr     $3, %rax
    cmp     %rax, %r8
    jae     9f
    mov     %r8, %r9
    add     $1, %r9
    mov     $AV_FLAGS, %eax
    test    %rax, %rax
    je      8f
    mov     (AV_PREV + 16)(%rdi), %rax
    sub     AV_PREV(%rdi), %rax
    cmp     %rax, %r8
    jae     9f
    mov     (AV_PREV + 160)(%rdi), %rax
    sub     (AV_PREV + 16)(%rdi), %rax
    cmp     %rax, %r8
    jae     9f
    mov     $INACTIVITY_SCORES_NEXT, %eax
    add     %rdi, %rax
    mov     (%rax), %rax
    sub     (AV_PREV + 160)(%rdi), %rax
    shr     $3, %rax
    cmp     %rax, %r8
    jae     9f
    xor     %eax, %eax
    .irp k, 0, 16
    mov     (AV_PREV + \k)(%rdi), %r10
    add     %rdi, %r10
    add     %r8, %r10
    mov     %al, (%r10)
    mov     %r9, (AV_PREV + \k + 8)(%rdi)
    .endr
    mov     %r8, %r10
    shl     $3, %r10
    add     (AV_PREV + 160)(%rdi), %r10
    add     %rdi, %r10
    mov     %rax, (%r10)
    mov     %r9, (AV_PREV + 168)(%rdi)
8:  mov     %r8, %r10
    shl     $3, %r10
    add     BeaconState_balances(%rdi), %r10
    add     %rdi, %r10
    mov     (%rcx), %rax
    mov     %rax, (%r10)
    mov     %r9, (BeaconState_balances + 8)(%rdi)
    shl     $7, %r8
    add     BeaconState_validators(%rdi), %r8
    add     %rdi, %r8
    mov     %r9, (BeaconState_validators + 8)(%rdi)
    mov     %rsi, %rdi
    mov     %rdx, %rsi
    mov     %rcx, %rdx
    mov     %r8, %rcx
    DEPOSIT_VALIDATOR_BODY
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
SPEC_END add_validator_to_registry

.if FORK <= FORK_ELECTRA
.if FORK == FORK_ELECTRA
/*
 * The deposit's (pubkey, withdrawal_credentials, amount, signature) are the fields of the
 * DepositData at rsi. rbx state, rbp data, r12 config, r13 scratch.
 * Locals: L zero amount, L+8 valid, L+16 the PendingDeposit.
 */
SPEC_FUNCTION apply_deposit
    ENTER 288
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     BeaconState_pending_deposits(%rbx), %rax    # room for the PendingDeposit, before any change
    mov     (BeaconState_pending_deposits + 8)(%rbx), %rcx
    mov     BeaconState_pending_partial_withdrawals(%rbx), %rdx
    sub     %rax, %rdx
    cmp     $PENDING_DEPOSITS_LIMIT, %rcx
    jae     9f
    imul    $PendingDeposit__mem, %rcx, %rcx
    sub     %rcx, %rdx
    cmp     $PendingDeposit__mem, %rdx
    jb      9f
    mov     %rbx, %rdi
    lea     DepositData_pubkey(%rbp), %rsi  # if pubkey not in validator_pubkeys
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 208)
    cmp     $-1, %rax
    jne     5f
    mov     %rbx, %rdi                      # room for the validator, before any change
    VALIDATOR_CAPACITY (L + 0)
    test    %rax, %rax
    jz      9f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    mov     %r13, %rdx
    lea     (L + 8)(%rsp), %rcx
    call    lantern_is_valid_deposit_signature
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (L + 8)(%rsp)
    je      8f                              # an invalid signature: the deposit is skipped
    movq    $0, L(%rsp)
    mov     %rbx, %rdi                      # add_validator_to_registry(state, pubkey, withdrawal_credentials, Gwei(0))
    lea     DepositData_pubkey(%rbp), %rsi
    lea     DepositData_withdrawal_credentials(%rbp), %rdx
    lea     L(%rsp), %rcx
    call    lantern_add_validator_to_registry
    test    %rax, %rax
    jnz     7f
5:  lea     (L + 16)(%rsp), %rdi            # state.pending_deposits.append(PendingDeposit(..., slot=GENESIS_SLOT))
    mov     %rbp, %rsi
    mov     $DepositData__mem, %edx
    call    lantern_copy
    movq    $0, (L + 16 + PendingDeposit_slot)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 16)(%rsp), %rsi
    call    lantern_append_pending_deposit
    jmp     7f
8:  xor     %eax, %eax
7:  LEAVE 288
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 288
SPEC_END apply_deposit
.if (PendingDeposit_slot != DepositData__mem) || (PendingDeposit__mem > 192)
.error "apply_deposit copies a DepositData into the first fields of a PendingDeposit"
.endif
.else
/*
 * The deposit's (pubkey, withdrawal_credentials, amount, signature) are the fields of the
 * DepositData at rsi. rbx state, rbp data, r12 config, r13 scratch. Locals: L index, L+8 valid.
 */
SPEC_FUNCTION apply_deposit
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    lea     DepositData_pubkey(%rbp), %rsi  # if pubkey not in validator_pubkeys
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 16)
    cmp     $-1, %rax
    jne     5f
    mov     %rbx, %rdi                      # room for the validator, before any change
    VALIDATOR_CAPACITY (L + 0)
    test    %rax, %rax
    jz      9f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    mov     %r13, %rdx
    lea     (L + 8)(%rsp), %rcx
    call    lantern_is_valid_deposit_signature
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (L + 8)(%rsp)
    je      8f                              # an invalid signature: the deposit is skipped
    mov     %rbx, %rdi
    lea     DepositData_pubkey(%rbp), %rsi
    lea     DepositData_withdrawal_credentials(%rbp), %rdx
    lea     DepositData_amount(%rbp), %rcx
    call    lantern_add_validator_to_registry
    jmp     7f
5:  mov     %rax, L(%rsp)                   # else increase_balance(state, index, amount)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     DepositData_amount(%rbp), %rdx
    call    lantern_increase_balance
8:  xor     %eax, %eax
7:  LEAVE 128
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 128
SPEC_END apply_deposit
.endif

/*
 * rbx state, rbp deposit, r12 config, r13 scratch, r14 result, r15 scratch size.
 * Locals: L leaf (32), L+32 depth, L+40 index, L+48 valid.
 */
SPEC_FUNCTION process_deposit
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    movq    $0, (%r14)
    mov     (%r13), %r15
    mov     %rbx, %rdi                      # room for a new validator, before any change
    VALIDATOR_CAPACITY (L + 0)
    test    %rax, %rax
    jz      9f
    ADDRESS %rdi, lantern_type_DepositData  # leaf = hash_tree_root(deposit.data)
    lea     Deposit_data(%rbp), %rsi
    mov     %r13, %rdx
    lea     L(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
    movq    $(DEPOSIT_CONTRACT_TREE_DEPTH + 1), (L + 32)(%rsp)
    mov     BeaconState_eth1_deposit_index(%rbx), %rax
    mov     %rax, (L + 40)(%rsp)
    lea     L(%rsp), %rdi                   # assert is_valid_merkle_branch(...)
    lea     Deposit_proof(%rbp), %rsi
    lea     (L + 32)(%rsp), %rdx
    lea     (L + 40)(%rsp), %rcx
    lea     (BeaconState_eth1_data + Eth1Data_deposit_root)(%rbx), %r8
    lea     (L + 48)(%rsp), %r9
    call    lantern_is_valid_merkle_branch
    test    %rax, %rax
    jnz     7f
    mov     $LANTERN_INVALID_DEPOSIT, %eax
    cmpq    $0, (L + 48)(%rsp)
    je      6f
    mov     BeaconState_eth1_deposit_index(%rbx), %rcx     # state.eth1_deposit_index += 1
    add     $1, %rcx
    mov     $LANTERN_INVALID_OVERFLOW, %eax
    jc      6f
    mov     %rcx, BeaconState_eth1_deposit_index(%rbx)
    mov     %r15, (%r13)
    mov     %rbx, %rdi
    lea     Deposit_data(%rbp), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    call    lantern_apply_deposit
7:  LEAVE 128
6:  mov     %rax, (%r14)
    xor     %eax, %eax
    LEAVE 128
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 128
SPEC_END process_deposit
.endif

.if FORK >= FORK_ELECTRA
/* rbx state, rbp deposit, r12 config, r13 scratch. Locals: L valid, L+8 index. */
SPEC_FUNCTION apply_pending_deposit
    ENTER 96
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    lea     PendingDeposit_pubkey(%rbp), %rsi
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 16)
    cmp     $-1, %rax
    jne     1f
    mov     %rbp, %rdi                      # a new public key: a validator when the signature is valid
    mov     %r12, %rsi
    mov     %r13, %rdx
    lea     L(%rsp), %rcx
    call    lantern_is_valid_deposit_signature
    test    %rax, %rax
    jnz     7f
    cmpq    $0, L(%rsp)
    je      8f
    mov     %rbx, %rdi
    lea     PendingDeposit_pubkey(%rbp), %rsi
    lea     PendingDeposit_withdrawal_credentials(%rbp), %rdx
    lea     PendingDeposit_amount(%rbp), %rcx
    call    lantern_add_validator_to_registry
    jmp     7f
1:  mov     %rax, (L + 8)(%rsp)             # increase_balance(state, validator_index, deposit.amount)
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    lea     PendingDeposit_amount(%rbp), %rdx
    call    lantern_increase_balance
8:  xor     %eax, %eax
7:  LEAVE 96
SPEC_END apply_pending_deposit
.endif

.if FORK >= FORK_ELECTRA
.set POSTPONE_BYTES, MAX_PENDING_DEPOSITS_PER_EPOCH * PendingDeposit__mem
.endif

.if FORK >= FORK_ELECTRA
/*
 * rbx state, rbp config, r12 scratch, r13 result, r14 next deposit index, r15 processed,
 * S7 available, S8 postponed, S9 postponed count, S10 scratch size.
 * Locals: L current epoch, L+8 next epoch, L+16 churn, L+24 reached, L+32 finalized slot,
 * L+40 the deposit (PendingDeposit__mem bytes), L+232 the entries kept.
 */
SPEC_FUNCTION process_pending_deposits
    ENTER 320
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    NEED_SCRATCH_B %r12, %rbx, 1, POSTPONE_BYTES, 9f
    mov     %rbx, %rdi
    VALIDATOR_CAPACITY (L + 0)
    cmp     $MAX_PENDING_DEPOSITS_PER_EPOCH, %rax
    jb      9f
    movq    $0, (%r13)
    mov     (%r12), %rax
    mov     %rax, S10(%rsp)
    sub     $POSTPONE_BYTES, %rax
    lea     (%r12,%rax), %rcx
    mov     %rcx, S8(%rsp)                  # deposits_to_postpone: at the end of scratch
    mov     %rax, (%r12)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     L(%rsp), %rax
    inc     %rax
    mov     %rax, (L + 8)(%rsp)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    lea     (L + 16)(%rsp), %rcx
.if FORK >= FORK_GLOAS
    call    lantern_get_activation_churn_limit
.else
    call    lantern_get_activation_exit_churn_limit
.endif
    test    %rax, %rax
    jnz     7f
    mov     BeaconState_deposit_balance_to_consume(%rbx), %rax
    add     (L + 16)(%rsp), %rax
    jc      6f
    mov     %rax, S7(%rsp)                  # available_for_processing
    xor     %r15d, %r15d
    xor     %r14d, %r14d
    movq    $0, S9(%rsp)
    movq    $0, (L + 24)(%rsp)
    lea     (BeaconState_finalized_checkpoint + Checkpoint_epoch)(%rbx), %rdi
    lea     (L + 32)(%rsp), %rsi
    call    lantern_compute_start_slot_at_epoch
    test    %rax, %rax                      # the finalized slot leaves the Uint64 range
    jnz     6f
1:  PART    %rsi, %rcx, %rbx, BeaconState_pending_deposits
    cmp     %rcx, %r14                      # for deposit in state.pending_deposits
    jae     4f
    imul    $PendingDeposit__mem, %r14, %rax
    add     %rax, %rsi
    mov     PendingDeposit_slot(%rsi), %rax
.if FORK == FORK_ELECTRA
    test    %rax, %rax                      # a deposit request (slot > GENESIS_SLOT)
    jz      11f
    mov     BeaconState_eth1_deposit_index(%rbx), %rcx
    cmp     BeaconState_deposit_requests_start_index(%rbx), %rcx    # while Eth1 bridge deposits are pending
    jb      4f
11:
.endif
    cmp     (L + 32)(%rsp), %rax            # a deposit not yet finalized
    ja      4f
    cmp     $MAX_PENDING_DEPOSITS_PER_EPOCH, %r14
    jae     4f
    lea     (L + 40)(%rsp), %rdi            # a copy of the deposit, apart from the state
    mov     $PendingDeposit__mem, %edx
    call    lantern_copy
    mov     %rbx, %rdi
    lea     (L + 40 + PendingDeposit_pubkey)(%rsp), %rsi
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 240)
    cmp     $-1, %rax
    je      3f                              # not exited, not withdrawn
    mov     BeaconState_validators(%rbx), %rcx
    add     %rbx, %rcx
    shl     $7, %rax
    add     %rax, %rcx
    mov     Validator_withdrawable_epoch(%rcx), %rax
    cmp     (L + 8)(%rsp), %rax
    jb      2f                              # withdrawn: apply
    cmpq    $-1, Validator_exit_epoch(%rcx)
    je      3f
    imul    $PendingDeposit__mem, S9(%rsp), %rdi    # exited: postpone
    add     S8(%rsp), %rdi
    lea     (L + 40)(%rsp), %rsi
    mov     $PendingDeposit__mem, %edx
    call    lantern_copy
    incq    S9(%rsp)
    jmp     25f
3:  mov     (L + 40 + PendingDeposit_amount)(%rsp), %rax
    add     %r15, %rax                      # is_churn_limit_reached = processed_amount + deposit.amount > available
    jc      6f
    cmp     S7(%rsp), %rax
    ja      35f
    mov     %rax, %r15
2:  mov     S10(%rsp), %rax
    sub     $POSTPONE_BYTES, %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi
    lea     (L + 40)(%rsp), %rsi
    mov     %rbp, %rdx
    mov     %r12, %rcx
    call    lantern_apply_pending_deposit
    test    %rax, %rax
    jnz     7f
25: inc     %r14
    jmp     1b
35: movq    $1, (L + 24)(%rsp)
4:  PART    %rdi, %rcx, %rbx, BeaconState_pending_deposits  # pending_deposits[next_deposit_index:] + deposits_to_postpone
    sub     %r14, %rcx
    mov     %rcx, (L + 232)(%rsp)           # the entries kept
    imul    $PendingDeposit__mem, %rcx, %rdx
    imul    $PendingDeposit__mem, %r14, %rsi
    add     %rdi, %rsi
    call    lantern_copy
    PART    %rdi, %rcx, %rbx, BeaconState_pending_deposits
    imul    $PendingDeposit__mem, (L + 232)(%rsp), %rax
    add     %rax, %rdi
    mov     S8(%rsp), %rsi
    imul    $PendingDeposit__mem, S9(%rsp), %rdx
    call    lantern_copy
    mov     (L + 232)(%rsp), %rax
    add     S9(%rsp), %rax
    mov     %rax, (BeaconState_pending_deposits + 8)(%rbx)
    xor     %eax, %eax                      # deposit_balance_to_consume
    cmpq    $0, (L + 24)(%rsp)
    je      45f
    mov     S7(%rsp), %rax                  # available_for_processing - processed_amount
    sub     %r15, %rax
45: mov     %rax, BeaconState_deposit_balance_to_consume(%rbx)
    jmp     8f
6:  movq    $LANTERN_INVALID_OVERFLOW, (%r13)
8:  xor     %eax, %eax
7:  LEAVE 320
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 320
SPEC_END process_pending_deposits
.endif
