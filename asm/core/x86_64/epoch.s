/*
 * Epoch processing, x86-64. Requirements: docs/reference/epoch-processing.md.
 * v1: each function follows its spec steps and calls the spec functions it
 * names. A call whose result the loop cannot change is made once, before the loop.
 */

/* ---------------------------------------------------------------- Justification and finalization */

.if FORK >= FORK_ALTAIR
/*
 * A candidate of ARCHITECTURE.md section 9: get_unslashed_participating_indices,
 * get_total_active_balance and get_total_balance inlined in one pass over the validators.
 * rbx state, rbp config, then the validator count; r12 scratch, then previous_epoch_participation;
 * r13 result; r14 validator; r15 current_epoch_participation. Locals: L current epoch,
 * L+8 previous epoch, L+16 total active balance, L+24 previous target balance, L+32 current target balance.
 */
SPEC_FUNCTION process_justification_and_finalization
    ENTER 48
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    NEED_SCRATCH %r12, %rbx, 3, 9f
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    cmpq    $(GENESIS_EPOCH + 1), L(%rsp)
    jbe     8f
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_previous_epoch
    PART    %r14, %rbp, %rbx, BeaconState_validators
    PART    %r12, %rax, %rbx, BeaconState_previous_epoch_participation
    PART    %r15, %rax, %rbx, BeaconState_current_epoch_participation
    mov     L(%rsp), %rsi                   # current
    mov     (L + 8)(%rsp), %rdi             # previous
    xor     %r8d, %r8d                      # total active balance
    xor     %r9d, %r9d                      # previous target balance
    xor     %r10d, %r10d                    # current target balance
    test    %rbp, %rbp
    jz      2f
1:  mov     Validator_activation_epoch(%r14), %rax
    mov     Validator_exit_epoch(%r14), %rcx
    mov     Validator_effective_balance(%r14), %rdx
    cmp     %rsi, %rax                      # is_active_validator(validator, current)
    ja      3f
    cmp     %rcx, %rsi
    jae     3f
    add     %rdx, %r8
    cmpb    $0, Validator_slashed(%r14)     # and not slashed, with the target flag
    jne     3f
    movzbl  (%r15), %r11d                   # current_epoch_participation[index]
    bt      $TIMELY_TARGET_FLAG_INDEX, %r11d
    sbb     %r11, %r11
    and     %rdx, %r11
    add     %r11, %r10
3:  cmp     %rdi, %rax                      # the same in the previous epoch
    ja      4f
    cmp     %rcx, %rdi
    jae     4f
    cmpb    $0, Validator_slashed(%r14)
    jne     4f
    movzbl  (%r12), %r11d                   # previous_epoch_participation[index]
    bt      $TIMELY_TARGET_FLAG_INDEX, %r11d
    sbb     %r11, %r11
    and     %rdx, %r11
    add     %r11, %r9
4:  add     $Validator__mem, %r14
    inc     %r12
    inc     %r15
    dec     %rbp
    jnz     1b
2:  mov     $EFFECTIVE_BALANCE_INCREMENT, %rcx    # get_total_balance: max(EFFECTIVE_BALANCE_INCREMENT, sum)
    cmp     %rcx, %r8
    cmovbe  %rcx, %r8
    cmp     %rcx, %r9
    cmovbe  %rcx, %r9
    cmp     %rcx, %r10
    cmovbe  %rcx, %r10
    mov     %r8, (L + 16)(%rsp)
    mov     %r9, (L + 24)(%rsp)
    mov     %r10, (L + 32)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 16)(%rsp), %rsi
    lea     (L + 24)(%rsp), %rdx
    lea     (L + 32)(%rsp), %rcx
    mov     %r13, %r8
    call    lantern_weigh_justification_and_finalization
    LEAVE 48
8:  movq    $0, (%r13)
    xor     %eax, %eax
    LEAVE 48
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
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
    mov     0(%rdx), %rdx
    mov     %rdx, %rax
    add     %rdx, %rax
    jb      98f
    add     %rdx, %rax
    jb      98f
    mov     0(%rsi), %rsi
    add     %rsi, %rsi
    jb      98f
    mov     BeaconState_slot(%rdi), %r9
    shr     $LOG2_SLOTS_PER_EPOCH, %r9
    mov     $BeaconState_justification_bits, %r11
    add     %rdi, %r11
    mov     0(%r11), %r10
    shl     $1, %r10
    and     $14, %r10
    mov     $0, %rdx
    cmp     %rsi, %rax
    jb      2f
    mov     %r9, %rdx
    cmp     $0, %rdx
    je      1f
    sub     $1, %rdx
1:
    mov     %rdx, %rax
    shl     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     BeaconState_slot(%rdi), %rax
    jae     97f
    /* ADD imm32, RAX. Keep branch offsets identical across presets. */
    .byte   0x48, 0x05
    .long   SLOTS_PER_HISTORICAL_ROOT
    jb      98f
    add     $1, %rdx
    or      $2, %r10
2:
    mov     0(%rcx), %rcx
    mov     %rcx, %rax
    add     %rcx, %rax
    jb      98f
    add     %rcx, %rax
    jb      98f
    cmp     %rsi, %rax
    jb      3f
    mov     %r9, %rdx
    mov     %rdx, %rax
    shl     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     BeaconState_slot(%rdi), %rax
    jae     97f
    /* ADD imm32, RAX. Keep branch offsets identical across presets. */
    .byte   0x48, 0x05
    .long   SLOTS_PER_HISTORICAL_ROOT
    jb      98f
    add     $1, %rdx
    or      $1, %r10
3:
    /* Use the original checkpoints for all four rules. Later matches win. */
    mov     $0, %rsi
    mov     %r10, %rax
    and     $14, %rax
    cmp     $14, %rax
    jne     4f
    mov     8(%r11), %rcx
    add     $3, %rcx
    jb      98f
    cmp     %r9, %rcx
    jne     4f
    mov     %r11, %rsi
    add     $8, %rsi
4:
    mov     %r10, %rax
    and     $6, %rax
    cmp     $6, %rax
    jne     5f
    mov     8(%r11), %rcx
    add     $2, %rcx
    jb      98f
    cmp     %r9, %rcx
    jne     5f
    mov     %r11, %rsi
    add     $8, %rsi
5:
    mov     %r10, %rax
    and     $7, %rax
    cmp     $7, %rax
    jne     6f
    mov     48(%r11), %rcx
    add     $2, %rcx
    jb      98f
    cmp     %r9, %rcx
    jne     6f
    mov     %r11, %rsi
    add     $48, %rsi
6:
    mov     %r10, %rax
    and     $3, %rax
    cmp     $3, %rax
    jne     7f
    mov     48(%r11), %rcx
    add     $1, %rcx
    jb      98f
    cmp     %r9, %rcx
    jne     7f
    mov     %r11, %rsi
    add     $48, %rsi
7:
    /* All checks passed. Commit finalized before overwriting either source. */
    cmp     $0, %rsi
    je      8f
    mov     0(%rsi), %rax
    mov     %rax, 88(%r11)
    mov     8(%rsi), %rax
    mov     %rax, 96(%r11)
    mov     16(%rsi), %rax
    mov     %rax, 104(%r11)
    mov     24(%rsi), %rax
    mov     %rax, 112(%r11)
    mov     32(%rsi), %rax
    mov     %rax, 120(%r11)
8:
    mov     %r10, 0(%r11)
    mov     48(%r11), %rax
    mov     %rax, 8(%r11)
    mov     56(%r11), %rax
    mov     %rax, 16(%r11)
    mov     64(%r11), %rax
    mov     %rax, 24(%r11)
    mov     72(%r11), %rax
    mov     %rax, 32(%r11)
    mov     80(%r11), %rax
    mov     %rax, 40(%r11)
    cmp     $0, %rdx
    je      9f
    sub     $1, %rdx
    mov     %rdx, 48(%r11)
    shl     $LOG2_SLOTS_PER_EPOCH, %rdx
    /* AND imm32, RDX in both presets. */
    .byte   0x48, 0x81, 0xe2
    .long   SLOTS_PER_HISTORICAL_ROOT - 1
    shl     $5, %rdx
    add     %rdi, %rdx
    mov     (BeaconState_block_roots + 0)(%rdx), %rax
    mov     %rax, 56(%r11)
    mov     (BeaconState_block_roots + 8)(%rdx), %rax
    mov     %rax, 64(%r11)
    mov     (BeaconState_block_roots + 16)(%rdx), %rax
    mov     %rax, 72(%r11)
    mov     (BeaconState_block_roots + 24)(%rdx), %rax
    mov     %rax, 80(%r11)
9:
    mov     $LANTERN_VALID, %rax
    mov     %rax, 0(%r8)
    mov     $LANTERN_OK, %rax
    ret
97:
    mov     $LANTERN_INVALID_BLOCK_ROOT_SLOT, %rax
    mov     %rax, 0(%r8)
    mov     $LANTERN_OK, %rax
    ret
98:
    mov     $LANTERN_INVALID_OVERFLOW, %rax
    mov     %rax, 0(%r8)
    mov     $LANTERN_OK, %rax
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
    mov     (BeaconState_validators+8)(%rdi), %r11
    mov     %r11, %rax
    add     %r11, %rax
    add     %r11, %rax
    shl     $3, %rax
    add     $(LANTERN_SCRATCH_FIXED+3*LIST_FIXED), %rax
    cmp     %rax, (%rdx)
    jb      90f
    mov     BeaconState_slot(%rdi), %r8
    shr     $LOG2_SLOTS_PER_EPOCH, %r8
    test    %r8, %r8
    je      80f
    mov     BeaconState_finalized_checkpoint(%rdi), %rax
    xor     %edx, %edx
    cmp     %r8, %rax
    jb      1f
    xor     %esi, %esi
    jmp     2f
1:  add     $CONFIG_INACTIVITY_SCORE_BIAS, %rsi
    add     $(MIN_EPOCHS_TO_INACTIVITY_PENALTY+1), %rax
    cmp     %r8, %rax
    jb      2f
    mov     (CONFIG_INACTIVITY_SCORE_RECOVERY_RATE-CONFIG_INACTIVITY_SCORE_BIAS)(%rsi), %rdx
2:  mov     BeaconState_previous_epoch_participation(%rdi), %r9
    add     %rdi, %r9
    mov     BeaconState_inactivity_scores(%rdi), %r10
    add     %rdi, %r10
    mov     BeaconState_validators(%rdi), %rax
    add     %rax, %rdi
3:  test    %r11, %r11
    je      80f
    mov     Validator_activation_epoch(%rdi), %rax
    cmp     %r8, %rax
    jae     4f
    mov     Validator_exit_epoch(%rdi), %rax
    cmp     %r8, %rax
    jb      4f
    movzbl  Validator_slashed(%rdi), %eax
    test    %rax, %rax
    jne     5f
    movzbl  (%r9), %eax
    and     $2, %eax
    test    %rax, %rax
    je      5f
    mov     (%r10), %rax
    test    %rax, %rax
    je      6f
    sub     $1, %rax
    jmp     6f
4:  movzbl  Validator_slashed(%rdi), %eax
    test    %rax, %rax
    je      8f
    mov     Validator_withdrawable_epoch(%rdi), %rax
    cmp     %rax, %r8
    jae     8f
5:  test    %rsi, %rsi
    je      91f
    mov     (%r10), %rax
    add     (%rsi), %rax
    jb      91f
    jmp     7f
6:  test    %rsi, %rsi
    je      91f
7:  cmp     %rdx, %rax
    jae     71f
    xor     %eax, %eax
    jmp     72f
71: sub     %rdx, %rax
72: mov     %rax, (%r10)
8:  add     $Validator__mem, %rdi
    add     $1, %r9
    add     $8, %r10
    sub     $1, %r11
    jmp     3b
80: movq    $LANTERN_VALID, (%rcx)
    xor     %eax, %eax
    ret
90: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
91: movq    $LANTERN_INVALID_OVERFLOW, (%rcx)
    xor     %eax, %eax
    ret
SPEC_END process_inactivity_updates
.endif

/* ---------------------------------------------------------------- Rewards and penalties */

/* n points to a u64 entry count. list starts with an accurate accessible-size word. */
LOCAL_FUNCTION lantern_zero_deltas
    FRAME   0
    mov     (%rdi), %rdx
    movabs  $VALIDATOR_REGISTRY_LIMIT, %rax
    cmp     %rdx, %rax
    jb      1f
    lea     LIST_FIXED(,%rdx,8), %rcx
    cmp     %rcx, LIST_SIZE(%rsi)
    jb      2f
    movq    $LIST_FIXED, LIST_OFFSET(%rsi)
    mov     %rdx, LIST_COUNT(%rsi)
    shl     $3, %rdx
    mov     %rdx, (%rsp)
    mov     %rsp, %rdi
    add     $LIST_FIXED, %rsi
    call    lantern_zero
    jmp     3f
1:  mov     $LANTERN_INVALID_INDEX, %eax
    jmp     3f
2:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
3:  UNFRAME 0
END_FUNCTION lantern_zero_deltas

.if FORK >= FORK_ALTAIR
/*
 * rbx state, rbp flag index, r12 scratch, r13 rewards, r14 penalties, r15 eligible cursor,
 * S7 participating list then its cursor, S8 eligible list.
 * Locals: L previous epoch, L+8 participating balance, L+16 total active, L+24 leak,
 * L+32 eligible end, L+40 participating end, L+48 base reward, L+72 index, L+80 weight,
 * L+88 the scratch size on entry, L+96 base reward per increment.
 */
SPEC_FUNCTION get_flag_index_deltas
    ENTER 112
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    NEED_SCRATCH %r12, %rbx, 3, 9f
    mov     (BeaconState_validators + 8)(%rbx), %rax
    lea     LIST_FIXED(,%rax,8), %rcx       # each output has room for every validator
    cmp     %rcx, LIST_SIZE(%r13)
    jb      9f
    cmp     %rcx, LIST_SIZE(%r14)
    jb      9f
    lea     (BeaconState_validators + 8)(%rbx), %rdi
    mov     %r13, %rsi
    call    lantern_zero_deltas
    test    %rax, %rax
    jnz     8f
    lea     (BeaconState_validators + 8)(%rbx), %rdi
    mov     %r14, %rsi
    call    lantern_zero_deltas
    test    %rax, %rax
    jnz     8f
    mov     (%r12), %rax
    mov     %rax, (L + 88)(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_previous_epoch
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    mov     (L + 88)(%rsp), %rax
    SCRATCH_LIST %rdx, %r12, %rax, 0, %rcx
    mov     %rdx, S7(%rsp)
    SCRATCH_LIST %rdx, %r12, %rax, 1, %rcx
    mov     %rdx, S8(%rsp)
    SCRATCH_GIVE %r12, %rax, 2, %rcx
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    lea     L(%rsp), %rdx
    mov     %r12, %rcx
    mov     S7(%rsp), %r8
    call    lantern_get_unslashed_participating_indices
    test    %rax, %rax
    jnz     8f
    mov     (%rbp), %rax                    # weight = PARTICIPATION_FLAG_WEIGHTS[flag_index]
    mov     $TIMELY_SOURCE_WEIGHT, %ecx     # the source and head weights are equal
    mov     $TIMELY_TARGET_WEIGHT, %edx
    cmp     $TIMELY_TARGET_FLAG_INDEX, %rax
    cmove   %rdx, %rcx
    mov     %rcx, (L + 80)(%rsp)
    mov     %rbx, %rdi
    mov     S7(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_get_total_balance
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    SCRATCH_GIVE %r12, (L+88)(%rsp), 2, %rcx
    mov     %rbx, %rdi
    mov     %r12, %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_get_total_active_balance
    test    %rax, %rax
    jnz     8f
    mov     %rbx, %rdi
    mov     S8(%rsp), %rsi
    call    lantern_get_eligible_validator_indices
    test    %rax, %rax
    jnz     8f
    mov     %rbx, %rdi
    lea     (L + 24)(%rsp), %rsi
    call    lantern_is_in_inactivity_leak
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    SCRATCH_GIVE %r12, (L+88)(%rsp), 2, %rcx
    mov     %rbx, %rdi                      # get_base_reward's factor, once for every index
    mov     %r12, %rsi
    lea     (L + 96)(%rsp), %rdx
    call    lantern_get_base_reward_per_increment
    test    %rax, %rax
    jnz     8f
    mov     S8(%rsp), %rax
    lea     LIST_FIXED(%rax), %r15
    mov     LIST_COUNT(%rax), %rcx
    lea     (%r15,%rcx,8), %rcx
    mov     %rcx, (L + 32)(%rsp)
    mov     S7(%rsp), %rax
    lea     LIST_FIXED(%rax), %rdx
    mov     LIST_COUNT(%rax), %rcx
    lea     (%rdx,%rcx,8), %rcx
    mov     %rcx, (L + 40)(%rsp)
    mov     %rdx, S7(%rsp)
2:  cmp     (L + 32)(%rsp), %r15
    jae     7f
    mov     (%r15), %rax
    add     $8, %r15
    mov     %rax, (L + 72)(%rsp)
    PART    %rcx, %rdx, %rbx, BeaconState_validators
    shl     $7, %rax                        # base_reward = get_base_reward(state, index):
    mov     Validator_effective_balance(%rcx,%rax), %rax
    xor     %edx, %edx
    mov     $EFFECTIVE_BALANCE_INCREMENT, %ecx
    div     %rcx                            # increments * base_reward_per_increment
    imul    (L + 96)(%rsp), %rax
    mov     %rax, (L + 48)(%rsp)
    mov     (L + 72)(%rsp), %rax
    mov     S7(%rsp), %rcx
    IN_SORTED %rax, %rcx, (L+40)(%rsp), %rdx
    mov     %rcx, S7(%rsp)
    test    %rdx, %rdx
    jz      3f
    cmpq    $0, (L + 24)(%rsp)              # participating: a reward unless leaking
    jne     2b
    MOVQ    %rsi, EFFECTIVE_BALANCE_INCREMENT
    mov     (L + 8)(%rsp), %rax
    xor     %edx, %edx
    div     %rsi                            # unslashed_participating_increments
    mov     %rax, %rdi
    imul    (L + 48)(%rsp), %rdi
    imul    (L + 80)(%rsp), %rdi            # reward_numerator
    mov     (L + 16)(%rsp), %rax
    xor     %edx, %edx
    div     %rsi                            # active_increments
    imul    $WEIGHT_DENOMINATOR, %rax, %rsi # reward_denominator
    mov     %rdi, %rax
    xor     %edx, %edx
    div     %rsi
    mov     (L + 72)(%rsp), %rcx
    add     %rax, LIST_FIXED(%r13,%rcx,8)
    jmp     2b
3:  cmpq    $TIMELY_HEAD_FLAG_INDEX, (%rbp) # not participating: a penalty unless the flag is head
    je      2b
    mov     (L + 48)(%rsp), %rax
    imul    (L + 80)(%rsp), %rax
    shr     $6, %rax                        # // WEIGHT_DENOMINATOR, which is 64
    mov     (L + 72)(%rsp), %rcx
    add     %rax, LIST_FIXED(%r14,%rcx,8)
    jmp     2b
7:  xor     %eax, %eax
8:  LEAVE 112
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 112
SPEC_END get_flag_index_deltas
.endif

.if FORK >= FORK_ALTAIR
/*
 * rbx state, rbp config, r12 scratch, r13 rewards, r14 penalties, r15 eligible cursor,
 * S7 participating list then its cursor, S8 eligible list.
 * Locals: L previous epoch, L+8 flag index, L+24 eligible end, L+32 participating end, L+40 the scratch size.
 */
SPEC_FUNCTION get_inactivity_penalty_deltas
    ENTER 64
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    NEED_SCRATCH %r12, %rbx, 3, 9f
    mov     (BeaconState_validators + 8)(%rbx), %rax
    lea     LIST_FIXED(,%rax,8), %rcx
    cmp     %rcx, LIST_SIZE(%r13)
    jb      9f
    cmp     %rcx, LIST_SIZE(%r14)
    jb      9f
    lea     (BeaconState_validators + 8)(%rbx), %rdi
    mov     %r13, %rsi
    call    lantern_zero_deltas
    test    %rax, %rax
    jnz     8f
    lea     (BeaconState_validators + 8)(%rbx), %rdi
    mov     %r14, %rsi
    call    lantern_zero_deltas
    test    %rax, %rax
    jnz     8f
    mov     (%r12), %rax
    mov     %rax, (L + 40)(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_previous_epoch
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    mov     (L + 40)(%rsp), %rax
    SCRATCH_LIST %rdx, %r12, %rax, 0, %rcx
    mov     %rdx, S7(%rsp)
    SCRATCH_LIST %rdx, %r12, %rax, 1, %rcx
    mov     %rdx, S8(%rsp)
    SCRATCH_GIVE %r12, %rax, 2, %rcx
    movq    $TIMELY_TARGET_FLAG_INDEX, (L + 8)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    lea     L(%rsp), %rdx
    mov     %r12, %rcx
    mov     S7(%rsp), %r8
    call    lantern_get_unslashed_participating_indices
    test    %rax, %rax
    jnz     8f
    mov     %rbx, %rdi
    mov     S8(%rsp), %rsi
    call    lantern_get_eligible_validator_indices
    test    %rax, %rax
    jnz     8f
    mov     S8(%rsp), %rax
    lea     LIST_FIXED(%rax), %r15
    mov     LIST_COUNT(%rax), %rcx
    lea     (%r15,%rcx,8), %rcx
    mov     %rcx, (L + 24)(%rsp)
    mov     S7(%rsp), %rax
    lea     LIST_FIXED(%rax), %rdx
    mov     LIST_COUNT(%rax), %rcx
    lea     (%rdx,%rcx,8), %rcx
    mov     %rcx, (L + 32)(%rsp)
    mov     %rdx, S7(%rsp)
1:  cmp     (L + 24)(%rsp), %r15
    jae     7f
    mov     (%r15), %rax
    add     $8, %r15
    mov     S7(%rsp), %rcx
    IN_SORTED %rax, %rcx, (L+32)(%rsp), %rdx
    mov     %rcx, S7(%rsp)
    test    %rdx, %rdx
    jnz     1b
    mov     BeaconState_validators(%rbx), %rcx
    add     %rbx, %rcx
    mov     %rax, %rdx
    shl     $7, %rdx
    mov     Validator_effective_balance(%rcx,%rdx), %rsi
    mov     BeaconState_inactivity_scores(%rbx), %rcx
    add     %rbx, %rcx
    imul    (%rcx,%rax,8), %rsi             # penalty_numerator
    mov     CONFIG_INACTIVITY_SCORE_BIAS(%rbp), %rcx
    imul    $FORK_INACTIVITY_PENALTY_QUOTIENT, %rcx, %rcx  # penalty_denominator
    mov     %rax, %rdi
    mov     %rsi, %rax
    xor     %edx, %edx
    div     %rcx
    add     %rax, LIST_FIXED(%r14,%rdi,8)
    jmp     1b
7:  xor     %eax, %eax
8:  LEAVE 64
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 64
SPEC_END get_inactivity_penalty_deltas
.endif

.if FORK >= FORK_ALTAIR
/*
 * A candidate of ARCHITECTURE.md section 9: get_flag_index_deltas and
 * get_inactivity_penalty_deltas inlined in two passes over the validators, with no lists.
 * Pass 1 sums the total active balance and each flag's unslashed participating balance;
 * pass 2 changes each eligible validator's balance by its deltas, in the spec's order.
 * rbx state, then balances; rbp config, then the validator count; r12 participation;
 * r13 result; r14 validator; r15 index. Locals: L current epoch, L+8 previous epoch,
 * L+16 total active balance, L+24 its square root, L+32 leak, L+40 previous epoch + 1,
 * L+48 EFFECTIVE_BALANCE_INCREMENT, L+56 to L+72 weight * unslashed_participating_increments
 * of the source, target and head flags, L+80 active_increments * WEIGHT_DENOMINATOR,
 * L+88 the inactivity penalty denominator, L+96 base reward per increment.
 */
SPEC_FUNCTION process_rewards_and_penalties
    ENTER 112
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    NEED_SCRATCH %r12, %rbx, 11, 9f
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    cmpq    $GENESIS_EPOCH, L(%rsp)
    je      8f
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_previous_epoch
    mov     CONFIG_INACTIVITY_SCORE_BIAS(%rbp), %rax
    imul    $FORK_INACTIVITY_PENALTY_QUOTIENT, %rax, %rax   # penalty_denominator
    mov     %rax, (L + 88)(%rsp)
    movq    $EFFECTIVE_BALANCE_INCREMENT, (L + 48)(%rsp)
    mov     L(%rsp), %rsi                   # current
    mov     (L + 8)(%rsp), %rdi             # previous
    PART    %r14, %rbp, %rbx, BeaconState_validators
    PART    %r12, %rax, %rbx, BeaconState_previous_epoch_participation
    xor     %r8d, %r8d                      # total active balance
    xor     %r9d, %r9d                      # the source, target and head balances
    xor     %r10d, %r10d
    xor     %r11d, %r11d
    test    %rbp, %rbp
    jz      2f
1:  mov     Validator_activation_epoch(%r14), %rax
    mov     Validator_exit_epoch(%r14), %rcx
    mov     Validator_effective_balance(%r14), %rdx
    cmp     %rsi, %rax                      # is_active_validator(validator, current)
    ja      3f
    cmp     %rcx, %rsi
    jae     3f
    add     %rdx, %r8
3:  cmp     %rdi, %rax                      # active in previous and not slashed: its flags count
    ja      4f
    cmp     %rcx, %rdi
    jae     4f
    cmpb    $0, Validator_slashed(%r14)
    jne     4f
    movzbl  (%r12), %r15d                   # previous_epoch_participation[index]
    bt      $TIMELY_SOURCE_FLAG_INDEX, %r15d
    sbb     %rax, %rax
    and     %rdx, %rax
    add     %rax, %r9
    bt      $TIMELY_TARGET_FLAG_INDEX, %r15d
    sbb     %rax, %rax
    and     %rdx, %rax
    add     %rax, %r10
    bt      $TIMELY_HEAD_FLAG_INDEX, %r15d
    sbb     %rax, %rax
    and     %rdx, %rax
    add     %rax, %r11
4:  add     $Validator__mem, %r14
    inc     %r12
    dec     %rbp
    jnz     1b
2:  mov     $EFFECTIVE_BALANCE_INCREMENT, %rcx    # get_total_balance: max(EFFECTIVE_BALANCE_INCREMENT, sum)
    cmp     %rcx, %r8
    cmovbe  %rcx, %r8
    cmp     %rcx, %r9
    cmovbe  %rcx, %r9
    cmp     %rcx, %r10
    cmovbe  %rcx, %r10
    cmp     %rcx, %r11
    cmovbe  %rcx, %r11
    mov     %r8, (L + 16)(%rsp)
    mov     %r9, %rax                       # weight * unslashed_participating_increments
    xor     %edx, %edx
    div     %rcx
    imul    $TIMELY_SOURCE_WEIGHT, %rax, %rax
    mov     %rax, (L + 56)(%rsp)
    mov     %r10, %rax
    xor     %edx, %edx
    div     %rcx
    imul    $TIMELY_TARGET_WEIGHT, %rax, %rax
    mov     %rax, (L + 64)(%rsp)
    mov     %r11, %rax
    xor     %edx, %edx
    div     %rcx
    imul    $TIMELY_HEAD_WEIGHT, %rax, %rax
    mov     %rax, (L + 72)(%rsp)
    mov     %r8, %rax                       # active_increments * WEIGHT_DENOMINATOR
    xor     %edx, %edx
    div     %rcx
    imul    $WEIGHT_DENOMINATOR, %rax, %rax
    mov     %rax, (L + 80)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 32)(%rsp), %rsi
    call    lantern_is_in_inactivity_leak
    lea     (L + 16)(%rsp), %rdi            # get_base_reward_per_increment
    lea     (L + 24)(%rsp), %rsi
    call    lantern_integer_squareroot
    MOVQ    %rax, EFFECTIVE_BALANCE_INCREMENT * BASE_REWARD_FACTOR
    xor     %edx, %edx
    divq    (L + 24)(%rsp)
    mov     %rax, (L + 96)(%rsp)
    mov     (L + 8)(%rsp), %rdi             # previous epoch, and it + 1
    lea     1(%rdi), %rax
    mov     %rax, (L + 40)(%rsp)
    PART    %r14, %rbp, %rbx, BeaconState_validators
    PART    %r12, %rax, %rbx, BeaconState_previous_epoch_participation
    PART    %rsi, %rax, %rbx, BeaconState_inactivity_scores
    PART    %rax, %rcx, %rbx, BeaconState_balances
    mov     %rax, %rbx
    xor     %r15d, %r15d
    test    %rbp, %rbp
    jz      8f
5:  mov     Validator_activation_epoch(%r14), %rax
    mov     Validator_exit_epoch(%r14), %rcx
    movzbl  (%r12,%r15), %r8d               # previous_epoch_participation[index]
    cmp     %rdi, %rax                      # is_active_validator(validator, previous)
    ja      6f
    cmp     %rcx, %rdi
    jae     6f
    cmpb    $0, Validator_slashed(%r14)
    je      10f
    xor     %r8d, %r8d                      # slashed: in no unslashed participating set
    jmp     10f
6:  cmpb    $0, Validator_slashed(%r14)     # get_eligible_validator_indices: or slashed and
    je      7f
    mov     (L + 40)(%rsp), %rax            # previous_epoch + 1 < withdrawable_epoch
    cmp     Validator_withdrawable_epoch(%r14), %rax
    jae     7f
    xor     %r8d, %r8d
10: mov     Validator_effective_balance(%r14), %r9
    mov     %r9, %rax                       # base_reward = get_base_reward(state, index)
    xor     %edx, %edx
    divq    (L + 48)(%rsp)
    imul    (L + 96)(%rsp), %rax
    mov     %rax, %r10
    mov     (%rbx,%r15,8), %r11             # balances[index]
    xor     %ecx, %ecx
    bt      $TIMELY_SOURCE_FLAG_INDEX, %r8d
    jnc     11f
    cmpq    $0, (L + 32)(%rsp)              # participating: a reward unless leaking
    jne     12f
    mov     %r10, %rax
    imul    (L + 56)(%rsp), %rax
    xor     %edx, %edx
    divq    (L + 80)(%rsp)
    add     %rax, %r11
    jmp     12f
11: imul    $TIMELY_SOURCE_WEIGHT, %r10, %rax   # not participating: decrease_balance by the penalty
    shr     $6, %rax                        # // WEIGHT_DENOMINATOR, which is 64
    sub     %rax, %r11
    cmovb   %rcx, %r11
12: bt      $TIMELY_TARGET_FLAG_INDEX, %r8d
    jnc     13f
    cmpq    $0, (L + 32)(%rsp)
    jne     14f
    mov     %r10, %rax
    imul    (L + 64)(%rsp), %rax
    xor     %edx, %edx
    divq    (L + 80)(%rsp)
    add     %rax, %r11
    jmp     14f
13: imul    $TIMELY_TARGET_WEIGHT, %r10, %rax
    shr     $6, %rax
    sub     %rax, %r11
    cmovb   %rcx, %r11
14: bt      $TIMELY_HEAD_FLAG_INDEX, %r8d   # no head penalty
    jnc     15f
    cmpq    $0, (L + 32)(%rsp)
    jne     15f
    mov     %r10, %rax
    imul    (L + 72)(%rsp), %rax
    xor     %edx, %edx
    divq    (L + 80)(%rsp)
    add     %rax, %r11
15: bt      $TIMELY_TARGET_FLAG_INDEX, %r8d # get_inactivity_penalty_deltas
    jc      16f
    mov     %r9, %rax
    imul    (%rsi,%r15,8), %rax             # penalty_numerator
    xor     %edx, %edx
    divq    (L + 88)(%rsp)
    xor     %ecx, %ecx
    sub     %rax, %r11
    cmovb   %rcx, %r11
16: mov     %r11, (%rbx,%r15,8)
7:  add     $Validator__mem, %r14
    inc     %r15
    cmp     %rbp, %r15
    jb      5b
8:  movq    $0, (%r13)
    xor     %eax, %eax
    LEAVE 112
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 112
SPEC_END process_rewards_and_penalties
.endif

/* ---------------------------------------------------------------- Registry */

.if FORK >= FORK_ELECTRA
/*
 * rbx state, rbp config, r12 scratch, r13 result, r14 validator, r15 index, S7 validator count.
 * Locals: L current epoch, L+8 activation epoch, L+16 predicate, L+24 index.
 */
SPEC_FUNCTION process_registry_updates
    ENTER 32
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    NEED_SCRATCH %r12, %rbx, 1, 9f
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    lea     L(%rsp), %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_compute_activation_exit_epoch
    mov     (BeaconState_validators + 8)(%rbx), %rax
    mov     %rax, S7(%rsp)
    xor     %r15d, %r15d
1:  cmp     S7(%rsp), %r15
    jae     8f
    mov     BeaconState_validators(%rbx), %r14
    add     %rbx, %r14
    mov     %r15, %rax
    shl     $7, %rax
    add     %rax, %r14
    mov     %r14, %rdi
    lea     (L + 16)(%rsp), %rsi
    call    lantern_is_eligible_for_activation_queue
    cmpq    $0, (L + 16)(%rsp)
    je      2f
    mov     L(%rsp), %rax                   # activation_eligibility_epoch = current_epoch + 1
    inc     %rax
    mov     %rax, Validator_activation_eligibility_epoch(%r14)
    jmp     4f
2:  mov     %r14, %rdi
    lea     L(%rsp), %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_is_active_validator
    cmpq    $0, (L + 16)(%rsp)
    je      3f
    mov     CONFIG_EJECTION_BALANCE(%rbp), %rax
    cmp     %rax, Validator_effective_balance(%r14)
    ja      3f
    mov     %r15, (L + 24)(%rsp)            # initiate_validator_exit(state, index)
    mov     %rbx, %rdi
    lea     (L + 24)(%rsp), %rsi
    mov     %rbp, %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    call    lantern_initiate_validator_exit
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r13)
    jne     7f
    jmp     4f
3:  mov     %rbx, %rdi
    mov     %r14, %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_is_eligible_for_activation
    cmpq    $0, (L + 16)(%rsp)
    je      4f
    mov     (L + 8)(%rsp), %rax
    mov     %rax, Validator_activation_epoch(%r14)
4:  inc     %r15
    jmp     1b
8:  movq    $0, (%r13)
    xor     %eax, %eax
7:  LEAVE 32
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 32
SPEC_END process_registry_updates

/* rbx state, rbp index, r12 config, r13 scratch, r14 validator, r15 result. Locals: L exit queue epoch. */
SPEC_FUNCTION initiate_validator_exit
    ENTER 16
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r15
    NEED_SCRATCH %r13, %rbx, 1, 9f
    movq    $0, (%r15)
    mov     BeaconState_validators(%rbx), %r14
    add     %rbx, %r14
    mov     %rbp, %rax
    shl     $7, %rax
    add     %rax, %r14
    cmpq    $-1, Validator_exit_epoch(%r14) # already exiting
    jne     8f
    mov     %rbx, %rdi
    lea     Validator_effective_balance(%r14), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    lea     L(%rsp), %r8
    mov     %r15, %r9
    call    lantern_compute_exit_epoch_and_update_churn
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r15)
    jne     8f
    mov     L(%rsp), %rax
    mov     %rax, Validator_exit_epoch(%r14)
    add     CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY(%r12), %rax  # exit_epoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    jc      6f
    mov     %rax, Validator_withdrawable_epoch(%r14)
8:  xor     %eax, %eax
7:  LEAVE 16
6:  movq    $LANTERN_INVALID_OVERFLOW, (%r15)
    xor     %eax, %eax
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END initiate_validator_exit
.else
/*
 * Before electra. rbx state, rbp config, r12 scratch, r13 result, r14 validator, r15 index,
 * S7 validator count, S8 activations left, S9 the queue's next validator, S10 its key.
 * Locals: L current epoch, L+8 activation epoch, L+16 predicate, L+24 index, L+32 churn limit.
 */
SPEC_FUNCTION process_registry_updates
    ENTER 48
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    movq    $0, (%r13)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    lea     L(%rsp), %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_compute_activation_exit_epoch
    mov     (BeaconState_validators + 8)(%rbx), %rax
    mov     %rax, S7(%rsp)
    xor     %r15d, %r15d
1:  cmp     S7(%rsp), %r15                  # for index, validator in enumerate(state.validators)
    jae     4f
    VALIDATOR %r14, %rbx, %r15
    mov     %r14, %rdi
    lea     (L + 16)(%rsp), %rsi
    call    lantern_is_eligible_for_activation_queue
    cmpq    $0, (L + 16)(%rsp)
    je      2f
    mov     L(%rsp), %rax                   # activation_eligibility_epoch = current_epoch + 1
    inc     %rax
    mov     %rax, Validator_activation_eligibility_epoch(%r14)
2:  mov     %r14, %rdi
    lea     L(%rsp), %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_is_active_validator
    cmpq    $0, (L + 16)(%rsp)
    je      3f
    mov     CONFIG_EJECTION_BALANCE(%rbp), %rax
    cmp     %rax, Validator_effective_balance(%r14)
    ja      3f
    mov     %r15, (L + 24)(%rsp)            # initiate_validator_exit(state, index)
    mov     %rbx, %rdi
    lea     (L + 24)(%rsp), %rsi
    mov     %rbp, %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    call    lantern_initiate_validator_exit
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r13)
    jne     7f
3:  inc     %r15
    jmp     1b
4:  mov     %rbx, %rdi                      # the churn limit
    mov     %rbp, %rsi
    lea     (L + 32)(%rsp), %rdx
.if FORK == FORK_DENEB
    call    lantern_get_validator_activation_churn_limit
.else
    call    lantern_get_validator_churn_limit
.endif
    mov     (L + 32)(%rsp), %rax
    mov     %rax, S8(%rsp)
5:  cmpq    $0, S8(%rsp)                    # the queue, by (activation_eligibility_epoch, index):
    je      8f
    movq    $-1, S9(%rsp)                   # take its first validator, which activation then leaves out
    movq    $-1, S10(%rsp)
    xor     %r15d, %r15d
51: cmp     S7(%rsp), %r15
    jae     54f
    VALIDATOR %r14, %rbx, %r15
    mov     %rbx, %rdi
    mov     %r14, %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_is_eligible_for_activation
    cmpq    $0, (L + 16)(%rsp)
    je      53f
    mov     Validator_activation_eligibility_epoch(%r14), %rax
    cmp     S10(%rsp), %rax                 # the lowest epoch; in index order, the first wins a tie
    jae     53f
    mov     %rax, S10(%rsp)
    mov     %r15, S9(%rsp)
53: inc     %r15
    jmp     51b
54: mov     S9(%rsp), %rax
    cmp     $-1, %rax
    je      8f                              # the queue is empty
    VALIDATOR %r14, %rbx, %rax
    mov     (L + 8)(%rsp), %rax             # activation_epoch = compute_activation_exit_epoch(get_current_epoch(state))
    mov     %rax, Validator_activation_epoch(%r14)
    decq    S8(%rsp)
    jmp     5b
8:  movq    $0, (%r13)
    xor     %eax, %eax
7:  LEAVE 48
SPEC_END process_registry_updates

/* Before electra. A leaf. */
SPEC_LEAF get_validator_churn_limit
    mov     BeaconState_slot(%rdi), %r8
    shr     $LOG2_SLOTS_PER_EPOCH, %r8      # the current epoch
    PART    %r9, %rcx, %rdi, BeaconState_validators
    xor     %eax, %eax                      # len(get_active_validator_indices(state, get_current_epoch(state)))
1:  test    %rcx, %rcx
    jz      3f
    cmp     %r8, Validator_activation_epoch(%r9)
    ja      2f
    cmp     Validator_exit_epoch(%r9), %r8
    jae     2f
    inc     %rax
2:  add     $Validator__mem, %r9
    dec     %rcx
    jmp     1b
3:  mov     %rdx, %r9
    xor     %edx, %edx
    divq    CONFIG_CHURN_LIMIT_QUOTIENT(%rsi)
    mov     CONFIG_MIN_PER_EPOCH_CHURN_LIMIT(%rsi), %rcx
    cmp     %rcx, %rax                      # max(MIN_PER_EPOCH_CHURN_LIMIT, ...)
    cmovb   %rcx, %rax
    mov     %rax, (%r9)
    RETURN_OK
SPEC_END get_validator_churn_limit

.if FORK == FORK_DENEB
/* Locals: rsp+0 config, rsp+8 out, rsp+16 churn limit. */
SPEC_FUNCTION get_validator_activation_churn_limit
    FRAME 32
    mov     %rsi, 0(%rsp)
    mov     %rdx, 8(%rsp)
    lea     16(%rsp), %rdx
    call    lantern_get_validator_churn_limit
    mov     0(%rsp), %rsi
    mov     16(%rsp), %rax
    mov     CONFIG_MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT(%rsi), %rcx
    cmp     %rcx, %rax                      # min(MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT, get_validator_churn_limit(state))
    cmova   %rcx, %rax
    mov     8(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
    UNFRAME 32
SPEC_END get_validator_activation_churn_limit
.endif

/*
 * Before electra. rbx state, rbp index, r12 config, r14 validator, r15 result.
 * Locals: L current epoch, L+8 exit queue epoch, L+16 churn limit.
 */
SPEC_FUNCTION initiate_validator_exit
    ENTER 32
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     %rdx, %r12
    mov     %r8, %r15
    movq    $0, (%r15)
    VALIDATOR %r14, %rbx, %rbp
    cmpq    $-1, Validator_exit_epoch(%r14) # already exiting
    jne     8f
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    lea     L(%rsp), %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_compute_activation_exit_epoch
    test    %rax, %rax
    jnz     6f
    mov     (L + 8)(%rsp), %rax             # exit_queue_epoch = max(exit_epochs + [compute_activation_exit_epoch(...)])
    PART    %r8, %rcx, %rbx, BeaconState_validators
1:  test    %rcx, %rcx
    jz      2f
    mov     Validator_exit_epoch(%r8), %rdx
    cmp     $-1, %rdx
    je      11f
    cmp     %rax, %rdx
    cmova   %rdx, %rax
11: add     $Validator__mem, %r8
    dec     %rcx
    jmp     1b
2:  PART    %r8, %rcx, %rbx, BeaconState_validators
    xor     %edx, %edx                      # exit_queue_churn = len([v for v in validators if v.exit_epoch == exit_queue_epoch])
3:  test    %rcx, %rcx
    jz      4f
    cmp     Validator_exit_epoch(%r8), %rax
    jne     31f
    inc     %rdx
31: add     $Validator__mem, %r8
    dec     %rcx
    jmp     3b
4:  mov     %rax, (L + 8)(%rsp)
    mov     %rdx, L(%rsp)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_get_validator_churn_limit
    mov     (L + 8)(%rsp), %rax
    mov     L(%rsp), %rdx
    cmp     (L + 16)(%rsp), %rdx            # if exit_queue_churn >= get_validator_churn_limit(state): exit_queue_epoch += 1
    jb      5f
    add     $1, %rax
    jc      6f
5:  mov     %rax, Validator_exit_epoch(%r14)
    add     CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY(%r12), %rax  # exit_epoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    jc      6f
    mov     %rax, Validator_withdrawable_epoch(%r14)
8:  xor     %eax, %eax
    LEAVE 32
6:  movq    $LANTERN_INVALID_OVERFLOW, (%r15)
    xor     %eax, %eax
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
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %r8, 16(%rsp)
    mov     %r9, 24(%rsp)
    mov     %rdx, %rsi
    mov     %rcx, %rdx
    lea     32(%rsp), %rcx
.if FORK >= FORK_GLOAS
    call    lantern_get_exit_churn_limit
.else
    call    lantern_get_activation_exit_churn_limit
.endif
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      9f
    mov     24(%rsp), %r9
    test    %rax, %rax
    jnz     6f
    mov     0(%rsp), %r8
    mov     8(%rsp), %r11
    mov     (%r11), %r11
    mov     32(%rsp), %rdi
    mov     BeaconState_slot(%r8), %rsi
    shr     $LOG2_SLOTS_PER_EPOCH, %rsi
    add     $(1 + MAX_SEED_LOOKAHEAD), %rsi
    mov     BeaconState_earliest_exit_epoch(%r8), %rax
    mov     BeaconState_exit_balance_to_consume(%r8), %rcx
    cmp     %rsi, %rax
    cmovae  %rax, %rsi
    cmovb   %rdi, %rcx
    cmp     %rcx, %r11
    jbe     3f
    test    %rdi, %rdi
    jz      6f
    mov     %r11, %rax
    sub     %rcx, %rax
    dec     %rax
    xor     %edx, %edx
    div     %rdi
    inc     %rax
    add     %rax, %rsi
    jc      6f
    mul     %rdi
    test    %rdx, %rdx
    jnz     6f
    add     %rax, %rcx
    jc      6f
3:  sub     %r11, %rcx
    mov     16(%rsp), %r10
    mov     %rcx, BeaconState_exit_balance_to_consume(%r8)
    mov     %rsi, BeaconState_earliest_exit_epoch(%r8)
    mov     %rsi, (%r10)
    movq    $0, (%r9)
    jmp     8f
6:  movq    $LANTERN_INVALID_OVERFLOW, (%r9)
8:  xor     %eax, %eax
9:  UNFRAME 48
SPEC_END compute_exit_epoch_and_update_churn
.endif

.if FORK >= FORK_ELECTRA
/* Locals: rsp+0 config, rsp+8 out, rsp+16 total active balance. */
SPEC_FUNCTION get_balance_churn_limit
    FRAME 32
    mov     %rsi, 0(%rsp)
    mov     %rcx, 8(%rsp)
    mov     %rdx, %rsi
    lea     16(%rsp), %rdx
    call    lantern_get_total_active_balance
    test    %rax, %rax
    jnz     1f
    mov     0(%rsp), %rsi
    mov     16(%rsp), %rax
    xor     %edx, %edx
    divq    CONFIG_CHURN_LIMIT_QUOTIENT(%rsi)
    mov     CONFIG_MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA(%rsi), %rcx
    cmp     %rcx, %rax                      # churn = max(MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA, total // quotient)
    cmovb   %rcx, %rax
    MOVQ    %rcx, EFFECTIVE_BALANCE_INCREMENT
    xor     %edx, %edx
    div     %rcx
    imul    %rcx, %rax                      # churn - churn % EFFECTIVE_BALANCE_INCREMENT
    mov     8(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
1:  UNFRAME 32
SPEC_END get_balance_churn_limit
.endif

.if FORK >= FORK_ELECTRA
/* Locals: rsp+0 config, rsp+8 out, rsp+16 the balance churn limit. */
SPEC_FUNCTION get_activation_exit_churn_limit
    FRAME 32
    mov     %rsi, 0(%rsp)
    mov     %rcx, 8(%rsp)
    lea     16(%rsp), %rcx
    call    lantern_get_balance_churn_limit
    test    %rax, %rax
    jnz     1f
    mov     0(%rsp), %rsi
    mov     16(%rsp), %rax
    mov     CONFIG_MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT(%rsi), %rcx
    cmp     %rcx, %rax
    cmovae  %rcx, %rax
    mov     8(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
1:  UNFRAME 32
SPEC_END get_activation_exit_churn_limit
.endif

.if FORK >= FORK_GLOAS
/* (state, config, scratch, out). Locals: rsp+0 config, rsp+8 out, rsp+16 total active balance. */
SPEC_FUNCTION get_exit_churn_limit
    FRAME 32
    mov     %rsi, 0(%rsp)
    mov     %rcx, 8(%rsp)
    mov     %rdx, %rsi
    lea     16(%rsp), %rdx
    call    lantern_get_total_active_balance
    test    %rax, %rax
    jnz     1f
    mov     0(%rsp), %rsi
    mov     16(%rsp), %rax
    xor     %edx, %edx
    divq    CONFIG_CHURN_LIMIT_QUOTIENT_GLOAS(%rsi)
    mov     CONFIG_MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA(%rsi), %rcx
    cmp     %rcx, %rax                      # churn = max(MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA, total // CHURN_LIMIT_QUOTIENT_GLOAS)
    cmovb   %rcx, %rax
    MOVQ    %rcx, EFFECTIVE_BALANCE_INCREMENT
    xor     %edx, %edx
    div     %rcx
    imul    %rcx, %rax                      # churn - churn % EFFECTIVE_BALANCE_INCREMENT
    mov     8(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
1:  UNFRAME 32
SPEC_END get_exit_churn_limit

/* get_exit_churn_limit's churn, capped: the spec's steps compute the same rounded churn first. */
SPEC_FUNCTION get_activation_churn_limit
    FRAME 32
    mov     %rsi, 0(%rsp)
    mov     %rcx, 8(%rsp)
    lea     16(%rsp), %rcx
    call    lantern_get_exit_churn_limit
    test    %rax, %rax
    jnz     1f
    mov     0(%rsp), %rsi
    mov     16(%rsp), %rax
    mov     CONFIG_MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS(%rsi), %rcx
    cmp     %rcx, %rax                      # min(MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS, churn)
    cmovae  %rcx, %rax
    mov     8(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
1:  UNFRAME 32
SPEC_END get_activation_churn_limit
.endif

.if FORK >= FORK_ELECTRA
/* As for exits, publish only a fully checked epoch and remaining balance.
 * Place this routine next to its limit helper in every fork.
 */
SPEC_FUNCTION compute_consolidation_epoch_and_update_churn
    FRAME 48
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %r8, 16(%rsp)
    mov     %r9, 24(%rsp)
    mov     %rdx, %rsi
    mov     %rcx, %rdx
    lea     32(%rsp), %rcx
    call    lantern_get_consolidation_churn_limit
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      9f
    mov     24(%rsp), %r9
    test    %rax, %rax
    jnz     6f
    mov     0(%rsp), %r8
    mov     8(%rsp), %r11
    mov     (%r11), %r11
    mov     32(%rsp), %rdi
    mov     BeaconState_slot(%r8), %rsi
    shr     $LOG2_SLOTS_PER_EPOCH, %rsi
    add     $(1 + MAX_SEED_LOOKAHEAD), %rsi
    mov     BeaconState_earliest_consolidation_epoch(%r8), %rax
    mov     BeaconState_consolidation_balance_to_consume(%r8), %rcx
    cmp     %rsi, %rax
    cmovae  %rax, %rsi
    cmovb   %rdi, %rcx
    cmp     %rcx, %r11
    jbe     3f
    test    %rdi, %rdi
    jz      6f
    mov     %r11, %rax
    sub     %rcx, %rax
    dec     %rax
    xor     %edx, %edx
    div     %rdi
    inc     %rax
    add     %rax, %rsi
    jc      6f
    mul     %rdi
    test    %rdx, %rdx
    jnz     6f
    add     %rax, %rcx
    jc      6f
3:  sub     %r11, %rcx
    mov     16(%rsp), %r10
    mov     %rcx, BeaconState_consolidation_balance_to_consume(%r8)
    mov     %rsi, BeaconState_earliest_consolidation_epoch(%r8)
    mov     %rsi, (%r10)
    movq    $0, (%r9)
    jmp     8f
6:  movq    $LANTERN_INVALID_OVERFLOW, (%r9)
8:  xor     %eax, %eax
9:  UNFRAME 48
SPEC_END compute_consolidation_epoch_and_update_churn
.endif

.if FORK >= FORK_GLOAS

/* Locals: rsp+0 config, rsp+8 out, rsp+16 total active balance. */
SPEC_FUNCTION get_consolidation_churn_limit
    FRAME 32
    mov     %rsi, 0(%rsp)
    mov     %rcx, 8(%rsp)
    mov     %rdx, %rsi
    lea     16(%rsp), %rdx
    call    lantern_get_total_active_balance
    test    %rax, %rax
    jnz     1f
    mov     0(%rsp), %rsi
    mov     16(%rsp), %rax
    xor     %edx, %edx
    divq    CONFIG_CONSOLIDATION_CHURN_LIMIT_QUOTIENT(%rsi)   # churn = total // CONSOLIDATION_CHURN_LIMIT_QUOTIENT
    MOVQ    %rcx, EFFECTIVE_BALANCE_INCREMENT
    xor     %edx, %edx
    div     %rcx
    imul    %rcx, %rax
    mov     8(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
1:  UNFRAME 32
SPEC_END get_consolidation_churn_limit
.elseif FORK >= FORK_ELECTRA
/* Locals: rsp+0 state, rsp+8 config, rsp+16 scratch, rsp+24 out, rsp+32 balance churn, rsp+40 activation exit churn. */
SPEC_FUNCTION get_consolidation_churn_limit
    /* Reuse the full limit to subtract min(limit, cap) without rescanning validators. */
    FRAME 32
    mov     %rsi, 0(%rsp)
    mov     %rcx, 8(%rsp)
    lea     16(%rsp), %rcx
    call    lantern_get_balance_churn_limit
    test    %rax, %rax
    jnz     1f
    mov     0(%rsp), %rsi
    mov     16(%rsp), %rax
    mov     CONFIG_MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT(%rsi), %rcx
    cmp     %rcx, %rax
    cmovb   %rax, %rcx
    sub     %rcx, %rax
    mov     8(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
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
31: mov     $BeaconState_slashings, %esi
    add     %rdi, %rsi
    mov     $EPOCHS_PER_SLASHINGS_VECTOR, %r8d
    xor     %eax, %eax
4:  mov     (%rsi), %r9
    add     %r9, %rax
    jb      8f
    mov     8(%rsi), %r9
    add     %r9, %rax
    jb      8f
    mov     16(%rsi), %r9
    add     %r9, %rax
    jb      8f
    mov     24(%rsi), %r9
    add     %r9, %rax
    jb      8f
    add     $32, %rsi
    sub     $4, %r8
    test    %r8, %r8
    jne     4b
    mov     $FORK_PROPORTIONAL_SLASHING_MULTIPLIER, %r10d
    mul     %r10
    test    %rdx, %rdx
    jne     8f
    cmp     %r11, %rax
    jb      41f
    mov     %r11, %rax
41: mov     %rax, %r10
    mov     $.Lslash_electra, %edx
    test    %rdx, %rdx
    je      5f
    mov     %r11, %rax
    mov     $EFFECTIVE_BALANCE_INCREMENT, %r8d
    xor     %edx, %edx
    div     %r8
    mov     %rax, %r8
    mov     %r10, %rax
    xor     %edx, %edx
    div     %r8
    mov     %rax, %r10
    xor     %r11d, %r11d
5:  mov     BeaconState_validators(%rdi), %rsi
    add     %rdi, %rsi
    mov     (BeaconState_validators+8)(%rdi), %r8
    mov     BeaconState_balances(%rdi), %r9
    add     %rdi, %r9
    mov     BeaconState_slot(%rdi), %rdi
    shr     $LOG2_SLOTS_PER_EPOCH, %rdi
    mov     $(EPOCHS_PER_SLASHINGS_VECTOR / 2), %eax
    add     %rax, %rdi
6:  test    %r8, %r8
    je      71f
    mov     Validator_slashed(%rsi), %rax
    and     $255, %rax
    test    %rax, %rax
    je      7f
    mov     Validator_withdrawable_epoch(%rsi), %rax
    cmp     %rdi, %rax
    jne     7f
    mov     Validator_effective_balance(%rsi), %rax
    # Divide by 10^9 using the high half of the product after removing 2^9.
    shr     $9, %rax
    movabs  $19342813113834067, %rdx
    mul     %rdx
    shr     $11, %rdx
    mov     %rdx, %rax
    mul     %r10
    test    %rdx, %rdx
    jne     8f
    test    %r11, %r11
    je      61f
    div     %r11
    mov     $EFFECTIVE_BALANCE_INCREMENT, %edx
    mul     %rdx
    test    %rdx, %rdx
    jne     8f
61: mov     (%r9), %rdx
    cmp     %rax, %rdx
    jae     62f
    mov     %rdx, %rax
62: sub     %rax, %rdx
    mov     %rdx, (%r9)
7:  add     $128, %rsi
    add     $8, %r9
    sub     $1, %r8
    jmp     6b
71: xor     %eax, %eax
    mov     %rax, (%rcx)
    ret
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
SPEC_END process_slashings

/* ---------------------------------------------------------------- Eth1 data, consolidations */

/* Locals: rsp+0 state, rsp+8 result, rsp+16 epoch. */
/* Section 9. Inline the current epoch from the slot. Both preset
 * moduli are powers of two, so the low bits give the circular index. */
SPEC_LEAF process_eth1_data_reset
.if (EPOCHS_PER_ETH1_VOTING_PERIOD & (EPOCHS_PER_ETH1_VOTING_PERIOD - 1)) != 0
    .error "epoch reset modulus must be a power of two"
.endif
    mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    add     $1, %rax
    and     $(EPOCHS_PER_ETH1_VOTING_PERIOD - 1), %rax
    jnz     1f
    movq    $0, (BeaconState_eth1_data_votes + 8)(%rdi)
1:  movq    $0, (%rcx)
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
    mov     BeaconState_slot(%rdi), %r8
    shr     $LOG2_SLOTS_PER_EPOCH, %r8
    add     $1, %r8
    mov     BeaconState_pending_consolidations(%rdi), %rsi
    add     %rdi, %rsi
    mov     (BeaconState_pending_consolidations+8)(%rdi), %rdx
1:  test    %rdx, %rdx
    je      4f
    mov     (%rsi), %r11
    mov     %r11, %rax
    shl     $7, %rax
    mov     BeaconState_validators(%rdi), %r10
    add     %rdi, %r10
    add     %r10, %rax
    movzbl  Validator_slashed(%rax), %r10d
    test    %r10, %r10
    jne     3f
    mov     Validator_withdrawable_epoch(%rax), %r10
    cmp     %r10, %r8
    jb      4f
    mov     8(%rsi), %r9
    cmp     %r9, %r11
    je      3f
    mov     Validator_effective_balance(%rax), %rax
    mov     BeaconState_balances(%rdi), %r10
    add     %rdi, %r10
    shl     $3, %r11
    add     %r10, %r11
    shl     $3, %r9
    add     %r10, %r9
    mov     (%r11), %r10
    cmp     %rax, %r10
    jae     2f
    mov     %r10, %rax
2:  mov     (%r9), %r10
    add     %rax, %r10
    jb      9f
    mov     %r10, (%r9)
    mov     (%r11), %r10
    sub     %rax, %r10
    mov     %r10, (%r11)
3:  add     $PendingConsolidation__mem, %rsi
    sub     $1, %rdx
    jmp     1b
4:  mov     (BeaconState_pending_consolidations+8)(%rdi), %rax
    cmp     %rax, %rdx
    je      8f
    mov     %rdx, (BeaconState_pending_consolidations+8)(%rdi)
    mov     BeaconState_pending_consolidations(%rdi), %rax
    add     %rax, %rdi
5:  test    %rdx, %rdx
    je      8f
    mov     (%rsi), %rax
    mov     %rax, (%rdi)
    mov     8(%rsi), %rax
    mov     %rax, 8(%rdi)
    add     $16, %rsi
    add     $16, %rdi
    sub     $1, %rdx
    jmp     5b
8:  movq    $LANTERN_VALID, (%rcx)
    xor     %eax, %eax
    ret
9:  movq    $LANTERN_INVALID_OVERFLOW, (%rcx)
    xor     %eax, %eax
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
    mov     BeaconState_validators(%rdi), %r8
    add     %rdi, %r8
    mov     BeaconState_balances(%rdi), %r9
    add     %rdi, %r9
    mov     (BeaconState_validators+8)(%rdi), %r10
1:  test    %r10, %r10
    jz      3f
    mov     (%r9), %rax
    mov     Validator_effective_balance(%r8), %r11
    add     $250000000, %rax
    jb      9f
    cmp     %r11, %rax
    jb      2f
    add     $1250000000, %r11
    jb      9f
2:  add     $128, %r8
    add     $8, %r9
    sub     $1, %r10
    jmp     1b
3:
    mov     BeaconState_validators(%rdi), %r8
    add     %rdi, %r8
    mov     BeaconState_balances(%rdi), %r9
    add     %rdi, %r9
    mov     (BeaconState_validators+8)(%rdi), %r10
4:  test    %r10, %r10
    jz      8f
    mov     (%r9), %rax
    mov     Validator_effective_balance(%r8), %r11
    mov     %rax, %rdx
    add     $250000000, %rdx
    cmp     %r11, %rdx
    jb      5f
    add     $1250000000, %r11
    cmp     %rax, %r11
    jae     7f
5:  mov     %rax, %r11
    mov     $1000000000, %esi
    xor     %edx, %edx
    div     %rsi
    sub     %rdx, %r11
    movabs  $32000000000, %rax
.if FORK >= FORK_ELECTRA
    cmpb    $2, Validator_withdrawal_credentials(%r8)
    jne     6f
    movabs  $2048000000000, %rax
.endif
6:  cmp     %r11, %rax
    jae     61f
    mov     %rax, %r11
61: mov     %r11, Validator_effective_balance(%r8)
7:  add     $128, %r8
    add     $8, %r9
    sub     $1, %r10
    jmp     4b
8:  movq    $0, (%rcx)
    RETURN_OK
9:  movq    $LANTERN_INVALID_OVERFLOW, (%rcx)
    RETURN_OK
SPEC_END process_effective_balance_updates

/* ---------------------------------------------------------------- Resets and rotations */

/* Locals: rsp+0 state, rsp+8 result, rsp+16 epoch. */
/* Section 9. Inline the current epoch from the slot. Both preset
 * moduli are powers of two, so the low bits give the circular index. */
SPEC_LEAF process_slashings_reset
.if (EPOCHS_PER_SLASHINGS_VECTOR & (EPOCHS_PER_SLASHINGS_VECTOR - 1)) != 0
    .error "epoch reset modulus must be a power of two"
.endif
    mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    add     $1, %rax
    and     $(EPOCHS_PER_SLASHINGS_VECTOR - 1), %rax
    movq    $0, BeaconState_slashings(%rdi,%rax,8)
    movq    $0, (%rcx)
    RETURN_OK
SPEC_END process_slashings_reset

/* Locals: rsp+0 state, rsp+8 result, rsp+16 epoch. */
/* Section 9. Inline get_current_epoch and get_randao_mix. The two
 * adjacent entries wrap independently. Load every word before writing. */
SPEC_LEAF process_randao_mixes_reset
.if (EPOCHS_PER_HISTORICAL_VECTOR & (EPOCHS_PER_HISTORICAL_VECTOR - 1)) != 0
    .error "RANDAO ring length must be a power of two"
.endif

    mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    lea     1(%rax), %rdx
    shl     $5, %rax
    shl     $5, %rdx
    and     $((EPOCHS_PER_HISTORICAL_VECTOR - 1) * 32), %rax
    and     $((EPOCHS_PER_HISTORICAL_VECTOR - 1) * 32), %rdx
    mov     (BeaconState_randao_mixes + 0)(%rdi,%rax), %r8
    mov     (BeaconState_randao_mixes + 8)(%rdi,%rax), %r9
    mov     (BeaconState_randao_mixes + 16)(%rdi,%rax), %r10
    mov     (BeaconState_randao_mixes + 24)(%rdi,%rax), %r11
    mov     %r8, (BeaconState_randao_mixes + 0)(%rdi,%rdx)
    mov     %r9, (BeaconState_randao_mixes + 8)(%rdi,%rdx)
    mov     %r10, (BeaconState_randao_mixes + 16)(%rdi,%rdx)
    mov     %r11, (BeaconState_randao_mixes + 24)(%rdi,%rdx)
    movq    $0, (%rcx)
    RETURN_OK
SPEC_END process_randao_mixes_reset

.if FORK <= FORK_BELLATRIX
.if BeaconState_state_roots != BeaconState_block_roots + BlockRoots__mem
.error "the state's block_roots and state_roots are not laid out as one HistoricalBatch"
.endif
/* rbx state, rbp scratch, r12 result, r13 the new entry. Locals: L epoch. */
SPEC_FUNCTION process_historical_roots_update
    ENTER 16
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    mov     %rcx, %r12
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     L(%rsp), %rax                   # if next_epoch % (SLOTS_PER_HISTORICAL_ROOT // SLOTS_PER_EPOCH) == 0
    inc     %rax
    test    $(SLOTS_PER_HISTORICAL_ROOT / SLOTS_PER_EPOCH - 1), %rax
    jnz     8f
    MOVQ    %rax, SSZ_SCR_WORK + HistoricalBatch__work  # scratch for the root
    cmp     %rax, (%rbp)
    jb      9f
    mov     BeaconState_historical_roots(%rbx), %rax
    mov     (BeaconState_historical_roots + 8)(%rbx), %rcx
    mov     BeaconState_eth1_data_votes(%rbx), %rdx     # the next part starts at its room's end
    sub     %rax, %rdx
    lea     1(%rcx), %rsi
    shl     $5, %rsi
    cmp     %rsi, %rdx
    jb      9f
    lea     (%rbx,%rax), %r13
    shl     $5, %rcx
    add     %rcx, %r13
    ADDRESS %rdi, lantern_type_HistoricalBatch  # historical_roots.append(hash_tree_root(HistoricalBatch(block_roots, state_roots)))
    lea     BeaconState_block_roots(%rbx), %rsi
    mov     %rbp, %rdx
    mov     %r13, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
    incq    (BeaconState_historical_roots + 8)(%rbx)
8:  movq    $0, (%r12)
    xor     %eax, %eax
7:  LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END process_historical_roots_update
.endif

.if FORK >= FORK_CAPELLA
/* rbx state, rbp scratch, r12 result, r13 the new summary. Locals: L epoch. */
SPEC_FUNCTION process_historical_summaries_update
    ENTER 16
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    mov     %rcx, %r12
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     L(%rsp), %rax
    inc     %rax
    test    $(SLOTS_PER_HISTORICAL_ROOT / SLOTS_PER_EPOCH - 1), %rax
    jnz     8f
    MOVQ    %rax, SSZ_SCR_WORK + BlockRoots__work   # scratch for the roots
    cmp     %rax, (%rbp)
    jb      9f
    mov     BeaconState_historical_summaries(%rbx), %rax
    mov     (BeaconState_historical_summaries + 8)(%rbx), %rcx
.if FORK >= FORK_ELECTRA
    mov     BeaconState_pending_deposits(%rbx), %rdx    # the next part starts its room's end
.else
    mov     (%rbx), %rdx                    # the last part ends at the end of the value
.endif
    sub     %rax, %rdx
    lea     1(%rcx), %rsi
    shl     $6, %rsi                        # HistoricalSummary__mem is 64
    cmp     %rsi, %rdx
    jb      9f
    lea     (%rbx,%rax), %r13
    shl     $6, %rcx
    add     %rcx, %r13
    ADDRESS %rdi, lantern_type_BlockRoots   # block_summary_root = hash_tree_root(state.block_roots)
    lea     BeaconState_block_roots(%rbx), %rsi
    mov     %rbp, %rdx
    lea     HistoricalSummary_block_summary_root(%r13), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    ADDRESS %rdi, lantern_type_BlockRoots   # state_summary_root = hash_tree_root(state.state_roots)
    lea     BeaconState_state_roots(%rbx), %rsi
    mov     %rbp, %rdx
    lea     HistoricalSummary_state_summary_root(%r13), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    incq    (BeaconState_historical_summaries + 8)(%rbx)
8:  movq    $0, (%r12)
    xor     %eax, %eax
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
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
    mov     BeaconState_previous_epoch_participation(\state), %r8
    mov     BeaconState_current_epoch_participation(\state), %r9
    mov     (BeaconState_current_epoch_participation+8)(\state), %rcx
    mov     %r9, %rdx
    sub     %r8, %rdx
.if \extra
    lea     \extra(%rcx), %rsi
    cmp     %rsi, %rdx
.else
    cmp     %rcx, %rdx
.endif
    jb      \fail
    mov     (BeaconState_validators+8)(\state), %rax
    mov     BeaconState_inactivity_scores(\state), %rdx
    sub     %r9, %rdx
.if \extra
    lea     \extra(%rax), %rsi
    cmp     %rsi, %rdx
.else
    cmp     %rax, %rdx
.endif
    jb      \fail
.endm

SPEC_LEAF process_participation_flag_updates
    mov     %rcx, %r10
    PARTICIPATION_ROOM %rdi, 0, 9f
    mov     %rcx, (BeaconState_previous_epoch_participation+8)(%rdi)
    mov     %rax, (BeaconState_current_epoch_participation+8)(%rdi)
    add     %rdi, %r9
    add     %r8, %rdi
    mov     %r9, %rsi
    rep movsb
    mov     %r9, %rdi
    mov     %rax, %rcx
    xor     %eax, %eax
    rep stosb
    mov     %rax, (%r10)
    ret
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
SPEC_END process_participation_flag_updates
.endif

/* ---------------------------------------------------------------- Proposer lookahead */

.set LOOKAHEAD_LOCALS, (8 * SLOTS_PER_EPOCH + 8 + 15) / 16 * 16

.if FORK >= FORK_FULU
/* rbx state, rbp config, r12 scratch, r13 result. Locals: L the last epoch's proposers, then the epoch. */
SPEC_FUNCTION process_proposer_lookahead
    ENTER LOOKAHEAD_LOCALS
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    NEED_SCRATCH %r12, %rbx, 2, 9f
    movq    $0, (%r13)
    mov     %rbx, %rdi
    lea     (L + 8 * SLOTS_PER_EPOCH)(%rsp), %rsi
    call    lantern_get_current_epoch
    addq    $(MIN_SEED_LOOKAHEAD + 1), (L + 8 * SLOTS_PER_EPOCH)(%rsp)
    mov     %rbx, %rdi                      # get_beacon_proposer_indices(state, current + MIN_SEED_LOOKAHEAD + 1)
    lea     (L + 8 * SLOTS_PER_EPOCH)(%rsp), %rsi
    mov     %r12, %rdx
    lea     L(%rsp), %rcx
    call    lantern_get_beacon_proposer_indices
    CHECK_STATUS %r13, 7f, 8f
    lea     BeaconState_proposer_lookahead(%rbx), %rdi
    lea     (BeaconState_proposer_lookahead + 8 * SLOTS_PER_EPOCH)(%rbx), %rsi
    mov     $(8 * SLOTS_PER_EPOCH * MIN_SEED_LOOKAHEAD), %edx
    call    lantern_copy
    lea     (BeaconState_proposer_lookahead + 8 * SLOTS_PER_EPOCH * MIN_SEED_LOOKAHEAD)(%rbx), %rdi
    lea     L(%rsp), %rsi
    mov     $(8 * SLOTS_PER_EPOCH), %edx
    call    lantern_copy
8:  xor     %eax, %eax
7:  LEAVE LOOKAHEAD_LOCALS
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE LOOKAHEAD_LOCALS
SPEC_END process_proposer_lookahead
.endif

.if FORK >= FORK_GLOAS
/*
 * rbx state, rbp config, r12 scratch, r13 result, r14 slot, r15 slots left, S7 the window entry,
 * S8 scratch size. Locals: L slot.
 */
SPEC_FUNCTION process_ptc_window
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    NEED_SCRATCH %r12, %rbx, 4, 9f
    movq    $0, (%r13)
    mov     (%r12), %rax
    mov     %rax, S8(%rsp)
    lea     BeaconState_ptc_window(%rbx), %rdi  # ptc_window[:len - SLOTS_PER_EPOCH] = ptc_window[SLOTS_PER_EPOCH:]
    lea     (BeaconState_ptc_window + SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem)(%rbx), %rsi
    MOVQ    %rdx, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    call    lantern_copy
    mov     BeaconState_slot(%rbx), %r14
    shr     $LOG2_SLOTS_PER_EPOCH, %r14
    add     $(MIN_SEED_LOOKAHEAD + 1), %r14 # next_epoch = get_current_epoch(state) + MIN_SEED_LOOKAHEAD + 1
    shl     $LOG2_SLOTS_PER_EPOCH, %r14     # start_slot = compute_start_slot_at_epoch(next_epoch)
    lea     (BeaconState_ptc_window + (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem)(%rbx), %rax
    mov     %rax, S7(%rsp)
    mov     $SLOTS_PER_EPOCH, %r15d
1:  mov     %r14, L(%rsp)                   # ptc_window[len - SLOTS_PER_EPOCH:] = [compute_ptc(state, slot) for each slot]
    mov     S8(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    mov     CONFIG_COMMITTEE_CACHE(%rbp), %rdx
    mov     %r12, %rcx
    mov     S7(%rsp), %r8
    call    lantern_compute_ptc
    CHECK_STATUS %r13, 7f, 8f
    inc     %r14
    addq    $PayloadTimelinessCommittee__mem, S7(%rsp)
    dec     %r15
    jnz     1b
8:  xor     %eax, %eax
7:  LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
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

/* One step: stop at a failed status or a failed check. rbx, rbp, r12, r13 hold the arguments, r14 the scratch size. */
.macro EPOCH_STEP fn
    mov     %r14, (%r12)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    call    \fn
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r13)
    jne     8f
.endm

/* rbx state, rbp config, r12 scratch, r13 result, r14 scratch size. Locals: L epoch. */
SPEC_FUNCTION process_epoch
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    NEED_SCRATCH_B %r12, %rbx, EPOCH_LISTS, EPOCH_EXTRA, 9f
.if FORK >= FORK_ELECTRA
    PARTICIPATION_ROOM %rbx, MAX_PENDING_DEPOSITS_PER_EPOCH, 9f
.elseif FORK >= FORK_ALTAIR
    PARTICIPATION_ROOM %rbx, 0, 9f
.endif
.if FORK >= FORK_ELECTRA
    mov     %rbx, %rdi                      # room for the deposits of the epoch
    VALIDATOR_CAPACITY (L + 0)
    cmp     $MAX_PENDING_DEPOSITS_PER_EPOCH, %rax
    jb      9f
.endif
.if FORK >= FORK_GLOAS
    mov     BeaconState_latest_execution_payload_bid(%rbx), %rax   # room for a builder withdrawal of each payment
    sub     BeaconState_builder_pending_withdrawals(%rbx), %rax
    xor     %edx, %edx
    mov     $BuilderPendingWithdrawal__mem, %ecx
    div     %rcx
    sub     (BeaconState_builder_pending_withdrawals + 8)(%rbx), %rax
    cmp     $SLOTS_PER_EPOCH, %rax
    jb      9f
.endif
.if FORK == FORK_PHASE0
    mov     %rbx, %rdi                      # room for the current epoch's attestations in the previous list
    CHECK_RECORD_ROOM
    test    %rax, %rax
    jnz     9f
.endif
    mov     %rbx, %rdi                      # and for a historical batch root or summary when one is due
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     L(%rsp), %rax
    inc     %rax
    test    $(SLOTS_PER_HISTORICAL_ROOT / SLOTS_PER_EPOCH - 1), %rax
    jnz     1f
.if FORK >= FORK_CAPELLA
    mov     BeaconState_historical_summaries(%rbx), %rax
    mov     (BeaconState_historical_summaries + 8)(%rbx), %rcx
.if FORK >= FORK_ELECTRA
    mov     BeaconState_pending_deposits(%rbx), %rdx
.else
    mov     (%rbx), %rdx                    # the last part ends at the end of the value
.endif
    sub     %rax, %rdx
    lea     1(%rcx), %rsi
    shl     $6, %rsi
.else
    mov     BeaconState_historical_roots(%rbx), %rax
    mov     (BeaconState_historical_roots + 8)(%rbx), %rcx
    mov     BeaconState_eth1_data_votes(%rbx), %rdx
    sub     %rax, %rdx
    lea     1(%rcx), %rsi
    shl     $5, %rsi
.endif
    cmp     %rsi, %rdx
    jb      9f
1:  mov     (%r12), %r14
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
8:  xor     %eax, %eax
7:  LEAVE 128
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 128
SPEC_END process_epoch
