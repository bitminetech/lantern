/*
 * Fork upgrades, x86-64. Requirements: docs/reference/fork-upgrades.md.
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
.set UP_APPEND, 6                   /* room for S8 entries that the upgrade appends: electra pending deposits, gloas builders */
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

/* Copy the fixed field name of the state before rbx to the new state r14. */
.macro UP_COPY_FIELD name
    .if BeaconState_\name\()__mem != PRE_BeaconState_\name\()__mem
    .error "UP_FIXED: a field changes its size"
    .endif
    lea     BeaconState_\name(%r14), %rdi
    lea     PRE_BeaconState_\name(%rbx), %rsi
    MOVQ    %rdx, BeaconState_\name\()__mem
    call    lantern_copy
.endm

/* rax = the entries of the new part name. */
.macro UP_COUNT name, how
.if (\how) == UP_COPY
    mov     (PRE_BeaconState_\name + 8)(%rbx), %rax
.elseif (\how) == UP_ZEROS
    mov     (PRE_BeaconState_validators + 8)(%rbx), %rax
.elseif (\how) == UP_APPEND
    mov     S8(%rsp), %rax
.elseif (\how) == UP_EMPTY
    xor     %eax, %eax
.else
    mov     $1, %eax                        # one nested value
.endif
.endm

/*
 * rcx = the bytes of a part of rax entries of stride with the room at room of StateRoom rbp, at
 * least its least entries, rounded up to 8; a nested value: its least room.
 */
.macro UP_CAPACITY stride, room, least=0
.if \stride
    .if (\room) >= 0
    mov     \room(%rbp), %rcx
    add     %rax, %rcx
    .else
    mov     %rax, %rcx
    .endif
    .if \least
    cmp     $(\least), %rcx
    jae     96f
    mov     $(\least), %ecx
96:
    .endif
    imul    $(\stride), %rcx, %rcx
    add     $7, %rcx
    and     $-8, %rcx
.else
    MOVQ    %rcx, \room
.endif
.endm


/* Write the part name of the new state r14 at cursor r15, from the state before rbx, and move the cursor. */
.macro UP_WRITE_PART name, stride, room, how, least=0
    UP_COUNT \name, \how
    UP_CAPACITY \stride, \room, \least
    mov     %r15, BeaconState_\name(%r14)
.if (\how) == UP_APPEND
    movq    $0, (BeaconState_\name + 8)(%r14)
.else
    mov     %rax, (BeaconState_\name + 8)(%r14)
.endif
    lea     (%r14,%r15), %rdi
    add     %rcx, %r15
.if (\how) == UP_COPY
    PART    %rsi, %rdx, %rbx, PRE_BeaconState_\name
    .if \stride
    imul    $(\stride), %rdx, %rdx
    .else
    mov     (%rsi), %rdx                    # a nested value: its size
    .endif
    call    lantern_copy
.elseif (\how) == UP_ZEROS
    imul    $(\stride), %rax, %rsi
    ZERO_SPAN %rdi, %rsi, (L + 240)
.elseif (\how) == UP_HEADER_EMPTY
    call    lantern_upgrade_empty_header
.elseif (\how) == UP_HEADER
    /* Gather only the live extra_data bytes into the zero-padded input. */
    mov     %rdi, %rdx
    PART    %rdi, %rax, %rbx, PRE_BeaconState_latest_execution_payload_header
    PART    %rsi, %rcx, %rdi, PRE_ExecutionPayloadHeader_extra_data
    mov     %rdi, %r8
    lea     (L + 32)(%rsp), %rdi
    movq    $0, 0(%rdi)
    movq    $0, 8(%rdi)
    movq    $0, 16(%rdi)
    movq    $0, 24(%rdi)
    rep movsb
    mov     %r8, %rdi
    lea     (L + 32)(%rsp), %rsi
    call    lantern_upgrade_header
.elseif (\how) == UP_BID
    mov     %rdi, %rdx
    mov     %rbx, %rdi
    mov     %r13, %rsi
    call    lantern_upgrade_bid
    test    %rax, %rax
    jnz     7f
.endif
.endm

.if FORK == FORK_BELLATRIX
/* ExecutionPayloadHeader() at rdi. Locals: rsp+0 the header. */
LOCAL_FUNCTION lantern_upgrade_empty_header
    UNWIND_END_PROLOGUE
    /* The empty Bellatrix header has no extra_data storage. Its size and
     * extra_data offset both point to the end of the fixed fields. */
    mov     $ExecutionPayloadHeader__fixed, %ecx
    mov     $0, %edx
    .irp off, 0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400,408,416,424,432,440,448,456,464,472,480,488,496,504,512,520,528,536,544,552
    .if (\off == 0) || (\off == ExecutionPayloadHeader_extra_data)
    mov     %rcx, \off(%rdi)
    .else
    mov     %rdx, \off(%rdi)
    .endif
    .endr
    xor     %eax, %eax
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
    mov     456(%rdi), %rax
    add     $(ExecutionPayloadHeader__fixed + 7), %rax
    and     $-8, %rax
    mov     %rax, (%rdx)
    .irp off, 8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,272,280,288,296,304,312,320,328,336,344,352,360,368,376,384,392,400
    mov     \off(%rdi), %rax
    mov     %rax, (\off)(%rdx)
    .endr
    mov     408(%rdi), %rax
    shl     $32, %rax
    shr     $32, %rax
    mov     %rax, 408(%rdx)
    .irp off, 416,424,432,440
    mov     \off(%rdi), %rax
    mov     %rax, (\off)(%rdx)
    .endr
    mov     $ExecutionPayloadHeader__fixed, %eax
    mov     %rax, 448(%rdx)
    .irp off, 456,464,472,480,488,496,504,512,520,528,536,544,552
    mov     \off(%rdi), %rax
    mov     %rax, (\off)(%rdx)
    .endr
.if FORK == FORK_DENEB
    .irp off, 560,568,576,584
    mov     \off(%rdi), %rax
    mov     %rax, (\off)(%rdx)
    .endr
.endif
    mov     $0, %eax
    .irp off, 0,8,16,24
    .if PRE_ExecutionPayloadHeader__fixed + \off < ExecutionPayloadHeader__fixed
    mov     %rax, (PRE_ExecutionPayloadHeader__fixed + \off)(%rdx)
    .endif
    .endr
    .irp off, 0,8,16,24
    mov     \off(%rsi), %rax
    mov     %rax, (ExecutionPayloadHeader__fixed + \off)(%rdx)
    .endr
    RETURN_OK
END_FUNCTION lantern_upgrade_header
.endif

.if FORK == FORK_ELECTRA
/* Electra queue length from Deneb validator and balance arrays. */
LOCAL_FUNCTION lantern_upgrade_deposit_count
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
    xor     %r8d, %r8d
    MOVQ    %r9, MIN_ACTIVATION_BALANCE
1:  cmp     8(%rsi), %rax
    jae     2f
    cmpq    $-1, Validator_activation_epoch(%rdi)
    je      4f
    cmpb    $COMPOUNDING_WITHDRAWAL_PREFIX, Validator_withdrawal_credentials(%rdi)
    jne     3f
    cmp     (%rdx), %r9
    jae     3f
4:  add     $1, %r8
3:  add     $Validator__mem, %rdi
    add     $8, %rdx
    add     $1, %rax
    jmp     1b
2:  mov     %r8, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_upgrade_deposit_count

.macro ELIGIBILITY_SIFT root, end
97: lea     1(\root,\root), %rax            # child = 2 * root + 1
    cmp     \end, %rax
    jae     98f
    mov     (%rdi,%rax,8), %rcx
    lea     1(%rax), %r11
    cmp     \end, %r11
    jae     96f
    mov     (%rdi,%r11,8), %r8
    shl     $7, %r8
    mov     Validator_activation_eligibility_epoch(%rdx,%r8), %r8
    mov     %rcx, %r11
    shl     $7, %r11
    mov     Validator_activation_eligibility_epoch(%rdx,%r11), %r11
    cmp     %r11, %r8
    mov     8(%rdi,%rax,8), %r8
    jne     95f
    cmp     %rcx, %r8
95:
    jbe     96f
    lea     1(%rax), %rax
    mov     %r8, %rcx
96: mov     (%rdi,\root,8), %r8
    shl     $7, %r8
    mov     Validator_activation_eligibility_epoch(%rdx,%r8), %r8
    mov     %rcx, %r11
    shl     $7, %r11
    mov     Validator_activation_eligibility_epoch(%rdx,%r11), %r11
    cmp     %r11, %r8
    mov     (%rdi,%r10,8), %r8
    jne     95f
    cmp     %rcx, %r8
95:
    jae     98f
    mov     %rcx, (%rdi,\root,8)
    mov     %r8, (%rdi,%rax,8)
    mov     %rax, \root
    jmp     97b
98:
.endm

/* Build one heap on the validator indices. Resolve equal eligibility
 * epochs by index. The count pointer names the caller's list header. */
LOCAL_FUNCTION lantern_sort_by_eligibility
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    mov     %rsi, %r9
    shr     $1, %r9
1:  test    %r9, %r9
    jz      2f
    sub     $1, %r9
    mov     %r9, %r10
    jmp     3f
2:  cmp     $2, %rsi
    jb      9f
    sub     $1, %rsi
    mov     (%rdi), %rax
    mov     (%rdi,%rsi,8), %rcx
    mov     %rcx, (%rdi)
    mov     %rax, (%rdi,%rsi,8)
    xor     %r10d, %r10d
3:  ELIGIBILITY_SIFT    %r10, %rsi
    jmp     1b
9:  xor     %eax, %eax
    ret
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
    ADDRESS %rcx, upgrade_size_parts
    mov     (%rcx), %r8
    add     $8, %rcx
1:  mov     (%rcx), %rax
    test    %rax, %rax
    jz      5f
    add     %rdi, %rax
    mov     8(%rax), %r10
    mov     8(%rcx), %r11
    mov     %r10, %r9
    imul    %r11, %r9
    mov     16(%rcx), %rax
    add     %rsi, %rax
    mov     (%rax), %r10
    mov     40(%rcx), %r11
    cmp     %r10, %r11
    jb      9f
    mov     24(%rcx), %r11
    imul    %r11, %r10
    add     %r10, %r9
    jb      9f
    mov     32(%rcx), %rax
    cmp     %rax, %r9
    cmovb   %rax, %r9
    add     $7, %r9
    jb      9f
    shr     $3, %r9
    shl     $3, %r9
    add     %r9, %r8
    jb      9f
    add     $48, %rcx
    jmp     1b
5:  mov     8(%rcx), %rax
    test    %rax, %rax
    jz      8f
    add     %rdi, %rax
    mov     8(%rax), %r10
    mov     (%rax), %rsi
    add     %rdi, %rsi
    mov     16(%rcx), %rax
    test    %rax, %rax
    jz      6f
    add     %rdi, %rax
    mov     (%rax), %rax
    add     %rax, %rdi
    mov     24(%rcx), %r11
1:  test    %r10, %r10
    jz      8f
    cmpq    $-1, 104(%rsi)
    je      2f
    cmpb    $COMPOUNDING_WITHDRAWAL_PREFIX, 48(%rsi)
    jne     3f
    cmp     (%rdi), %r11
    jae     3f
2:  add     $192, %r8
    jb      9f
3:  add     $128, %rsi
    add     $8, %rdi
    sub     $1, %r10
    jmp     1b
6:  test    %r10, %r10
    jz      8f
    cmpb    $BUILDER_WITHDRAWAL_PREFIX, 48(%rsi)
    jne     7f
    add     $96, %r8
    jb      9f
7:  add     $192, %rsi
    sub     $1, %r10
    jmp     6b
8:  mov     %r8, (%rdx)
    RETURN_OK
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END upgrade_size
.endif

.if FORK == FORK_ALTAIR
/*
 * rbx state, rbp pre, r12 scratch, r13 the entry, r14 entries left, r15 committee,
 * S7 flags mask, S8 scratch size, S9 the size callees get. Locals: L flags (FLAGS_BYTES).
 */
SPEC_FUNCTION translate_participation
    ENTER 64
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    NEED_SCRATCH %r12, %rbx, 2, 9f
    mov     (%r12), %rax
    mov     %rax, S8(%rsp)
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    SCRATCH_LIST %r15, %r12, %rax, 0, %rcx  # the committee: the last list
    SCRATCH_GIVE %r12, S8(%rsp), 1, %rcx
    mov     (%r12), %rax
    mov     %rax, S9(%rsp)
    PART    %r13, %r14, %rbp, PRE_BeaconState_previous_epoch_attestations
1:  test    %r14, %r14                      # for attestation in pending_attestations
    jz      8f
    movq    $FLAGS_BYTES, L(%rsp)
    mov     %rbx, %rdi                      # participation_flag_indices = get_attestation_participation_flag_indices(state, data, inclusion_delay)
    lea     PRE_PendingAttestation_data(%r13), %rsi
    lea     PRE_PendingAttestation_inclusion_delay(%r13), %rdx
    lea     L(%rsp), %rcx
    call    lantern_get_attestation_participation_flag_indices
    test    %rax, %rax
    jnz     7f
    xor     %eax, %eax                      # the flags as one mask: add_flag of each
    mov     (L + LIST_COUNT)(%rsp), %rcx
    lea     (L + LIST_FIXED)(%rsp), %rdx
2:  test    %rcx, %rcx
    jz      3f
    mov     (%rdx), %r8
    add     $8, %rdx
    bts     %r8, %rax
    dec     %rcx
    jmp     2b
3:  mov     %rax, S7(%rsp)
    mov     S9(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi                      # committee = get_beacon_committee(state, data.slot, data.index)
    lea     (PRE_PendingAttestation_data + PRE_AttestationData_slot)(%r13), %rsi
    lea     (PRE_PendingAttestation_data + PRE_AttestationData_index)(%r13), %rdx
    mov     %r12, %r8
    mov     %r15, %r9
    xor     %rcx, %rcx
    call    lantern_get_beacon_committee
    test    %rax, %rax
    jnz     7f
    PART    %rsi, %rdx, %r13, PRE_PendingAttestation_aggregation_bits
    PART    %rdi, %r8, %rbx, BeaconState_previous_epoch_participation
    mov     LIST_COUNT(%r15), %r9
    lea     LIST_FIXED(%r15), %r10
    mov     S7(%rsp), %rax
    xor     %ecx, %ecx
4:  cmp     %r9, %rcx                       # each committee member whose aggregation bit is set
    jae     6f
    cmp     %rdx, %rcx
    jae     6f
    bt      %rcx, (%rsi)
    jnc     5f
    mov     (%r10,%rcx,8), %r11
    or      %al, (%rdi,%r11)
5:  inc     %rcx
    jmp     4b
6:  mov     (%r13), %rax                    # the next nested value
    add     %rax, %r13
    dec     %r14
    jmp     1b
8:  xor     %eax, %eax
7:  mov     S8(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 64
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 64
SPEC_END translate_participation
.endif

.if FORK >= FORK_FULU
/* rbx state, rbp scratch, r12 out, r13 scratch size, r14 i. Locals: L epoch. */
SPEC_FUNCTION initialize_proposer_lookahead
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    NEED_SCRATCH %rbp, %rbx, 2, 9f
    mov     (%rbp), %r13
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    xor     %r14d, %r14d
1:  cmp     $(MIN_SEED_LOOKAHEAD + 1), %r14 # for i in range(MIN_SEED_LOOKAHEAD + 1)
    jae     8f
    mov     %r13, (%rbp)
    mov     %rbx, %rdi                      # lookahead.extend(get_beacon_proposer_indices(state, current_epoch + i))
    lea     L(%rsp), %rsi
    mov     %rbp, %rdx
    imul    $(8 * SLOTS_PER_EPOCH), %r14, %rcx
    add     %r12, %rcx
    call    lantern_get_beacon_proposer_indices
    test    %rax, %rax
    jnz     7f
    addq    $1, L(%rsp)
    jc      6f
    inc     %r14
    jmp     1b
8:  xor     %eax, %eax
7:  mov     %r13, (%rbp)
    LEAVE 16
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    jmp     7b
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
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
    xor     %eax, %eax
    xor     %r8d, %r8d
1:  cmp     8(%rsi), %rax
    jae     2f
    cmpb    $BUILDER_WITHDRAWAL_PREFIX, PRE_PendingDeposit_withdrawal_credentials(%rdi)
    jne     3f
    add     $1, %r8
3:  add     $PRE_PendingDeposit__mem, %rdi
    add     $1, %rax
    jmp     1b
2:  mov     %r8, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_upgrade_builder_count

/* Fulu pre, borrowed scratch, fixed self-build bid, in core ABI order.
 * No execution requests exist at the upgrade. Both preset roots are
 * checked against ETHLIB in LanternReference.UpgradeBidRoot. */
.if ExecutionPayloadBid__fixed != 248 || ExecutionPayloadBid_execution_requests_root != 216
.error "recheck the empty Gloas bid layout"
.endif
LOCAL_FUNCTION lantern_upgrade_bid
    UNWIND_END_PROLOGUE
    mov     PRE_BeaconState_latest_execution_payload_header(%rdi), %rsi
    add     %rdi, %rsi
    movq    $ExecutionPayloadBid__fixed, (%rdx)
    .irp off, 0,8,16,24
    mov     (PRE_ExecutionPayloadHeader_parent_hash + \off)(%rsi), %rax
    mov     %rax, (ExecutionPayloadBid_parent_block_hash + \off)(%rdx)
    .endr
    .irp off, 0,8,16,24
    mov     (PRE_BeaconState_latest_block_header + PRE_BeaconBlockHeader_parent_root + \off)(%rdi), %rax
    mov     %rax, (ExecutionPayloadBid_parent_block_root + \off)(%rdx)
    .endr
    .irp off, 0,8,16,24
    mov     (PRE_ExecutionPayloadHeader_block_hash + \off)(%rsi), %rax
    mov     %rax, (ExecutionPayloadBid_block_hash + \off)(%rdx)
    .endr
    .irp off, 0,8,16,24
    mov     (PRE_ExecutionPayloadHeader_prev_randao + \off)(%rsi), %rax
    mov     %rax, (ExecutionPayloadBid_prev_randao + \off)(%rdx)
    .endr
    .irp off, 0,8,16
    movq    $0, (ExecutionPayloadBid_fee_recipient + \off)(%rdx)
    .endr
    mov     (PRE_ExecutionPayloadHeader_gas_limit)(%rsi), %rax
    mov     %rax, (ExecutionPayloadBid_gas_limit)(%rdx)
    movq    $-1, (ExecutionPayloadBid_builder_index)(%rdx)
    mov     (PRE_BeaconState_latest_block_header + PRE_BeaconBlockHeader_slot)(%rdi), %rax
    mov     %rax, (ExecutionPayloadBid_slot)(%rdx)
    movq    $0, (ExecutionPayloadBid_value)(%rdx)
    movq    $0, (ExecutionPayloadBid_execution_payment)(%rdx)
    movq    $ExecutionPayloadBid__fixed, (ExecutionPayloadBid_blob_kzg_commitments)(%rdx)
    movq    $0, (ExecutionPayloadBid_blob_kzg_commitments + 8)(%rdx)
    movabs  $0xd438e6c309ab687, %rax
    mov     %rax, (ExecutionPayloadBid_execution_requests_root + 0)(%rdx)
    movabs  $0xce275eacc4f75708, %rax
    mov     %rax, (ExecutionPayloadBid_execution_requests_root + 8)(%rdx)
    movabs  $0x5d2e3cd40811facf, %rax
    mov     %rax, (ExecutionPayloadBid_execution_requests_root + 16)(%rdx)
    movabs  $0x23a4a7fe568038f7, %rax
    mov     %rax, (ExecutionPayloadBid_execution_requests_root + 24)(%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_upgrade_bid

/* rbx state, rbp cache, r12 scratch, r13 the window entry, r14 slot, r15 slots left, S7 scratch size. Locals: L slot. */
SPEC_FUNCTION initialize_ptc_window
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    NEED_SCRATCH %r12, %rbx, 4, 9f
    mov     (%r12), %rax
    mov     %rax, S7(%rsp)
    mov     %r13, %rdi                      # empty_previous_epoch: SLOTS_PER_EPOCH committees of index 0
    MOVQ    %rsi, SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    ZERO_ALIGNED %rdi, %rsi, (L + 16)
    MOVQ    %rax, SLOTS_PER_EPOCH * PayloadTimelinessCommittee__mem
    add     %rax, %r13
    mov     BeaconState_slot(%rbx), %r14
    shr     $LOG2_SLOTS_PER_EPOCH, %r14
    shl     $LOG2_SLOTS_PER_EPOCH, %r14     # compute_start_slot_at_epoch(get_current_epoch(state))
    mov     $((MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH), %r15d
1:  mov     %r14, L(%rsp)                   # ptcs += [compute_ptc(state, start_slot + index) for index in range(SLOTS_PER_EPOCH)], each epoch
    mov     S7(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    mov     %rbp, %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    call    lantern_compute_ptc
    test    %rax, %rax
    jnz     7f
    MOVQ    %rax, PayloadTimelinessCommittee__mem
    add     %rax, %r13
    dec     %r15
    jz      8f
    add     $1, %r14                        # a start slot past 2^64 - 1
    jc      6f
    jmp     1b
8:  xor     %eax, %eax
7:  mov     S7(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 16
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    jmp     7b
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END initialize_ptc_window

/*
 * rbx state, rbp config, r12 scratch, r13 result, r14 the deposit, r15 deposits left, S7 the next kept
 * entry, S8 kept count, S9 scratch size. Locals: L valid, L+8 PAYLOAD_BUILDER_VERSION, L+16 kept count.
 */
.if PendingDeposit_pubkey != 0 || PendingDeposit_withdrawal_credentials != 48 || PendingDeposit_amount != 80
.error "recheck borrowed deposit fields"
.endif
SPEC_FUNCTION onboard_builders_from_pending_deposits
    ENTER 112
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    NEED_SCRATCH %r12, %rbx, 0, 9f
    movq    $0, (%r13)
    mov     (%r12), %rax
    mov     %rax, S9(%rsp)
    PART    %r14, %r15, %rbx, BeaconState_pending_deposits  # room for a new builder of each builder deposit, before any change
    xor     %r8d, %r8d
1:  test    %r15, %r15
    jz      2f
    cmpb    $BUILDER_WITHDRAWAL_PREFIX, PendingDeposit_withdrawal_credentials(%r14)
    jne     11f
    inc     %r8
11: add     $PendingDeposit__mem, %r14
    dec     %r15
    jmp     1b
2:  mov     BeaconState_builder_pending_withdrawals(%rbx), %rax
    sub     BeaconState_builders(%rbx), %rax
    xor     %edx, %edx
    mov     $Builder__mem, %ecx
    div     %rcx
    sub     (BeaconState_builders + 8)(%rbx), %rax
    cmp     %r8, %rax
    jb      9f
    PART    %r14, %r15, %rbx, BeaconState_pending_deposits
    mov     %r14, S7(%rsp)
    movq    $0, S8(%rsp)
3:  test    %r15, %r15                      # for deposit in state.pending_deposits
    jz      8f
    lea     PendingDeposit_withdrawal_credentials(%r14), %rdi
    lea     L(%rsp), %rsi
    call    lantern_is_builder_withdrawal_credential
    cmpq    $0, L(%rsp)
    je      5f                              # not a builder credential: pending_deposits.append(deposit)
    mov     %rbx, %rdi                      # deposit.pubkey in builder_pubkeys, of the builders now
    lea     PendingDeposit_pubkey(%r14), %rsi
    FIND_PUBKEY_INDEX lantern_builder_find, BeaconState_builders, Builder__mem, (L + 32)
    cmp     (BeaconState_builders + 8)(%rbx), %rax
    jb      4f
    mov     S9(%rsp), %rax
    mov     %rax, (%r12)
    mov     %r14, %rdi                      # is_valid_deposit_signature(pubkey, withdrawal_credentials, amount, signature)
    mov     %rbp, %rsi
    mov     %r12, %rdx
    lea     L(%rsp), %rcx
    call    lantern_is_valid_deposit_signature
    test    %rax, %rax
    jnz     7f
    cmpq    $0, L(%rsp)
    jne     35f
    mov     %rbx, %rdi                      # not valid: kept when deposit.pubkey in validator_pubkeys
    lea     PendingDeposit_pubkey(%r14), %rsi
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 32)
    cmp     $-1, %rax
    jne     5f
    mov     S8(%rsp), %rax                  # or is_pending_validator(pending_deposits, deposit.pubkey): the entries kept so far
    mov     %rax, (L + 16)(%rsp)
    mov     S9(%rsp), %rax
    mov     %rax, (%r12)
    PART    %rdi, %rax, %rbx, BeaconState_pending_deposits
    lea     (L + 16)(%rsp), %rsi
    lea     PendingDeposit_pubkey(%r14), %rdx
    mov     %rbp, %rcx
    mov     %r12, %r8
    lea     L(%rsp), %r9
    call    lantern_is_pending_validator
    test    %rax, %rax
    jnz     7f
    cmpq    $0, L(%rsp)
    jne     5f
    jmp     6f                              # else dropped
35: movq    $PAYLOAD_BUILDER_VERSION, (L + 8)(%rsp)
    /* Reuse the dead lookup workspace. No argument may alias the writable state. */
    mov     0(%r14), %rax
    mov     %rax, (L + 16)(%rsp)
    mov     8(%r14), %rax
    mov     %rax, (L + 24)(%rsp)
    mov     16(%r14), %rax
    mov     %rax, (L + 32)(%rsp)
    mov     24(%r14), %rax
    mov     %rax, (L + 40)(%rsp)
    mov     32(%r14), %rax
    mov     %rax, (L + 48)(%rsp)
    mov     40(%r14), %rax
    mov     %rax, (L + 56)(%rsp)
    mov     48(%r14), %rax
    mov     %rax, (L + 64)(%rsp)
    mov     56(%r14), %rax
    mov     %rax, (L + 72)(%rsp)
    mov     64(%r14), %rax
    mov     %rax, (L + 80)(%rsp)
    mov     72(%r14), %rax
    mov     %rax, (L + 88)(%rsp)
    mov     80(%r14), %rax
    mov     %rax, (L + 96)(%rsp)
    mov     PendingDeposit_slot(%r14), %rax
    mov     %rax, (L + 104)(%rsp)
    mov     %rbx, %rdi                      # add_builder_to_registry(state, pubkey, PAYLOAD_BUILDER_VERSION, withdrawal_credentials[12:], amount, slot)
    lea     (L + 16)(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    lea     (L + 76)(%rsp), %rcx
    lea     (L + 96)(%rsp), %r8
    lea     (L + 104)(%rsp), %r9
    call    lantern_add_builder_to_registry
    test    %rax, %rax
    jnz     7f
    jmp     6f
4:  imul    $Builder__mem, %rax, %rax       # state.builders[builder_index].balance += deposit.amount
    add     BeaconState_builders(%rbx), %rax
    add     %rbx, %rax
    mov     Builder_balance(%rax), %rcx
    add     PendingDeposit_amount(%r14), %rcx
    jc      96f
    mov     %rcx, Builder_balance(%rax)
    jmp     6f
5:  mov     S7(%rsp), %rdi                  # pending_deposits.append(deposit): in place, as entry S8
    cmp     %r14, %rdi
    je      55f
    mov     %r14, %rsi
    mov     $PendingDeposit__mem, %edx
    call    lantern_copy
55: addq    $PendingDeposit__mem, S7(%rsp)
    incq    S8(%rsp)
6:  add     $PendingDeposit__mem, %r14
    dec     %r15
    jmp     3b
8:  mov     S8(%rsp), %rax                  # state.pending_deposits = pending_deposits
    mov     %rax, (BeaconState_pending_deposits + 8)(%rbx)
    xor     %eax, %eax
7:  mov     S9(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 112
96: movq    $LANTERN_INVALID_OVERFLOW, (%r13)
    xor     %eax, %eax
    jmp     7b
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 112
SPEC_END onboard_builders_from_pending_deposits
.endif

/*
 * The upgrade of the fork, under its spec name.
 * rbx pre, rbp room, r12 config, r13 scratch, r14 out, r15 cursor, S7 validator count,
 * S8 electra: pending deposits, gloas: builder deposits, S9 scratch size, S10 electra: the pre_activation list.
 * Locals: L size, L+8 epoch, L+16 a number, L+24 index, L+32 PendingDeposit (PendingDeposit__mem).
 */
.macro UPGRADE_FUNCTION name, version
SPEC_FUNCTION \name
    ENTER (240 + 16)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     (%r13), %rax
    mov     %rax, S9(%rsp)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    lea     L(%rsp), %rdx
    call    lantern_upgrade_size
    test    %rax, %rax
    jnz     7f
    mov     L(%rsp), %rax
    cmp     %rax, (%r14)
    jb      9f
.if FORK == FORK_ALTAIR
    NEED_SCRATCH_B %r13, %rbx, 2, SYNC_COMMITTEE_SCRATCH, 9f
.elseif FORK == FORK_ELECTRA || FORK == FORK_FULU
    NEED_SCRATCH %r13, %rbx, 2, 9f
.elseif FORK == FORK_GLOAS
    NEED_SCRATCH %r13, %rbx, 4, 9f
.endif
    mov     (PRE_BeaconState_validators + 8)(%rbx), %rax
    mov     %rax, S7(%rsp)
.if FORK == FORK_ELECTRA
    lea     PRE_BeaconState_validators(%rbx), %rsi
    mov     (%rsi), %rdi
    add     %rbx, %rdi
    mov     PRE_BeaconState_balances(%rbx), %rdx
    add     %rbx, %rdx
    lea     S8(%rsp), %rcx
    call    lantern_upgrade_deposit_count
.elseif FORK == FORK_GLOAS
    lea     PRE_BeaconState_pending_deposits(%rbx), %rsi
    mov     (%rsi), %rdi
    add     %rbx, %rdi
    lea     S8(%rsp), %rdx
    call    lantern_upgrade_builder_count
.endif
    lea     8(%r14), %rdi                   # the fixed part, after out's own size: zero, then the shared fields
    MOVQ    %rsi, BeaconState__fixed - 8
    ZERO_ALIGNED %rdi, %rsi, (L + 240)
    UP_FIXED UP_COPY_FIELD
    mov     (PRE_BeaconState_fork + PRE_Fork_current_version)(%rbx), %eax  # fork = Fork(pre.fork.current_version, the fork's version, epoch)
    mov     %eax, (BeaconState_fork + Fork_previous_version)(%r14)
    mov     \version(%r12), %eax
    mov     %eax, (BeaconState_fork + Fork_current_version)(%r14)
    mov     PRE_BeaconState_slot(%rbx), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (BeaconState_fork + Fork_epoch)(%r14)
    mov     %rax, (L + 8)(%rsp)
    MOVQ    %r15, BeaconState__fixed        # the parts, in field order
    UP_PARTS UP_WRITE_PART
.if FORK == FORK_ALTAIR
    mov     S9(%rsp), %rax
    mov     %rax, (%r13)
    mov     %r14, %rdi                      # translate_participation(post, pre.previous_epoch_attestations)
    mov     %rbx, %rsi
    mov     %r13, %rdx
    call    lantern_translate_participation
    test    %rax, %rax
    jnz     7f
    mov     S9(%rsp), %rax
    mov     %rax, (%r13)
    mov     %r14, %rdi                      # post.current_sync_committee = get_next_sync_committee(post)
    mov     %r13, %rsi
    lea     BeaconState_current_sync_committee(%r14), %rdx
    call    lantern_get_next_sync_committee
    test    %rax, %rax
    jnz     7f
    mov     S9(%rsp), %rax
    mov     %rax, (%r13)
    mov     %r14, %rdi                      # post.next_sync_committee = get_next_sync_committee(post)
    mov     %r13, %rsi
    lea     BeaconState_next_sync_committee(%r14), %rdx
    call    lantern_get_next_sync_committee
    test    %rax, %rax
    jnz     7f
.elseif FORK == FORK_ELECTRA
    lea     (L + 8)(%rsp), %rdi             # earliest_exit_epoch = compute_activation_exit_epoch(epoch)
    lea     (L + 16)(%rsp), %rsi
    call    lantern_compute_activation_exit_epoch
    test    %rax, %rax
    jnz     7f
    mov     (L + 16)(%rsp), %rax
    mov     %rax, BeaconState_earliest_consolidation_epoch(%r14)
    PART    %rsi, %rcx, %r14, BeaconState_validators
1:  test    %rcx, %rcx                      # max with each exit_epoch other than FAR_FUTURE_EPOCH
    jz      2f
    mov     Validator_exit_epoch(%rsi), %rdx
    add     $Validator__mem, %rsi
    dec     %rcx
    cmp     $-1, %rdx
    je      1b
    cmp     %rax, %rdx
    cmova   %rdx, %rax
    jmp     1b
2:  add     $1, %rax                        # earliest_exit_epoch += 1
    jc      6f
    mov     %rax, BeaconState_earliest_exit_epoch(%r14)
    movq    $-1, BeaconState_deposit_requests_start_index(%r14)   # UNSET_DEPOSIT_REQUESTS_START_INDEX
    mov     S9(%rsp), %rax
    mov     %rax, (%r13)
    mov     %r14, %rdi                      # exit_balance_to_consume = get_activation_exit_churn_limit(post)
    mov     %r12, %rsi
    mov     %r13, %rdx
    lea     (L + 16)(%rsp), %rcx
    call    lantern_get_activation_exit_churn_limit
    test    %rax, %rax
    jnz     7f
    mov     (L + 16)(%rsp), %rax
    mov     %rax, BeaconState_exit_balance_to_consume(%r14)
    mov     S9(%rsp), %rax
    mov     %rax, (%r13)
    mov     %r14, %rdi                      # consolidation_balance_to_consume = get_consolidation_churn_limit(post)
    mov     %r12, %rsi
    mov     %r13, %rdx
    lea     (L + 16)(%rsp), %rcx
    call    lantern_get_consolidation_churn_limit
    test    %rax, %rax
    jnz     7f
    mov     (L + 16)(%rsp), %rax
    mov     %rax, BeaconState_consolidation_balance_to_consume(%r14)
    mov     S7(%rsp), %rcx
    SCRATCH_LIST %rax, %r13, S9(%rsp), 0, %rcx   # pre_activation: the last list of scratch
    mov     %rax, S10(%rsp)
    PART    %rsi, %rcx, %r14, BeaconState_validators
    lea     LIST_FIXED(%rax), %rdi
    xor     %edx, %edx
3:  cmp     %rcx, %rdx                      # the validators with activation_epoch FAR_FUTURE_EPOCH, in index order
    jae     4f
    cmpq    $-1, Validator_activation_epoch(%rsi)
    jne     35f
    mov     %rdx, (%rdi)
    add     $8, %rdi
35: add     $Validator__mem, %rsi
    inc     %rdx
    jmp     3b
4:  mov     S10(%rsp), %rax
    lea     LIST_FIXED(%rax), %rsi
    sub     %rsi, %rdi
    shr     $3, %rdi
    mov     %rdi, LIST_COUNT(%rax)
    lea     LIST_COUNT(%rax), %rsi                      # sorted by (activation_eligibility_epoch, index)
    lea     LIST_FIXED(%rax), %rdi
    PART    %rdx, %r8, %r14, BeaconState_validators
    call    lantern_sort_by_eligibility
    lea     (L + 32 + PendingDeposit_signature)(%rsp), %rdi    # signature: G2_POINT_AT_INFINITY; slot: GENESIS_SLOT
    mov     $96, %esi
    ZERO_ALIGNED %rdi, %rsi, (L + 240)
    movb    $0xc0, (L + 32 + PendingDeposit_signature)(%rsp)
    movq    $0, (L + 32 + PendingDeposit_slot)(%rsp)
    mov     S10(%rsp), %rax
    mov     LIST_COUNT(%rax), %rcx
    lea     LIST_FIXED(%rax,%rcx,8), %rcx
    mov     %rcx, (L + 16)(%rsp)            # the end of the list
    lea     LIST_FIXED(%rax), %r15
5:  cmp     (L + 16)(%rsp), %r15
    jae     55f
    mov     (%r15), %rax                    # for index in pre_activation
    add     $8, %r15
    PART    %rsi, %rcx, %r14, BeaconState_balances
    mov     (%rsi,%rax,8), %rdx
    movq    $0, (%rsi,%rax,8)               # post.balances[index] = 0
    mov     %rdx, (L + 32 + PendingDeposit_amount)(%rsp)
    PART    %rsi, %rcx, %r14, BeaconState_validators
    shl     $7, %rax
    add     %rax, %rsi
    movq    $0, Validator_effective_balance(%rsi)
    movq    $-1, Validator_activation_eligibility_epoch(%rsi)
    lea     (L + 32)(%rsp), %rdi            # PendingDeposit(validator.pubkey, validator.withdrawal_credentials, balance, ...)
    mov     $PendingDeposit_amount, %edx
    call    lantern_copy
    mov     %r14, %rdi
    lea     (L + 32)(%rsp), %rsi
    call    lantern_append_pending_deposit
    test    %rax, %rax
    jnz     7f
    jmp     5b
55: xor     %r15d, %r15d
56: cmp     S7(%rsp), %r15                  # queue_excess_active_balance for each compounding validator
    jae     8f
    PART    %rsi, %rcx, %r14, BeaconState_validators
    mov     %r15, %rax
    shl     $7, %rax
    cmpb    $COMPOUNDING_WITHDRAWAL_PREFIX, Validator_withdrawal_credentials(%rsi,%rax)
    jne     57f
    mov     %r15, (L + 24)(%rsp)
    mov     %r14, %rdi
    lea     (L + 24)(%rsp), %rsi
    call    lantern_queue_excess_active_balance
    test    %rax, %rax
    jnz     7f
57: inc     %r15
    jmp     56b
.elseif FORK == FORK_FULU
    mov     S9(%rsp), %rax
    mov     %rax, (%r13)
    mov     %r14, %rdi                      # post.proposer_lookahead = initialize_proposer_lookahead(post)
    mov     %r13, %rsi
    lea     BeaconState_proposer_lookahead(%r14), %rdx
    call    lantern_initialize_proposer_lookahead
    test    %rax, %rax
    jnz     7f
.elseif FORK == FORK_GLOAS
    PART    %rsi, %rcx, %rbx, PRE_BeaconState_latest_execution_payload_header   # latest_block_hash = pre.latest_execution_payload_header.block_hash
    lea     PRE_ExecutionPayloadHeader_block_hash(%rsi), %rsi
    lea     BeaconState_latest_block_hash(%r14), %rdi
    COPY32  %rdi, %rsi
    lea     BeaconState_execution_payload_availability(%r14), %rdi  # execution_payload_availability: every bit 1
    MOVQ    %rcx, SLOTS_PER_HISTORICAL_ROOT / 64
1:  movq    $-1, (%rdi)
    add     $8, %rdi
    dec     %rcx
    jnz     1b
    mov     BeaconState_slot(%r14), %rax    # execution_payload_availability[post.slot % SLOTS_PER_HISTORICAL_ROOT] = False
    and     $(SLOTS_PER_HISTORICAL_ROOT - 1), %eax
    btr     %rax, BeaconState_execution_payload_availability(%r14)
    mov     S9(%rsp), %rax
    mov     %rax, (%r13)
    mov     %r14, %rdi                      # post.ptc_window = initialize_ptc_window(post)
    mov     CONFIG_COMMITTEE_CACHE(%r12), %rsi
    mov     %r13, %rdx
    lea     BeaconState_ptc_window(%r14), %rcx
    call    lantern_initialize_ptc_window
    test    %rax, %rax
    jnz     7f
    mov     S9(%rsp), %rax
    mov     %rax, (%r13)
    mov     %r14, %rdi                      # onboard_builders_from_pending_deposits(post)
    mov     %r12, %rsi
    mov     %r13, %rdx
    lea     (L + 16)(%rsp), %rcx
    call    lantern_onboard_builders_from_pending_deposits
    test    %rax, %rax
    jnz     7f
    mov     (L + 16)(%rsp), %rax            # an invalid code: the upgrade's status
    test    %rax, %rax
    jnz     7f
.endif
8:  xor     %eax, %eax
7:  mov     S9(%rsp), %rcx
    mov     %rcx, (%r13)
    LEAVE (240 + 16)
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    jmp     7b
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE (240 + 16)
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
