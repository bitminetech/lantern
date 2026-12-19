/*
 * Beacon state buffers, x86-64. Requirements: docs/reference/state.md.
 */

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/* Room of an ExecutionPayloadHeader value with the longest extra_data. */
.set HEADER_ROOM, (ExecutionPayloadHeader__fixed + MAX_EXTRA_DATA_BYTES + 7) / 8 * 8
.endif
.if FORK >= FORK_GLOAS
/* Room of an ExecutionPayloadBid value with MAX_BLOB_COMMITMENTS_PER_BLOCK commitments. */
.set BID_ROOM, (ExecutionPayloadBid__fixed + Bytes48__mem * MAX_BLOB_COMMITMENTS_PER_BLOCK + 7) / 8 * 8
.endif
.if FORK == FORK_PHASE0
/* Room of a PendingAttestation value with the longest aggregation_bits. */
.set PENDING_ATTESTATION_ROOM, (PendingAttestation__fixed + (MAX_VALIDATORS_PER_COMMITTEE + 7) / 8 + 7) / 8 * 8
.endif

/* The stride of a list of nested values, which each start with their size. */
.set STATE_NESTED, -1

/*
 * The parts of a BeaconState of this fork, in field order: PartRef offset, entry stride
 * (0: one nested value; STATE_NESTED: a list of nested values), StateRoom offset or -1 (for
 * one nested value: its least room in bytes), and the least entries a list part has room for.
 */
.macro STATE_PARTS m
    \m BeaconState_historical_roots, Bytes32__mem, 48
    \m BeaconState_eth1_data_votes, Eth1Data__mem, 8
    \m BeaconState_validators, Validator__mem, 0
    \m BeaconState_balances, 8, 0
.if FORK == FORK_PHASE0
    \m BeaconState_previous_epoch_attestations, STATE_NESTED, 56
    \m BeaconState_current_epoch_attestations, STATE_NESTED, 56
.else
    \m BeaconState_previous_epoch_participation, 1, 0
    \m BeaconState_current_epoch_participation, 1, 0
    \m BeaconState_inactivity_scores, 8, 0
.endif
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
    \m BeaconState_latest_execution_payload_header, 0, HEADER_ROOM
.endif
.if FORK >= FORK_CAPELLA
    \m BeaconState_historical_summaries, HistoricalSummary__mem, 16
.endif
.if FORK >= FORK_ELECTRA
    \m BeaconState_pending_deposits, PendingDeposit__mem, 24
    \m BeaconState_pending_partial_withdrawals, PendingPartialWithdrawal__mem, 32
    \m BeaconState_pending_consolidations, PendingConsolidation__mem, 40
.endif
.if FORK >= FORK_GLOAS
    \m BeaconState_builders, Builder__mem, 64
    \m BeaconState_builder_pending_withdrawals, BuilderPendingWithdrawal__mem, 72
    \m BeaconState_latest_execution_payload_bid, 0, BID_ROOM
    \m BeaconState_payload_expected_withdrawals, Withdrawal__mem, -1, MAX_WITHDRAWALS_PER_PAYLOAD
.endif
.endm

/* Checked layout shared by sizing and copying.
 * The first word is the fixed size. Each row holds PartRef offset, element
 * stride (zero for nested values), room offset, room stride, minimum bytes
 * and the largest room count that can be multiplied without overflow.
 * A zero PartRef offset terminates the plan. */
.macro SIZE_LIMIT width
    .if (\width) <= 1
    .quad -1
    .else
    .quad 0x7fffffffffffffff / ((\width) / 2)
    .endif
.endm
.macro SIZE_PART ref, stride, room, least=0
    .if (\stride) == STATE_NESTED
    .quad \ref, 0, \room, PENDING_ATTESTATION_ROOM, 0
    SIZE_LIMIT PENDING_ATTESTATION_ROOM
    .elseif (\stride) == 0
    .quad \ref, 0, 0, 0, \room, -1
    .elseif (\room) < 0
    .quad \ref, \stride, 0, 0, (\least) * (\stride), -1
    .else
    .quad \ref, \stride, \room, \stride, (\least) * (\stride)
    SIZE_LIMIT \stride
    .endif
.endm
    RODATA
    .p2align 3
state_copy_parts:
    .quad BeaconState__fixed
    STATE_PARTS SIZE_PART
    .quad 0
    .text

SPEC_LEAF beacon_state_copy_size
    ADDRESS %rcx, state_copy_parts
    mov     (%rcx), %r8
    add     $8, %rcx
1:  mov     (%rcx), %rax
    test    %rax, %rax
    jz      8f
    add     %rdi, %rax
    mov     8(%rax), %r10
    mov     8(%rcx), %r11
    test    %r11, %r11
    jz      2f
    mov     %r10, %r9
    imul    %r11, %r9
    jmp     4f
2:  mov     (%rax), %rax
    add     %rdi, %rax
    xor     %r9d, %r9d
3:  test    %r10, %r10
    jz      4f
    mov     (%rax), %r11
    add     %r11, %r9
    add     %r11, %rax
    sub     $1, %r10
    jmp     3b
4:  mov     16(%rcx), %rax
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
8:  mov     %r8, (%rdx)
    RETURN_OK
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END beacon_state_copy_size

/* Visit the checked plan once. Relocate only complete parts that fit.
 * Continue the size calculation on shortage so overflow has priority.
 * The size word is never overwritten. Discard incomplete output on error. */
SPEC_LEAF beacon_state_copy
    ADDRESS %rcx, state_copy_parts
    mov     (%rcx), %r8
    add     $8, %rcx
    cmp     %r8, (%rdx)
    jb      1f
    mov     %rdi, %r10
    mov     %rsi, %r11
    mov     %rcx, %rax
    mov     %rdi, %rsi
    add     $8, %rsi
    mov     %rdx, %rdi
    add     $8, %rdi
    mov     %r8, %rcx
    sub     $8, %rcx
    rep movsb
    mov     %rax, %rcx
    mov     %r11, %rsi
    mov     %r10, %rdi
1:  mov     (%rcx), %rax
    test    %rax, %rax
    jz      8f
    add     %rdi, %rax
    mov     8(%rax), %r10
    mov     8(%rcx), %r11
    test    %r11, %r11
    jz      2f
    mov     %r10, %r9
    imul    %r11, %r9
    jmp     4f
2:  mov     (%rax), %rax
    add     %rdi, %rax
    xor     %r9d, %r9d
3:  test    %r10, %r10
    jz      4f
    mov     (%rax), %r11
    add     %r11, %r9
    add     %r11, %rax
    sub     $1, %r10
    jmp     3b
4:  mov     (%rdx), %rax
    sub     %r8, %rax
    jb      6f
    cmp     %r9, %rax
    jb      6f
    mov     (%rcx), %rax
    mov     %r8, (%rdx,%rax)
    test    %r9, %r9
    jz      6f
    mov     %rdi, %r10
    mov     %rsi, %r11
    mov     (%rdi,%rax), %rsi
    add     %r10, %rsi
    mov     %rdx, %rdi
    add     %r8, %rdi
    mov     %rcx, %rax
    mov     %r9, %rcx
    rep movsb
    mov     %rax, %rcx
    mov     %r11, %rsi
    mov     %r10, %rdi
6:  mov     16(%rcx), %rax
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
8:  cmp     %r8, (%rdx)
    jb      7f
    RETURN_OK
7:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END beacon_state_copy
