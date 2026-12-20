/*
 * The block steps, the block, slots and the state transition, x86-64.
 * Requirements: docs/reference/block-processing.md and docs/reference/state-transition.md.
 */

/* ---------------------------------------------------------------- RANDAO and eth1 data */

/*
 * rbx state, rbp body, r12 config, r13 scratch, r14 result, r15 proposer.
 * Locals: L epoch, L+8 proposer index, L+16 domain type, L+24 domain (32),
 * L+56 signing root as a ByteList (56), L+112 sha256(reveal), L+144 mix.
 */
SPEC_LEAF process_randao
    xor     %r9d, %r9d
    jmp     lantern_randao_step
SPEC_END process_randao

/*
 * (state, body, config, scratch, result, skip r9): process_randao; with skip 1, no check of the
 * reveal's signature (block production with skip_randao_verification, block-processing.md).
 * rbx state, rbp body, r12 config, r13 scratch, r14 result, r15 the proposer; S7 skip.
 */
LOCAL_FUNCTION lantern_randao_step
    ENTER 176
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, S7(%rsp)
.if FORK >= FORK_FULU
    NEED_SCRATCH %r13, %rbx, 0, 9f
.else
    NEED_SCRATCH %r13, %rbx, 2, 9f              # get_beacon_proposer_index takes S(2)
.endif
    movq    $0, (%r14)
    mov     (%r13), %r15
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     %rbx, %rdi
.if FORK >= FORK_FULU
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_beacon_proposer_index
.else
    mov     %r13, %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_get_beacon_proposer_index
    mov     %r15, (%r13)
    test    %rax, %rax
    jz      1f
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      7f
    jmp     6f
1:
.endif
    mov     (L + 8)(%rsp), %rcx
    mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    cmp     (BeaconState_validators + 8)(%rbx), %rcx
    jae     6f
    VALIDATOR %r15, %rbx, %rcx
    movl    $DOMAIN_RANDAO, (L + 16)(%rsp)  # signing_root = compute_signing_root(epoch, get_domain(state, DOMAIN_RANDAO))
    mov     %rbx, %rdi
    lea     (L + 16)(%rsp), %rsi
    lea     L(%rsp), %rdx
    mov     %r13, %rcx
    lea     (L + 24)(%rsp), %r8
    call    lantern_get_domain
    test    %rax, %rax
    jnz     7f
    ADDRESS %rdi, lantern_type_Uint64
    lea     L(%rsp), %rsi
    lea     (L + 24)(%rsp), %rdx
    mov     %r13, %rcx
    lea     (L + 80)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     7f
    cmpq    $0, S7(%rsp)                    # skip: no check of the reveal's signature
    jne     3f
    lea     Validator_pubkey(%r15), %rdi    # assert bls.Verify(proposer.pubkey, signing_root, body.randao_reveal)
    lea     BeaconBlockBody_randao_reveal(%rbp), %rsi
    lea     (L + 56)(%rsp), %rdx
    mov     %r13, %rcx
    call    lantern_verify_root_signature
    test    %rax, %rax
    jnz     7f
    mov     $LANTERN_INVALID_RANDAO_REVEAL, %eax
    test    %rdx, %rdx
    jz      6f
3:  lea     BeaconBlockBody_randao_reveal(%rbp), %rdi   # mix = xor(get_randao_mix(state, epoch), sha256(randao_reveal))
    ADDRESS %rsi, .Lsha256_length_96
    lea     (L + 112)(%rsp), %rdx
    call    lantern_sha256_short
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     (L + 144)(%rsp), %rdx
    call    lantern_get_randao_mix
    mov     L(%rsp), %rax
    and     $(EPOCHS_PER_HISTORICAL_VECTOR - 1), %eax
    shl     $5, %rax
    lea     BeaconState_randao_mixes(%rbx,%rax), %rdx
    lea     (L + 144)(%rsp), %rdi
    lea     (L + 112)(%rsp), %rsi
    call    lantern_xor
    xor     %eax, %eax
7:  LEAVE 176
6:  mov     %rax, (%r14)
    xor     %eax, %eax
    LEAVE 176
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 176
END_FUNCTION lantern_randao_step

/* Count prior votes before appending. The new vote supplies the first
 * match. Reject a full voting period even if the allocation is larger. */
.set EV_PERIOD, EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH
.if (EV_PERIOD != 32) && (EV_PERIOD != 2048)
.error "unexpected Eth1 voting period"
.endif
.if (BeaconState_validators != BeaconState_eth1_data_votes + 24) || (BeaconState_eth1_data + 72 != BeaconState_eth1_data_votes) || (BeaconBlockBody_eth1_data != 104)
.error "unexpected Eth1 vote layout"
.endif
SPEC_LEAF process_eth1_data
    cmpq    $LANTERN_SCRATCH_FIXED, (%rcx)
    jb      9f
    mov     BeaconState_eth1_data_votes(%rdi), %rax
    mov     (BeaconState_eth1_data_votes+8)(%rdi), %r10
    mov     BeaconState_validators(%rdi), %rdx
    mov     $EV_PERIOD, %r11d
    cmp     %r11, %r10
    jae     9f
    sub     %rax, %rdx
    imul    $Eth1Data__mem, %r10, %r11
    sub     %r11, %rdx
    cmp     $Eth1Data__mem, %rdx
    jae     1f
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
1:  add     %rdi, %rax
    mov     $1, %r9d
    mov     %r10, %rcx
    test    %rcx, %rcx
    jz      4f
2:
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64
    mov     \k(%rax), %rdx
    cmp     (BeaconBlockBody_eth1_data+\k)(%rsi), %rdx
    jne     3f
    .endr
    add     $1, %r9
3:  add     $Eth1Data__mem, %rax
    sub     $1, %rcx
    jnz     2b
4:  add     $1, %r10
    mov     %r10, (BeaconState_eth1_data_votes+8)(%rdi)
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64
    mov     (BeaconBlockBody_eth1_data+\k)(%rsi), %rdx
    mov     %rdx, \k(%rax)
    .endr
    mov     $(EV_PERIOD / 2), %r11d
    cmp     %r11, %r9
    jbe     5f
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64
    mov     (BeaconBlockBody_eth1_data+\k)(%rsi), %rdx
    mov     %rdx, (BeaconState_eth1_data+\k)(%rdi)
    .endr
5:  xor     %eax, %eax
    mov     %rax, (%r8)
    ret
SPEC_END process_eth1_data

.if Eth1Data__mem != 72
.error "lantern_process_eth1_data compares Eth1Data 8 bytes at a time"
.endif

/* ---------------------------------------------------------------- Operations */

/*
 * Call fn(state, entry, config, scratch, result) for each entry of a list of fixed size entries
 * of value (a register). rbx, r12, r13, r14 hold the arguments, r15 the scratch size; S7 the entry, S8 entries left.
 */
.macro FOR_FIXED value, ref, stride, fn
    PART    %rax, %rcx, \value, \ref
    mov     %rax, S7(%rsp)
    mov     %rcx, S8(%rsp)
91: cmpq    $0, S8(%rsp)
    je      92f
    mov     %r15, (%r13)
    mov     %rbx, %rdi
    mov     S7(%rsp), %rsi
    /* The packed request stride is 116. Pass an eight-byte aligned copy. */
    .ifc \fn,lantern_process_consolidation_request
    .irp k,0,8,16,24,32,40,48,56,64,72,80,88,96,104
    mov     \k(%rsi), %rax
    mov     %rax, (L+\k)(%rsp)
    .endr
    mov     112(%rsi), %eax
    mov     %eax, (L+112)(%rsp)
    lea     L(%rsp), %rsi
    .endif
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    \fn
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r14)
    jne     8f
    addq    $(\stride), S7(%rsp)
    decq    S8(%rsp)
    jmp     91b
92:
.endm

/* The same for a list of nested values: each starts with its size. */
.macro FOR_VARIABLE value, ref, fn, memo=0
    PART    %rax, %rcx, \value, \ref
    mov     %rax, S7(%rsp)
    mov     %rcx, S8(%rsp)
91: cmpq    $0, S8(%rsp)
    je      92f
    mov     %r15, (%r13)
    mov     %rbx, %rdi
    mov     S7(%rsp), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
.if \memo
    lea     L(%rsp), %r9                    # the block's base reward factor
.endif
    call    \fn
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r14)
    jne     8f
    mov     S7(%rsp), %rax
    add     (%rax), %rax
    mov     %rax, S7(%rsp)
    decq    S8(%rsp)
    jmp     91b
92:
.endm

.if FORK >= FORK_GLOAS
/* Branch to 6f with rcx = LANTERN_INVALID_OPERATIONS when list ref of body rbp has more than max entries. Uses rax, rcx. */
.macro MAX_OPS ref, max
    mov     $LANTERN_INVALID_OPERATIONS, %ecx
    MOVQ    %rax, \max
    cmp     %rax, ((\ref) + 8)(%rbp)
    ja      6f
.endm

/*
 * (state, body, parent_slot, config, scratch, result). rbx state, rbp body, r12 config, r13 scratch,
 * r14 result, r15 scratch size, S7 entry, S8 left. Locals: L the attestations' base reward factor,
 * L+8 the parent_slot pointer: lantern_attestation_memo reads it at 8(%r9).
 */
SPEC_FUNCTION process_operations
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, (L + 8)(%rsp)
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    mov     (%r13), %r15
    movq    $0, (%r14)
    movq    $0, L(%rsp)                     # the attestations' base reward factor: not found yet
    mov     $LANTERN_INVALID_DEPOSITS, %ecx
    cmpq    $0, (BeaconBlockBody_deposits + 8)(%rbp)    # assert len(body.deposits) == 0
    jne     6f
    MAX_OPS BeaconBlockBody_proposer_slashings, MAX_PROPOSER_SLASHINGS
    MAX_OPS BeaconBlockBody_attester_slashings, MAX_ATTESTER_SLASHINGS_ELECTRA
    MAX_OPS BeaconBlockBody_attestations, MAX_ATTESTATIONS_ELECTRA
    MAX_OPS BeaconBlockBody_voluntary_exits, MAX_VOLUNTARY_EXITS
    MAX_OPS BeaconBlockBody_bls_to_execution_changes, MAX_BLS_TO_EXECUTION_CHANGES
    MAX_OPS BeaconBlockBody_payload_attestations, MAX_PAYLOAD_ATTESTATIONS
    FOR_FIXED %rbp, BeaconBlockBody_proposer_slashings, ProposerSlashing__mem, lantern_process_proposer_slashing
    FOR_VARIABLE %rbp, BeaconBlockBody_attester_slashings, lantern_process_attester_slashing
    FOR_VARIABLE %rbp, BeaconBlockBody_attestations, lantern_attestation_memo, 1
    FOR_FIXED %rbp, BeaconBlockBody_voluntary_exits, SignedVoluntaryExit__mem, lantern_process_voluntary_exit
    FOR_FIXED %rbp, BeaconBlockBody_bls_to_execution_changes, SignedBLSToExecutionChange__mem, lantern_process_bls_to_execution_change
    FOR_FIXED %rbp, BeaconBlockBody_payload_attestations, PayloadAttestation__mem, lantern_process_payload_attestation
8:  xor     %eax, %eax
7:  LEAVE 16
6:  mov     %rcx, (%r14)
    jmp     8b
SPEC_END process_operations

/* ---------------------------------------------------------------- The parent's execution payload */


.if PendingDeposit__mem != 192
.error "unexpected PendingDeposit stride"
.endif
.if PendingPartialWithdrawal__mem != 24
.error "unexpected PendingPartialWithdrawal stride"
.endif
.if PendingConsolidation__mem != 16
.error "unexpected PendingConsolidation stride"
.endif
.if Builder__mem != 96
.error "unexpected Builder stride"
.endif
.if BuilderPendingWithdrawal__mem != 40
.error "unexpected BuilderPendingWithdrawal stride"
.endif

/* Copy five consecutive state PartRefs, their final bound and four request counts. */
.macro PARENT_CAPACITY base
    mov     (BeaconState_pending_deposits)(%rdi), %rax
    mov     %rax, (\base + 0)(%rsp)
    mov     (BeaconState_pending_deposits + 8)(%rdi), %rax
    mov     %rax, (\base + 8)(%rsp)
    mov     (BeaconState_pending_partial_withdrawals)(%rdi), %rax
    mov     %rax, (\base + 16)(%rsp)
    mov     (BeaconState_pending_partial_withdrawals + 8)(%rdi), %rax
    mov     %rax, (\base + 24)(%rsp)
    mov     (BeaconState_pending_consolidations)(%rdi), %rax
    mov     %rax, (\base + 32)(%rsp)
    mov     (BeaconState_pending_consolidations + 8)(%rdi), %rax
    mov     %rax, (\base + 40)(%rsp)
    mov     (BeaconState_builders)(%rdi), %rax
    mov     %rax, (\base + 48)(%rsp)
    mov     (BeaconState_builders + 8)(%rdi), %rax
    mov     %rax, (\base + 56)(%rsp)
    mov     (BeaconState_builder_pending_withdrawals)(%rdi), %rax
    mov     %rax, (\base + 64)(%rsp)
    mov     (BeaconState_builder_pending_withdrawals + 8)(%rdi), %rax
    mov     %rax, (\base + 72)(%rsp)
    mov     (BeaconState_latest_execution_payload_bid)(%rdi), %rax
    mov     %rax, (\base + 80)(%rsp)
    mov     (ExecutionRequests_deposits + 8)(%rsi), %rax
    mov     %rax, (\base + 88)(%rsp)
    mov     (ExecutionRequests_withdrawals + 8)(%rsi), %rax
    mov     %rax, (\base + 96)(%rsp)
    mov     (ExecutionRequests_consolidations + 8)(%rsi), %rax
    mov     %rax, (\base + 104)(%rsp)
    mov     (ExecutionRequests_builder_deposits + 8)(%rsi), %rax
    mov     %rax, (\base + 112)(%rsp)
    lea     (\base)(%rsp), %rdi
    call    lantern_parent_room
.endm

/*
 * (state, requests, config, scratch, result). rbx state, rbp requests, r12 config, r13 scratch,
 * r14 result, r15 scratch size, S7 entry, S8 left, S9 the parent bid, S10 parent_slot.
 * Locals: L payment index, L+16 the BuilderPendingWithdrawal.
 */
SPEC_FUNCTION apply_parent_execution_payload
    ENTER 192
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     (%r13), %r15
    movq    $0, (%r14)
    PART    %rax, %rcx, %rbx, BeaconState_latest_execution_payload_bid  # parent_bid
    mov     %rax, S9(%rsp)
    mov     (BeaconState_latest_block_header + BeaconBlockHeader_slot)(%rbx), %rax  # parent_slot
    mov     %rax, S10(%rsp)
    mov     $LANTERN_INVALID_PARENT_REQUESTS, %ecx
    cmpq    $MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD, (ExecutionRequests_withdrawals + 8)(%rbp)
    ja      6f
    cmpq    $MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD, (ExecutionRequests_consolidations + 8)(%rbp)
    ja      6f
    cmpq    $MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD, (ExecutionRequests_builder_deposits + 8)(%rbp)
    ja      6f
    cmpq    $MAX_BUILDER_EXIT_REQUESTS_PER_PAYLOAD, (ExecutionRequests_builder_exits + 8)(%rbp)
    ja      6f
    NEED_SCRATCH %r13, %rbx, 1, 9f          # the scratch and the room of the steps, before any change
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    PARENT_CAPACITY (L + 64)
    test    %rax, %rax
    jnz     7f
    mov     S10(%rsp), %rax
    mov     %rax, %rdx
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # parent_epoch
    mov     BeaconState_slot(%rbx), %rsi
    shr     $LOG2_SLOTS_PER_EPOCH, %rsi     # get_current_epoch(state)
    and     $(SLOTS_PER_EPOCH - 1), %edx
    cmp     %rsi, %rax
    jne     1f
    add     $SLOTS_PER_EPOCH, %rdx          # the current epoch: payment_index = SLOTS_PER_EPOCH + parent_slot % SLOTS_PER_EPOCH
    jmp     2f
1:  lea     -1(%rsi), %rdi                  # get_previous_epoch(state)
    test    %rsi, %rsi
    cmovz   %rsi, %rdi
    cmp     %rdi, %rax
    jne     3f                              # the previous epoch: payment_index = parent_slot % SLOTS_PER_EPOCH
2:  mov     %rdx, L(%rsp)                   # settle_builder_payment(state, payment_index)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_settle_builder_payment
    CHECK_STATUS %r14, 7f, 8f
    jmp     4f
3:  mov     S9(%rsp), %rsi                  # elif parent_bid.value > 0: append its withdrawal
    mov     ExecutionPayloadBid_value(%rsi), %rax
    test    %rax, %rax
    jz      4f
    lea     (L + 16)(%rsp), %rdi
    mov     ExecutionPayloadBid_fee_recipient(%rsi), %rdx
    mov     %rdx, BuilderPendingWithdrawal_fee_recipient(%rdi)
    mov     (ExecutionPayloadBid_fee_recipient + 8)(%rsi), %rdx
    mov     %rdx, (BuilderPendingWithdrawal_fee_recipient + 8)(%rdi)
    mov     (ExecutionPayloadBid_fee_recipient + 16)(%rsi), %edx
    mov     %edx, (BuilderPendingWithdrawal_fee_recipient + 16)(%rdi)
    movl    $0, (BuilderPendingWithdrawal_fee_recipient + 20)(%rdi)     # padding
    mov     %rax, BuilderPendingWithdrawal_amount(%rdi)
    mov     ExecutionPayloadBid_builder_index(%rsi), %rdx
    mov     %rdx, BuilderPendingWithdrawal_builder_index(%rdi)
    mov     %rbx, %rdi
    ADDRESS %rsi, part_builder_pending_withdrawals
    /* Keep the index and value disjoint from the writable state. */
    mov     (BeaconState_builder_pending_withdrawals + 8)(%rbx), %rax
    mov     %rax, (L + 8)(%rsp)
    lea     (L + 8)(%rsp), %rdx
    lea     (L + 16)(%rsp), %rcx
    call    lantern_set_or_append_list
    test    %rax, %rax
    jnz     7f
4:  FOR_FIXED %rbp, ExecutionRequests_deposits, DepositRequest__mem, lantern_process_deposit_request
    FOR_FIXED %rbp, ExecutionRequests_withdrawals, WithdrawalRequest__mem, lantern_process_withdrawal_request
    FOR_FIXED %rbp, ExecutionRequests_consolidations, ConsolidationRequest__mem, lantern_process_consolidation_request
    FOR_FIXED %rbp, ExecutionRequests_builder_deposits, BuilderDepositRequest__mem, lantern_process_builder_deposit_request
    FOR_FIXED %rbp, ExecutionRequests_builder_exits, BuilderExitRequest__mem, lantern_process_builder_exit_request
    mov     S10(%rsp), %rax                 # execution_payload_availability[parent_slot % SLOTS_PER_HISTORICAL_ROOT] = True
    and     $(SLOTS_PER_HISTORICAL_ROOT - 1), %eax
    bts     %rax, BeaconState_execution_payload_availability(%rbx)
    lea     BeaconState_latest_block_hash(%rbx), %rdi   # state.latest_block_hash = parent_bid.block_hash
    mov     S9(%rsp), %rsi
    add     $ExecutionPayloadBid_block_hash, %rsi
    COPY32  %rdi, %rsi
8:  xor     %eax, %eax
7:  mov     %r15, (%r13)
    LEAVE 192
6:  mov     %rcx, (%r14)
    jmp     8b
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     7b
SPEC_END apply_parent_execution_payload

/*
 * (state, block, config, scratch, result). rbx state, rbp body, r12 config, r13 scratch, r14 result,
 * r15 the requests. Locals: L hash_tree_root(requests) (32).
 */
SPEC_FUNCTION process_parent_execution_payload
    ENTER 32
    mov     %rdi, %rbx
    PART    %rbp, %rax, %rsi, BeaconBlock_body
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    movq    $0, (%r14)
    PART    %rax, %rcx, %rbp, BeaconBlockBody_signed_execution_payload_bid
    PART    %rsi, %rcx, %rax, SignedExecutionPayloadBid_message    # bid
    PART    %r15, %rcx, %rbp, BeaconBlockBody_parent_execution_requests
    lea     ExecutionPayloadBid_parent_block_hash(%rsi), %rdi
    PART    %rax, %rcx, %rbx, BeaconState_latest_execution_payload_bid
    add     $ExecutionPayloadBid_block_hash, %rax
    NE32    %rdi, %rax, 1f                  # bid.parent_block_hash != parent_bid.block_hash: the parent was empty
    ADDRESS %rdi, lantern_type_ExecutionRequests    # assert hash_tree_root(requests) == parent_bid.execution_requests_root
    mov     %r15, %rsi
    mov     %r13, %rdx
    lea     L(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
    lea     L(%rsp), %rdi
    PART    %rax, %rcx, %rbx, BeaconState_latest_execution_payload_bid
    add     $ExecutionPayloadBid_execution_requests_root, %rax
    NE32    %rdi, %rax, 6f
    mov     %rbx, %rdi                      # apply_parent_execution_payload(state, requests)
    mov     %r15, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    lantern_apply_parent_execution_payload
    LEAVE 32
1:  .irp f, deposits, withdrawals, consolidations, builder_deposits, builder_exits
    cmpq    $0, (ExecutionRequests_\f + 8)(%r15)    # assert requests == ExecutionRequests.empty()
    jne     6f
    .endr
8:  xor     %eax, %eax
7:  LEAVE 32
6:  movq    $LANTERN_INVALID_PARENT_REQUESTS, (%r14)
    jmp     8b
SPEC_END process_parent_execution_payload
.else
/* rbx state, rbp body, r12 config, r13 scratch, r14 result, r15 scratch size, S7 entry, S8 left, S9 requests. Locals: L the attestations' base reward factor. */
.if FORK >= FORK_ELECTRA && FORK <= FORK_FULU
.set OP_LOCALS, 128
.else
.set OP_LOCALS, 16
.endif
SPEC_FUNCTION process_operations
    ENTER OP_LOCALS
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     (%r13), %r15
    movq    $0, (%r14)
    movq    $0, L(%rsp)                     # the attestations' base reward factor: not found yet
.if FORK >= FORK_FULU
    cmpq    $0, (BeaconBlockBody_deposits + 8)(%rbp)    # assert len(body.deposits) == 0
    je      1f
.elseif FORK == FORK_ELECTRA
    mov     (BeaconState_eth1_data + Eth1Data_deposit_count)(%rbx), %rax
    mov     BeaconState_deposit_requests_start_index(%rbx), %rdx
    cmp     %rdx, %rax
    cmova   %rdx, %rax                      # eth1_deposit_index_limit
    xor     %ecx, %ecx
    sub     BeaconState_eth1_deposit_index(%rbx), %rax
    cmovbe  %rcx, %rax                      # limit - eth1_deposit_index while below the limit, else 0
    mov     $MAX_DEPOSITS, %edx
    cmp     %rdx, %rax
    cmova   %rdx, %rax
    cmp     (BeaconBlockBody_deposits + 8)(%rbp), %rax  # assert len(body.deposits) == that
    je      1f
.else
    mov     (BeaconState_eth1_data + Eth1Data_deposit_count)(%rbx), %rax
    mov     $LANTERN_INVALID_OVERFLOW, %ecx
    sub     BeaconState_eth1_deposit_index(%rbx), %rax  # state.eth1_data.deposit_count - state.eth1_deposit_index
    jb      2f
    mov     $MAX_DEPOSITS, %edx
    cmp     %rdx, %rax
    cmova   %rdx, %rax
    cmp     (BeaconBlockBody_deposits + 8)(%rbp), %rax  # assert len(body.deposits) == min(MAX_DEPOSITS, ...)
    je      1f
.endif
    mov     $LANTERN_INVALID_DEPOSITS, %ecx
2:  mov     %rcx, (%r14)
    jmp     8f
1:  FOR_FIXED %rbp, BeaconBlockBody_proposer_slashings, ProposerSlashing__mem, lantern_process_proposer_slashing
    FOR_VARIABLE %rbp, BeaconBlockBody_attester_slashings, lantern_process_attester_slashing
.if FORK >= FORK_ALTAIR
    FOR_VARIABLE %rbp, BeaconBlockBody_attestations, lantern_attestation_memo, 1
.else
    FOR_VARIABLE %rbp, BeaconBlockBody_attestations, lantern_process_attestation
.endif
.if FORK < FORK_FULU
    FOR_FIXED %rbp, BeaconBlockBody_deposits, Deposit__mem, lantern_process_deposit
.endif
    FOR_FIXED %rbp, BeaconBlockBody_voluntary_exits, SignedVoluntaryExit__mem, lantern_process_voluntary_exit
.if FORK >= FORK_CAPELLA
    FOR_FIXED %rbp, BeaconBlockBody_bls_to_execution_changes, SignedBLSToExecutionChange__mem, lantern_process_bls_to_execution_change
.endif
.if FORK >= FORK_ELECTRA && FORK <= FORK_FULU
    PART    %rax, %rcx, %rbp, BeaconBlockBody_execution_requests
    mov     %rax, S9(%rsp)
    mov     S9(%rsp), %rdx
    FOR_FIXED %rdx, ExecutionRequests_deposits, DepositRequest__mem, lantern_process_deposit_request
    mov     S9(%rsp), %rdx
    FOR_FIXED %rdx, ExecutionRequests_withdrawals, WithdrawalRequest__mem, lantern_process_withdrawal_request
    mov     S9(%rsp), %rdx
    FOR_FIXED %rdx, ExecutionRequests_consolidations, ConsolidationRequest__mem, lantern_process_consolidation_request
.endif
8:  xor     %eax, %eax
7:  LEAVE OP_LOCALS
SPEC_END process_operations
.endif

/* ---------------------------------------------------------------- The block */

/* rax = free entries of one list of state rdi: (next part offset - offset) // stride - count. Uses rcx, rdx. */
.macro FREE ref, next, stride
    mov     (\next)(%rdi), %rax
    sub     (\ref)(%rdi), %rax
    xor     %edx, %edx
    mov     $(\stride), %ecx
    div     %rcx
    sub     ((\ref) + 8)(%rdi), %rax
.endm

.if FORK >= FORK_ELECTRA
.if FORK >= FORK_GLOAS
/*
 * Check the storage needed by the parent execution requests, in 8-byte words.
 * Each deficit sets bit 63. Strides and bounds keep successful differences below it.
 */
LOCAL_FUNCTION lantern_parent_room
    UNWIND_END_PROLOGUE
    /* Pending deposits, including switches to compounding. */
    mov     $0, %eax
    mov     (%rdi), %rcx
    mov     16(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     8(%rdi), %r8
    mov     88(%rdi), %rcx
    add     %rcx, %r8
    mov     104(%rdi), %rcx
    add     %rcx, %r8
    mov     %r8, %rcx
    shl     $1, %r8
    add     %rcx, %r8
    shl     $3, %r8
    sub     %r8, %rdx
    or      %rdx, %rax
    /* Pending partial withdrawals. */
    mov     16(%rdi), %rcx
    mov     32(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     24(%rdi), %r8
    mov     96(%rdi), %rcx
    add     %rcx, %r8
    mov     %r8, %rcx
    shl     $1, %r8
    add     %rcx, %r8
    sub     %r8, %rdx
    or      %rdx, %rax
    /* Pending consolidations. */
    mov     32(%rdi), %rcx
    mov     48(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     40(%rdi), %r8
    mov     104(%rdi), %rcx
    add     %rcx, %r8
    shl     $1, %r8
    sub     %r8, %rdx
    or      %rdx, %rax
    /* Builders. */
    mov     48(%rdi), %rcx
    mov     64(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     56(%rdi), %r8
    mov     112(%rdi), %rcx
    add     %rcx, %r8
    mov     %r8, %rcx
    shl     $1, %r8
    add     %rcx, %r8
    shl     $2, %r8
    sub     %r8, %rdx
    or      %rdx, %rax
    /* One pending builder withdrawal. */
    mov     64(%rdi), %rcx
    mov     80(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     72(%rdi), %r8
    add     $1, %r8
    mov     %r8, %rcx
    shl     $2, %r8
    add     %rcx, %r8
    sub     %r8, %rdx
    or      %rdx, %rax
    shr     $63, %rax
    ret
END_FUNCTION lantern_parent_room
.else
/*
 * Check the storage needed by the block and its execution requests, in 8-byte words.
 * Each deficit sets bit 63. Strides and bounds keep successful differences below it.
 */
LOCAL_FUNCTION lantern_requests_room
    UNWIND_END_PROLOGUE
    /* Pending deposits, including switches to compounding. */
    mov     $0, %eax
    mov     (%rdi), %rcx
    mov     16(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     8(%rdi), %r8
    mov     80(%rdi), %rcx
    add     %rcx, %r8
    mov     96(%rdi), %rcx
    add     %rcx, %r8
    mov     104(%rdi), %rcx
    add     %rcx, %r8
    mov     %r8, %rcx
    shl     $1, %r8
    add     %rcx, %r8
    shl     $3, %r8
    sub     %r8, %rdx
    or      %rdx, %rax
    /* Pending partial withdrawals. */
    mov     16(%rdi), %rcx
    mov     32(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     24(%rdi), %r8
    mov     88(%rdi), %rcx
    add     %rcx, %r8
    mov     %r8, %rcx
    shl     $1, %r8
    add     %rcx, %r8
    sub     %r8, %rdx
    or      %rdx, %rax
    /* Pending consolidations. */
    mov     32(%rdi), %rcx
    mov     48(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     40(%rdi), %r8
    mov     96(%rdi), %rcx
    add     %rcx, %r8
    shl     $1, %r8
    sub     %r8, %rdx
    or      %rdx, %rax
    /* One Eth1 data vote. */
    mov     56(%rdi), %rcx
    mov     72(%rdi), %rdx
    sub     %rcx, %rdx
    shr     $3, %rdx
    mov     64(%rdi), %r8
    add     $1, %r8
    mov     %r8, %rcx
    shl     $3, %r8
    add     %rcx, %r8
    sub     %r8, %rdx
    or      %rdx, %rax
    shr     $63, %rax
    ret
END_FUNCTION lantern_requests_room

.if PendingDeposit__mem != 192
.error "unexpected PendingDeposit stride"
.endif
.if PendingPartialWithdrawal__mem != 24
.error "unexpected PendingPartialWithdrawal stride"
.endif
.if PendingConsolidation__mem != 16
.error "unexpected PendingConsolidation stride"
.endif
.if Eth1Data__mem != 72
.error "unexpected Eth1Data stride"
.endif

.endif
.endif

    RODATA
    .p2align 3
/* State PartRef offsets. Zero ends the validator, request or builder group.
 * A zero following a final part selects the state's size header. */
block_room_parts:
    .quad BeaconState_eth1_data_votes, BeaconState_validators
.if FORK < FORK_FULU
    .quad BeaconState_balances
.if FORK == FORK_PHASE0
    .quad BeaconState_previous_epoch_attestations, BeaconState_current_epoch_attestations, 0, 0
.else
    .quad BeaconState_previous_epoch_participation, BeaconState_current_epoch_participation
    .quad BeaconState_inactivity_scores, INACTIVITY_SCORES_NEXT
.endif
.else
    .quad 0, 0, 0, 0, 0
.endif
.if FORK >= FORK_ELECTRA
.if FORK >= FORK_GLOAS
    .quad BeaconBlockBody_parent_execution_requests
.else
    .quad BeaconBlockBody_execution_requests
.endif
    .quad BeaconState_pending_deposits, BeaconState_pending_partial_withdrawals, BeaconState_pending_consolidations
.else
    .quad 0, 0, 0, 0
.endif
.if FORK >= FORK_GLOAS
    .quad BeaconState_builders, BeaconState_builder_pending_withdrawals
    .quad BeaconState_latest_execution_payload_bid, BeaconState_payload_expected_withdrawals
    .quad BeaconBlockBody_signed_execution_payload_bid, (MAX_WITHDRAWALS_PER_PAYLOAD * Withdrawal__mem)
.else
    .quad 0, 0, 0, 0, 0, 0
.endif
    .text

/* Check all block reservations in place. Use 8-byte words for votes
 * and requests so a projected progressive list cannot wrap the byte count.
 * Only Phase 0 needs to walk variable-size entries. */
LOCAL_FUNCTION lantern_block_room
    UNWIND_END_PROLOGUE
    ADDRESS %r10, block_room_parts
    /* One vote, then registry growth through Electra. */
    mov     $1, %r11d
    mov     (%r10), %rcx
    add     %rdi, %rcx
    mov     8(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    shr     $3, %rdx
    mov     $9, %ecx
    imul    %rcx, %rax
    cmp     %rax, %rdx
    jb      9f
    mov     $0, %r11d
    mov     16(%r10), %rcx
    test    %rcx, %rcx
    jz      2f
    mov     264(%rsi), %r11
    mov     8(%r10), %rcx
    add     %rdi, %rcx
    mov     16(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    mov     $128, %ecx
    imul    %rcx, %rax
    cmp     %rax, %rdx
    jb      9f
    mov     16(%r10), %rcx
    add     %rdi, %rcx
    mov     24(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    mov     $8, %ecx
    imul    %rcx, %rax
    cmp     %rax, %rdx
    jb      9f
    mov     40(%r10), %rcx
    test    %rcx, %rcx
    jz      4f
    mov     24(%r10), %rcx
    add     %rdi, %rcx
    mov     32(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    cmp     %rax, %rdx
    jb      9f
    mov     32(%r10), %rcx
    add     %rdi, %rcx
    mov     40(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    cmp     %rax, %rdx
    jb      9f
    mov     40(%r10), %rcx
    add     %rdi, %rcx
    mov     48(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    mov     $8, %ecx
    imul    %rcx, %rax
    cmp     %rax, %rdx
    jb      9f
2:
    /* Execution requests. Each consolidation could also queue a deposit. */
    mov     56(%r10), %r8
    test    %r8, %r8
    jz      11f
    add     %rsi, %r8
    mov     (%r8), %r8
    add     %rsi, %r8
    mov     16(%r8), %rcx
    add     %rcx, %r11
    mov     48(%r8), %rcx
    add     %rcx, %r11
    mov     64(%r10), %rcx
    add     %rdi, %rcx
    mov     72(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    shr     $3, %rdx
    mov     $24, %ecx
    imul    %rcx, %rax
    cmp     %rax, %rdx
    jb      9f
    mov     32(%r8), %r11
    mov     72(%r10), %rcx
    add     %rdi, %rcx
    mov     80(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    shr     $3, %rdx
    mov     $3, %ecx
    imul    %rcx, %rax
    cmp     %rax, %rdx
    jb      9f
    mov     48(%r8), %r11
    mov     80(%r10), %rcx
    add     %rdi, %rcx
    mov     88(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    shr     $3, %rdx
    mov     $2, %ecx
    imul    %rcx, %rax
    cmp     %rax, %rdx
    jb      9f
    /* Gloas builder deposits, one pending withdrawal, the bid and the payload withdrawals. */
    mov     88(%r10), %rcx
    test    %rcx, %rcx
    jz      11f
    mov     64(%r8), %r11
    mov     88(%r10), %rcx
    add     %rdi, %rcx
    mov     96(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    shr     $3, %rdx
    mov     $12, %ecx
    imul    %rcx, %rax
    cmp     %rax, %rdx
    jb      9f
    mov     $1, %r11d
    mov     96(%r10), %rcx
    add     %rdi, %rcx
    mov     104(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %rax
    add     %r11, %rax
    shr     $3, %rdx
    mov     $5, %ecx
    imul    %rcx, %rax
    cmp     %rax, %rdx
    jb      9f
    mov     120(%r10), %r11
    add     %rsi, %r11
    mov     (%r11), %r11
    add     %rsi, %r11
    mov     8(%r11), %rcx
    add     %rcx, %r11
    mov     (%r11), %r11
    mov     104(%r10), %rcx
    add     %rdi, %rcx
    mov     112(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    cmp     %r11, %rdx
    jb      9f
    mov     128(%r10), %r11
    mov     112(%r10), %rcx
    add     %rdi, %rcx
    mov     (%rdi), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    cmp     %r11, %rdx
    jb      9f
    jmp     11f
4:
    /* Phase 0. Reserve the full pending-attestation stride in each epoch list. */
    mov     248(%rsi), %r11
    mov     $424, %ecx
    imul    %rcx, %r11
    mov     24(%r10), %rcx
    add     %rdi, %rcx
    mov     32(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %r9
    add     %rdi, %rax
5:
    test    %r9, %r9
    jz      6f
    mov     (%rax), %rcx
    sub     %rcx, %rdx
    add     %rcx, %rax
    sub     $1, %r9
    jmp     5b
6:
    cmp     %r11, %rdx
    jb      9f
    mov     32(%r10), %rcx
    add     %rdi, %rcx
    mov     (%rdi), %rdx
    mov     (%rcx), %rax
    sub     %rax, %rdx
    mov     8(%rcx), %r9
    add     %rdi, %rax
7:
    test    %r9, %r9
    jz      8f
    mov     (%rax), %rcx
    sub     %rcx, %rdx
    add     %rcx, %rax
    sub     $1, %r9
    jmp     7b
8:
    cmp     %r11, %rdx
    jb      9f
11:
    mov     $LANTERN_OK, %eax
    ret
9:
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION lantern_block_room

/*
 * Scratch size in bytes for a block. Each unsigned maximum selects the
 * difference exactly when the subtraction has no borrow.
 */
LOCAL_FUNCTION lantern_block_scratch
    UNWIND_END_PROLOGUE
    /* Attestations and sync aggregate. */
    mov     (%rdi), %rdx
    shl     $3, %rdx
    mov     %rdx, %rax
    shl     $2, %rax
    add     %rdx, %rax
    shl     $1, %rax
    mov     8(%rdi), %rcx
    add     %rcx, %rax
    mov     16(%rdi), %rcx
    add     %rcx, %rdx
    mov     %rdx, %rcx
    sub     %rax, %rcx
    mov     $0, %r10d
    sub     $1, %r10
    sub     %rdx, %r10
    mov     %rax, %rdx
    or      %r10, %rdx
    and     %rcx, %rdx
    and     %rax, %r10
    or      %r10, %rdx
    shr     $63, %rdx
    sub     $1, %rdx
    and     %rdx, %rcx
    add     %rcx, %rax
    /* Withdrawals. */
    mov     24(%rdi), %rdx
    mov     %rdx, %rcx
    sub     %rax, %rcx
    mov     $0, %r10d
    sub     $1, %r10
    sub     %rdx, %r10
    mov     %rax, %rdx
    or      %r10, %rdx
    and     %rcx, %rdx
    and     %rax, %r10
    or      %r10, %rdx
    shr     $63, %rdx
    sub     $1, %rdx
    and     %rdx, %rcx
    add     %rcx, %rax
    /* Payload attestations. */
    mov     32(%rdi), %rdx
    mov     %rdx, %rcx
    sub     %rax, %rcx
    mov     $0, %r10d
    sub     $1, %r10
    sub     %rdx, %r10
    mov     %rax, %rdx
    or      %r10, %rdx
    and     %rcx, %rdx
    and     %rax, %r10
    or      %r10, %rdx
    shr     $63, %rdx
    sub     $1, %rdx
    and     %rdx, %rcx
    add     %rcx, %rax
    /* Execution payload and transactions. */
    mov     40(%rdi), %rdx
    mov     48(%rdi), %rcx
    add     %rcx, %rdx
    mov     %rdx, %rcx
    sub     %rax, %rcx
    mov     $0, %r10d
    sub     $1, %r10
    sub     %rdx, %r10
    mov     %rax, %rdx
    or      %r10, %rdx
    and     %rcx, %rdx
    and     %rax, %r10
    or      %r10, %rdx
    shr     $63, %rdx
    sub     $1, %rdx
    and     %rdx, %rcx
    add     %rcx, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_block_scratch

/* Query words occupy L..L+55, followed by the scratch size. */
.macro BLOCK_SCRATCH_SIZE
    mov     %rdx, (L + 0)(%rsp)
    mov     $(LANTERN_SCRATCH_FIXED + 10 * LIST_FIXED + ATTEST_EXTRA), %eax
    mov     %rax, (L + 8)(%rsp)
.if FORK >= FORK_ALTAIR
    mov     $(LANTERN_SCRATCH_FIXED + LIST_FIXED + SYNC_AGG_EXTRA), %eax
    mov     %rax, (L + 16)(%rsp)
.else
    mov     $(0), %eax
    mov     %rax, (L + 16)(%rsp)
.endif
.if FORK >= FORK_GLOAS
    mov     $(LANTERN_SCRATCH_FIXED + EXPECTED_SCRATCH + EXPECTED_BYTES), %eax
    mov     %rax, (L + 24)(%rsp)
    mov     $(LANTERN_SCRATCH_FIXED + PAYLOAD_INDEXED_BYTES + PAYLOAD_KEYS_BYTES), %eax
    mov     %rax, (L + 32)(%rsp)
.else
    mov     $(0), %eax
    mov     %rax, (L + 24)(%rsp)
    mov     $(0), %eax
    mov     %rax, (L + 32)(%rsp)
.endif
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
    mov     BeaconBlockBody_execution_payload(%rsi), %r8
    add     %rsi, %r8
    TX_BYTES %rdx, %r8
    mov     %rdx, (L + 40)(%rsp)
    mov     $(LANTERN_SCRATCH_FIXED + HEADER_ROOM + 24 + PAYLOAD_WLIST_BYTES), %eax
    mov     %rax, (L + 48)(%rsp)
    add     %rdx, %rax
    jc      9f
.else
    mov     $(0), %eax
    mov     %rax, (L + 40)(%rsp)
    mov     $(0), %eax
    mov     %rax, (L + 48)(%rsp)
.endif
    lea     L(%rsp), %rdi
    lea     (L + 56)(%rsp), %rsi
    call    lantern_block_scratch
    mov     (L + 56)(%rsp), %rax
.endm

/* One block step: stop at a failed status or a failed check. */
.macro BLOCK_STEP
    test    %rax, %rax
    jnz     7f
    cmpq    $(0), (%r14)
    jne     8f
.endm

/* Reset scratch r13 to the size in S8. */
.macro SCRATCH_RESET
    mov     S8(%rsp), %rax
    mov     %rax, (%r13)
.endm

/*
 * rbx state, rbp block, r12 config, r13 scratch, r14 result, r15 body, S7 execution_valid, S8 scratch size.
 * Locals: L execution enabled, or gloas's parent_slot.
 */
SPEC_FUNCTION process_block
    ENTER 64
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, S7(%rsp)
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    PART    %r15, %rax, %rbp, BeaconBlock_body
    mov     %rbx, %rdi
    mov     %r15, %rsi
    call    lantern_block_room
    test    %rax, %rax
    jnz     7f
    mov     %r15, %rsi
    mov     (BeaconState_validators + 8)(%rbx), %rdx
    BLOCK_SCRATCH_SIZE
    mov     (%r13), %rcx
    mov     %rcx, S8(%rsp)
    cmp     %rax, %rcx
    jb      9f
    movq    $0, (%r14)
.if FORK >= FORK_GLOAS
    mov     (BeaconState_latest_block_header + BeaconBlockHeader_slot)(%rbx), %rax
    mov     %rax, L(%rsp)                   # parent_slot = state.latest_block_header.slot
    mov     %rbx, %rdi                      # process_parent_execution_payload(state, block)
    mov     %rbp, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    lantern_process_parent_execution_payload
    BLOCK_STEP
    SCRATCH_RESET
.endif
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    lantern_process_block_header
    BLOCK_STEP
.if FORK >= FORK_GLOAS
    SCRATCH_RESET
    mov     %rbx, %rdi                      # process_withdrawals(state)
    mov     %r12, %rsi
    mov     %r13, %rdx
    mov     %r14, %rcx
    call    lantern_process_withdrawals
    BLOCK_STEP
    SCRATCH_RESET
    mov     %rbx, %rdi                      # process_execution_payload_bid(state, block.body.signed_execution_payload_bid)
    PART    %rsi, %rax, %r15, BeaconBlockBody_signed_execution_payload_bid
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    lantern_process_execution_payload_bid
    BLOCK_STEP
.endif
.if FORK >= FORK_CAPELLA && FORK <= FORK_FULU
    SCRATCH_RESET
    mov     %rbx, %rdi
    PART    %rsi, %rax, %r15, BeaconBlockBody_execution_payload
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    lantern_process_withdrawals
    BLOCK_STEP
    SCRATCH_RESET
    mov     %rbx, %rdi
    mov     %r15, %rsi
    mov     S7(%rsp), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    mov     %r14, %r9
    call    lantern_process_execution_payload
    BLOCK_STEP
.elseif FORK == FORK_BELLATRIX
    mov     %rbx, %rdi                      # if is_execution_enabled(state, block.body):
    mov     %r15, %rsi
    lea     L(%rsp), %rdx
    call    lantern_is_execution_enabled
    cmpq    $0, L(%rsp)
    je      1f
    SCRATCH_RESET
    mov     %rbx, %rdi
    mov     %r15, %rsi
    mov     S7(%rsp), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    mov     %r14, %r9
    call    lantern_process_execution_payload
    BLOCK_STEP
1:
.endif
    SCRATCH_RESET
    mov     %rbx, %rdi
    mov     %r15, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    mov     S7(%rsp), %r9                   # bit 1 of execution_valid: no check of the reveal's signature
    mov     (%r9), %r9
    shr     $1, %r9
    and     $1, %r9d
    call    lantern_randao_step
    BLOCK_STEP
    SCRATCH_RESET
    mov     %rbx, %rdi
    mov     %r15, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    lantern_process_eth1_data
    BLOCK_STEP
    SCRATCH_RESET
    mov     %rbx, %rdi
    mov     %r15, %rsi
.if FORK >= FORK_GLOAS
    lea     L(%rsp), %rdx                   # process_operations(state, block.body, parent_slot)
    mov     %r12, %rcx
    mov     %r13, %r8
    mov     %r14, %r9
.else
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
.endif
    call    lantern_process_operations
    BLOCK_STEP
.if FORK >= FORK_ALTAIR
    SCRATCH_RESET
    mov     %rbx, %rdi
    lea     BeaconBlockBody_sync_aggregate(%r15), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    lantern_process_sync_aggregate
    BLOCK_STEP
.endif
8:  xor     %eax, %eax
7:  LEAVE 64
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 64
SPEC_END process_block

/* ---------------------------------------------------------------- Slots */

/* rbx state, rbp scratch, r12 slot index. Locals: L the state root, L+32 the header root. */
SPEC_FUNCTION process_slot
    ENTER 64
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    mov     %rsi, %r13
    mov     BeaconState_slot(%rbx), %r12
    and     $(SLOTS_PER_HISTORICAL_ROOT - 1), %r12d
    mov     %rbx, %rdi                      # previous_state_root = hash_tree_root(state)
    mov     CONFIG_STATE_CACHE(%r13), %rsi
    mov     %rbp, %rdx
    lea     L(%rsp), %rcx
    call    lantern_state_root
    test    %rax, %rax
    jnz     7f
    mov     %r12, %rax
    shl     $5, %rax
    lea     BeaconState_state_roots(%rbx,%rax), %rdi
    lea     L(%rsp), %rsi
    COPY32  %rdi, %rsi
    lea     (BeaconState_latest_block_header + BeaconBlockHeader_state_root)(%rbx), %rdi
    mov     (%rdi), %rax
    or      8(%rdi), %rax
    or      16(%rdi), %rax
    or      24(%rdi), %rax
    jnz     1f
    COPY32  %rdi, %rsi                      # the latest header's state root, when it is zero
1:  ADDRESS %rdi, lantern_type_BeaconBlockHeader    # previous_block_root = hash_tree_root(state.latest_block_header)
    lea     BeaconState_latest_block_header(%rbx), %rsi
    mov     %rbp, %rdx
    lea     (L + 32)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
    mov     %r12, %rax
    shl     $5, %rax
    lea     BeaconState_block_roots(%rbx,%rax), %rdi
    lea     (L + 32)(%rsp), %rsi
    COPY32  %rdi, %rsi
.if FORK >= FORK_GLOAS
    mov     BeaconState_slot(%rbx), %rax    # execution_payload_availability[(state.slot + 1) % SLOTS_PER_HISTORICAL_ROOT] = False
    inc     %rax
    and     $(SLOTS_PER_HISTORICAL_ROOT - 1), %eax
    btr     %rax, BeaconState_execution_payload_availability(%rbx)
.endif
    xor     %eax, %eax
7:  LEAVE 64
SPEC_END process_slot

/* Each budget row gives the part, its end, the bytes per entry,
 * the growth in bytes per boundary and the largest safe multiplier.
 * The first row counts historical batches. All others count epochs. */
SSZ_DEPTH SLOTS_ROOM_BATCH_SHIFT, SLOTS_PER_HISTORICAL_ROOT
.macro SLOTS_ROOM_VAL label, ref, next, stride
    .quad \ref, \next, \stride, ((\stride) * MAX_PENDING_DEPOSITS_PER_EPOCH)
    SIZE_LIMIT ((\stride) * MAX_PENDING_DEPOSITS_PER_EPOCH)
.endm
    RODATA
    .p2align 3
slots_room_parts:
    .quad LOG2_SLOTS_PER_EPOCH, SLOTS_ROOM_BATCH_SHIFT
.if FORK >= FORK_CAPELLA
    .quad BeaconState_historical_summaries
.if FORK >= FORK_ELECTRA
    .quad BeaconState_pending_deposits
.else
    .quad 0
.endif
    .quad 64, 64
    SIZE_LIMIT 64
.else
    .quad BeaconState_historical_roots, BeaconState_eth1_data_votes, 32, 32
    SIZE_LIMIT 32
.endif
.if FORK >= FORK_ELECTRA
    VALIDATOR_LISTS SLOTS_ROOM_VAL
.endif
.if FORK >= FORK_GLOAS
    .quad BeaconState_builder_pending_withdrawals, BeaconState_latest_execution_payload_bid
    .quad BuilderPendingWithdrawal__mem, (BuilderPendingWithdrawal__mem * SLOTS_PER_EPOCH)
    SIZE_LIMIT (BuilderPendingWithdrawal__mem * SLOTS_PER_EPOCH)
.endif
    .quad 0, (BeaconState_validators + 8)
.if FORK >= FORK_ELECTRA
    .quad MAX_PENDING_DEPOSITS_PER_EPOCH
.else
    .quad 0
.endif
    .quad (8 * EPOCH_LISTS), (LANTERN_SCRATCH_FIXED + EPOCH_EXTRA + LIST_FIXED * EPOCH_LISTS)
.if FORK == FORK_PHASE0
    .quad BeaconState_previous_epoch_attestations
.else
    .quad 0
.endif
    .text

/* (state, slot, scratch, extra, epochs). All arguments are pointers.
 * Finish every capacity check before writing the number of epochs. */
LOCAL_FUNCTION lantern_slots_room
    UNWIND_END_PROLOGUE
    ADDRESS %r10, slots_room_parts
    mov     (%rdx), %r9
    mov     (%rcx), %rax
    cmp     %rax, %r9
    jb      9f
    mov     (%rsi), %rsi
    mov     BeaconState_slot(%rdi), %rdx
    mov     (%r10), %rcx
    mov     %rsi, %r11
    mov     %rdx, %rax
    shr     %cl, %r11
    shr     %cl, %rax
    sub     %rax, %r11
    jae     1f
    xor     %r11d, %r11d
1:  mov     8(%r10), %rcx
    shr     %cl, %rsi
    shr     %cl, %rdx
    sub     %rdx, %rsi
    jae     2f
    xor     %esi, %esi
2:  add     $16, %r10
3:  mov     (%r10), %rcx
    test    %rcx, %rcx
    jz      4f
    mov     32(%r10), %rax
    cmp     %rsi, %rax
    jb      9f
    mov     8(%r10), %rdx
    add     %rdi, %rdx
    mov     (%rdx), %rax
    add     %rdi, %rcx
    mov     (%rcx), %rdx
    sub     %rdx, %rax
    mov     8(%rcx), %rdx
    mov     16(%r10), %rcx
    imul    %rcx, %rdx
    sub     %rdx, %rax
    mov     24(%r10), %rcx
    imul    %rsi, %rcx
    cmp     %rcx, %rax
    jb      9f
    mov     %r11, %rsi
    add     $40, %r10
    jmp     3b
4:  mov     8(%r10), %rcx
    add     %rdi, %rcx
    mov     (%rcx), %rcx
    mov     16(%r10), %rax
    imul    %r11, %rax
    add     %rcx, %rax
    mov     24(%r10), %rcx
    imul    %rcx, %rax
    mov     32(%r10), %rcx
    add     %rcx, %rax
    cmp     %rax, %r9
    jb      9f
    test    %r11, %r11
    jz      8f
    mov     40(%r10), %rcx
    test    %rcx, %rcx
    jz      8f
    add     %rdi, %rcx
    mov     (%rcx), %rdx
    mov     16(%rcx), %rsi
    mov     24(%rcx), %rax
    mov     %rsi, %r9
    sub     %rdx, %r9
    add     %rdi, %rsi
5:  test    %rax, %rax
    jz      8f
    mov     (%rsi), %rcx
    cmp     %rcx, %r9
    jb      9f
    sub     %rcx, %r9
    add     %rcx, %rsi
    sub     $1, %rax
    jmp     5b
8:  mov     %r11, (%r8)
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION lantern_slots_room

/* rbx state, rbp slot, r12 config, r13 scratch, r14 result, r15 scratch size. */
SPEC_FUNCTION process_slots
    ENTER 16
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    movq    $0, (%r14)
    cmp     BeaconState_slot(%rbx), %rbp    # assert state.slot < slot
    ja      1f
    movq    $LANTERN_INVALID_SLOT, (%r14)
    jmp     8f
1:  mov     %rbx, %rdi
    mov     %r13, %rdx
    movq    $0, L(%rsp)
    lea     L(%rsp), %rcx
    lea     (L + 8)(%rsp), %r8
    call    lantern_slots_room
    test    %rax, %rax
    jnz     7f
    mov     (%r13), %r15
2:  cmp     BeaconState_slot(%rbx), %rbp
    jbe     8f
    mov     %r15, (%r13)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    mov     %r13, %rdx
    call    lantern_process_slot
    test    %rax, %rax
    jnz     7f
    mov     BeaconState_slot(%rbx), %rax
    inc     %rax
    test    $(SLOTS_PER_EPOCH - 1), %rax
    jnz     3f
    mov     %r15, (%r13)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    mov     %r13, %rdx
    mov     %r14, %rcx
    call    lantern_process_epoch
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r14)
    jne     8f
3:  incq    BeaconState_slot(%rbx)
    jmp     2b
8:  xor     %eax, %eax
7:  LEAVE 16
SPEC_END process_slots

/* ---------------------------------------------------------------- Blocks and the transition */

/*
 * rbx state, rbp signed block, r12 scratch, r13 out, r14 block, r15 proposer.
 * Locals: L epoch, L+8 domain type, L+16 domain (32), L+48 signing root as a ByteList (56).
 */
SPEC_FUNCTION verify_block_signature
    ENTER 112
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    movq    $0, (%r13)
    PART    %r14, %rax, %rbp, SignedBeaconBlock_message
    mov     BeaconBlock_proposer_index(%r14), %rcx
    cmp     (BeaconState_validators + 8)(%rbx), %rcx
    jae     6f
    VALIDATOR %r15, %rbx, %rcx
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    movl    $DOMAIN_BEACON_PROPOSER, (L + 8)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    lea     L(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 16)(%rsp), %r8
    call    lantern_get_domain
    test    %rax, %rax
    jnz     7f
    ADDRESS %rdi, lantern_type_BeaconBlock
    mov     %r14, %rsi
    lea     (L + 16)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 72)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     7f
    lea     Validator_pubkey(%r15), %rdi
    lea     SignedBeaconBlock_signature(%rbp), %rsi
    lea     (L + 48)(%rsp), %rdx
    mov     %r12, %rcx
    call    lantern_verify_root_signature
    test    %rax, %rax
    jnz     7f
    mov     %rdx, (%r13)
7:  LEAVE 112
6:  mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    LEAVE 112
SPEC_END verify_block_signature

/*
 * rbx state, rbp signed block, r12 options, r13 config, r14 scratch, r15 result,
 * S7 block, S8 scratch size. Locals: L valid, L+8 state root (32).
 */
SPEC_FUNCTION state_transition
    ENTER 64
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    movq    $0, (%r15)
    PART    %rax, %rcx, %rbp, SignedBeaconBlock_message
    mov     %rax, S7(%rsp)
    mov     (%r14), %rcx
    mov     %rcx, S8(%rsp)
    PART    %rsi, %rcx, %rax, BeaconBlock_body  # before any change: room and scratch for the slots and the block
    mov     %rbx, %rdi
    call    lantern_block_room
    test    %rax, %rax
    jnz     7f
    mov     %rbx, %rdi                      # the epochs the slots cross
    mov     S7(%rsp), %rax
    lea     BeaconBlock_slot(%rax), %rsi
    mov     %r14, %rdx
    movq    $0, L(%rsp)
    lea     L(%rsp), %rcx
    lea     (L + 8)(%rsp), %r8
    call    lantern_slots_room
    test    %rax, %rax
    jnz     7f
.if FORK >= FORK_ELECTRA
    mov     (L + 8)(%rsp), %rdx
    imul    $MAX_PENDING_DEPOSITS_PER_EPOCH, %rdx, %rdx # the block's scratch, with every validator they may add
    add     (BeaconState_validators + 8)(%rbx), %rdx
.else
    mov     (BeaconState_validators + 8)(%rbx), %rdx
.endif
    mov     S7(%rsp), %rax
    PART    %rsi, %rcx, %rax, BeaconBlock_body
    BLOCK_SCRATCH_SIZE
    cmp     %rax, (%r14)
    jb      9f
    cmpq    $0, 16(%r12)                    # slots_done and a state at the block's slot: no process_slots
    je      3f
    mov     S7(%rsp), %rax
    mov     BeaconBlock_slot(%rax), %rax
    cmp     BeaconState_slot(%rbx), %rax
    je      4f
3:  mov     %rbx, %rdi                      # process_slots(state, block.slot)
    mov     S7(%rsp), %rsi
    add     $BeaconBlock_slot, %rsi
    mov     %r13, %rdx
    mov     %r14, %rcx
    mov     %r15, %r8
    call    lantern_process_slots
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r15)
    jne     8f
4:  cmpq    $0, (%r12)                      # if validate_result: assert verify_block_signature(state, signed_block)
    je      1f
    mov     S8(%rsp), %rax
    mov     %rax, (%r14)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r14, %rdx
    lea     L(%rsp), %rcx
    call    lantern_verify_block_signature
    CHECK_STATUS %r15, 7f, 8f
    cmpq    $0, L(%rsp)
    jne     1f
    movq    $LANTERN_INVALID_BLOCK_SIGNATURE, (%r15)
    jmp     8f
1:  mov     CONFIG_PUBKEY_CACHE(%r13), %rax # the block's attestation signatures at once, into the SigTable
    test    %rax, %rax
    jz      11f
    mov     (PUBKEY_SIGS + SigTable_used)(%rax), %rax
    mov     %rax, (L + 40)(%rsp)
    mov     S8(%rsp), %rax
    mov     %rax, (%r14)
    mov     %rbx, %rdi
    mov     S7(%rsp), %rsi
    mov     %r13, %rdx
    mov     %r14, %rcx
    call    lantern_block_sigs
11: mov     S8(%rsp), %rax
    mov     %rax, (%r14)
    mov     %rbx, %rdi                      # process_block(state, block)
    mov     S7(%rsp), %rsi
    lea     8(%r12), %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    mov     %r15, %r9
    call    lantern_process_block
    mov     CONFIG_PUBKEY_CACHE(%r13), %rcx # the SigTable without the block's entries
    test    %rcx, %rcx
    jz      12f
    mov     (L + 40)(%rsp), %rdx
    mov     %rdx, (PUBKEY_SIGS + SigTable_used)(%rcx)
12: test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r15)
    jne     8f
    cmpq    $0, (%r12)                      # if validate_result: assert block.state_root == hash_tree_root(state)
    je      8f
    mov     S8(%rsp), %rax
    mov     %rax, (%r14)
    mov     %rbx, %rdi
    mov     CONFIG_STATE_CACHE(%r13), %rsi
    mov     %r14, %rdx
    lea     (L + 8)(%rsp), %rcx
    call    lantern_state_root
    test    %rax, %rax
    jnz     7f
    mov     S7(%rsp), %rax
    lea     BeaconBlock_state_root(%rax), %rcx
    lea     (L + 8)(%rsp), %rdx
    NE32    %rcx, %rdx, 2f
    jmp     8f
2:  movq    $LANTERN_INVALID_STATE_ROOT, (%r15)
8:  xor     %eax, %eax
7:  LEAVE 64
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 64
SPEC_END state_transition
