/*
 * The gloas gossip validations of the execution payload, the payload attestation message, the bid and the
 * proposer preferences, and their helpers, x86-64; from fulu those of the proposer preferences, for the
 * messages of the epoch before the gloas fork.
 * Requirements: docs/reference/networking.md.
 */

.if FORK >= FORK_FULU

/* ---------------------------------------------------------------- Helpers */

/* rax = is_past_slot(store rdi, slot rsi, current_time_ms rdx). A leaf; uses rcx, rdx, r8. */
LOCAL_FUNCTION lantern_is_past_slot
    UNWIND_END_PROLOGUE
    mov     %rdx, %r8
    SLOT_TIME %rcx, %rdi, %rsi
    WITH_DISPARITY %rdx, %rdi, %rcx
    xor     %eax, %eax
    cmp     %rdx, %r8
    seta    %al
    ret
END_FUNCTION lantern_is_past_slot

/* The SeenRoot at rsp + at: every byte 0, then kind k. Uses the registers a call may change. */
.macro SEEN_ROOT_AT at, k
    lea     (\at)(%rsp), %rdi
    ZERO_LENGTH %rdi, .Lseen_root_zero_size
    movq    $(\k), ((\at) + SeenRoot_kind)(%rsp)
.endm

/* Branch to fail when scratch s has fewer than LANTERN_SCRATCH_FIXED bytes. Uses r10. */
.macro NEED_SCRATCH_FIXED s, fail
    MOVQ    %r10, LANTERN_SCRATCH_FIXED
    cmp     %r10, (\s)
    jb      \fail
.endm

.endif

.if FORK >= FORK_GLOAS

/* rax = is_current_or_next_slot(store rdi, slot rsi, current_time_ms rdx), for a slot that is not 0. Locals: rsp+0 store, slot, time. */
LOCAL_FUNCTION lantern_is_current_or_next_slot
    FRAME 32
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rdx, %rcx                      # is_current_slot(store, slot, current_time_ms)
    xor     %edx, %edx
    call    lantern_is_within_slot_range
    test    %rax, %rax
    jnz     1f
    mov     0(%rsp), %rdi                   # is_current_slot(store, slot - 1, current_time_ms)
    mov     8(%rsp), %rsi
    dec     %rsi
    xor     %edx, %edx
    mov     16(%rsp), %rcx
    call    lantern_is_within_slot_range
1:  UNFRAME 32
END_FUNCTION lantern_is_current_or_next_slot

/*
 * rax = status, rdx = is_gas_limit_target_compatible(parent_gas_limit rdi, gas_limit rsi, target_gas_limit rdx).
 * A leaf; uses rcx, r8, r9.
 */
LOCAL_FUNCTION lantern_is_gas_limit_target_compatible
    UNWIND_END_PROLOGUE
    mov     %rdi, %rcx                      # max_gas_limit_difference = saturating_sub(parent_gas_limit // 1024, 1)
    shr     $10, %rcx
    sub     $1, %rcx
    adc     $0, %rcx
    mov     %rdi, %r8                       # min_gas_limit
    sub     %rcx, %r8
    mov     %rdi, %r9                       # max_gas_limit
    add     %rcx, %r9
    jc      9f
    cmp     %r8, %rdx
    jb      1f
    cmp     %r9, %rdx
    ja      2f
    cmp     %rdx, %rsi                      # gas_limit == target_gas_limit
    jmp     3f
1:  cmp     %r8, %rsi                       # gas_limit == min_gas_limit
    jmp     3f
2:  cmp     %r9, %rsi                       # gas_limit == max_gas_limit
3:  sete    %dl
    movzbl  %dl, %edx
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_is_gas_limit_target_compatible

/*
 * rax = get_builder_bid_limit(state rdi, builder_index* rsi, limit* rdx).
 * Frame words: index, pending amount, state pointer, limit pointer.
 */
LOCAL_FUNCTION lantern_get_builder_bid_limit
    FRAME 32
    mov     %rdi, 16(%rsp)
    mov     %rdx, 24(%rsp)
    mov     (%rsi), %rsi
    mov     %rsi, 0(%rsp)
    mov     %rsp, %rsi
    lea     8(%rsp), %rdx
    call    lantern_get_pending_balance_to_withdraw_for_builder
    test    %rax, %rax
    jnz     9f
    mov     16(%rsp), %rdi
    PART    %rcx, %rdx, %rdi, BeaconState_builders
    imul    $Builder__mem, 0(%rsp), %rdx
    mov     Builder_balance(%rcx,%rdx), %rax    # saturating_sub(balance, pending_withdrawals_amount) // ETH_TO_GWEI
    sub     8(%rsp), %rax
    jnc     1f
    xor     %eax, %eax
1:  MOVQ    %rcx, ETH_TO_GWEI
    xor     %edx, %edx
    div     %rcx
    mov     24(%rsp), %rdx
    mov     %rax, (%rdx)
    xor     %eax, %eax
9:  UNFRAME 32
END_FUNCTION lantern_get_builder_bid_limit

/*
 * rax = status, rdx = get_max_payload_gas_limit(store rdi, node rsi): the gas limit of a node is its bid's,
 * which is its payload's once the payload is verified. A leaf; uses rcx, rsi, r8, r11.
 */
LOCAL_FUNCTION lantern_get_max_payload_gas_limit
    UNWIND_END_PROLOGUE
    NODE    %rcx, %rdi, %rsi
    mov     BlockNode_gas_limit(%rcx), %rdx # bid.gas_limit
1:  mov     BlockNode_parent(%rcx), %rsi    # while block.parent_root in store.blocks
    cmp     $-1, %rsi
    je      8f
    mov     BlockNode_parent_payload(%rcx), %r8     # is_parent_node_full(store, block)
    NODE    %rcx, %rdi, %rsi
    cmp     $PAYLOAD_STATUS_FULL, %r8
    jne     1b
    cmpq    $0, BlockNode_payload_verified(%rcx)    # store.payloads[block.parent_root]
    je      7f
    mov     BlockNode_gas_limit(%rcx), %rdx # parent_gas_limit + saturating_sub(parent_gas_limit // 1024, 1)
    mov     %rdx, %r8
    shr     $10, %r8
    sub     $1, %r8
    adc     $0, %r8
    add     %r8, %rdx
    jc      6f
8:  xor     %eax, %eax
    ret
7:  mov     $LANTERN_INVALID_PARENT_PAYLOAD, %eax
    ret
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_get_max_payload_gas_limit

/* Eight resolved comparisons and store facts in the order of the public query. */
LOCAL_FUNCTION lantern_is_bid_compatible_with_head
    UNWIND_END_PROLOGUE
    mov     0(%rdi), %rax
    mov     8(%rdi), %rcx
    and     %rcx, %rax
    mov     24(%rdi), %rdx
    mov     32(%rdi), %r8
    or      %r8, %rdx
    mov     16(%rdi), %r9
    and     %r9, %rdx
    and     %rax, %rdx
    mov     56(%rdi), %r8
    xor     %rcx, %r8
    mov     48(%rdi), %r9
    and     %r9, %r8
    xor     %rcx, %r8
    mov     40(%rdi), %r9
    and     %r9, %r8
    xor     $1, %rax
    and     %rax, %r8
    or      %r8, %rdx
    mov     %rdx, (%rsi)
    RETURN_OK
END_FUNCTION lantern_is_bid_compatible_with_head

/* ---------------------------------------------------------------- Gossip: execution_payload */

/*
 * rbx seen, rbp store, r12 signed envelope, r13 block state, r14 scratch, r15 payload; S7 envelope, S8 the bid,
 * S9 result, S10 scratch size.
 * Locals: L the envelope key (128), L+128 a root (32), L+160 a withdrawal list, L+168 a time,
 * L+176 a root (32), L+208 out, L+216 the block's node.
 */
SPEC_FUNCTION validate_execution_payload_envelope_gossip
    ENTER 368
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, S9(%rsp)
    movq    $0, (%r9)
    NEED_SCRATCH_FIXED %r14, 9f
    mov     (%r14), %rax
    mov     %rax, S10(%rsp)
    PART    %rax, %rcx, %r12, SignedExecutionPayloadEnvelope_message
    mov     %rax, S7(%rsp)
    PART    %r15, %rcx, %rax, ExecutionPayloadEnvelope_payload
    SEEN_ROOT_AT L, SEEN_ROOT_ENVELOPE      # [IGNORE] the first envelope for (block_root, builder_index)
    mov     S7(%rsp), %rcx
    mov     ExecutionPayloadEnvelope_builder_index(%rcx), %rax
    mov     %rax, (L + SeenRoot_index)(%rsp)
    mov     ExecutionPayload_slot_number(%r15), %rax
    mov     %rax, (L + SeenRoot_keep)(%rsp)
    lea     (L + SeenRoot_root)(%rsp), %rax
    add     $ExecutionPayloadEnvelope_beacon_block_root, %rcx
    COPY32  %rax, %rcx
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    FIND_SEEN_ROOT (L + 224)
    test    %rax, %rax
    jnz     4f
    mov     %rbp, %rdi                      # [IGNORE] the block has been seen; [REJECT] it passes validation
    mov     %rbx, %rsi
    mov     S7(%rsp), %rdx
    add     $ExecutionPayloadEnvelope_beacon_block_root, %rdx
    LOOKUP_BLOCK 304
    test    %rdx, %rdx
    jz      4f
    cmp     $2, %rdx
    jne     5f
    mov     %rax, (L + 216)(%rsp)
    /* Finalized epoch overflow is a protocol exception. */
    lea     (Store_finalized_checkpoint + Checkpoint_epoch)(%rbp), %rdi
    lea     (L + 168)(%rsp), %rsi
    call    lantern_finalized_slot
    mov     (L + 168)(%rsp), %rax
    cmp     $-1, %rax
    jne     90f
    mov     $LANTERN_INVALID_OVERFLOW, %eax
    jmp     6f
90:
    cmp     %rax, ExecutionPayload_slot_number(%r15)
    jb      4f
    mov     (L + 216)(%rsp), %rax
    NODE    %rsi, %rbp, %rax
    PART    %rax, %rcx, %r13, BeaconState_latest_execution_payload_bid  # bid = block.body.signed_execution_payload_bid.message
    mov     %rax, S8(%rsp)
    mov     BlockNode_slot(%rsi), %rax      # [REJECT] block.slot == payload.slot_number
    mov     %rax, (L + 168)(%rsp)
    cmp     ExecutionPayload_slot_number(%r15), %rax
    jne     5f
    mov     S7(%rsp), %rdi                  # [REJECT] == block.parent_root
    lea     ExecutionPayloadEnvelope_parent_beacon_block_root(%rdi), %rax
    lea     BlockNode_parent_root(%rsi), %rcx
    NE32    %rax, %rcx, 5f
    mov     S8(%rsp), %rsi
    mov     ExecutionPayloadEnvelope_builder_index(%rdi), %rax  # [REJECT] the bid's builder
    cmp     ExecutionPayloadBid_builder_index(%rsi), %rax
    jne     5f
    lea     ExecutionPayload_prev_randao(%r15), %rax    # [REJECT] the bid's prev_randao
    lea     ExecutionPayloadBid_prev_randao(%rsi), %rcx
    NE32    %rax, %rcx, 5f
    mov     ExecutionPayload_gas_limit(%r15), %rax      # [REJECT] the bid's gas_limit
    cmp     ExecutionPayloadBid_gas_limit(%rsi), %rax
    jne     5f
    lea     ExecutionPayload_block_hash(%r15), %rax     # [REJECT] the bid's block_hash
    lea     ExecutionPayloadBid_block_hash(%rsi), %rcx
    NE32    %rax, %rcx, 5f
    ADDRESS %rdi, lantern_type_ExecutionRequests       # [REJECT] the bid's execution_requests_root
    mov     S7(%rsp), %rax
    PART    %rsi, %rcx, %rax, ExecutionPayloadEnvelope_execution_requests
    mov     %r14, %rdx
    lea     (L + 128)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
    mov     S8(%rsp), %rax
    add     $ExecutionPayloadBid_execution_requests_root, %rax
    lea     (L + 128)(%rsp), %rcx
    NE32    %rax, %rcx, 5f
    mov     S7(%rsp), %rax                  # [REJECT] verify_execution_requests_limits
    PART    %rdi, %rcx, %rax, ExecutionPayloadEnvelope_execution_requests
    call    lantern_verify_execution_requests_limits
    test    %rax, %rax
    jnz     6f
    cmpq    $MAX_WITHDRAWALS_PER_PAYLOAD, (ExecutionPayload_withdrawals + 8)(%r15)    # [REJECT] at most MAX_WITHDRAWALS_PER_PAYLOAD withdrawals
    ja      5f
    mov     %rbp, %rdi                      # [REJECT] at most get_max_payload_gas_limit // MIN_TRANSACTION_GAS transactions
    mov     (L + 216)(%rsp), %rsi
    call    lantern_get_max_payload_gas_limit
    test    %rax, %rax
    jnz     6f
    mov     %rdx, %rax
    xor     %edx, %edx
    divq    (Store_config + CONFIG_MIN_TRANSACTION_GAS)(%rbp)
    cmp     %rax, (ExecutionPayload_transactions + 8)(%r15)
    ja      5f
    lea     ExecutionPayload_parent_hash(%r15), %rax    # [REJECT] payload.parent_hash == state.latest_block_hash
    lea     BeaconState_latest_block_hash(%r13), %rcx
    NE32    %rax, %rcx, 5f
    lea     BeaconState_genesis_time(%r13), %rdi    # [REJECT] payload.timestamp == compute_time_at_slot(state.genesis_time, block.slot)
    lea     (L + 168)(%rsp), %rsi
    lea     Store_config(%rbp), %rdx
    lea     (L + 168)(%rsp), %rcx
    call    lantern_compute_time_at_slot
    test    %rax, %rax
    jnz     6f
    mov     ExecutionPayload_timestamp(%r15), %rax
    cmp     (L + 168)(%rsp), %rax
    jne     5f
    PART    %rax, %rcx, %r15, ExecutionPayload_transactions    # [REJECT] no empty transaction
1:  test    %rcx, %rcx
    jz      2f
    cmpq    $0, 16(%rax)
    je      5f
    add     (%rax), %rax
    dec     %rcx
    jmp     1b
2:  ENV_WCOUNT %rax, %r15, %r13             # [REJECT] the expected withdrawals: room for the larger list at the end of scratch
    mov     $Withdrawal__mem, %ecx
    mul     %rcx
    jc      9f
    MOVQ    %rcx, LANTERN_SCRATCH_FIXED + LIST_FIXED
    add     %rcx, %rax
    jc      9f
    cmp     %rax, S10(%rsp)
    jb      9f
    ENV_WROOT %r15, ExecutionPayload_withdrawals, L + 128
    ENV_WROOT %r13, BeaconState_payload_expected_withdrawals, L + 176
    mov     S10(%rsp), %rax
    mov     %rax, (%r14)
    lea     (L + 128)(%rsp), %rax
    lea     (L + 176)(%rsp), %rcx
    NE32    %rax, %rcx, 5f
    mov     %r15, %rdi                      # [REJECT] compute_execution_block_hash(...) == payload.block_hash
    mov     S7(%rsp), %rax
    lea     ExecutionPayloadEnvelope_parent_beacon_block_root(%rax), %rsi
    PART    %rdx, %rcx, %rax, ExecutionPayloadEnvelope_execution_requests
    mov     %r14, %rcx
    lea     (L + 128)(%rsp), %r8
    call    lantern_compute_execution_block_hash
    mov     S10(%rsp), %rcx
    mov     %rcx, (%r14)
    test    %rax, %rax
    jnz     7f
    lea     ExecutionPayload_block_hash(%r15), %rax
    lea     (L + 128)(%rsp), %rcx
    NE32    %rax, %rcx, 5f
    mov     %r13, %rdi                      # [REJECT] verify_execution_payload_envelope_signature
    mov     %r12, %rsi
    lea     Store_config(%rbp), %rdx
    mov     %r14, %rcx
    lea     (L + 208)(%rsp), %r8
    call    lantern_verify_execution_payload_envelope_signature
    CHECK_RESULT S9, 7f, 8f
    cmpq    $0, (L + 208)(%rsp)
    je      5f
    lea     Seen_headers(%rbx), %rdi        # room for the envelope key and the payload
    lea     (L + 208)(%rsp), %rsi
    call    lantern_seen_root_room
    mov     (L + 208)(%rsp), %rax
    cmp     $2, %rax
    jb      9f
    mov     %rbx, %rdi                      # seen.execution_payload_envelopes.add(envelope_key)
    lea     L(%rsp), %rsi
    call    lantern_seen_add_root
    SEEN_ROOT_AT L, SEEN_ROOT_PAYLOAD       # seen.execution_payloads[payload.block_hash] = payload: its gas_limit
    lea     (L + SeenRoot_hash)(%rsp), %rax
    lea     ExecutionPayload_block_hash(%r15), %rcx
    COPY32  %rax, %rcx
    mov     ExecutionPayload_slot_number(%r15), %rax
    mov     %rax, (L + SeenRoot_keep)(%rsp)
    mov     ExecutionPayload_gas_limit(%r15), %rax
    mov     %rax, (L + SeenRoot_value)(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    FIND_SEEN_ROOT (L + 224)
    test    %rax, %rax
    jz      3f
    mov     (L + SeenRoot_value)(%rsp), %rcx
    mov     %rcx, SeenRoot_value(%rax)
    mov     (L + SeenRoot_keep)(%rsp), %rcx
    mov     %rcx, SeenRoot_keep(%rax)
    jmp     8f
3:  mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_seen_add_root
    jmp     8f
    GOSSIP_TAIL S9, 368
SPEC_END validate_execution_payload_envelope_gossip

/* ---------------------------------------------------------------- Gossip: payload_attestation_message */

/*
 * rbx seen, rbp store, r12 message, r13 current_time_ms, r14 head state, r15 scratch; S9 result,
 * S10 data.slot. Locals: L the epoch.
 */
SPEC_FUNCTION validate_payload_attestation_message_gossip
    ENTER 160
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     (%rcx), %r13
    mov     %r8, %r14
    mov     %r9, %r15
    mov     (160 + 96)(%rsp), %rax           # the seventh argument
    mov     %rax, S9(%rsp)
    movq    $0, (%rax)
    NEED_SCRATCH %r15, %r14, 0, 9f
    mov     (PayloadAttestationMessage_data + PayloadAttestationData_slot)(%r12), %rax
    mov     %rax, S10(%rsp)
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # [REJECT] the slot is at or after the gloas fork
    mov     %rax, L(%rsp)
    cmp     (Store_config + CONFIG_GLOAS_FORK_EPOCH)(%rbp), %rax
    jb      5f
    mov     %rbx, %rdi                      # [IGNORE] the first message from the validator for the slot
    mov     $SEEN_PAYLOAD_ATTESTATION, %esi
    mov     S10(%rsp), %rdx
    mov     PayloadAttestationMessage_validator_index(%r12), %rcx
    xor     %r8d, %r8d
    SEEN_FIND_KEY 16
    test    %rax, %rax
    jnz     4f
    mov     %rbp, %rdi                      # [IGNORE] is_current_slot
    mov     S10(%rsp), %rsi
    xor     %edx, %edx
    mov     %r13, %rcx
    call    lantern_is_within_slot_range
    test    %rax, %rax
    jz      4f
    mov     %rbp, %rdi                      # [IGNORE] the block has been seen; [REJECT] it passes validation
    mov     %rbx, %rsi
    lea     (PayloadAttestationMessage_data + PayloadAttestationData_beacon_block_root)(%r12), %rdx
    LOOKUP_BLOCK 96
    test    %rdx, %rdx
    jz      4f
    cmp     $2, %rdx
    jne     5f
    cmp     S10(%rsp), %r8                  # [IGNORE] the block is at the slot
    jne     4f
    mov     PayloadAttestationMessage_validator_index(%r12), %rax  # [REJECT] the validator index is valid
    cmp     (BeaconState_validators + 8)(%r14), %rax
    jae     5f
    mov     %r14, %rdi                      # [REJECT] a member of get_ptc(state, data.slot), at the front of scratch
    lea     (PayloadAttestationMessage_data + PayloadAttestationData_slot)(%r12), %rsi
    lea     Store_config(%rbp), %rdx
    lea     8(%r15), %rcx
    call    lantern_get_ptc
    CHECK_RESULT S9, 7f, 8f
    lea     8(%r15), %rax
    mov     $PTC_SIZE, %ecx
    mov     PayloadAttestationMessage_validator_index(%r12), %rdx
1:  test    %rcx, %rcx
    jz      5f
    cmp     %rdx, (%rax)
    je      2f
    add     $8, %rax
    dec     %rcx
    jmp     1b
2:  mov     PayloadAttestationMessage_validator_index(%r12), %rax  # [REJECT] the signature: DOMAIN_PTC_ATTESTER at the slot's epoch
    VALIDATOR_AT %r9, %r14, %rax, 5f
    lea     PayloadAttestationMessage_signature(%r12), %rax
    mov     %rax, S7(%rsp)
    mov     %r15, S8(%rsp)
    mov     %r14, %rdi
    mov     $DOMAIN_PTC_ATTESTER, %esi
    mov     L(%rsp), %rdx
    ADDRESS %rcx, lantern_type_PayloadAttestationData
    lea     PayloadAttestationMessage_data(%r12), %r8
    add     $Validator_pubkey, %r9
    call    lantern_verify_signed
    CHECK_RESULT S9, 7f, 8f
    test    %rdx, %rdx
    jz      5f
    lea     Seen_keys(%rbx), %rdi           # seen.payload_attestation_validators.add(payload_attestation_key)
    lea     (L + 16)(%rsp), %rsi
    call    lantern_seen_key_room
    mov     (L + 16)(%rsp), %rax
    test    %rax, %rax
    jz      9f
    mov     %rbx, %rdi
    mov     $SEEN_PAYLOAD_ATTESTATION, %esi
    mov     S10(%rsp), %rdx
    mov     PayloadAttestationMessage_validator_index(%r12), %rcx
    xor     %r8d, %r8d
    SEEN_ADD_KEY 16
    jmp     8f
    GOSSIP_TAIL S9, 160
SPEC_END validate_payload_attestation_message_gossip

/* ---------------------------------------------------------------- Gossip: execution_payload_bid */

.macro BEST_BID_KEY
    SEEN_ROOT_AT L, SEEN_ROOT_BEST_BID
    mov     ExecutionPayloadBid_slot(%r15), %rax
    mov     %rax, (L + SeenRoot_slot)(%rsp)
    mov     %rax, (L + SeenRoot_keep)(%rsp)
    lea     (L + SeenRoot_root)(%rsp), %rax
    lea     ExecutionPayloadBid_parent_block_root(%r15), %rcx
    COPY32  %rax, %rcx
    lea     (L + SeenRoot_hash)(%rsp), %rax
    lea     ExecutionPayloadBid_parent_block_hash(%r15), %rcx
    COPY32  %rax, %rcx
.endm

/*
 * rbx seen, rbp store, r12 signed bid, r13 current_time_ms, r14 the parent's state, then the bid's, r15 the bid;
 * S7 head, S8 scratch, S9 result, S10 the parent's node, then the builder.
 * Locals: L the best bid key (128), L+128 the bid count key (128), L+256 bid_state, L+264 parent_envelope,
 * L+272 an epoch, L+280 max_blobs_per_block, L+288 the proposal epoch, L+296 a root (32), L+328 the
 * preferences, L+336 the parent's gas_limit, L+344 out.
 */
SPEC_FUNCTION validate_execution_payload_bid_gossip
    ENTER (352 + 48)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     (%rcx), %r13
    mov     %r8, S7(%rsp)
    mov     %r9, %r14
    mov     (400 + 96)(%rsp), %rax          # the seventh to tenth arguments
    mov     %rax, (L + 256)(%rsp)
    mov     (400 + 96 + 8)(%rsp), %rax
    mov     %rax, (L + 264)(%rsp)
    mov     (400 + 96 + 16)(%rsp), %rax
    mov     %rax, S8(%rsp)
    mov     (400 + 96 + 24)(%rsp), %rax
    mov     %rax, S9(%rsp)
    movq    $0, (%rax)
    mov     S8(%rsp), %rax
    NEED_SCRATCH_FIXED %rax, 9f
    PART    %r15, %rax, %r12, SignedExecutionPayloadBid_message
    BEST_BID_KEY
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    FIND_SEEN_ROOT (L + 352)
    test    %rax, %rax
    jz      1f
    mov     ExecutionPayloadBid_value(%r15), %rcx
    cmp     SeenRoot_value(%rax), %rcx
    jbe     4f
1:  mov     ExecutionPayloadBid_slot(%r15), %rsi    # [IGNORE] the current or the next slot: slot - 1 raises for slot 0
    test    %rsi, %rsi
    jz      10f
    mov     %rbp, %rdi
    mov     %r13, %rdx
    call    lantern_is_current_or_next_slot
    test    %rax, %rax
    jz      4f
    mov     ExecutionPayloadBid_slot(%r15), %rcx    # [IGNORE] after the payload attestation due time of the slot before
    dec     %rcx
    SLOT_TIME %r8, %rbp, %rcx
    mov     (Store_config + CONFIG_PAYLOAD_ATTESTATION_DUE_BPS)(%rbp), %rax  # get_payload_attestation_due_ms()
    mulq    (Store_config + CONFIG_SLOT_DURATION_MS)(%rbp)
    jc      10f
    add     $(BASIS_POINTS / 2), %rax
    jc      10f
    mov     $BASIS_POINTS, %ecx
    xor     %edx, %edx
    div     %rcx
    add     %rax, %r8
    jc      10f
    cmp     %r8, %r13
    jb      4f
    cmpq    $0, ExecutionPayloadBid_execution_payment(%r15)    # [REJECT] execution_payment is 0
    jne     5f
    lea     ExecutionPayloadBid_block_hash(%r15), %rax  # [REJECT] block_hash != parent_block_hash
    lea     ExecutionPayloadBid_parent_block_hash(%r15), %rcx
    NE32    %rax, %rcx, 2f
    jmp     5f
2:  mov     ExecutionPayloadBid_slot(%r15), %rax    # [REJECT] at most get_blob_parameters(proposal_epoch).max_blobs_per_block commitments
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (L + 288)(%rsp)
    lea     (L + 288)(%rsp), %rdi
    lea     Store_config(%rbp), %rsi
    lea     (L + 272)(%rsp), %rdx
    call    lantern_get_blob_parameters
    mov     (ExecutionPayloadBid_blob_kzg_commitments + 8)(%r15), %rax
    cmp     (L + 280)(%rsp), %rax
    ja      5f
    mov     %rbp, %rdi                      # [IGNORE] the parent block is known
    mov     %rbx, %rsi
    lea     ExecutionPayloadBid_parent_block_root(%r15), %rdx
    LOOKUP_BLOCK 336
    test    %rdx, %rdx
    jz      4f
    cmp     %r8, ExecutionPayloadBid_slot(%r15)     # [REJECT] bid.slot > the parent's slot
    jbe     5f
    cmp     $2, %rdx                        # [IGNORE] the parent has been imported
    jne     4f
    mov     %rax, S10(%rsp)
    mov     BeaconState_slot(%r14), %rax    # [IGNORE] proposal_epoch <= get_current_epoch(state) + MIN_SEED_LOOKAHEAD
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (L + 272)(%rsp)
    add     $MIN_SEED_LOOKAHEAD, %rax
    cmp     %rax, (L + 288)(%rsp)
    ja      4f
    SEEN_ROOT_AT L + 128, SEEN_ROOT_PREFERENCES    # [IGNORE] the preferences for (bid.slot, dependent_root) have been seen
    mov     ExecutionPayloadBid_slot(%r15), %rax
    mov     %rax, (L + 128 + SeenRoot_slot)(%rsp)
    mov     (L + 288)(%rsp), %rdx           # dependent_root = get_shuffling_dependent_root(store, parent_block_root, proposal_epoch)
    sub     $MIN_SEED_LOOKAHEAD, %rdx
    jnc     11f
    xor     %edx, %edx
11: shl     $LOG2_SLOTS_PER_EPOCH, %rdx
    sub     $1, %rdx
    adc     $0, %rdx
    mov     %rbp, %rdi
    mov     S10(%rsp), %rsi
    ANCESTOR_AT (L + 352)
    test    %rax, %rax
    jnz     6f
    NODE    %rcx, %rbp, %rdx
    lea     (L + 128 + SeenRoot_root)(%rsp), %rax
    add     $BlockNode_root, %rcx
    COPY32  %rax, %rcx
    mov     %rbx, %rdi
    lea     (L + 128)(%rsp), %rsi
    FIND_SEEN_ROOT (L + 352)
    test    %rax, %rax
    jz      4f
    mov     %rax, (L + 328)(%rsp)
    mov     SeenRoot_fee_recipient(%rax), %rcx  # [IGNORE] bid.fee_recipient == the preferences' fee_recipient
    cmp     ExecutionPayloadBid_fee_recipient(%r15), %rcx
    jne     4f
    mov     (SeenRoot_fee_recipient + 8)(%rax), %rcx
    cmp     (ExecutionPayloadBid_fee_recipient + 8)(%r15), %rcx
    jne     4f
    mov     (SeenRoot_fee_recipient + 16)(%rax), %ecx
    cmp     (ExecutionPayloadBid_fee_recipient + 16)(%r15), %ecx
    jne     4f
    SEEN_ROOT_AT L + 128, SEEN_ROOT_PAYLOAD # [IGNORE] parent_block_hash is a known execution payload
    lea     (L + 128 + SeenRoot_hash)(%rsp), %rax
    lea     ExecutionPayloadBid_parent_block_hash(%r15), %rcx
    COPY32  %rax, %rcx
    mov     %rbx, %rdi
    lea     (L + 128)(%rsp), %rsi
    FIND_SEEN_ROOT (L + 352)
    test    %rax, %rax
    jz      4f
    mov     SeenRoot_value(%rax), %rdi      # [IGNORE] is_gas_limit_target_compatible
    mov     ExecutionPayloadBid_gas_limit(%r15), %rsi
    mov     (L + 328)(%rsp), %rdx
    mov     SeenRoot_value(%rdx), %rdx
    call    lantern_is_gas_limit_target_compatible
    test    %rax, %rax
    jnz     6f
    test    %rdx, %rdx
    jz      4f
    /* Resolve bid compatibility at L+296 with the answer at L+360.
     * The vote query reuses both seen keys. Rebuild them before updating Seen. */
    mov     S7(%rsp), %rcx
    mov     (%rcx), %rax
    NODE    %r13, %rbp, %rax
    xor     %edx, %edx
    mov     %rdx, (L + 296)(%rsp)
    mov     %rdx, (L + 304)(%rsp)
    mov     %rdx, (L + 312)(%rsp)
    mov     %rdx, (L + 320)(%rsp)
    mov     %rdx, (L + 328)(%rsp)
    mov     %rdx, (L + 336)(%rsp)
    mov     %rdx, (L + 344)(%rsp)
    mov     %rdx, (L + 352)(%rsp)
    lea     ExecutionPayloadBid_parent_block_root(%r15), %rax
    lea     BlockNode_parent_root(%r13), %rcx
    NE32    %rax, %rcx, 83f
    movq    $1, (L + 296)(%rsp)
83: lea     ExecutionPayloadBid_parent_block_hash(%r15), %rax
    lea     BlockNode_parent_block_hash(%r13), %rcx
    NE32    %rax, %rcx, 85f
    movq    $1, (L + 304)(%rsp)
    cmpq    $0, (L + 296)(%rsp)
    jz      85f
    mov     BlockNode_slot(%r13), %rax
    add     $1, %rax
    jc      10f
    cmp     ExecutionPayloadBid_slot(%r15), %rax
    jne     89f
    movq    $1, (L + 312)(%rsp)
    testq   $(1 << ATTESTATION_TIMELINESS_INDEX), BlockNode_timely(%r13)
    jnz     84f
    movq    $1, (L + 320)(%rsp)
    jmp     89f
84: mov     %rbp, %rdi
    mov     S7(%rsp), %rsi
    mov     (%rsi), %rsi
    call    lantern_is_proposer_equivocation
    mov     %rax, (L + 328)(%rsp)
    jmp     89f
85: lea     ExecutionPayloadBid_parent_block_root(%r15), %rax
    lea     BlockNode_root(%r13), %rcx
    NE32    %rax, %rcx, 89f
    movq    $1, (L + 336)(%rsp)
    mov     %r13, %r9
    mov     S7(%rsp), %r8
    mov     8(%r8), %r8
    mov     ExecutionPayloadBid_slot(%r15), %rdx
    BUILD_ON_FULL 6f
    mov     %rax, (L + 344)(%rsp)
    lea     ExecutionPayloadBid_parent_block_hash(%r15), %rax
    lea     BlockNode_block_hash(%r13), %rcx
    NE32    %rax, %rcx, 89f
    movq    $1, (L + 352)(%rsp)
89: lea     (L + 296)(%rsp), %rdi
    lea     (L + 360)(%rsp), %rsi
    call    lantern_is_bid_compatible_with_head
    test    %rax, %rax
    jnz     6f
    cmpq    $0, (L + 360)(%rsp)
    je      4f
    mov     %r14, %rdi                      # [REJECT] bid.prev_randao == get_randao_mix(state, get_current_epoch(state))
    lea     (L + 272)(%rsp), %rsi
    lea     (L + 296)(%rsp), %rdx
    call    lantern_get_randao_mix
    test    %rax, %rax
    jnz     6f
    lea     ExecutionPayloadBid_prev_randao(%r15), %rax
    lea     (L + 296)(%rsp), %rcx
    NE32    %rax, %rcx, 5f
    mov     (L + 256)(%rsp), %r14           # state = bid_state: the parent's state after process_slots(state, bid.slot)
    mov     ExecutionPayloadBid_builder_index(%r15), %rax  # [REJECT] the builder index is valid
    PART    %rcx, %rdx, %r14, BeaconState_builders
    cmp     %rdx, %rax
    jae     5f
    imul    $Builder__mem, %rax, %rax
    add     %rcx, %rax
    mov     %rax, S10(%rsp)
    cmpb    $PAYLOAD_BUILDER_VERSION, Builder_version(%rax)    # [REJECT] a payload builder
    jne     5f
    mov     %r14, %rdi                      # [REJECT] is_active_builder
    lea     ExecutionPayloadBid_builder_index(%r15), %rsi
    lea     (L + 344)(%rsp), %rdx
    call    lantern_is_active_builder
    test    %rax, %rax
    jnz     6f
    cmpq    $0, (L + 344)(%rsp)
    je      5f
    SEEN_ROOT_AT L + 128, SEEN_ROOT_BID_COUNT   # [IGNORE] the builder's bids for (slot, parent_block_hash, parent_block_root) are below its limit
    mov     ExecutionPayloadBid_slot(%r15), %rax
    mov     %rax, (L + 128 + SeenRoot_slot)(%rsp)
    mov     %rax, (L + 128 + SeenRoot_keep)(%rsp)
    mov     ExecutionPayloadBid_builder_index(%r15), %rax
    mov     %rax, (L + 128 + SeenRoot_index)(%rsp)
    lea     (L + 128 + SeenRoot_root)(%rsp), %rax
    lea     ExecutionPayloadBid_parent_block_root(%r15), %rcx
    COPY32  %rax, %rcx
    lea     (L + 128 + SeenRoot_hash)(%rsp), %rax
    lea     ExecutionPayloadBid_parent_block_hash(%r15), %rcx
    COPY32  %rax, %rcx
    mov     %r14, %rdi
    lea     ExecutionPayloadBid_builder_index(%r15), %rsi
    lea     (L + 344)(%rsp), %rdx
    call    lantern_get_builder_bid_limit
    test    %rax, %rax
    jnz     6f
    mov     %rbx, %rdi
    lea     (L + 128)(%rsp), %rsi
    FIND_SEEN_ROOT (L + 352)
    xor     %ecx, %ecx                      # a Counter: 0 for a key with no entry
    test    %rax, %rax
    jz      3f
    mov     SeenRoot_value(%rax), %rcx
3:  cmp     (L + 344)(%rsp), %rcx
    jae     4f
    mov     %r14, %rdi                      # [IGNORE] can_builder_cover_bid
    lea     ExecutionPayloadBid_builder_index(%r15), %rsi
    lea     ExecutionPayloadBid_value(%r15), %rdx
    lea     (L + 344)(%rsp), %rcx
    call    lantern_can_builder_cover_bid
    test    %rax, %rax
    jnz     6f
    cmpq    $0, (L + 344)(%rsp)
    je      4f
    PART    %rax, %rcx, %r14, BeaconState_latest_execution_payload_bid  # [IGNORE] the parent's payload does not exit the builder
    lea     ExecutionPayloadBid_parent_block_hash(%r15), %rcx
    add     $ExecutionPayloadBid_block_hash, %rax
    NE32    %rcx, %rax, 20f
    mov     (L + 264)(%rsp), %rax           # envelope = store.payloads[bid.parent_block_root]
    test    %rax, %rax
    jnz     14f
    mov     $LANTERN_INVALID_PARENT_PAYLOAD, %eax
    jmp     6f
14: PART    %rcx, %rdx, %rax, SignedExecutionPayloadEnvelope_message
    PART    %rax, %rdx, %rcx, ExecutionPayloadEnvelope_execution_requests
    PART    %r8, %r9, %rax, ExecutionRequests_builder_exits
    mov     S10(%rsp), %rdi                 # the builder
12: test    %r9, %r9
    jz      20f
    lea     BuilderExitRequest_pubkey(%r8), %rax    # request.pubkey == builder.pubkey
    lea     Builder_pubkey(%rdi), %rcx
    NE32    %rax, %rcx, 13f
    mov     32(%rax), %rdx
    cmp     32(%rcx), %rdx
    jne     13f
    mov     40(%rax), %rdx
    cmp     40(%rcx), %rdx
    jne     13f
    lea     BuilderExitRequest_source_address(%r8), %rax    # request.source_address == builder.execution_address
    lea     Builder_execution_address(%rdi), %rcx
    mov     (%rax), %rdx
    cmp     (%rcx), %rdx
    jne     13f
    mov     8(%rax), %rdx
    cmp     8(%rcx), %rdx
    jne     13f
    mov     16(%rax), %edx
    cmp     16(%rcx), %edx
    je      4f
13: add     $BuilderExitRequest__mem, %r8
    dec     %r9
    jmp     12b
20: mov     %r14, %rdi                      # [REJECT] verify_execution_payload_bid_signature
    mov     %r12, %rsi
    lea     Store_config(%rbp), %rdx
    mov     S8(%rsp), %rcx
    lea     (L + 344)(%rsp), %r8
    call    lantern_verify_execution_payload_bid_signature
    CHECK_RESULT S9, 7f, 8f
    cmpq    $0, (L + 344)(%rsp)
    je      5f
    lea     Seen_headers(%rbx), %rdi        # room for the count and the best bid
    lea     (L + 344)(%rsp), %rsi
    call    lantern_seen_root_room
    mov     (L + 344)(%rsp), %rax
    cmp     $2, %rax
    jb      9f
    mov     %rbx, %rdi                      # seen.execution_payload_bid_counts[bid_key] += 1
    lea     (L + 128)(%rsp), %rsi
    FIND_SEEN_ROOT (L + 352)
    test    %rax, %rax
    jz      21f
    incq    SeenRoot_value(%rax)
    jmp     22f
21: movq    $1, (L + 128 + SeenRoot_value)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 128)(%rsp), %rsi
    call    lantern_seen_add_root
22: BEST_BID_KEY
    mov     %rbx, %rdi                      # seen.best_execution_payload_bid[best_bid_key] = bid.value
    lea     L(%rsp), %rsi
    FIND_SEEN_ROOT (L + 352)
    mov     ExecutionPayloadBid_value(%r15), %rcx
    test    %rax, %rax
    jz      23f
    mov     %rcx, SeenRoot_value(%rax)
    jmp     8f
23: mov     %rcx, (L + SeenRoot_value)(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_seen_add_root
    jmp     8f
10: mov     $LANTERN_INVALID_OVERFLOW, %eax
    jmp     6f
    GOSSIP_TAIL S9, 400
SPEC_END validate_execution_payload_bid_gossip

.endif

.if FORK >= FORK_FULU

/* ---------------------------------------------------------------- Gossip: proposer_preferences */

/*
 * rbx seen, rbp store, r12 signed preferences, r13 current_time_ms, r14 dependent state, r15 the preferences;
 * S7 head, S8 scratch, S9 result, S10 lookahead_start_slot.
 * Locals: L the key (128), L+128 the proposal epoch, L+136 the fork version, L+144 the domain (32),
 * L+176 the domain type, L+184 the dependent node.
 */
SPEC_FUNCTION validate_proposer_preferences_gossip
    ENTER 336
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     (%rcx), %r13
    mov     %r8, S7(%rsp)
    mov     %r9, %r14
    mov     (336 + 96)(%rsp), %rax          # the seventh and eighth arguments
    mov     %rax, S8(%rsp)
    mov     (336 + 96 + 8)(%rsp), %rax
    mov     %rax, S9(%rsp)
    movq    $0, (%rax)
    mov     S8(%rsp), %rax
    NEED_SCRATCH_FIXED %rax, 9f
    lea     SignedProposerPreferences_message(%r12), %r15
    SEEN_ROOT_AT L, SEEN_ROOT_PREFERENCES   # [IGNORE] the first preferences for (proposal_slot, dependent_root)
    mov     ProposerPreferences_proposal_slot(%r15), %rax
    mov     %rax, (L + SeenRoot_slot)(%rsp)
    mov     %rax, (L + SeenRoot_keep)(%rsp)
    lea     (L + SeenRoot_root)(%rsp), %rax
    lea     ProposerPreferences_dependent_root(%r15), %rcx
    COPY32  %rax, %rcx
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    FIND_SEEN_ROOT (L + 192)
    test    %rax, %rax
    jnz     4f
    mov     ProposerPreferences_proposal_slot(%r15), %rax  # [IGNORE] the proposal epoch is at or after the gloas fork
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (L + 128)(%rsp)
    cmp     (Store_config + CONFIG_GLOAS_FORK_EPOCH)(%rbp), %rax
    jb      4f
    mov     %rbp, %rdi                      # [IGNORE] the proposal slot has not started
    mov     ProposerPreferences_proposal_slot(%r15), %rsi
    mov     %r13, %rdx
    call    lantern_is_past_slot
    test    %rax, %rax
    jnz     4f
    mov     (L + 128)(%rsp), %rax           # [IGNORE] the proposer is known: lookahead_start_slot is not in the future
    sub     $MIN_SEED_LOOKAHEAD, %rax
    jnc     1f
    xor     %eax, %eax
1:  shl     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, S10(%rsp)
    mov     %rbp, %rdi
    mov     %rax, %rsi
    mov     %r13, %rdx
    call    lantern_is_future_slot
    test    %rax, %rax
    jnz     4f
    mov     %rbp, %rdi                      # [IGNORE] the dependent block has been seen and passes validation
    mov     %rbx, %rsi
    lea     ProposerPreferences_dependent_root(%r15), %rdx
    LOOKUP_BLOCK 272
    cmp     $2, %rdx
    jne     4f
    mov     %rax, (L + 184)(%rsp)
    mov     S10(%rsp), %rdx                 # [REJECT] its slot is at or below compute_shuffling_dependent_slot
    sub     $1, %rdx
    adc     $0, %rdx
    cmp     %rdx, %r8
    ja      5f
    mov     %rbp, %rdi                      # [IGNORE] is_valid_dependent_root
    mov     %rax, %rsi
    mov     S7(%rsp), %rcx
    mov     (%rcx), %rcx
    call    lantern_is_valid_dependent_root
    test    %rax, %rax
    jz      4f
    mov     ProposerPreferences_proposal_slot(%r15), %rax  # [REJECT] state.proposer_lookahead[proposal_slot - lookahead_start_slot]
    sub     S10(%rsp), %rax
    mov     BeaconState_proposer_lookahead(%r14,%rax,8), %rcx
    cmp     ProposerPreferences_validator_index(%r15), %rcx
    jne     5f
.if FORK >= FORK_GLOAS
    lea     (L + 128)(%rsp), %rdi           # [REJECT] the signature: compute_domain(DOMAIN_PROPOSER_PREFERENCES,
    lea     Store_config(%rbp), %rsi        # compute_fork_version(proposal_epoch), state.genesis_validators_root)
    lea     (L + 136)(%rsp), %rdx
    call    lantern_compute_fork_version
    test    %rax, %rax
    jnz     6f
.else
    mov     (Store_config + CONFIG_GLOAS_FORK_VERSION)(%rbp), %eax  # [REJECT] the signature; fulu: GLOAS_FORK_VERSION,
    mov     %eax, (L + 136)(%rsp)           # compute_fork_version of a proposal epoch of gloas
.endif
    movl    $DOMAIN_PROPOSER_PREFERENCES, (L + 176)(%rsp)
    lea     (L + 176)(%rsp), %rdi
    lea     (L + 136)(%rsp), %rsi
    lea     BeaconState_genesis_validators_root(%r14), %rdx
    mov     S8(%rsp), %rcx
    lea     (L + 144)(%rsp), %r8
    call    lantern_compute_domain
    test    %rax, %rax
    jnz     7f
    mov     ProposerPreferences_validator_index(%r15), %rax
    VALIDATOR_AT %rcx, %r14, %rax, 5f
    lea     (L + 144)(%rsp), %rdi
    ADDRESS %rsi, lantern_type_ProposerPreferences
    mov     %r15, %rdx
    add     $Validator_pubkey, %rcx
    lea     SignedProposerPreferences_signature(%r12), %r8
    mov     S8(%rsp), %r9
    call    lantern_verify_with_domain
    CHECK_RESULT S9, 7f, 8f
    test    %rdx, %rdx
    jz      5f
    lea     Seen_headers(%rbx), %rdi        # seen.proposer_preferences[prefs_key] = preferences
    lea     (L + 184)(%rsp), %rsi
    call    lantern_seen_root_room
    mov     (L + 184)(%rsp), %rax
    test    %rax, %rax
    jz      9f
    mov     ProposerPreferences_target_gas_limit(%r15), %rax
    mov     %rax, (L + SeenRoot_value)(%rsp)
    mov     ProposerPreferences_fee_recipient(%r15), %rax
    mov     %rax, (L + SeenRoot_fee_recipient)(%rsp)
    mov     (ProposerPreferences_fee_recipient + 8)(%r15), %rax
    mov     %rax, (L + SeenRoot_fee_recipient + 8)(%rsp)
    mov     (ProposerPreferences_fee_recipient + 16)(%r15), %eax
    mov     %eax, (L + SeenRoot_fee_recipient + 16)(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_seen_add_root
    jmp     8f
    GOSSIP_TAIL S9, 336
SPEC_END validate_proposer_preferences_gossip
.endif

RODATA
.p2align 3
.Lseen_root_zero_size:
.quad SeenRoot__mem
.text
