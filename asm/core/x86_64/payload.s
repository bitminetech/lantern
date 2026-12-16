/*
 * The execution payload, x86-64. Requirements: docs/reference/block-processing.md.
 */

.if FORK >= FORK_FULU
SPEC_LEAF get_blob_parameters
    mov     (%rdi), %rax                    # epoch
    mov     CONFIG_BLOB_SCHEDULE_COUNT(%rsi), %rcx
1:  test    %rcx, %rcx                      # the schedule, from its latest epoch down
    jz      2f
    dec     %rcx
    mov     %rcx, %r8
    shl     $4, %r8
    mov     CONFIG_BLOB_SCHEDULE(%rsi,%r8), %r9
    cmp     %r9, %rax
    jb      1b
    mov     (CONFIG_BLOB_SCHEDULE + 8)(%rsi,%r8), %r8
    mov     %r9, (%rdx)
    mov     %r8, 8(%rdx)
    RETURN_OK
2:  mov     CONFIG_ELECTRA_FORK_EPOCH(%rsi), %r9
    mov     CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA(%rsi), %r8
    mov     %r9, (%rdx)
    mov     %r8, 8(%rdx)
    RETURN_OK
SPEC_END get_blob_parameters
.endif

.if FORK >= FORK_DENEB
/* Locals: rsp+0 out. */
SPEC_FUNCTION kzg_commitment_to_versioned_hash
    FRAME 16
    mov     %rsi, 0(%rsp)
    mov     %rsi, %rdx
    movq    $48, 8(%rsp)
    lea     8(%rsp), %rsi
    call    lantern_sha256_short
    mov     0(%rsp), %rsi
    movb    $VERSIONED_HASH_VERSION_KZG, (%rsi)
    xor     %eax, %eax
    UNFRAME 16
SPEC_END kzg_commitment_to_versioned_hash
.endif

SPEC_LEAF compute_time_at_slot
    mov     %rdx, %r8                       # config
    mov     (%rdi), %rax                    # genesis_time
    mov     $1000, %r9d
    mul     %r9                             # seconds_to_milliseconds saturates at UINT64_MAX
    test    %rdx, %rdx
    jz      1f
    mov     $-1, %rax
1:  mov     %rax, %r10
    mov     (%rsi), %rax                    # genesis_time_ms + slot * SLOT_DURATION_MS
    mulq    CONFIG_SLOT_DURATION_MS(%r8)
    test    %rdx, %rdx
    jnz     2f
    add     %r10, %rax
    jc      2f
    xor     %edx, %edx                      # milliseconds_to_seconds
    div     %r9
    mov     %rax, (%rcx)
    RETURN_OK
2:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END compute_time_at_slot

.if FORK >= FORK_BELLATRIX
/* dst = the bytes of the transactions part of payload p: up to the withdrawals part from capella on, else to the end of the value. */
.macro TX_BYTES dst, p
.if FORK >= FORK_CAPELLA
    mov     ExecutionPayload_withdrawals(\p), \dst
.else
    mov     (\p), \dst
.endif
    sub     ExecutionPayload_transactions(\p), \dst
.endm
.if FORK >= FORK_CAPELLA
.set PAYLOAD_WLIST_BYTES, WLIST_BYTES
.else
.set PAYLOAD_WLIST_BYTES, 0
.endif
.endif

.if FORK == FORK_BELLATRIX
/* See include/lantern.inc for the pointer ABI. */
LOCAL_FUNCTION lantern_all_zero
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    xor     %eax, %eax
1:  test    %rsi, %rsi
    jz      2f
    orb     (%rdi), %al
    inc     %rdi
    dec     %rsi
    jmp     1b
2:  test    %al, %al
    sete    %al
    mov     %rax, (%rdx)
    RETURN_OK
END_FUNCTION lantern_all_zero

/* rdi points to the bytes. Use two aligned u64 locals after the caller's first local. */
.macro ALL_ZERO count
    movq    $\count, (L + 8)(%rsp)
    lea     (L + 8)(%rsp), %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_all_zero
    mov     (L + 16)(%rsp), %rax
.endm

/*
 * rax = 1 when the fields that ExecutionPayload and ExecutionPayloadHeader share are all zero
 * and extra_data is empty in the value of type at rdi, else 0: parent_hash to prev_randao,
 * block_number to timestamp, extra_data, base_fee_per_gas and block_hash. Uses rbx.
 */
.macro EMPTY_SHARED_FIELDS type
    mov     %rdi, %rbx
    lea     \type\()_parent_hash(%rbx), %rdi
    ALL_ZERO (\type\()_prev_randao + 32 - \type\()_parent_hash)
    test    %rax, %rax
    jz      99f
    lea     \type\()_block_number(%rbx), %rdi
    ALL_ZERO 32
    test    %rax, %rax
    jz      99f
    xor     %eax, %eax
    cmpq    $0, (\type\()_extra_data + 8)(%rbx)
    jne     99f
    lea     \type\()_base_fee_per_gas(%rbx), %rdi
    ALL_ZERO 64
99:
.endm

/* The first span packs byte fields without padding. Every borrowed span starts aligned. */
.macro CHECK_EMPTY_SPANS type
    .if ((\type\()_parent_hash | \type\()_block_number | \type\()_base_fee_per_gas) & 7)
        .error "ALL_ZERO needs an aligned start"
    .endif
    .if (\type\()_fee_recipient != \type\()_parent_hash + 32) || (\type\()_state_root != \type\()_fee_recipient + 20) || (\type\()_receipts_root != \type\()_state_root + 32) || (\type\()_logs_bloom != \type\()_receipts_root + 32) || (\type\()_prev_randao != \type\()_logs_bloom + 256)
        .error "ALL_ZERO shared byte fields must be contiguous"
    .endif
    .if (\type\()_gas_limit != \type\()_block_number + 8) || (\type\()_gas_used != \type\()_gas_limit + 8) || (\type\()_timestamp != \type\()_gas_used + 8) || (\type\()_block_hash != \type\()_base_fee_per_gas + 32)
        .error "ALL_ZERO shared numeric and hash fields must be contiguous"
    .endif
.endm
CHECK_EMPTY_SPANS ExecutionPayload
CHECK_EMPTY_SPANS ExecutionPayloadHeader
.if (ExecutionPayloadHeader_transactions_root & 7)
    .error "ALL_ZERO needs an aligned transactions_root"
.endif

/* rbx the header. Locals: L out. */
SPEC_FUNCTION is_merge_transition_complete
    ENTER 32
    mov     %rsi, L(%rsp)
    add     BeaconState_latest_execution_payload_header(%rdi), %rdi    # state.latest_execution_payload_header != ExecutionPayloadHeader.empty()
    EMPTY_SHARED_FIELDS ExecutionPayloadHeader
    test    %rax, %rax
    jz      1f
    lea     ExecutionPayloadHeader_transactions_root(%rbx), %rdi
    ALL_ZERO 32
1:  xor     $1, %eax
    mov     L(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
    LEAVE 32
SPEC_END is_merge_transition_complete

/* Pass 0 tests the latest header. Only an empty header needs pass 1
 * over the payload. The shared scan skips ExtraData's offset, discards
 * the four padding bytes after prev_randao and reads the word at 536
 * as a transactions-root limb or the payload's transaction count. */
.if (ExecutionPayload_parent_hash != 8) || (ExecutionPayload_prev_randao != 380) || (ExecutionPayload_block_number != 416) || (ExecutionPayload_extra_data != 448) || (ExecutionPayload_base_fee_per_gas != 464) || (ExecutionPayload_transactions != 528)
.error "unexpected Bellatrix payload layout"
.endif
.if (ExecutionPayloadHeader_parent_hash != 8) || (ExecutionPayloadHeader_prev_randao != 380) || (ExecutionPayloadHeader_block_number != 416) || (ExecutionPayloadHeader_extra_data != 448) || (ExecutionPayloadHeader_base_fee_per_gas != 464) || (ExecutionPayloadHeader_transactions_root != 528)
.error "unexpected Bellatrix header layout"
.endif
SPEC_LEAF is_merge_transition_block
    mov     BeaconState_latest_execution_payload_header(%rdi), %r8
    add     %rdi, %r8
    xor     %eax, %eax
    mov     (ExecutionPayloadHeader_transactions_root + 0)(%r8), %r9
    or      (ExecutionPayloadHeader_transactions_root + 16)(%r8), %r9
    or      (ExecutionPayloadHeader_transactions_root + 24)(%r8), %r9
1:  mov     (ExecutionPayload_prev_randao + 28)(%r8), %r10
    shl     $32, %r10
    or      %r10, %r9
    or      (ExecutionPayload_block_number + 0)(%r8), %r9
    or      (ExecutionPayload_block_number + 8)(%r8), %r9
    or      (ExecutionPayload_block_number + 16)(%r8), %r9
    or      (ExecutionPayload_block_number + 24)(%r8), %r9
    or      (ExecutionPayload_extra_data + 8)(%r8), %r9
    or      (ExecutionPayload_base_fee_per_gas + 0)(%r8), %r9
    or      (ExecutionPayload_base_fee_per_gas + 8)(%r8), %r9
    or      (ExecutionPayload_base_fee_per_gas + 16)(%r8), %r9
    or      (ExecutionPayload_base_fee_per_gas + 24)(%r8), %r9
    or      (ExecutionPayload_base_fee_per_gas + 32)(%r8), %r9
    or      (ExecutionPayload_base_fee_per_gas + 40)(%r8), %r9
    or      (ExecutionPayload_base_fee_per_gas + 48)(%r8), %r9
    or      (ExecutionPayload_base_fee_per_gas + 56)(%r8), %r9
    or      (ExecutionPayload_transactions + 8)(%r8), %r9
    mov     $50, %ecx
2:  or      8(%r8), %r9
    add     $8, %r8
    sub     $1, %rcx
    jnz     2b
    test    %r9, %r9
    jnz     4f
    test    %rax, %rax
    jnz     3f
    mov     BeaconBlockBody_execution_payload(%rsi), %r8
    add     %rsi, %r8
    mov     $1, %eax
    xor     %r9d, %r9d
    jmp     1b
3:  xor     %eax, %eax
4:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
SPEC_END is_merge_transition_block

/* rbx state, rbp body, r12 out. Locals: L block, L+8 complete. */
SPEC_FUNCTION is_execution_enabled
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    lea     L(%rsp), %rdx
    call    lantern_is_merge_transition_block
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_is_merge_transition_complete
    mov     L(%rsp), %rax                   # is_merge_transition_block(state, body) or is_merge_transition_complete(state)
    or      (L + 8)(%rsp), %rax
    mov     %rax, (%r12)
    xor     %eax, %eax
    LEAVE 16
SPEC_END is_execution_enabled
.endif

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/*
 * rbx state, rbp body, r12 config, r13 scratch, r14 result, r15 payload,
 * S7 execution_valid, S8 the new header, S9 scratch size.
 * Locals: L epoch, L+8 mix, L+40 time, L+48 blob parameters (16).
 */
SPEC_FUNCTION process_execution_payload
    ENTER 64
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, S7(%rsp)
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    PART    %r15, %rax, %rbp, BeaconBlockBody_execution_payload
    # Scratch: the new header value, then a standalone Transactions or Withdrawals value to hash.
    TX_BYTES %rcx, %r15                     # bytes of the transactions part
    MOVQ    %rax, LANTERN_SCRATCH_FIXED + HEADER_ROOM + 24 + PAYLOAD_WLIST_BYTES
    add     %rcx, %rax
    mov     (%r13), %rcx
    mov     %rcx, S9(%rsp)
    cmp     %rax, %rcx
    jb      9f
.if FORK == FORK_BELLATRIX
    mov     %rbx, %rdi                      # if is_merge_transition_complete(state):
    lea     (L + 48)(%rsp), %rsi
    call    lantern_is_merge_transition_complete
    cmpq    $0, (L + 48)(%rsp)
    je      2f
.endif
    mov     BeaconState_latest_execution_payload_header(%rbx), %rax    # the header value in its part
    lea     ExecutionPayloadHeader_block_hash(%rbx,%rax), %rcx
    lea     ExecutionPayload_parent_hash(%r15), %rdx
    mov     $LANTERN_INVALID_PAYLOAD_PARENT_HASH, %eax  # assert payload.parent_hash == latest header's block_hash
    NE32    %rdx, %rcx, 6f
2:  mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     %rbx, %rdi                      # assert payload.prev_randao == get_randao_mix(state, epoch)
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_get_randao_mix
    lea     ExecutionPayload_prev_randao(%r15), %rcx
    lea     (L + 8)(%rsp), %rdx
    mov     $LANTERN_INVALID_PAYLOAD_PREV_RANDAO, %eax
    NE32    %rcx, %rdx, 6f
    lea     BeaconState_genesis_time(%rbx), %rdi    # assert payload.timestamp == compute_time_at_slot(...)
    lea     BeaconState_slot(%rbx), %rsi
    mov     %r12, %rdx
    lea     (L + 40)(%rsp), %rcx
    call    lantern_compute_time_at_slot
    test    %rax, %rax
    jnz     6f
    mov     ExecutionPayload_timestamp(%r15), %rcx
    mov     $LANTERN_INVALID_PAYLOAD_TIMESTAMP, %eax
    cmp     (L + 40)(%rsp), %rcx
    jne     6f
.if FORK >= FORK_DENEB
.if FORK >= FORK_FULU
    lea     L(%rsp), %rdi                   # assert len(blob_kzg_commitments) <= get_blob_parameters(epoch).max_blobs_per_block
    mov     %r12, %rsi
    lea     (L + 48)(%rsp), %rdx
    call    lantern_get_blob_parameters
    mov     (L + 56)(%rsp), %rdx
.elseif FORK == FORK_ELECTRA
    mov     CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA(%r12), %rdx
.else
    mov     CONFIG_MAX_BLOBS_PER_BLOCK(%r12), %rdx
.endif
    mov     (BeaconBlockBody_blob_kzg_commitments + 8)(%rbp), %rcx
    mov     $LANTERN_INVALID_BLOB_COUNT, %eax
    cmp     %rdx, %rcx
    ja      6f
.endif
    mov     S7(%rsp), %rcx                  # assert execution_engine.verify_and_notify_new_payload(...): bit 0
    mov     $LANTERN_INVALID_PAYLOAD, %eax
    testq   $1, (%rcx)
    jz      6f
    # The new header, built in scratch before the state changes.
    mov     S9(%rsp), %rax
    sub     $HEADER_ROOM, %rax
    add     %r13, %rax
    mov     %rax, S8(%rsp)
    mov     %rax, %rdi
    mov     %r15, %rsi
    mov     %r13, %rdx
    mov     S9(%rsp), %rcx
    call    lantern_build_payload_header
    test    %rax, %rax
    jnz     7f
    mov     BeaconState_latest_execution_payload_header(%rbx), %rdi    # state.latest_execution_payload_header = header
    add     %rbx, %rdi
    mov     S8(%rsp), %rsi
    mov     (%rsi), %rdx
    call    lantern_copy
    movq    $0, (%r14)
    xor     %eax, %eax
7:  LEAVE 64
6:  mov     %rax, (%r14)
    xor     %eax, %eax
    LEAVE 64
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 64
SPEC_END process_execution_payload
.endif

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/*
 * The ExecutionPayloadHeader of payload rsi at rdi, with scratch rdx of size rcx whose last
 * HEADER_ROOM bytes hold rdi. rbx header, rbp payload, r12 scratch, r13 scratch size,
 * r14 a standalone value to hash, r15 bytes of the transactions part.
 */
LOCAL_FUNCTION lantern_build_payload_header
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    movq    $ExecutionPayloadHeader__fixed, (%rbx)  # size, without extra_data so far
    lea     ExecutionPayloadHeader_parent_hash(%rbx), %rdi  # parent_hash to prev_randao: one layout
    lea     ExecutionPayload_parent_hash(%rbp), %rsi
    mov     $(ExecutionPayload_block_number - ExecutionPayload_parent_hash), %edx
    call    lantern_copy
    .irp f, block_number, gas_limit, gas_used, timestamp
    mov     ExecutionPayload_\f(%rbp), %rax
    mov     %rax, ExecutionPayloadHeader_\f(%rbx)
    .endr
.if FORK >= FORK_DENEB
    .irp f, blob_gas_used, excess_blob_gas
    mov     ExecutionPayload_\f(%rbp), %rax
    mov     %rax, ExecutionPayloadHeader_\f(%rbx)
    .endr
.endif
    lea     ExecutionPayloadHeader_base_fee_per_gas(%rbx), %rdi
    lea     ExecutionPayload_base_fee_per_gas(%rbp), %rsi
    COPY32  %rdi, %rsi
    lea     ExecutionPayloadHeader_block_hash(%rbx), %rdi
    lea     ExecutionPayload_block_hash(%rbp), %rsi
    COPY32  %rdi, %rsi
    PART    %rsi, %rdx, %rbp, ExecutionPayload_extra_data   # extra_data: its part after the fixed fields
    movq    $ExecutionPayloadHeader__fixed, ExecutionPayloadHeader_extra_data(%rbx)
    mov     %rdx, (ExecutionPayloadHeader_extra_data + 8)(%rbx)
    lea     ExecutionPayloadHeader__fixed(%rbx), %rdi
    lea     (ExecutionPayloadHeader__fixed + 7)(%rdx), %rax
    and     $-8, %rax
    mov     %rax, (%rbx)
    call    lantern_copy
.if FORK >= FORK_CAPELLA
    # withdrawals_root = hash_tree_root(payload.withdrawals): a standalone Withdrawals value in scratch.
    lea     -(HEADER_ROOM + WLIST_BYTES)(%r13), %rax
    lea     (%r12,%rax), %r14
    movq    $WLIST_BYTES, LIST_SIZE(%r14)
    movq    $LIST_FIXED, LIST_OFFSET(%r14)
    PART    %rsi, %rdx, %rbp, ExecutionPayload_withdrawals
    mov     %rdx, LIST_COUNT(%r14)
    lea     LIST_FIXED(%r14), %rdi
    imul    $Withdrawal__mem, %rdx, %rdx
    call    lantern_copy
    lea     -(HEADER_ROOM + WLIST_BYTES)(%r13), %rax
    mov     %rax, (%r12)
    ADDRESS %rdi, lantern_type_Withdrawals
    mov     %r14, %rsi
    mov     %r12, %rdx
    lea     ExecutionPayloadHeader_withdrawals_root(%rbx), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
.endif
    # transactions_root = hash_tree_root(payload.transactions): its part copied into a standalone value.
    TX_BYTES %r15, %rbp                     # bytes of the part
    mov     %r13, %rax
    sub     $(HEADER_ROOM + LIST_FIXED), %rax
    sub     %r15, %rax
    lea     (%r12,%rax), %r14
    lea     LIST_FIXED(%r15), %rax
    mov     %rax, LIST_SIZE(%r14)
    movq    $LIST_FIXED, LIST_OFFSET(%r14)
    PART    %rsi, %rdx, %rbp, ExecutionPayload_transactions
    mov     %rdx, LIST_COUNT(%r14)
    lea     LIST_FIXED(%r14), %rdi
    mov     %r15, %rdx
    call    lantern_copy
    mov     %r14, %rax
    sub     %r12, %rax
    mov     %rax, (%r12)
    ADDRESS %rdi, lantern_type_Transactions
    mov     %r14, %rsi
    mov     %r12, %rdx
    lea     ExecutionPayloadHeader_transactions_root(%rbx), %rcx
    CALL_GLOBAL ssz_hash_tree_root
7:  LEAVE 16
END_FUNCTION lantern_build_payload_header
.endif

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
.if (ExecutionPayload_parent_hash != ExecutionPayloadHeader_parent_hash) || (ExecutionPayload_prev_randao != ExecutionPayloadHeader_prev_randao) || (ExecutionPayload_block_number != ExecutionPayloadHeader_block_number)
.error "build_payload_header copies parent_hash to prev_randao in one block"
.endif
.endif

.if FORK >= FORK_GLOAS
/* ---------------------------------------------------------------- The execution payload bid */

.if BUILDER_INDEX_SELF_BUILD != 0xffffffffffffffff
.error "process_execution_payload_bid compares BUILDER_INDEX_SELF_BUILD as -1"
.endif

/*
 * (state, signed_bid, config, scratch, valid). rbx state, rbp signed bid, r12 scratch, r13 out,
 * r14 the bid, r15 the builder. Locals: L domain type, L+8 epoch, L+16 domain (32), L+48 message
 * (24 + 32, the signing root at L+72).
 */
SPEC_FUNCTION verify_execution_payload_bid_signature
    ENTER 112
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rcx, %r12
    mov     %r8, %r13
    movq    $0, (%r13)
    PART    %r14, %rax, %rbp, SignedExecutionPayloadBid_message
    mov     ExecutionPayloadBid_builder_index(%r14), %rax   # builder = state.builders[signed_bid.message.builder_index]
    cmp     (BeaconState_builders + 8)(%rbx), %rax
    jae     6f
    imul    $Builder__mem, %rax, %r15
    add     BeaconState_builders(%rbx), %r15
    add     %rbx, %r15
    movl    $DOMAIN_BEACON_BUILDER, L(%rsp) # get_domain(state, DOMAIN_BEACON_BUILDER)
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 16)(%rsp), %r8
    call    lantern_get_domain
    test    %rax, %rax
    jnz     7f
    ADDRESS %rdi, lantern_type_ExecutionPayloadBid  # signing_root = compute_signing_root(signed_bid.message, domain)
    mov     %r14, %rsi
    lea     (L + 16)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 72)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     7f
    movq    $56, (L + 48)(%rsp)
    movq    $24, (L + 56)(%rsp)
    movq    $32, (L + 64)(%rsp)
    lea     Builder_pubkey(%r15), %rdi      # bls.Verify(builder.pubkey, signing_root, signed_bid.signature)
    lea     (L + 48)(%rsp), %rsi
    lea     SignedExecutionPayloadBid_signature(%rbp), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 112
6:  mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    LEAVE 112
SPEC_END verify_execution_payload_bid_signature

/*
 * (state, signed_envelope, config, scratch, valid). rbx state, rbp signed envelope, r12 scratch, r13 out,
 * r14 the envelope, r15 the signer's pubkey. Locals: L domain type, L+8 epoch, L+16 domain (32),
 * L+48 message (24 + 32, the signing root at L+72).
 */
SPEC_FUNCTION verify_execution_payload_envelope_signature
    ENTER 112
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rcx, %r12
    mov     %r8, %r13
    movq    $0, (%r13)
    PART    %r14, %rax, %rbp, SignedExecutionPayloadEnvelope_message
    mov     ExecutionPayloadEnvelope_builder_index(%r14), %rax
    cmp     $-1, %rax                       # builder_index == BUILDER_INDEX_SELF_BUILD:
    jne     1f
    mov     (BeaconState_latest_block_header + BeaconBlockHeader_proposer_index)(%rbx), %rax  # state.validators[latest_block_header.proposer_index].pubkey
    cmp     (BeaconState_validators + 8)(%rbx), %rax
    jae     6f
    VALIDATOR %r15, %rbx, %rax
    add     $Validator_pubkey, %r15
    jmp     2f
1:  cmp     (BeaconState_builders + 8)(%rbx), %rax      # else state.builders[builder_index].pubkey
    jae     6f
    imul    $Builder__mem, %rax, %r15
    add     BeaconState_builders(%rbx), %r15
    add     %rbx, %r15
    add     $Builder_pubkey, %r15
2:  movl    $DOMAIN_BEACON_BUILDER, L(%rsp) # get_domain(state, DOMAIN_BEACON_BUILDER)
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 16)(%rsp), %r8
    call    lantern_get_domain
    test    %rax, %rax
    jnz     7f
    ADDRESS %rdi, lantern_type_ExecutionPayloadEnvelope     # signing_root = compute_signing_root(signed_envelope.message, domain)
    mov     %r14, %rsi
    lea     (L + 16)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 72)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     7f
    movq    $56, (L + 48)(%rsp)
    movq    $24, (L + 56)(%rsp)
    movq    $32, (L + 64)(%rsp)
    mov     %r15, %rdi                      # bls.Verify(pubkey, signing_root, signed_envelope.signature)
    lea     (L + 48)(%rsp), %rsi
    lea     SignedExecutionPayloadEnvelope_signature(%rbp), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 112
6:  mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    LEAVE 112
SPEC_END verify_execution_payload_envelope_signature

/*
 * rbx state, rbp signed bid, r12 config, r13 scratch, r14 result, r15 scratch size, S7 the bid,
 * S8 builder index, S9 amount. Locals: L the answer, L+8 epoch, L+16 BlobParameters (16),
 * L+32 the builder index or state.slot - 1, L+40 the amount or a root (32), L+72 the payment's
 * proposer index.
 */
SPEC_FUNCTION process_execution_payload_bid
    ENTER 80
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    movq    $0, (%r14)
    mov     (%r13), %r15
    PART    %rax, %rcx, %rbp, SignedExecutionPayloadBid_message
    mov     %rax, S7(%rsp)
    mov     BeaconState_payload_expected_withdrawals(%rbx), %rcx    # room for the bid in state.latest_execution_payload_bid, before any change
    sub     BeaconState_latest_execution_payload_bid(%rbx), %rcx
    cmp     %rcx, (%rax)
    ja      9f
    mov     ExecutionPayloadBid_builder_index(%rax), %rcx
    mov     %rcx, S8(%rsp)
    mov     ExecutionPayloadBid_value(%rax), %rdx
    mov     %rdx, S9(%rsp)
    mov     $LANTERN_INVALID_PAYLOAD_BID, %eax
    cmp     $-1, %rcx                       # builder_index == BUILDER_INDEX_SELF_BUILD:
    jne     2f
    test    %rdx, %rdx                      # assert amount == 0
    jnz     6f
    cmpb    $0xc0, SignedExecutionPayloadBid_signature(%rbp)  # assert signed_bid.signature == bls.G2_POINT_AT_INFINITY
    jne     6f
    mov     $1, %ecx
1:  cmpb    $0, SignedExecutionPayloadBid_signature(%rbp,%rcx)
    jne     6f
    inc     %rcx
    cmp     $96, %rcx
    jb      1b
    jmp     3f
2:  mov     %rcx, (L + 32)(%rsp)            # assert is_active_builder(state, builder_index)
    mov     %rbx, %rdi
    lea     (L + 32)(%rsp), %rsi
    lea     L(%rsp), %rdx
    call    lantern_is_active_builder
    CHECK_STATUS %r14, 7f, 8f
    mov     $LANTERN_INVALID_PAYLOAD_BID, %eax
    cmpq    $0, L(%rsp)
    je      6f
    imul    $Builder__mem, S8(%rsp), %rcx   # assert state.builders[builder_index].version == PAYLOAD_BUILDER_VERSION
    add     BeaconState_builders(%rbx), %rcx
    cmpb    $PAYLOAD_BUILDER_VERSION, Builder_version(%rbx,%rcx)
    jne     6f
    mov     S9(%rsp), %rcx                  # assert can_builder_cover_bid(state, builder_index, amount)
    mov     %rcx, (L + 40)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 32)(%rsp), %rsi
    lea     (L + 40)(%rsp), %rdx
    lea     L(%rsp), %rcx
    call    lantern_can_builder_cover_bid
    CHECK_STATUS %r14, 7f, 8f
    mov     $LANTERN_INVALID_PAYLOAD_BID, %eax
    cmpq    $0, L(%rsp)
    je      6f
    mov     %r15, (%r13)                    # assert verify_execution_payload_bid_signature(state, signed_bid)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    lea     L(%rsp), %r8
    call    lantern_verify_execution_payload_bid_signature
    CHECK_STATUS %r14, 7f, 8f
    mov     $LANTERN_INVALID_PAYLOAD_BID, %eax
    cmpq    $0, L(%rsp)
    je      6f
3:  mov     BeaconState_slot(%rbx), %rax    # assert len(bid.blob_kzg_commitments) <= get_blob_parameters(epoch).max_blobs_per_block
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (L + 8)(%rsp)
    lea     (L + 8)(%rsp), %rdi
    mov     %r12, %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_get_blob_parameters
    mov     S7(%rsp), %rdx
    mov     (ExecutionPayloadBid_blob_kzg_commitments + 8)(%rdx), %rcx
    mov     $LANTERN_INVALID_PAYLOAD_BID, %eax
    cmp     (L + 24)(%rsp), %rcx
    ja      6f
    mov     ExecutionPayloadBid_slot(%rdx), %rcx
    cmp     BeaconState_slot(%rbx), %rcx    # assert bid.slot == state.slot
    jne     6f
    test    %rcx, %rcx                      # assert state.slot > GENESIS_SLOT
    jz      6f
    lea     ExecutionPayloadBid_parent_block_hash(%rdx), %rcx
    lea     BeaconState_latest_block_hash(%rbx), %rsi
    NE32    %rcx, %rsi, 6f                  # assert bid.parent_block_hash == state.latest_block_hash
    lea     ExecutionPayloadBid_block_hash(%rdx), %rsi
    NE32    %rcx, %rsi, 4f                  # assert bid.block_hash != bid.parent_block_hash
    jmp     6f
4:  mov     BeaconState_slot(%rbx), %rcx
    dec     %rcx
    mov     %rcx, (L + 32)(%rsp)
    mov     %rbx, %rdi                      # assert bid.parent_block_root == get_block_root_at_slot(state, state.slot - 1)
    lea     (L + 32)(%rsp), %rsi
    lea     (L + 40)(%rsp), %rdx
    call    lantern_get_block_root_at_slot
    CHECK_STATUS %r14, 7f, 8f
    mov     S7(%rsp), %rcx
    lea     ExecutionPayloadBid_parent_block_root(%rcx), %rcx
    lea     (L + 40)(%rsp), %rdx
    mov     $LANTERN_INVALID_PAYLOAD_BID, %eax
    NE32    %rcx, %rdx, 6f
    mov     %rbx, %rdi                      # assert bid.prev_randao == get_randao_mix(state, get_current_epoch(state))
    lea     (L + 8)(%rsp), %rsi
    lea     (L + 40)(%rsp), %rdx
    call    lantern_get_randao_mix
    mov     S7(%rsp), %rcx
    lea     ExecutionPayloadBid_prev_randao(%rcx), %rcx
    lea     (L + 40)(%rsp), %rdx
    mov     $LANTERN_INVALID_PAYLOAD_BID, %eax
    NE32    %rcx, %rdx, 6f
    cmpq    $0, S9(%rsp)                    # if amount > 0: record the pending payment
    je      5f
    mov     %rbx, %rdi
    lea     (L + 72)(%rsp), %rsi
    call    lantern_get_beacon_proposer_index
    mov     S7(%rsp), %rdx
    mov     ExecutionPayloadBid_slot(%rdx), %rax
    and     $(SLOTS_PER_EPOCH - 1), %eax
    add     $SLOTS_PER_EPOCH, %rax          # builder_pending_payments[SLOTS_PER_EPOCH + bid.slot % SLOTS_PER_EPOCH]
    imul    $BuilderPendingPayment__mem, %rax, %rax
    lea     BeaconState_builder_pending_payments(%rbx,%rax), %rax
    movq    $0, BuilderPendingPayment_weight(%rax)
    movdqu  ExecutionPayloadBid_fee_recipient(%rdx), %xmm0
    movdqu  %xmm0, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_fee_recipient)(%rax)
    mov     (ExecutionPayloadBid_fee_recipient + 16)(%rdx), %ecx
    mov     %ecx, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_fee_recipient + 16)(%rax)
    movl    $0, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_fee_recipient + 20)(%rax)    # padding
    mov     S9(%rsp), %rcx
    mov     %rcx, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_amount)(%rax)
    mov     S8(%rsp), %rcx
    mov     %rcx, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_builder_index)(%rax)
    mov     (L + 72)(%rsp), %rcx
    mov     %rcx, BuilderPendingPayment_proposer_index(%rax)
5:  mov     S7(%rsp), %rsi                  # state.latest_execution_payload_bid = bid, in the room checked first
    mov     (%rsi), %rdx
    mov     BeaconState_latest_execution_payload_bid(%rbx), %rdi
    add     %rbx, %rdi
    call    lantern_copy
8:  xor     %eax, %eax
7:  mov     %r15, (%r13)
    LEAVE 80
6:  mov     %rax, (%r14)
    jmp     8b
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     7b
SPEC_END process_execution_payload_bid
.endif
