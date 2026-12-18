/*
 * The node's work on one fork, x86-64: decode SSZ bytes with the fork's types, then call the
 * fork's fork choice functions. lantern_node_run (node.s, in the common object) calls these
 * exports for the fork of the block or message. Requirements: docs/reference/node.md.
 */

/* The node reads the slot of a state of any fork at NODE_STATE_SLOT. */
.if BeaconState_slot - NODE_STATE_SLOT
.error "BeaconState_slot is not NODE_STATE_SLOT"
.endif
.if BeaconState_current_justified_checkpoint - BeaconState_previous_justified_checkpoint - 40 || BeaconState_finalized_checkpoint - BeaconState_current_justified_checkpoint - 40
.error "the checkpoints of BeaconState do not follow each other"
.endif
.if BeaconState_latest_block_header - NODE_STATE_HEADER || BeaconBlock_state_root - NODE_BLOCK_STATE_ROOT
.error "BeaconState_latest_block_header or BeaconBlock_state_root is not the common offset"
.endif
.if BeaconState_genesis_validators_root - NODE_STATE_GVR
.error "BeaconState_genesis_validators_root is not NODE_STATE_GVR"
.endif

.if FORK == FORK_BELLATRIX
/* Table, root query, output index. */
LOCAL_FUNCTION lantern_node_pow_block
    UNWIND_END_PROLOGUE
    ROOT_LOOKUP
END_FUNCTION lantern_node_pow_block
.endif


.if FORK >= FORK_GLOAS
/* The NODE_BID_BYTES at dst of the ExecutionPayloadBid value at bid: parent_block_hash, block_hash, builder_index; xmm0, xmm1, r11. */
.macro BID_FIELDS dst, bid
    lea     ExecutionPayloadBid_parent_block_hash(\bid), %r11
    COPY32  \dst, %r11
    lea     ExecutionPayloadBid_block_hash(\bid), %r11
    movdqu  (%r11), %xmm0
    movdqu  16(%r11), %xmm1
    movdqu  %xmm0, 32(\dst)
    movdqu  %xmm1, 48(\dst)
    mov     ExecutionPayloadBid_builder_index(\bid), %r11
    mov     %r11, 64(\dst)
.endm
.endif

/*
 * (store, node, data, state, options, scratch, result): on_block of the SignedBeaconBlock in
 * data, with a BlockOptions of its own at L: the first 40 bytes of options, then the PowBlocks.
 * Bellatrix: pow_block and pow_parent from the PowBlocks of the node.
 * rbx store, rbp data then the block, r12 state, r13 options, r14 scratch, r15 result, S7 node,
 * S8 the scratch size, restored on return, S9 the PowBlock.
 */
SPEC_FUNCTION node_import
    ENTER 304
    mov     %rdi, %rbx
    mov     %rsi, S7(%rsp)
    mov     %rdx, %rbp
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    mov     (304 + 96)(%rsp), %r15          # the seventh argument
    mov     (%r14), %rax
    mov     %rax, S8(%rsp)
    movq    $0, (%r15)
    lea     L(%rsp), %rdi                   # a BlockOptions of its own: options, then the PowBlocks
    mov     %r13, %rsi
    mov     $BlockOptions_pow_block, %edx
    call    lantern_copy
    movq    $0, (L + BlockOptions_has_pow_block)(%rsp)
    movq    $0, (L + BlockOptions_has_pow_parent)(%rsp)
    lea     L(%rsp), %r13
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
    mov     %rbp, %rsi
    mov     %r14, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rdx, %rbp
.if FORK == FORK_BELLATRIX
    PART    %rcx, %rax, %rbp, SignedBeaconBlock_message     # get_pow_block(payload.parent_hash) and its parent
    PART    %rdx, %rax, %rcx, BeaconBlock_body
    PART    %rcx, %rax, %rdx, BeaconBlockBody_execution_payload
    mov     S7(%rsp), %rdi
    lea     ExecutionPayload_parent_hash(%rcx), %rsi
    FIND_ROOT_ROW lantern_node_pow_block, Node_pow_blocks, POW_BLOCK_BYTES, (L + 240)
    test    %rax, %rax
    jz      1f
    mov     %rax, S9(%rsp)
    movq    $1, BlockOptions_has_pow_block(%r13)
    lea     BlockOptions_pow_block(%r13), %rdi
    mov     %rax, %rsi
    mov     $POW_BLOCK_BYTES, %edx
    call    lantern_copy
    mov     S7(%rsp), %rdi
    mov     S9(%rsp), %rsi
    add     $PowBlock_parent_hash, %rsi
    FIND_ROOT_ROW lantern_node_pow_block, Node_pow_blocks, POW_BLOCK_BYTES, (L + 240)
    test    %rax, %rax
    jz      1f
    movq    $1, BlockOptions_has_pow_parent(%r13)
    lea     BlockOptions_pow_parent(%r13), %rdi
    mov     %rax, %rsi
    mov     $POW_BLOCK_BYTES, %edx
    call    lantern_copy
1:
.endif
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    mov     %r15, %r9
    call    lantern_on_block
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r15)
    xor     %eax, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r14)
    LEAVE 304
SPEC_END node_import

.if FORK >= FORK_GLOAS
/*
 * (store, data, state, options, scratch, result): on_execution_payload_envelope of the
 * SignedExecutionPayloadEnvelope in data, with state the post-state of its block and options its
 * payload_status and data_available (node.md, lantern_node_import_envelope). rbx store, rbp the
 * envelope, r12 state, r13 options, r14 scratch, r15 result, S8 the scratch size, restored on
 * return.
 */
SPEC_FUNCTION node_import_envelope
    ENTER 0
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    mov     (%r14), %rax
    mov     %rax, S8(%rsp)
    movq    $0, (%r15)
    ADDRESS %rdi, lantern_type_SignedExecutionPayloadEnvelope
    mov     %rbp, %rsi
    mov     %r14, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rdx, %rsi
    mov     %rbx, %rdi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    mov     %r15, %r9
    call    lantern_on_execution_payload_envelope
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r15)
    xor     %eax, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r14)
    LEAVE 0
SPEC_END node_import_envelope

/*
 * (store, data, state, scratch, result): on_payload_attestation_message of the
 * PayloadAttestationMessage in data from the wire, with state the post-state of its block
 * (node.md, lantern_node_ptc_message). rbx store, rbp data, r12 state, r14 scratch, r15 result,
 * S8 the scratch size, restored on return. Locals: L is_from_block 0.
 */
SPEC_FUNCTION node_ptc_message
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r14
    mov     %r8, %r15
    mov     (%r14), %rax
    mov     %rax, S8(%rsp)
    movq    $0, (%r15)
    movq    $0, L(%rsp)
    ADDRESS %rdi, lantern_type_PayloadAttestationMessage
    mov     %rbp, %rsi
    mov     %r14, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rdx, %rsi
    mov     %rbx, %rdi
    lea     L(%rsp), %rdx
    mov     %r12, %rcx
    mov     %r14, %r8
    mov     %r15, %r9
    call    lantern_on_payload_attestation_message
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r15)
    xor     %eax, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r14)
    LEAVE 16
SPEC_END node_ptc_message

.set PREPARE_REQUESTS_ROOM, (ExecutionRequests__fixed + 15) / 16 * 16

/*
 * (store, prepare, state, data, scratch, out): the PayloadAttributes of prepare_execution_payload
 * (gloas validator.md) at out, of state at the proposal slot (a copy the call changes) and the
 * NodePrepare prepare (node.md, lantern_node_payload_attributes). rbx store, rbp prepare, r12
 * state, r13 data, r14 scratch, r15 out, S8 the scratch size, restored on return, S9 requests.
 * Locals: L a SeenRoot (128), L+128 ExecutionRequests.empty().
 */
SPEC_FUNCTION node_payload_attributes
    ENTER (128 + PREPARE_REQUESTS_ROOM + 48)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    mov     (%r14), %rax
    mov     %rax, S8(%rsp)
    movq    $0, S9(%rsp)
    movq    $0, NodePrepare_full(%rbp)
    mov     %rbx, %rdi                      # lantern_node_build_on_full(store, head, state.slot)
    lea     NodePrepare_head(%rbp), %rsi
    lea     BeaconState_slot(%r12), %rdx
    call    lantern_node_build_on_full
    test    %rax, %rax
    jz      3f
    mov     NodePrepare_head(%rbp), %rcx    # a head of a slot before gloas: its requests ExecutionRequests.empty()
    NODE    %rcx, %rbx, %rcx
    mov     BlockNode_slot(%rcx), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     (Store_config + CONFIG_GLOAS_FORK_EPOCH)(%rbx), %rax
    jae     1f
    lea     (L + 128)(%rsp), %rdi
    mov     $PREPARE_REQUESTS_ROOM, %esi
    ZERO_ALIGNED %rdi, %rsi, (L + 128 + PREPARE_REQUESTS_ROOM)
    mov     $ExecutionRequests__fixed, %eax
    mov     %rax, (L + 128)(%rsp)
    .irp f, deposits, withdrawals, consolidations, builder_deposits, builder_exits
    mov     %rax, (L + 128 + ExecutionRequests_\f)(%rsp)
    .endr
    lea     (L + 128)(%rsp), %rax
    mov     %rax, S9(%rsp)
    jmp     2f
1:  test    %r13, %r13                      # on full: the execution_requests of the head's envelope in data
    jz      7f
    ADDRESS %rdi, lantern_type_SignedExecutionPayloadEnvelope
    mov     %r13, %rsi
    mov     %r14, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      6f
    PART    %rcx, %rax, %rdx, SignedExecutionPayloadEnvelope_message
    PART    %rdx, %rax, %rcx, ExecutionPayloadEnvelope_execution_requests
    mov     %rdx, S9(%rsp)
2:  movq    $1, NodePrepare_full(%rbp)
3:  lea     L(%rsp), %rdi                   # the preferences for (state.slot, get_shuffling_dependent_root(store, head.root, epoch))
    mov     $SeenRoot__mem, %esi
    ZERO_ALIGNED %rdi, %rsi, (L + 128 + PREPARE_REQUESTS_ROOM)
    movq    $SEEN_ROOT_PREFERENCES, (L + SeenRoot_kind)(%rsp)
    mov     BeaconState_slot(%r12), %rdx
    mov     %rdx, (L + SeenRoot_slot)(%rsp)
    shr     $LOG2_SLOTS_PER_EPOCH, %rdx     # compute_shuffling_dependent_slot(epoch)
    sub     $MIN_SEED_LOOKAHEAD, %rdx
    jnc     11f
    xor     %edx, %edx
11: shl     $LOG2_SLOTS_PER_EPOCH, %rdx
    sub     $1, %rdx
    adc     $0, %rdx
    mov     %rbx, %rdi
    mov     NodePrepare_head(%rbp), %rsi
    ANCESTOR_AT (L + 128 + PREPARE_REQUESTS_ROOM)
    test    %rax, %rax
    jnz     4f                              # an ancestor before the store: no preferences
    NODE    %rcx, %rbx, %rdx
    lea     (L + SeenRoot_root)(%rsp), %rax
    add     $BlockNode_root, %rcx
    COPY32  %rax, %rcx
    mov     NodePrepare_seen(%rbp), %rdi
    lea     L(%rsp), %rsi
    FIND_SEEN_ROOT (L + 128 + PREPARE_REQUESTS_ROOM)
    test    %rax, %rax
    jz      4f
    mov     SeenRoot_value(%rax), %rcx      # its target_gas_limit and fee_recipient
    mov     %rcx, NodePrepare_target_gas_limit(%rbp)
    mov     SeenRoot_fee_recipient(%rax), %rcx
    mov     %rcx, NodePrepare_fee_recipient(%rbp)
    mov     (SeenRoot_fee_recipient + 8)(%rax), %rcx
    mov     %rcx, (NodePrepare_fee_recipient + 8)(%rbp)
    mov     (SeenRoot_fee_recipient + 16)(%rax), %ecx
    mov     %rcx, (NodePrepare_fee_recipient + 16)(%rbp)
    jmp     5f
4:  PART    %rcx, %rax, %r12, BeaconState_latest_execution_payload_bid  # else the parent bid's gas_limit
    mov     ExecutionPayloadBid_gas_limit(%rcx), %rcx
    mov     %rcx, NodePrepare_target_gas_limit(%rbp)
5:  mov     %r12, %rdi                      # get_payload_attributes(state, preferences, config, scratch, out, requests)
    lea     NodePrepare_fee_recipient(%rbp), %rsi
    lea     Store_config(%rbx), %rdx
    mov     %r14, %rcx
    mov     %r15, %r8
    mov     S9(%rsp), %r9
    call    lantern_get_payload_attributes
    jmp     99f
6:  mov     $LANTERN_INVALID_ENCODING, %eax
    jmp     99f
7:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r14)
    LEAVE (128 + PREPARE_REQUESTS_ROOM + 48)
SPEC_END node_payload_attributes

/*
 * (store, head, slot) -> rax: node.md, lantern_node_build_on_full. 1 for a head whose block's
 * epoch is before GLOAS_FORK_EPOCH; else should_build_on_full(store, head, slot).
 */
SPEC_FUNCTION node_build_on_full
    FRAME 288
    mov     (%rsi), %rcx
    NODE    %r9, %rdi, %rcx
    mov     BlockNode_slot(%r9), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     (Store_config + CONFIG_GLOAS_FORK_EPOCH)(%rdi), %rax
    jb      1f
    mov     8(%rsi), %r8
    mov     (%rdx), %rdx
    BUILD_ON_FULL 8f
    UNFRAME 288
8:  xor     %eax, %eax
    UNFRAME 288
1:  mov     $1, %eax
    UNFRAME 288
SPEC_END node_build_on_full

/*
 * (body, json, scratch, out): node.md, lantern_node_builder_config. rbx body, rbp json, r12
 * scratch, r13 out, S7 the scratch size. Locals: L a JsonFault (128).
 */
SPEC_FUNCTION node_builder_config
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     (%r12), %rax
    mov     %rax, S7(%rsp)
    movq    $24, 8(%r13)
    movq    $0, 16(%r13)
    test    %rbp, %rbp
    jz      1f
    ADDRESS %rdi, lantern_type_BuilderConfig  # JSON: its SSZ bytes
    mov     %rbx, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    lea     L(%rsp), %r8
    CALL_GLOBAL lantern_json_decode
    mov     S7(%rsp), %rcx
    mov     %rcx, (%r12)
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      9f
    test    %rax, %rax
    jnz     8f
    jmp     2f
1:  mov     16(%rbx), %rdx                  # SSZ: the bytes as they are
    lea     24(%rdx), %rax
    cmp     (%r13), %rax
    ja      9f
    mov     %rdx, 16(%r13)
    lea     24(%r13), %rdi
    mov     8(%rbx), %rsi
    add     %rbx, %rsi
    call    lantern_copy
2:  ADDRESS %rdi, lantern_type_BuilderConfig  # a value of the type
    mov     %r13, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    mov     S7(%rsp), %rcx
    mov     %rcx, (%r12)
    cmp     $1, %rax
    je      9f
    test    %rax, %rax
    jnz     8f
    mov     $LANTERN_OK, %eax
    LEAVE 128
8:  mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE 128
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 128
SPEC_END node_builder_config
.endif

/*
 * (data, scratch, root, result, blobs, bid): hash_tree_root of the message of the SignedBeaconBlock
 * in data, the length of its body's blob_kzg_commitments (0 before deneb; gloas: of the bid's), and
 * the bid's NODE_BID_BYTES into bid (gloas: parent_block_hash, block_hash, builder_index; zero
 * bytes before). rbp data, r12 scratch, r13 root, r14 result, r15 blobs, rbx bid, S8 the scratch
 * size, restored on return.
 */
SPEC_FUNCTION node_block_root
    ENTER 0
    mov     %rdi, %rbp
    mov     %rsi, %r12
    mov     %rdx, %r13
    mov     %rcx, %r14
    mov     %r8, %r15
    mov     %r9, %rbx
    mov     (%r12), %rax
    mov     %rax, S8(%rsp)
    movq    $0, (%r14)
    movq    $0, (%r15)
    pxor    %xmm0, %xmm0
    movdqu  %xmm0, (%rbx)
    movdqu  %xmm0, 16(%rbx)
    movdqu  %xmm0, 32(%rbx)
    movdqu  %xmm0, 48(%rbx)
    movq    $0, 64(%rbx)
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    PART    %rsi, %rax, %rdx, SignedBeaconBlock_message
.if FORK >= FORK_GLOAS
    PART    %rcx, %rax, %rsi, BeaconBlock_body
    PART    %rdi, %rax, %rcx, BeaconBlockBody_signed_execution_payload_bid
    PART    %rcx, %rax, %rdi, SignedExecutionPayloadBid_message
    mov     (ExecutionPayloadBid_blob_kzg_commitments + 8)(%rcx), %rax
    mov     %rax, (%r15)
    BID_FIELDS %rbx, %rcx
.elseif FORK >= FORK_DENEB
    PART    %rcx, %rax, %rsi, BeaconBlock_body
    mov     (BeaconBlockBody_blob_kzg_commitments + 8)(%rcx), %rax
    mov     %rax, (%r15)
.endif
    ADDRESS %rdi, lantern_type_BeaconBlock
    mov     %r12, %rdx
    mov     %r13, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    je      8f
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r14)
    xor     %eax, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 0
SPEC_END node_block_root

/*
 * (data, scratch, root) -> status: hash_tree_root of the AttestationData at data, its 128 SSZ
 * bytes, into root. scratch for ssz_hash_tree_root.
 */
SPEC_FUNCTION node_data_root
    FRAME 0
    mov     %rdx, %rcx
    mov     %rsi, %rdx
    mov     %rdi, %rsi
    ADDRESS %rdi, lantern_type_AttestationData
    CALL_GLOBAL ssz_hash_tree_root
    cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    jne     1f
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
1:  UNFRAME 0
SPEC_END node_data_root
.if AttestationData__mem != 128 || AttestationData__ssz != 128
.error "node_data_root: an AttestationData value is its 128 SSZ bytes"
.endif

/*
 * (data, scratch, out): the SignedBeaconBlockHeader of the SignedBeaconBlock in data: the message's
 * slot, proposer_index, parent_root, state_root, hash_tree_root of its body, and the signature.
 * rbp data, r12 scratch, r13 out, r14 the block, r15 its message, S8 the scratch size, restored.
 */
SPEC_FUNCTION node_block_header
    ENTER 0
    mov     %rdi, %rbp
    mov     %rsi, %r12
    mov     %rdx, %r13
    mov     (%r12), %rax
    mov     %rax, S8(%rsp)
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rdx, %r14
    PART    %r15, %rax, %r14, SignedBeaconBlock_message
    mov     BeaconBlock_slot(%r15), %rax
    mov     %rax, (%r13)
    mov     BeaconBlock_proposer_index(%r15), %rax
    mov     %rax, 8(%r13)
    lea     16(%r13), %rdi
    lea     BeaconBlock_parent_root(%r15), %rsi
    mov     $32, %edx
    call    lantern_copy
    lea     48(%r13), %rdi
    lea     BeaconBlock_state_root(%r15), %rsi
    mov     $32, %edx
    call    lantern_copy
    lea     112(%r13), %rdi
    lea     SignedBeaconBlock_signature(%r14), %rsi
    mov     $96, %edx
    call    lantern_copy
    PART    %rsi, %rax, %r15, BeaconBlock_body  # body_root
    ADDRESS %rdi, lantern_type_BeaconBlockBody
    mov     %r12, %rdx
    lea     80(%r13), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     8f
    xor     %eax, %eax
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  mov     $LANTERN_INVALID_ENCODING, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 0
SPEC_END node_block_header

/* (state, out): the previous_justified, current_justified and finalized checkpoints of the state. */
/* The three adjacent Checkpoints occupy exactly fifteen aligned words.
 * Inline the fixed-length copy. State and output do not overlap. */
SPEC_LEAF node_state_checkpoints
.if (BeaconState_current_justified_checkpoint - BeaconState_previous_justified_checkpoint) != 40
    .error "non-contiguous justified checkpoints"
.endif
.if (BeaconState_finalized_checkpoint - BeaconState_previous_justified_checkpoint) != 80
    .error "non-contiguous finalized checkpoint"
.endif
    .irp    pos, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112
    mov     (BeaconState_previous_justified_checkpoint + \pos)(%rdi), %rax
    mov     %rax, \pos(%rsi)
    .endr
    RETURN_OK
SPEC_END node_state_checkpoints

/*
 * (state, config, scratch, out): lantern_node_proposers (node.md): the dependent root of the epoch
 * of the state's slot, then its proposers. rbx state, rbp config, r12 scratch, r13 out, r15 the
 * scratch size, restored. Locals: L the epoch, L+8 the slot - 1, L+16 the latest_block_header (112).
 */
SPEC_FUNCTION node_proposers
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     (%r12), %r15
    mov     $LANTERN_INVALID_SLOT, %eax
    testq   $(SLOTS_PER_EPOCH - 1), BeaconState_slot(%rbx)
    jnz     99f
    NEED_SCRATCH %r12, %rbx, 2, 8f
    mov     BeaconState_slot(%rbx), %rax
    mov     %rax, %rcx
    shr     $LOG2_SLOTS_PER_EPOCH, %rcx
    mov     %rcx, L(%rsp)
    test    %rax, %rax
    jz      2f
    dec     %rax                            /* get_block_root_at_slot(state, slot - 1) */
    mov     %rax, (L + 8)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    mov     %r13, %rdx
    call    lantern_get_block_root_at_slot
    test    %rax, %rax
    jnz     99f
    jmp     3f
2:  lea     (L + 16)(%rsp), %rdi            /* slot 0: hash_tree_root of the latest_block_header, its state_root the state's when zero */
    lea     BeaconState_latest_block_header(%rbx), %rsi
    mov     $BeaconBlockHeader__mem, %edx
    call    lantern_copy
    mov     (L + 16 + BeaconBlockHeader_state_root)(%rsp), %rax
    or      (L + 16 + BeaconBlockHeader_state_root + 8)(%rsp), %rax
    or      (L + 16 + BeaconBlockHeader_state_root + 16)(%rsp), %rax
    or      (L + 16 + BeaconBlockHeader_state_root + 24)(%rsp), %rax
    jnz     21f
    mov     %rbx, %rdi
    mov     CONFIG_STATE_CACHE(%rbp), %rsi
    mov     %r12, %rdx
    lea     (L + 16 + BeaconBlockHeader_state_root)(%rsp), %rcx
    call    lantern_state_root
    test    %rax, %rax
    jnz     99f
21: ADDRESS %rdi, lantern_type_BeaconBlockHeader
    lea     (L + 16)(%rsp), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     8f
3:
.if FORK >= FORK_FULU
    lea     32(%r13), %rdi                  /* the proposers: the first SLOTS_PER_EPOCH of proposer_lookahead */
    lea     BeaconState_proposer_lookahead(%rbx), %rsi
    mov     $(8 * SLOTS_PER_EPOCH), %edx
    call    lantern_copy
    mov     (BeaconState_validators + 8)(%rbx), %rcx    /* each names a validator */
    xor     %edx, %edx
    mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
4:  cmp     %rcx, 32(%r13,%rdx,8)
    jae     99f
    inc     %rdx
    cmp     $SLOTS_PER_EPOCH, %rdx
    jb      4b
    xor     %eax, %eax
.else
    mov     %rbx, %rdi                      /* the proposers: get_beacon_proposer_indices of the epoch */
    lea     L(%rsp), %rsi
    mov     %r12, %rdx
    lea     32(%r13), %rcx
    call    lantern_get_beacon_proposer_indices
.endif
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
99: mov     %r15, (%r12)
    LEAVE 128
SPEC_END node_proposers

/*
 * (state, config, scratch, out): lantern_node_event_roots (node.md): the block root, the state root,
 * and the previous and current duty dependent roots of a block's post-state. rbx state, rbp config,
 * r12 scratch, r13 out, r14 which dependent root, r15 the scratch size, restored. Locals: L a slot,
 * L+8 its place, L+16 the latest_block_header (112).
 */
SPEC_FUNCTION node_event_roots
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     (%r12), %r15
    NEED_SCRATCH %r12, %rbx, 2, 8f
    lea     (L + 16)(%rsp), %rdi            # the header, its state_root the state's when zero
    lea     BeaconState_latest_block_header(%rbx), %rsi
    mov     $BeaconBlockHeader__mem, %edx
    call    lantern_copy
    mov     (L + 16 + BeaconBlockHeader_state_root)(%rsp), %rax
    or      (L + 16 + BeaconBlockHeader_state_root + 8)(%rsp), %rax
    or      (L + 16 + BeaconBlockHeader_state_root + 16)(%rsp), %rax
    or      (L + 16 + BeaconBlockHeader_state_root + 24)(%rsp), %rax
    jnz     1f
    mov     %rbx, %rdi
    mov     CONFIG_STATE_CACHE(%rbp), %rsi
    mov     %r12, %rdx
    lea     (L + 16 + BeaconBlockHeader_state_root)(%rsp), %rcx
    call    lantern_state_root
    test    %rax, %rax
    jnz     99f
1:  lea     32(%r13), %rdi
    lea     (L + 16 + BeaconBlockHeader_state_root)(%rsp), %rsi
    COPY32  %rdi, %rsi
    ADDRESS %rdi, lantern_type_BeaconBlockHeader    # the block root
    lea     (L + 16)(%rsp), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     8f
    xor     %r14d, %r14d                    # each dependent root: of the epoch before the state's (0), then of its epoch (1)
2:  mov     BeaconState_slot(%rbx), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    add     %r14, %rax
    mov     %r14, %rcx
    shl     $5, %rcx
    lea     64(%r13,%rcx), %rcx
    mov     %rcx, (L + 8)(%rsp)
    cmp     $2, %rax                        # get_block_root_at_slot(state, compute_start_slot_at_epoch(e) - 1), e = rax - 1
    jb      3f
    dec     %rax
    shl     $LOG2_SLOTS_PER_EPOCH, %rax
    dec     %rax
    mov     %rax, L(%rsp)
    jmp     31f
3:  cmpq    $0, BeaconState_slot(%rbx)      # on underflow, the genesis block root
    je      32f
    movq    $0, L(%rsp)
31: mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    mov     (L + 8)(%rsp), %rdx
    call    lantern_get_block_root_at_slot
    test    %rax, %rax
    jnz     99f
    jmp     4f
32: mov     (L + 8)(%rsp), %rdi
    COPY32  %rdi, %r13
4:  inc     %r14
    cmp     $2, %r14
    jb      2b
    xor     %eax, %eax
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
99: mov     %r15, (%r12)
    LEAVE 128
SPEC_END node_event_roots

.if BeaconState_state_roots != NODE_STATE_STATE_ROOTS || BeaconState_fork != NODE_STATE_FORK
.error "nodehooks: NODE_STATE_STATE_ROOTS or NODE_STATE_FORK is not the state's"
.endif
.if BeaconState_validators != NODE_STATE_VALIDATORS || BeaconState_balances != NODE_STATE_BALANCES || Validator__mem != NODE_VALIDATOR_MEM
.error "nodehooks: NODE_STATE_VALIDATORS, NODE_STATE_BALANCES or NODE_VALIDATOR_MEM is not the state's"
.endif
.if Validator_withdrawal_credentials != NODE_VALIDATOR_CREDENTIALS || Validator_effective_balance != NODE_VALIDATOR_EFFECTIVE_BALANCE || Validator_slashed != NODE_VALIDATOR_SLASHED
.error "nodehooks: a NODE_VALIDATOR_* offset is not the Validator's"
.endif
.if Validator_activation_eligibility_epoch != NODE_VALIDATOR_ELIGIBILITY || Validator_activation_epoch != NODE_VALIDATOR_ACTIVATION || Validator_exit_epoch != NODE_VALIDATOR_EXIT || Validator_withdrawable_epoch != NODE_VALIDATOR_WITHDRAWABLE
.error "nodehooks: a NODE_VALIDATOR_* epoch offset is not the Validator's"
.endif

/*
 * (state, config, index, scratch, out) -> rax: the AttestationData of the state's slot, its 128 SSZ
 * bytes in out (node.md, lantern_node_attestation_data). rbx the state, r12 the index, r13 out.
 * Locals: L lantern_node_event_roots's out (128).
 */
SPEC_FUNCTION node_attestation_data
    ENTER 128
    mov     %rdi, %rbx
    mov     %rdx, %r12
    mov     %r8, %r13
    mov     %rcx, %rdx
    lea     L(%rsp), %rcx
    call    lantern_node_event_roots
    test    %rax, %rax
    jnz     9f
    mov     BeaconState_slot(%rbx), %rax    # slot, index
    mov     %rax, (%r13)
.if FORK >= FORK_ELECTRA
    xor     %r12d, %r12d
.endif
    mov     %r12, 8(%r13)
    lea     16(%r13), %rdi                  # beacon_block_root
    lea     L(%rsp), %rsi
    mov     $32, %edx
    call    lantern_copy
    lea     48(%r13), %rdi                  # source: current_justified_checkpoint
    lea     BeaconState_current_justified_checkpoint(%rbx), %rsi
    mov     $40, %edx
    call    lantern_copy
    mov     BeaconState_slot(%rbx), %rax    # target: the epoch, and its boundary block's root
    mov     %rax, %rcx
    shr     $LOG2_SLOTS_PER_EPOCH, %rcx
    mov     %rcx, 88(%r13)
    shl     $LOG2_SLOTS_PER_EPOCH, %rcx
    lea     L(%rsp), %rsi
    cmp     %rax, %rcx
    je      1f
    and     $(SLOTS_PER_HISTORICAL_ROOT - 1), %ecx
    shl     $5, %rcx
    lea     BeaconState_block_roots(%rbx,%rcx), %rsi
1:  lea     96(%r13), %rdi
    mov     $32, %edx
    call    lantern_copy
    xor     %eax, %eax
9:  LEAVE 128
SPEC_END node_attestation_data

/*
 * (state, config, ids, scratch, out) -> rax: the committee assignments of the ids in the epoch of
 * the state at its first slot (node.md, lantern_node_attester_duties). rbx the state, rbp the
 * config, r12 the items, r13 scratch, r14 out, r15 the items' count; S7 a bit for each validator an
 * item names and S8 a committee's list, both at the end of scratch; S9 a member's place. Locals: L
 * the epoch, L+8 the committees at a slot, L+16 the validators, L+24 the scratch's size, L+32 a
 * slot, L+40 a committee index, L+64 lantern_node_event_roots's out (128).
 */
SPEC_FUNCTION node_attester_duties
    ENTER (192 + 16)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     8(%rdx), %r12
    add     %rdx, %r12
    mov     16(%rdx), %r15
    shr     $6, %r15
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     BeaconState_slot(%rbx), %rax    # the first slot of an epoch
    test    $(SLOTS_PER_EPOCH - 1), %eax
    jnz     95f
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, L(%rsp)
    mov     (%r13), %rax
    mov     %rax, (L + 24)(%rsp)
    mov     %rbx, %rdi                      # the dependent root: the previous duty dependent root
    mov     %rbp, %rsi
    mov     %r13, %rdx
    lea     (L + 64)(%rsp), %rcx
    call    lantern_node_event_roots
    test    %rax, %rax
    jnz     99f
    mov     %r14, %rdi
    lea     (L + 128)(%rsp), %rsi
    mov     $32, %edx
    call    lantern_copy
    mov     %rbx, %rdi                      # the committees at a slot
    lea     L(%rsp), %rsi
    mov     CONFIG_COMMITTEE_CACHE(%rbp), %rdx
    mov     %r13, %rcx
    lea     (L + 8)(%rsp), %r8
    call    lantern_get_committee_count_per_slot
    test    %rax, %rax
    jnz     99f
    mov     (L + 8)(%rsp), %rax
    mov     %rax, 32(%r14)
    lea     40(%r14), %rdi                  # no assignment yet
    imul    $48, %r15, %rsi
    ZERO_SPAN %rdi, %rsi, (L + 192)
    mov     (BeaconState_validators + 8)(%rbx), %rax    # the bits and a committee's list at the end of scratch, S(2) before them
    mov     %rax, (L + 16)(%rsp)
    lea     63(%rax), %rcx
    shr     $6, %rcx
    shl     $3, %rcx
    mov     (L + 8)(%rsp), %rsi
    imul    $SLOTS_PER_EPOCH, %rsi, %rsi
    xor     %edx, %edx
    div     %rsi
    lea     1(%rax), %rdx
    shl     $3, %rdx
    add     $LIST_FIXED, %rdx
    lea     (%rcx,%rdx), %r8
    mov     (L + 16)(%rsp), %rax
    shl     $3, %rax
    add     $LIST_FIXED, %rax
    shl     $1, %rax
    add     $LANTERN_SCRATCH_FIXED, %rax
    add     %r8, %rax
    mov     (%r13), %r9
    cmp     %rax, %r9
    jb      97f
    sub     %r8, %r9
    mov     %r9, (%r13)
    lea     (%r13,%r9), %rdi
    mov     %rdi, S7(%rsp)
    lea     (%rdi,%rcx), %rax
    mov     %rax, S8(%rsp)
    mov     %rdx, (%rax)
    movq    $LIST_FIXED, LIST_OFFSET(%rax)
    movq    $0, LIST_COUNT(%rax)
    mov     %rcx, %rsi
    ZERO_SPAN %rdi, %rsi, (L + 192)
    xor     %ecx, %ecx                      # a bit for each item's index
1:  cmp     %r15, %rcx
    jae     2f
    mov     %rcx, %rax
    shl     $6, %rax
    mov     8(%r12,%rax), %rax
    cmp     (L + 16)(%rsp), %rax
    jae     11f
    mov     S7(%rsp), %rdx
    bts     %rax, (%rdx)
11: inc     %rcx
    jmp     1b
2:  mov     L(%rsp), %rax                   # each committee of each slot of the epoch
    shl     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (L + 32)(%rsp)
3:  movq    $0, (L + 40)(%rsp)
4:  mov     %rbx, %rdi
    lea     (L + 32)(%rsp), %rsi
    lea     (L + 40)(%rsp), %rdx
    mov     CONFIG_COMMITTEE_CACHE(%rbp), %rcx
    mov     %r13, %r8
    mov     S8(%rsp), %r9
    call    lantern_get_beacon_committee
    test    %rax, %rax
    jnz     98f
    movq    $0, S9(%rsp)
5:  mov     S9(%rsp), %rcx
    mov     S8(%rsp), %rdx
    cmp     LIST_COUNT(%rdx), %rcx
    jae     7f
    mov     LIST_FIXED(%rdx,%rcx,8), %rax   # a member an item names: each such item's assignment
    mov     S7(%rsp), %rsi
    bt      %rax, (%rsi)
    jnc     6f
    xor     %r8d, %r8d
51: cmp     %r15, %r8
    jae     6f
    mov     %r8, %r9
    shl     $6, %r9
    cmp     8(%r12,%r9), %rax
    jne     52f
    imul    $48, %r8, %r9
    lea     40(%r14,%r9), %r9
    movq    $1, (%r9)
    mov     (L + 32)(%rsp), %r10
    mov     %r10, 8(%r9)
    mov     (L + 40)(%rsp), %r10
    mov     %r10, 16(%r9)
    mov     LIST_COUNT(%rdx), %r10
    mov     %r10, 24(%r9)
    mov     %rcx, 32(%r9)
    mov     %rax, 40(%r9)
52: inc     %r8
    jmp     51b
6:  incq    S9(%rsp)
    jmp     5b
7:  mov     (L + 40)(%rsp), %rax            # the next committee, then the next slot
    inc     %rax
    mov     %rax, (L + 40)(%rsp)
    cmp     (L + 8)(%rsp), %rax
    jb      4b
    mov     (L + 32)(%rsp), %rax
    inc     %rax
    mov     %rax, (L + 32)(%rsp)
    test    $(SLOTS_PER_EPOCH - 1), %eax
    jnz     3b
    xor     %eax, %eax
98: mov     (L + 24)(%rsp), %rcx
    mov     %rcx, (%r13)
99: LEAVE (192 + 16)
95: mov     $LANTERN_INVALID_SLOT, %eax
    LEAVE (192 + 16)
97: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE (192 + 16)
SPEC_END node_attester_duties

/*
 * (state, config, ids, scratch, out) -> rax: the PTC assignments of the ids in the epoch of the
 * state at its first slot (node.md, lantern_node_ptc_duties): get_ptc_assignment (gloas
 * validator.md) of each, out in the layout of node_attester_duties's, its committee fields 0. rbx
 * the state, rbp the config, r12 the items, r13 scratch, r14 out, r15 the items' count; S7 a bit for
 * each validator an item names, at the end of scratch, S8 a slot's PTC, S9 the slot. Locals: L the
 * scratch's size, L+8 the validators, L+64 lantern_node_event_roots's out (128).
 */
SPEC_FUNCTION node_ptc_duties
    ENTER 272
.if FORK < FORK_GLOAS
    mov     $LANTERN_INVALID_EVENT, %eax
    LEAVE 272
.else
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     8(%rdx), %r12
    add     %rdx, %r12
    mov     16(%rdx), %r15
    shr     $6, %r15
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     BeaconState_slot(%rbx), %rax    # the first slot of an epoch
    test    $(SLOTS_PER_EPOCH - 1), %eax
    jnz     95f
    mov     %rax, S9(%rsp)
    mov     (%r13), %rax
    mov     %rax, L(%rsp)
    mov     %rbx, %rdi                      # the dependent root: the previous duty dependent root
    mov     %rbp, %rsi
    mov     %r13, %rdx
    lea     (L + 64)(%rsp), %rcx
    call    lantern_node_event_roots
    test    %rax, %rax
    jnz     99f
    mov     %r14, %rdi
    lea     (L + 128)(%rsp), %rsi
    mov     $32, %edx
    call    lantern_copy
    movq    $0, 32(%r14)                    # no committee fields
    lea     40(%r14), %rdi                  # no assignment yet
    imul    $48, %r15, %rsi
    ZERO_SPAN %rdi, %rsi, (L + 192)
    mov     (BeaconState_validators + 8)(%rbx), %rax    # the bits at the end of scratch, S(2) before them
    mov     %rax, (L + 8)(%rsp)
    lea     63(%rax), %rcx
    shr     $6, %rcx
    shl     $3, %rcx
    mov     %rcx, %rax
    add     $LANTERN_SCRATCH_FIXED, %rax
    mov     (%r13), %r9
    cmp     %rax, %r9
    jb      97f
    sub     %rcx, %r9
    mov     %r9, (%r13)
    lea     (%r13,%r9), %rdi
    mov     %rdi, S7(%rsp)
    mov     %rcx, %rsi
    ZERO_SPAN %rdi, %rsi, (L + 192)
    xor     %ecx, %ecx                      # a bit for each item's index
1:  cmp     %r15, %rcx
    jae     3f
    mov     %rcx, %rax
    shl     $6, %rax
    mov     8(%r12,%rax), %rax
    cmp     (L + 8)(%rsp), %rax
    jae     2f
    mov     S7(%rsp), %rdx
    bts     %rax, (%rdx)
2:  inc     %rcx
    jmp     1b
3:  mov     %rbx, %rdi                      # each slot of the epoch: its PTC
    mov     S9(%rsp), %rsi
    mov     %rbp, %rdx
    PTC_ADDRESS 240
    test    %rax, %rax
    jnz     98f
    mov     %rsi, S8(%rsp)
    xor     %ecx, %ecx
4:  cmp     $PTC_SIZE, %rcx
    jae     7f
    mov     S8(%rsp), %rsi
    mov     (%rsi,%rcx,8), %rax             # a member an item names: each such item with no assignment yet
    cmp     (L + 8)(%rsp), %rax
    jae     6f
    mov     S7(%rsp), %rsi
    bt      %rax, (%rsi)
    jnc     6f
    xor     %r8d, %r8d
5:  cmp     %r15, %r8
    jae     6f
    mov     %r8, %r9
    shl     $6, %r9
    cmp     8(%r12,%r9), %rax
    jne     51f
    imul    $48, %r8, %r9
    lea     40(%r14,%r9), %r9
    cmpq    $0, (%r9)
    jne     51f
    movq    $1, (%r9)
    mov     S9(%rsp), %r10
    mov     %r10, 8(%r9)
    mov     %rax, 40(%r9)
51: inc     %r8
    jmp     5b
6:  inc     %rcx
    jmp     4b
7:  mov     S9(%rsp), %rax                  # the next slot
    inc     %rax
    mov     %rax, S9(%rsp)
    test    $(SLOTS_PER_EPOCH - 1), %eax
    jnz     3b
    xor     %eax, %eax
98: mov     L(%rsp), %rcx
    mov     %rcx, (%r13)
99: LEAVE 272
95: mov     $LANTERN_INVALID_SLOT, %eax
    LEAVE 272
97: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 272
.endif
SPEC_END node_ptc_duties

/*
 * (state, out) -> rax: the block number and hash of the state's latest_execution_payload_header
 * (node.md, lantern_node_payload_parent). Gloas states have no such header.
 */
SPEC_LEAF node_payload_parent
.if FORK < FORK_BELLATRIX || FORK >= FORK_GLOAS
    mov     $LANTERN_INVALID_EVENT, %eax
    ret
.else
    mov     BeaconState_latest_execution_payload_header(%rdi), %rax
    add     %rax, %rdi
    mov     ExecutionPayloadHeader_block_number(%rdi), %rax
    mov     %rax, 0(%rsi)
    mov     (ExecutionPayloadHeader_block_hash + 0)(%rdi), %rax
    mov     %rax, 8(%rsi)
    mov     (ExecutionPayloadHeader_block_hash + 8)(%rdi), %rax
    mov     %rax, 16(%rsi)
    mov     (ExecutionPayloadHeader_block_hash + 16)(%rdi), %rax
    mov     %rax, 24(%rsi)
    mov     (ExecutionPayloadHeader_block_hash + 24)(%rdi), %rax
    mov     %rax, 32(%rsi)
    RETURN_OK
.endif
SPEC_END node_payload_parent

/*
 * (ssz, scratch, out) -> rax: the block root of a sidecar's SSZ bytes, hash_tree_root of its
 * signed_block_header.message (node.md, lantern_node_sidecar_root). rbx the bytes, r12 their count.
 */
SPEC_FUNCTION node_sidecar_root
    ENTER 0
.if FORK < FORK_DENEB
    mov     $LANTERN_INVALID_EVENT, %eax
    LEAVE 0
.else
    mov     8(%rdi), %rbx
    add     %rdi, %rbx
    mov     16(%rdi), %r12
    mov     %rsi, %r13
    mov     %rdx, %r14
.if FORK >= FORK_GLOAS
    cmp     $NODE_COLUMN_GLOAS_FIXED, %r12   # a gloas DataColumnSidecar: its beacon_block_root after the index, two offsets and the slot
    jb      8f
    lea     NODE_COLUMN_GLOAS_ROOT(%rbx), %rsi
    COPY32  %r14, %rsi
    xor     %eax, %eax
    LEAVE 0
.elseif FORK < FORK_FULU
    MOVQ    %rax, PUB_BLOB_SIDECAR          # a BlobSidecar: its fixed size; the header after the index, blob, commitment and proof
    cmp     %rax, %r12
    jne     8f
    lea     (8 + PUB_BLOB_BYTES + 96)(%rbx), %rsi
.else
    cmp     $PUB_COLUMN_FIXED, %r12         # a DataColumnSidecar: the header after the index and three offsets
    jb      8f
    lea     20(%rbx), %rsi
.endif
    ADDRESS %rdi, lantern_type_BeaconBlockHeader
    mov     %r13, %rdx
    mov     %r14, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    LEAVE 0
8:  mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE 0
.endif
SPEC_END node_sidecar_root

/* Set the byte of each index of a phase0 epoch list of PendingAttestation values: of the part at ref of the state. */
.macro LIVE_PENDING ref
    MOVQ    %rax, \ref
    mov     (%rbx,%rax), %rcx               # the part's offset and count
    mov     8(%rbx,%rax), %rdx
    mov     %rcx, (L + 16)(%rsp)
    mov     %rdx, (L + 24)(%rsp)
71: mov     (L + 16)(%rsp), %rcx
    mov     (L + 24)(%rsp), %rdx
    test    %rdx, %rdx
    jz      74f
    mov     (%rbx,%rcx), %rax               # the next value starts after this one's size
    add     %rcx, %rax
    mov     %rax, (L + 16)(%rsp)
    dec     %rdx
    mov     %rdx, (L + 24)(%rsp)
    mov     S10(%rsp), %rax                 # the bytes and the indices at the end, S(4) before them
    SCRATCH_GIVE %r13, %rax, 2, %r15
    mov     %rbx, %rdi
    lea     (%rbx,%rcx), %rsi
    mov     (L + 32)(%rsp), %rdx
    mov     %r13, %rcx
    mov     S10(%rsp), %rax
    SCRATCH_LIST %r8, %r13, %rax, 1, %r15
    call    lantern_get_attesting_indices
    mov     S10(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     99f
    mov     S10(%rsp), %rax
    SCRATCH_LIST %rdi, %r13, %rax, 1, %r15
    mov     LIST_COUNT(%rdi), %rcx
    add     $LIST_FIXED, %rdi
72: test    %rcx, %rcx
    jz      71b
    mov     (%rdi), %rax
    movb    $1, (%r14,%rax)
    add     $8, %rdi
    dec     %rcx
    jmp     72b
74:
.endm

/* Set the byte of each validator whose participation flags, of the part at ref of the state, are not 0. */
.macro LIVE_FLAGS ref
    PART    %rsi, %rcx, %rbx, \ref
    cmp     %r15, %rcx
    cmova   %r15, %rcx
    xor     %eax, %eax
75: cmp     %rcx, %rax
    jae     77f
    cmpb    $0, (%rsi,%rax)
    je      76f
    movb    $1, (%r14,%rax)
76: inc     %rax
    jmp     75b
77:
.endm

/*
 * (state, config, seen, ids, epoch, scratch, out) -> rax: whether the validator of each item was
 * seen live in the epoch (node.md, lantern_node_liveness). rbx the state, rbp the seen, r12 the
 * items, r13 scratch, r14 a byte for each validator (list 0 of scratch), r15 the validator count;
 * S7 out, S8 the items' count, S9 the epoch, S10 the scratch's size. Locals: L the previous epoch,
 * L+8 the current epoch, L+16 the next value and the count left of an epoch list, L+32 the
 * CommitteeCache.
 */
SPEC_FUNCTION node_liveness
    ENTER (48 + 16)
    mov     %rdi, %rbx
    mov     CONFIG_COMMITTEE_CACHE(%rsi), %rax
    mov     %rax, (L + 32)(%rsp)
    mov     %rdx, %rbp
    mov     8(%rcx), %r12
    add     %rcx, %r12
    mov     16(%rcx), %rax
    shr     $6, %rax
    mov     %rax, S8(%rsp)
    mov     %r8, S9(%rsp)
    mov     %r9, %r13
    mov     (64 + 96)(%rsp), %rax           # the seventh argument
    mov     %rax, S7(%rsp)
.if FORK == FORK_PHASE0
    NEED_SCRATCH %r13, %rbx, 6, 98f
.else
    NEED_SCRATCH %r13, %rbx, 1, 98f
.endif
    mov     (BeaconState_validators + 8)(%rbx), %r15
    mov     (%r13), %rax
    mov     %rax, S10(%rsp)
    SCRATCH_LIST %r14, %r13, %rax, 0, %r15
    add     $LIST_FIXED, %r14               # a byte for each validator, 0
    mov     %r14, %rdi
    mov     %r15, %rsi
    ZERO_SPAN %rdi, %rsi, (L + 48)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_previous_epoch
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     S9(%rsp), %rax                  # in the beacon chain: the current epoch's list
    cmp     (L + 8)(%rsp), %rax
    jne     1f
.if FORK == FORK_PHASE0
    LIVE_PENDING BeaconState_current_epoch_attestations
.else
    LIVE_FLAGS BeaconState_current_epoch_participation
.endif
1:  mov     S9(%rsp), %rax                  # the previous epoch's list
    cmp     L(%rsp), %rax
    jne     2f
.if FORK == FORK_PHASE0
    LIVE_PENDING BeaconState_previous_epoch_attestations
.else
    LIVE_FLAGS BeaconState_previous_epoch_participation
.endif
2:  PART    %rsi, %rcx, %rbp, Seen_keys     # on the network and from the API: the Seen's keys
    mov     S9(%rsp), %r8
3:  test    %rcx, %rcx
    jz      6f
    mov     (%rsi), %rax                    # kind, a, b: the index
    mov     8(%rsi), %rdx
    mov     16(%rsi), %rdi
    add     $SeenKey__mem, %rsi
    dec     %rcx
    cmp     %r15, %rdi
    jae     3b
    cmp     $SEEN_ATTESTATION, %rax         # an epoch's keys
    je      4f
    cmp     $SEEN_AGGREGATOR_EPOCH, %rax
    je      4f
    cmp     $SEEN_PROPOSER_SLOT, %rax       # a slot's key; sync committee keys never count
    jne     3b
    shr     $LOG2_SLOTS_PER_EPOCH, %rdx
4:  cmp     %r8, %rdx
    jne     3b
    movb    $1, (%r14,%rdi)
    jmp     3b
6:  xor     %ecx, %ecx                      # each item: the byte of its index
    mov     S7(%rsp), %rdi
7:  cmp     S8(%rsp), %rcx
    jae     8f
    mov     %rcx, %rax
    shl     $6, %rax
    mov     8(%r12,%rax), %rax
    xor     %edx, %edx
    cmp     %r15, %rax
    jae     79f
    movzbl  (%r14,%rax), %edx
79: mov     %dl, (%rdi,%rcx)
    inc     %rcx
    jmp     7b
8:  xor     %eax, %eax
99: mov     S10(%rsp), %rcx
    mov     %rcx, (%r13)
    LEAVE (48 + 16)
98: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE (48 + 16)
SPEC_END node_liveness

/* ---------------------------------------------------------------- Rewards (beacon-api.md, getBlockRewards) */

.if FORK >= FORK_ALTAIR
/* The two resolved Gwei inputs are total active balance and reward per
 * increment. Write participant and proposer rewards to the output pair. */
.if EFFECTIVE_BALANCE_INCREMENT != 1000000000 || SYNC_REWARD_WEIGHT != 2 || WEIGHT_DENOMINATOR != 64 || PROPOSER_WEIGHT != 8
.error "unexpected sync reward constants"
.endif
.if SLOTS_PER_EPOCH == 32 && SYNC_COMMITTEE_SIZE == 512
.set NODE_SYNC_SHIFT, 19
.elseif SLOTS_PER_EPOCH == 8 && SYNC_COMMITTEE_SIZE == 32
.set NODE_SYNC_SHIFT, 13
.else
.error "unexpected sync reward preset"
.endif
LOCAL_FUNCTION lantern_node_sync_values
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     $EFFECTIVE_BALANCE_INCREMENT, %ecx
    xor     %edx, %edx
    div     %rcx
    mov     8(%rdi), %rcx
    imul    %rcx, %rax
    shr     $NODE_SYNC_SHIFT, %rax
    mov     %rax, (%rsi)
    mov     $7, %ecx
    xor     %edx, %edx
    div     %rcx
    mov     %rax, 8(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_node_sync_values
.endif

.if FORK == FORK_PHASE0
.if BASE_REWARDS_PER_EPOCH != 4 || PROPOSER_REWARD_QUOTIENT != 8
.error "lantern_node_block_rewards divides by BASE_REWARDS_PER_EPOCH and PROPOSER_REWARD_QUOTIENT with shifts"
.endif
/*
 * Of the E at st (k 1: early, its delays at r14 + 2n; k 2: late, at r14 + 3n): the square root of
 * its total active balance at root, and for each attestation of its previous_epoch_attestations each
 * attesting index below n takes the attestation's inclusion_delay when that is lower.
 */
.macro REWARD_LOWEST st, k, root
    mov     \st, %rax
    test    %rax, %rax
    jz      39f
    mov     S10(%rsp), %rcx
    SCRATCH_GIVE %r13, %rcx, 2, %r15
    mov     \st, %rdi
    mov     %r13, %rsi
    lea     (L + 120)(%rsp), %rdx
    call    lantern_get_total_active_balance
    mov     S10(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     99f
    lea     (L + 120)(%rsp), %rdi
    lea     \root(%rsp), %rsi
    call    lantern_integer_squareroot
    mov     \st, %rdi
    MOVQ    %rax, BeaconState_previous_epoch_attestations
    mov     (%rdi,%rax), %rcx               # the part's offset and count
    mov     8(%rdi,%rax), %rdx
    mov     %rcx, (L + 16)(%rsp)
    mov     %rdx, (L + 24)(%rsp)
32: mov     (L + 16)(%rsp), %rcx
    mov     (L + 24)(%rsp), %rdx
    test    %rdx, %rdx
    jz      39f
    mov     \st, %rdi
    mov     (%rdi,%rcx), %rax               # the next value starts after this one's size
    add     %rcx, %rax
    mov     %rax, (L + 16)(%rsp)
    dec     %rdx
    mov     %rdx, (L + 24)(%rsp)
    lea     (%rdi,%rcx), %rsi
    mov     %rsi, (L + 128)(%rsp)
    mov     S10(%rsp), %rax
    SCRATCH_GIVE %r13, %rax, 2, %r15
    mov     (L + 96)(%rsp), %rdx
    mov     %r13, %rcx
    mov     S10(%rsp), %rax
    SCRATCH_LIST %r8, %r13, %rax, 1, %r15
    call    lantern_get_attesting_indices
    mov     S10(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     99f
    mov     (L + 128)(%rsp), %rsi
    mov     PendingAttestation_inclusion_delay(%rsi), %r9
.if \k == 1
    lea     (%r14,%r15,2), %rdi
.else
    lea     (%r15,%r15,2), %rdi
    add     %r14, %rdi
.endif
    mov     S10(%rsp), %rax
    SCRATCH_LIST %rsi, %r13, %rax, 1, %r15
    mov     LIST_COUNT(%rsi), %rcx
    add     $LIST_FIXED, %rsi
33: test    %rcx, %rcx
    jz      32b
    mov     (%rsi), %rax
    add     $8, %rsi
    dec     %rcx
    cmp     %r15, %rax
    jae     33b
    movzbl  (%rdi,%rax), %edx
    cmp     %rdx, %r9
    jae     33b
    mov     %r9b, (%rdi,%rax)
    jmp     33b
39:
.endm
.endif

/*
 * (pre, block, early, late, config, scratch, out) -> rax: the proposer's rewards of the block on
 * its pre-state, part by part (node.md, lantern_node_block_rewards). rbx pre, rbp the body, r12
 * config, r13 scratch, r14 the bytes of the validators (list 0: the slashed marks at 0; from altair
 * the copies of the previous and current participation at n and 2n; in phase0 the rewarded marks
 * at n, bit 0 for the epoch before the block's and bit 1 for its own, and the lowest delays of
 * early and late at 2n and 3n), r15 the validator count n; S7 out, S8 early, S9 late, S10 the
 * scratch's size after the decoded block. Locals: L the scratch's size on entry, L+8 the epoch,
 * L+16 the next entry of a list and L+24 the count left, L+32 the base reward per increment
 * (phase0: the square root of early's total active balance, L+40 of late's), L+48 the flags
 * (FLAGS_BYTES), L+96 the CommitteeCache, L+104 the inclusion delay, L+112 EFFECTIVE_BALANCE_INCREMENT,
 * L+120 a value, L+128 the attestation, L+136 its E, L+144 its lowest delays, L+152 its bit; gloas:
 * L+160 parent_slot, L+168 1 when the block's bid builds on the parent's payload
 * (process_parent_execution_payload makes it available).
 */
SPEC_FUNCTION node_block_rewards
    ENTER 224
    mov     %rdi, %rbx
    mov     %rdx, S8(%rsp)
    mov     %rcx, S9(%rsp)
    mov     %r8, %r12
    mov     %r9, %r13
    mov     (224 + 96)(%rsp), %rax          # the seventh argument
    mov     %rax, S7(%rsp)
    mov     (%r13), %rax
    mov     %rax, L(%rsp)
    mov     CONFIG_COMMITTEE_CACHE(%r12), %rax
    mov     %rax, (L + 96)(%rsp)
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
    mov     %r13, %rdx
    call    lantern_node_decode                     # rsi: the block
    cmp     $1, %rax
    je      97f
    ja      96f
    PART    %rsi, %rcx, %rdx, SignedBeaconBlock_message
    mov     BeaconBlock_slot(%rsi), %rax
    cmp     BeaconState_slot(%rbx), %rax
    jne     95f
    PART    %rbp, %rcx, %rsi, BeaconBlock_body
    mov     BeaconBlock_proposer_index(%rsi), %rax
    mov     %rax, (L + 120)(%rsp)
    mov     (%r13), %rax
    mov     %rax, S10(%rsp)
    NEED_SCRATCH %r13, %rbx, 6, 97f
.if FORK == FORK_PHASE0
    mov     S8(%rsp), %rax
    test    %rax, %rax
    jz      1f
    NEED_SCRATCH %r13, %rax, 6, 97f
1:  mov     S9(%rsp), %rax
    test    %rax, %rax
    jz      2f
    NEED_SCRATCH %r13, %rax, 6, 97f
2:
.endif
    mov     S7(%rsp), %rdi                  # out: the proposer, then 0
    mov     (L + 120)(%rsp), %rax
    mov     %rax, (%rdi)
    xor     %eax, %eax
    mov     %rax, 8(%rdi)
    mov     %rax, 16(%rdi)
    mov     %rax, 24(%rdi)
    mov     %rax, 32(%rdi)
    mov     %rax, 40(%rdi)
    mov     (BeaconState_validators + 8)(%rbx), %r15
    mov     S10(%rsp), %rax
    SCRATCH_LIST %r14, %r13, %rax, 0, %r15
    add     $LIST_FIXED, %r14
    mov     %r14, %rdi
    lea     (,%r15,4), %rsi
    ZERO_SPAN %rdi, %rsi, (L + 176)
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_current_epoch
    PART    %rsi, %rcx, %rbp, BeaconBlockBody_proposer_slashings   # proposer_slashings: each whistleblower_reward
    PART    %r8, %r10, %rbx, BeaconState_validators
    mov     S7(%rsp), %r9
    MOVQ    %r11, FORK_WHISTLEBLOWER_REWARD_QUOTIENT
3:  test    %rcx, %rcx
    jz      4f
    mov     (ProposerSlashing_signed_header_1 + SignedBeaconBlockHeader_message + BeaconBlockHeader_proposer_index)(%rsi), %rdi
    cmp     %r15, %rdi
    jae     96f
    mov     %rdi, %rax
    shl     $7, %rax
    mov     Validator_effective_balance(%r8,%rax), %rax
    xor     %edx, %edx
    div     %r11
    add     %rax, 32(%r9)
    movb    $1, (%r14,%rdi)
    add     $ProposerSlashing__mem, %rsi
    dec     %rcx
    jmp     3b
4:  PART    %rsi, %rcx, %rbp, BeaconBlockBody_attester_slashings   # attester_slashings: those process_attester_slashing slashes
    mov     %rsi, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
5:  mov     (L + 16)(%rsp), %rsi
    mov     (L + 24)(%rsp), %rcx
    test    %rcx, %rcx
    jz      10f
    mov     (%rsi), %rax
    add     %rsi, %rax
    mov     %rax, (L + 16)(%rsp)
    dec     %rcx
    mov     %rcx, (L + 24)(%rsp)
    PART    %rdi, %rax, %rsi, AttesterSlashing_attestation_1
    PART    %r8, %rax, %rdi, IndexedAttestation_attesting_indices
    lea     (%r8,%rax,8), %r9
    PART    %rdi, %rax, %rsi, AttesterSlashing_attestation_2
    PART    %r10, %rax, %rdi, IndexedAttestation_attesting_indices
    lea     (%r10,%rax,8), %r11
6:  cmp     %r9, %r8                        # the sorted intersection, by merge
    jae     5b
    cmp     %r11, %r10
    jae     5b
    mov     (%r8), %rax
    mov     (%r10), %rdx
    cmp     %rdx, %rax
    jb      61f
    ja      62f
    add     $8, %r8
    add     $8, %r10
    cmp     %r15, %rax
    jae     96f
    cmpb    $0, (%r14,%rax)                 # an earlier slashing of the body slashed it
    jne     6b
    mov     BeaconState_validators(%rbx), %rdi  # is_slashable_validator(validator, epoch)
    add     %rbx, %rdi
    mov     %rax, %rcx
    shl     $7, %rcx
    add     %rcx, %rdi
    cmpb    $0, Validator_slashed(%rdi)
    jne     6b
    mov     (L + 8)(%rsp), %rdx
    cmp     Validator_activation_epoch(%rdi), %rdx
    jb      6b
    cmp     Validator_withdrawable_epoch(%rdi), %rdx
    jae     6b
    movb    $1, (%r14,%rax)
    mov     Validator_effective_balance(%rdi), %rax
    xor     %edx, %edx
    MOVQ    %rcx, FORK_WHISTLEBLOWER_REWARD_QUOTIENT
    div     %rcx
    mov     S7(%rsp), %rcx
    add     %rax, 40(%rcx)
    jmp     6b
61: add     $8, %r8
    jmp     6b
62: add     $8, %r10
    jmp     6b
10:
.if FORK >= FORK_ALTAIR
    mov     S10(%rsp), %rax                 # sync_aggregate: the set bits times proposer_reward
    SCRATCH_GIVE %r13, %rax, 2, %r15
    mov     %rbx, %rdi
    mov     %r13, %rsi
    lea     (L + 192)(%rsp), %rdx
    call    lantern_get_total_active_balance
    test    %rax, %rax
    jnz     99f
    mov     %rbx, %rdi
    mov     %r13, %rsi
    lea     (L + 200)(%rsp), %rdx
    call    lantern_get_base_reward_per_increment
    test    %rax, %rax
    jnz     99f
    lea     (L + 192)(%rsp), %rdi
    lea     (L + 208)(%rsp), %rsi
    call    lantern_node_sync_values
    test    %rax, %rax
    jnz     99f
    mov     (L + 208)(%rsp), %rdx
    mov     (L + 216)(%rsp), %rcx
    mov     S10(%rsp), %r8
    mov     %r8, (%r13)
    MOVQ    %rsi, BeaconBlockBody_sync_aggregate + SyncAggregate_sync_committee_bits
    add     %rbp, %rsi
    xor     %eax, %eax
    mov     $(SYNC_COMMITTEE_SIZE / 8), %r8d
11: test    %r8, %r8
    jz      13f
    movzbl  (%rsi), %r9d
12: test    %r9, %r9
    jz      121f
    lea     -1(%r9), %r10
    and     %r10, %r9
    inc     %rax
    jmp     12b
121: inc    %rsi
    dec     %r8
    jmp     11b
13: imul    %rcx, %rax
    mov     S7(%rsp), %rdi
    mov     %rax, 24(%rdi)
    PART    %rsi, %rdx, %rbx, BeaconState_previous_epoch_participation  # copies of the flags
    cmp     %r15, %rdx
    cmova   %r15, %rdx
    lea     (%r14,%r15), %rdi
    call    lantern_copy
    PART    %rsi, %rdx, %rbx, BeaconState_current_epoch_participation
    cmp     %r15, %rdx
    cmova   %r15, %rdx
    lea     (%r14,%r15,2), %rdi
    call    lantern_copy
    mov     S10(%rsp), %rax
    SCRATCH_GIVE %r13, %rax, 2, %r15
    mov     %rbx, %rdi
    mov     %r13, %rsi
    lea     (L + 32)(%rsp), %rdx
    call    lantern_get_base_reward_per_increment
    mov     S10(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     99f
    MOVQ    %rax, EFFECTIVE_BALANCE_INCREMENT
    mov     %rax, (L + 112)(%rsp)
.if FORK >= FORK_GLOAS
    mov     (BeaconState_latest_block_header + BeaconBlockHeader_slot)(%rbx), %rax     # parent_slot
    mov     %rax, (L + 160)(%rsp)
    PART    %rdx, %rcx, %rbp, BeaconBlockBody_signed_execution_payload_bid   # process_parent_execution_payload: a full parent's payload available
    PART    %rsi, %rcx, %rdx, SignedExecutionPayloadBid_message
    lea     ExecutionPayloadBid_parent_block_hash(%rsi), %r8
    PART    %rsi, %rcx, %rbx, BeaconState_latest_execution_payload_bid
    lea     ExecutionPayloadBid_block_hash(%rsi), %r9
    movq    $0, (L + 168)(%rsp)
    NE32    %r8, %r9, 160f
    movq    $1, (L + 168)(%rsp)
160:
.endif
    PART    %rsi, %rcx, %rbp, BeaconBlockBody_attestations   # attestations: process_attestation's proposer_reward of each
    mov     %rsi, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
20: mov     (L + 16)(%rsp), %rsi
    mov     (L + 24)(%rsp), %rcx
    test    %rcx, %rcx
    jz      90f
    mov     %rsi, (L + 128)(%rsp)
    mov     (%rsi), %rax
    add     %rsi, %rax
    mov     %rax, (L + 16)(%rsp)
    dec     %rcx
    mov     %rcx, (L + 24)(%rsp)
    mov     BeaconState_slot(%rbx), %rax
    sub     (Attestation_data + AttestationData_slot)(%rsi), %rax
    mov     %rax, (L + 104)(%rsp)
    movq    $FLAGS_BYTES, (L + 48)(%rsp)
    mov     %rbx, %rdi
    lea     Attestation_data(%rsi), %rsi
    lea     (L + 104)(%rsp), %rdx
.if FORK >= FORK_GLOAS
    lea     (L + 160)(%rsp), %rcx
    lea     (L + 48)(%rsp), %r8
    mov     (L + 168)(%rsp), %r9
    call    lantern_attestation_flags
.else
    lea     (L + 48)(%rsp), %rcx
    call    lantern_get_attestation_participation_flag_indices
.endif
    test    %rax, %rax
    jnz     99f
    mov     S10(%rsp), %rax
    SCRATCH_GIVE %r13, %rax, 2, %r15
    mov     %rbx, %rdi
    mov     (L + 128)(%rsp), %rsi
    mov     (L + 96)(%rsp), %rdx
    mov     %r13, %rcx
    mov     S10(%rsp), %rax
    SCRATCH_LIST %r8, %r13, %rax, 1, %r15
    call    lantern_get_attesting_indices
    mov     S10(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     99f
    mov     (L + 128)(%rsp), %rsi           # the copy of the target epoch's flags
    mov     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rsi), %rax
    lea     (%r14,%r15,2), %rdi
    cmp     (L + 8)(%rsp), %rax
    je      21f
    lea     (%r14,%r15), %rdi
21: mov     (L + 48 + LIST_COUNT)(%rsp), %rcx   # the flags as bits
    lea     (L + 48 + LIST_FIXED)(%rsp), %rsi
    xor     %r8d, %r8d
22: test    %rcx, %rcx
    jz      23f
    mov     (%rsi), %rax
    bts     %rax, %r8
    add     $8, %rsi
    dec     %rcx
    jmp     22b
23: mov     S10(%rsp), %rax
    SCRATCH_LIST %rsi, %r13, %rax, 1, %r15
    mov     LIST_COUNT(%rsi), %rcx
    add     $LIST_FIXED, %rsi
    xor     %r10d, %r10d                    # proposer_reward_numerator
    PART    %r9, %rax, %rbx, BeaconState_validators
24: test    %rcx, %rcx
    jz      29f
    mov     (%rsi), %rax
    add     $8, %rsi
    dec     %rcx
    cmp     %r15, %rax
    jae     96f
    movzbl  (%rdi,%rax), %edx
    mov     %edx, %r11d
    not     %r11
    and     %r8, %r11                       # the flags it takes now
    jz      24b
    or      %r11b, (%rdi,%rax)
    shl     $7, %rax
    mov     Validator_effective_balance(%r9,%rax), %rax
    xor     %edx, %edx
    divq    (L + 112)(%rsp)
    imul    (L + 32)(%rsp), %rax            # get_base_reward(state, index)
    xor     %edx, %edx
    test    $(1 << TIMELY_SOURCE_FLAG_INDEX), %r11
    jz      25f
    add     $TIMELY_SOURCE_WEIGHT, %rdx
25: test    $(1 << TIMELY_TARGET_FLAG_INDEX), %r11
    jz      26f
    add     $TIMELY_TARGET_WEIGHT, %rdx
26: test    $(1 << TIMELY_HEAD_FLAG_INDEX), %r11
    jz      27f
    add     $TIMELY_HEAD_WEIGHT, %rdx
27: imul    %rdx, %rax
    add     %rax, %r10
    jmp     24b
29: mov     %r10, %rax
    xor     %edx, %edx
    mov     $((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT), %ecx
    div     %rcx
    mov     S7(%rsp), %rdx
    add     %rax, 16(%rdx)
    jmp     20b
.else
    lea     (%r14,%r15,2), %rdi             # the lowest delays of early and late: none yet
    lea     (,%r15,2), %rcx
    mov     $255, %al
    rep stosb
    REWARD_LOWEST S8(%rsp), 1, (L + 32)
    REWARD_LOWEST S9(%rsp), 2, (L + 40)
    PART    %rsi, %rcx, %rbp, BeaconBlockBody_attestations   # attestations: the proposer rewards of get_inclusion_delay_deltas
    mov     %rsi, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
40: mov     (L + 16)(%rsp), %rsi
    mov     (L + 24)(%rsp), %rcx
    test    %rcx, %rcx
    jz      90f
    mov     %rsi, (L + 128)(%rsp)
    mov     (%rsi), %rax
    add     %rsi, %rax
    mov     %rax, (L + 16)(%rsp)
    dec     %rcx
    mov     %rcx, (L + 24)(%rsp)
    mov     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rsi), %rdx
    cmp     (L + 8)(%rsp), %rdx
    je      41f
    lea     1(%rdx), %rax
    cmp     (L + 8)(%rsp), %rax
    jne     95f
    mov     S8(%rsp), %r8                   # the epoch before the block's: early
    lea     (%r14,%r15,2), %r9
    mov     $1, %r10d
    jmp     42f
41: mov     S9(%rsp), %r8                   # the block's epoch: late
    lea     (%r15,%r15,2), %r9
    add     %r14, %r9
    mov     $2, %r10d
42: test    %r8, %r8
    jnz     43f
    lea     1(%rdx), %rax                   # no E: the epoch after the target's is altair's or later
    cmp     CONFIG_ALTAIR_FORK_EPOCH(%r12), %rax
    jb      95f
    jmp     40b
43: lea     2(%rdx), %rax                   # E at the last slot of the epoch after the target's
    shl     $LOG2_SLOTS_PER_EPOCH, %rax
    dec     %rax
    cmp     BeaconState_slot(%r8), %rax
    jne     95f
    mov     %r8, (L + 136)(%rsp)
    mov     %r9, (L + 144)(%rsp)
    mov     %r10, (L + 152)(%rsp)
    mov     BeaconState_slot(%rbx), %rax
    sub     (Attestation_data + AttestationData_slot)(%rsi), %rax
    mov     %rax, (L + 104)(%rsp)
    mov     S10(%rsp), %rax
    SCRATCH_GIVE %r13, %rax, 2, %r15
    mov     %rbx, %rdi
    mov     (L + 96)(%rsp), %rdx
    mov     %r13, %rcx
    mov     S10(%rsp), %rax
    SCRATCH_LIST %r8, %r13, %rax, 1, %r15
    call    lantern_get_attesting_indices
    mov     S10(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     99f
    mov     S10(%rsp), %rax
    SCRATCH_LIST %rsi, %r13, %rax, 1, %r15
    mov     LIST_COUNT(%rsi), %rcx
    add     $LIST_FIXED, %rsi
    mov     (L + 32)(%rsp), %r11            # the square root of E's total active balance
    cmpq    $1, (L + 152)(%rsp)
    je      45f
    mov     (L + 40)(%rsp), %r11
45: mov     (L + 136)(%rsp), %r8
    PART    %rdi, %r10, %r8, BeaconState_validators
    lea     (%r14,%r15), %r8                # the rewarded marks
    mov     (L + 144)(%rsp), %r9
44: test    %rcx, %rcx
    jz      40b
    mov     (%rsi), %rax
    add     $8, %rsi
    dec     %rcx
    cmp     %r15, %rax
    jae     96f
    movzbl  (%r8,%rax), %edx
    test    (L + 152)(%rsp), %dl
    jnz     44b
    or      (L + 152)(%rsp), %dl
    mov     %dl, (%r8,%rax)
    cmp     %r10, %rax
    jae     96f
    mov     %rax, %rdx
    shl     $7, %rdx
    cmpb    $0, Validator_slashed(%rdi,%rdx)    # unslashed in E
    jne     44b
    movzbl  (%r9,%rax), %eax                # and no attestation of E with a lower delay
    cmp     (L + 104)(%rsp), %rax
    jb      44b
    mov     Validator_effective_balance(%rdi,%rdx), %rax
    imul    $BASE_REWARD_FACTOR, %rax, %rax
    xor     %edx, %edx
    div     %r11
    shr     $2, %rax                        # get_base_reward(E, index): // BASE_REWARDS_PER_EPOCH
    shr     $3, %rax                        # // PROPOSER_REWARD_QUOTIENT
    mov     S7(%rsp), %rdx
    add     %rax, 16(%rdx)
    jmp     44b
.endif
90: mov     S7(%rsp), %rdi                  # total
    mov     16(%rdi), %rax
    add     24(%rdi), %rax
    add     32(%rdi), %rax
    add     40(%rdi), %rax
    mov     %rax, 8(%rdi)
    xor     %eax, %eax
99: mov     L(%rsp), %rcx
    mov     %rcx, (%r13)
    LEAVE 224
95: mov     $LANTERN_INVALID_SLOT, %eax
    jmp     99b
96: mov     $LANTERN_INVALID_ENCODING, %eax
    jmp     99b
97: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99b
SPEC_END node_block_rewards

.if FORK >= FORK_ALTAIR
/* (entries, query, balances, out) -> status. Publish ordinal and count.
 * The table includes one append slot beyond the committee and proposer. */
LOCAL_FUNCTION lantern_node_reward_entry
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
1:  cmp     16(%rsi), %rax
    jae     2f
    mov     (%rdi), %r8
    cmp     (%rsi), %r8
    je      3f
    add     $24, %rdi
    add     $1, %rax
    jmp     1b
2:  mov     (%rsi), %r8
    cmp     8(%rsi), %r8
    jae     5f
    mov     (%rdx,%r8,8), %r9
    mov     %r8, (%rdi)
    mov     %r9, 8(%rdi)
    movq    $0, 16(%rdi)
    mov     %rax, %r8
    add     $1, %r8
    jmp     4f
3:  mov     16(%rsi), %r8
4:  mov     %rax, (%rcx)
    mov     %r8, 8(%rcx)
    xor     %eax, %eax
    ret
5:  mov     $LANTERN_INVALID_ENCODING, %eax
    ret
END_FUNCTION lantern_node_reward_entry

.set SYNC_REWARD_EXTRA, 8 * SYNC_COMMITTEE_SIZE + SYNC_TABLE_BYTES + 24   /* the places, the table of lantern_find_pubkeys and its 3 words */
.if 24 * (SYNC_COMMITTEE_SIZE + 2) > SYNC_TABLE_BYTES
.error "lantern_node_sync_rewards keeps its entries where the table of find_pubkeys was"
.endif

/*
 * (pre, block, scratch, out) -> rax: the balance changes of the block's sync aggregate on its
 * pre-state (node.md, lantern_node_sync_rewards). rbx pre, rbp the bits, r12 out, r13 scratch, r14
 * the places' validator indices (at the end of scratch, before the decoded block), r15 the hash
 * table of lantern_find_pubkeys, then the entries of lantern_node_reward_entry. Locals: L the scratch's size on
 * entry, L+8 the proposer rewards it took, L+16 the entries' count, L+24 participant_reward, L+32
 * proposer_reward, L+40 the proposer, L+48 the place.
 */
SPEC_FUNCTION node_sync_rewards
    ENTER 128
    mov     %rdi, %rbx
    mov     %rdx, %r13
    mov     %rcx, %r12
    mov     (%r13), %rax
    mov     %rax, L(%rsp)
    MOVQ    %rax, 24 + 16 * SYNC_COMMITTEE_SIZE
    cmp     %rax, (%r12)
    jb      97f
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
    mov     %r13, %rdx
    call    lantern_node_decode                     # rsi: the block
    cmp     $1, %rax
    je      97f
    ja      96f
    PART    %rsi, %rcx, %rdx, SignedBeaconBlock_message
    mov     BeaconBlock_slot(%rsi), %rax
    cmp     BeaconState_slot(%rbx), %rax
    jne     95f
    mov     BeaconBlock_proposer_index(%rsi), %rax
    mov     %rax, (L + 40)(%rsp)
    PART    %rbp, %rcx, %rsi, BeaconBlock_body
    MOVQ    %rax, BeaconBlockBody_sync_aggregate + SyncAggregate_sync_committee_bits
    add     %rax, %rbp
    NEED_SCRATCH_B %r13, %rbx, 1, SYNC_REWARD_EXTRA, 97f
    mov     (%r13), %rax                    # the places, then the table, at the end
    MOVQ    %rcx, 8 * SYNC_COMMITTEE_SIZE
    sub     %rcx, %rax
    lea     (%r13,%rax), %r14
    MOVQ    %rcx, SYNC_TABLE_BYTES + 24
    sub     %rcx, %rax
    lea     (%r13,%rax), %r15
    mov     %rax, (%r13)                    # what callees get
    mov     %rbx, %rdi                      # committee_indices, as process_sync_aggregate finds them
    MOVQ    %rsi, BeaconState_current_sync_committee + SyncCommittee_pubkeys
    add     %rbx, %rsi
    mov     %r14, %rdx
    mov     %r15, %rcx
    call    lantern_find_pubkeys
    test    %rax, %rax
    jnz     96f
    mov     %rbx, %rdi
    mov     %r13, %rsi
    lea     (L + 96)(%rsp), %rdx
    call    lantern_get_total_active_balance
    test    %rax, %rax
    jnz     99f
    mov     %rbx, %rdi
    mov     %r13, %rsi
    lea     (L + 104)(%rsp), %rdx
    call    lantern_get_base_reward_per_increment
    test    %rax, %rax
    jnz     99f
    lea     (L + 96)(%rsp), %rdi
    lea     (L + 112)(%rsp), %rsi
    call    lantern_node_sync_values
    test    %rax, %rax
    jnz     99f
    mov     (L + 112)(%rsp), %rdx
    mov     (L + 120)(%rsp), %rcx
    mov     %rdx, (L + 24)(%rsp)
    mov     %rcx, (L + 32)(%rsp)
    xor     %eax, %eax
    mov     %rax, (L + 8)(%rsp)
    mov     %rax, (L + 16)(%rsp)
    mov     %rax, (L + 48)(%rsp)
1:  mov     (L + 48)(%rsp), %rcx            # each place, in order
    cmp     $SYNC_COMMITTEE_SIZE, %rcx
    jae     5f
    mov     (%r14,%rcx,8), %rdi
    mov     %rdi, (L + 56)(%rsp)
    PART    %rdx, %rcx, %rbx, BeaconState_balances
    mov     %rcx, (L + 64)(%rsp)
    mov     (L + 16)(%rsp), %rcx
    mov     %rcx, (L + 72)(%rsp)
    mov     %r15, %rdi
    lea     (L + 56)(%rsp), %rsi
    lea     (L + 80)(%rsp), %rcx
    call    lantern_node_reward_entry
    test    %rax, %rax
    jnz     96f
    mov     (L + 88)(%rsp), %rcx
    mov     %rcx, (L + 16)(%rsp)
    mov     (L + 80)(%rsp), %rax
    lea     (%rax,%rax,2), %rax
    lea     (%r15,%rax,8), %rax
    movq    $1, 16(%rax)                    # a member
    mov     (L + 48)(%rsp), %rcx
    mov     %rcx, %rdx
    shr     $3, %rdx
    movzbl  (%rbp,%rdx), %edx
    and     $7, %ecx
    shr     %cl, %edx
    test    $1, %dl
    jz      3f
    mov     (L + 24)(%rsp), %rcx            # the participant takes participant_reward, the proposer proposer_reward
    add     %rcx, 8(%rax)
    mov     (L + 40)(%rsp), %rdi
    mov     %rdi, (L + 56)(%rsp)
    PART    %rdx, %rcx, %rbx, BeaconState_balances
    mov     %rcx, (L + 64)(%rsp)
    mov     (L + 16)(%rsp), %rcx
    mov     %rcx, (L + 72)(%rsp)
    mov     %r15, %rdi
    lea     (L + 56)(%rsp), %rsi
    lea     (L + 80)(%rsp), %rcx
    call    lantern_node_reward_entry
    test    %rax, %rax
    jnz     96f
    mov     (L + 88)(%rsp), %rcx
    mov     %rcx, (L + 16)(%rsp)
    mov     (L + 80)(%rsp), %rax
    lea     (%rax,%rax,2), %rax
    lea     (%r15,%rax,8), %rax
    mov     (L + 32)(%rsp), %rcx
    add     %rcx, 8(%rax)
    add     %rcx, (L + 8)(%rsp)
    jmp     4f
3:  mov     8(%rax), %rdx                   # decrease_balance: down to 0 at the least
    sub     (L + 24)(%rsp), %rdx
    jae     31f
    xor     %edx, %edx
31: mov     %rdx, 8(%rax)
4:  incq    (L + 48)(%rsp)
    jmp     1b
5:  PART    %r8, %rcx, %rbx, BeaconState_balances   # the members in index order: the lowest after the last
    xor     %r9d, %r9d                      # 1 once one is written
    xor     %r10d, %r10d                    # the last written
    lea     24(%r12), %r11
6:  mov     $-1, %rax
    xor     %edx, %edx
    mov     %r15, %rsi
    mov     (L + 16)(%rsp), %rcx
7:  test    %rcx, %rcx
    jz      9f
    mov     (%rsi), %rdi
    cmpq    $0, 16(%rsi)
    je      8f
    test    %r9, %r9
    jz      71f
    cmp     %r10, %rdi
    jbe     8f
71: cmp     %rax, %rdi
    jae     8f
    mov     %rdi, %rax
    mov     %rsi, %rdx
8:  add     $24, %rsi
    dec     %rcx
    jmp     7b
9:  test    %rdx, %rdx
    jz      11f
    mov     8(%rdx), %rcx                   # after less before
    sub     (%r8,%rax,8), %rcx
    cmp     (L + 40)(%rsp), %rax
    jne     10f
    sub     (L + 8)(%rsp), %rcx             # the proposer: less the proposer rewards
10: mov     %rax, (%r11)
    mov     %rcx, 8(%r11)
    add     $16, %r11
    mov     $1, %r9d
    mov     %rax, %r10
    jmp     6b
11: mov     %r11, %rax
    sub     %r12, %rax
    sub     $24, %rax
    movq    $24, 8(%r12)
    mov     %rax, 16(%r12)
    xor     %eax, %eax
99: mov     L(%rsp), %rcx
    mov     %rcx, (%r13)
    LEAVE 128
95: mov     $LANTERN_INVALID_SLOT, %eax
    jmp     99b
96: mov     $LANTERN_INVALID_ENCODING, %eax
    jmp     99b
97: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99b
SPEC_END node_sync_rewards
.else
/* (pre, block, scratch, out) -> LANTERN_NO_STATE_ANSWER: phase0 has no sync committee (node.md, lantern_node_sync_rewards). */
SPEC_FUNCTION node_sync_rewards
    FRAME 0
    mov     $LANTERN_NO_STATE_ANSWER, %eax
    UNFRAME 0
SPEC_END node_sync_rewards
.endif

/* ---------------------------------------------------------------- Attestation rewards (beacon-api.md, getAttestationsRewards) */

.if FORK >= FORK_ALTAIR
/* The participating balance of the flag at the epoch (a memory operand) into out (a memory operand): get_total_balance of the unslashed participating indices. */
.macro TOTALS_FLAG flag, epoch, out
    movq    $\flag, (L+8)(%rsp)
    mov     S7(%rsp), %rax
    SCRATCH_GIVE %r12, %rax, 1, %r15
    mov     %rbx, %rdi
    lea     (L+8)(%rsp), %rsi
    lea     \epoch, %rdx
    mov     %r12, %rcx
    mov     S8(%rsp), %r8
    call    lantern_get_unslashed_participating_indices
    mov     S7(%rsp), %rcx
    mov     %rcx, (%r12)
    test    %rax, %rax
    jnz     99f
    mov     %rbx, %rdi
    mov     S8(%rsp), %rsi
    lea     \out, %rdx
    call    lantern_get_total_balance
.endm
.else
/* The attesting balance of the attestations of getter at the epoch (a memory operand) into out (a memory operand): lantern_get_attesting_balance. */
.macro TOTALS_PENDING getter, epoch, out
    mov     %rbx, %rdi
    lea     \epoch, %rsi
    mov     S8(%rsp), %rdx
    call    \getter
    test    %rax, %rax
    jnz     99f
    mov     S9(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi
    mov     S8(%rsp), %rsi
    mov     %r12, %rdx
    lea     \out, %rcx
    call    lantern_get_attesting_balance
    test    %rax, %rax
    jnz     99f
.endm
.endif

/*
 * (state, config, mode, scratch, out) -> rax: the totals of the attestation rewards of the
 * previous epoch (node.md, lantern_node_reward_totals). rbx state, rbp config, r12 scratch, r13
 * out, r14 mode, r15 the validator count; S7 the scratch's size, S8 a list of indices (phase0: the
 * matching attestations), S9 (phase0) the scratch's size before them. Locals: L the current
 * epoch, L+8 a flag, L+16 the current epoch's target balance.
 */
SPEC_FUNCTION node_reward_totals
    ENTER 32
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r14
    mov     %rcx, %r12
    mov     %r8, %r13
.if FORK == FORK_PHASE0
    NEED_SCRATCH_B %r12, %rbx, 6, PENDING_REFS_BYTES, 9f
.else
    NEED_SCRATCH %r12, %rbx, 3, 9f
.endif
    mov     (%r12), %rax
    mov     %rax, S7(%rsp)
    mov     (BeaconState_validators + 8)(%rbx), %r15
    movq    $0, (L + 16)(%rsp)
    mov     %rbx, %rdi
    mov     %r13, %rsi
    call    lantern_get_previous_epoch
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     %r14, 64(%r13)
    mov     CONFIG_INACTIVITY_SCORE_BIAS(%rbp), %rax
    mov     %rax, 80(%r13)
    mov     CONFIG_INACTIVITY_SCORE_RECOVERY_RATE(%rbp), %rax
    mov     %rax, 88(%r13)
    MOVQ    %rax, MAX_EFFECTIVE_BALANCE     # the largest effective balance of the fork of the previous epoch
.if FORK >= FORK_ELECTRA
    MOVQ    %rax, MAX_EFFECTIVE_BALANCE_ELECTRA
.if FORK == FORK_ELECTRA
    mov     (BeaconState_fork + Fork_epoch)(%rbx), %rcx     # before the state's fork: deneb's
    cmp     %rcx, (%r13)
    jae     1f
    MOVQ    %rax, MAX_EFFECTIVE_BALANCE
1:
.endif
.endif
    mov     %rax, 72(%r13)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    lea     24(%r13), %rdx
    call    lantern_get_total_active_balance
    test    %rax, %rax
    jnz     99f
.if FORK == FORK_PHASE0
    lea     24(%r13), %rdi
    lea     32(%r13), %rsi
    call    lantern_integer_squareroot
    TAKE_REFS %rax, %r12, %rcx
    mov     %rax, S8(%rsp)
    mov     %rcx, S9(%rsp)
    TOTALS_PENDING lantern_get_matching_source_attestations, (%r13), 40(%r13)
    TOTALS_PENDING lantern_get_matching_target_attestations, (%r13), 48(%r13)
    TOTALS_PENDING lantern_get_matching_head_attestations, (%r13), 56(%r13)
    test    %r14, %r14
    jz      5f
    cmpq    $(GENESIS_EPOCH + 1), L(%rsp)
    jbe     5f
    TOTALS_PENDING lantern_get_matching_target_attestations, L(%rsp), (L+16)(%rsp)
.else
    mov     %rbx, %rdi
    mov     %r12, %rsi
    lea     32(%r13), %rdx
    call    lantern_get_base_reward_per_increment
    test    %rax, %rax
    jnz     99f
    mov     S7(%rsp), %rax
    SCRATCH_LIST %rcx, %r12, %rax, 0, %r15
    mov     %rcx, S8(%rsp)
    TOTALS_FLAG TIMELY_SOURCE_FLAG_INDEX, (%r13), 40(%r13)
    TOTALS_FLAG TIMELY_TARGET_FLAG_INDEX, (%r13), 48(%r13)
    TOTALS_FLAG TIMELY_HEAD_FLAG_INDEX, (%r13), 56(%r13)
    test    %r14, %r14
    jz      5f
    cmpq    $(GENESIS_EPOCH + 1), L(%rsp)
    jbe     5f
    TOTALS_FLAG TIMELY_TARGET_FLAG_INDEX, L(%rsp), (L+16)(%rsp)
.endif
5:  mov     (BeaconState_finalized_checkpoint + Checkpoint_epoch)(%rbx), %rdx
    test    %r14, %r14                      # mode 1: the finalized epoch weigh_justification_and_finalization would leave
    jz      6f
    mov     L(%rsp), %r8
    cmp     $(GENESIS_EPOCH + 1), %r8
    jbe     6f
    movzbl  BeaconState_justification_bits(%rbx), %ecx
    shl     $1, %ecx
    and     $0xf, %ecx
    mov     24(%r13), %rsi
    shl     $1, %rsi                        # total * 2
    imul    $3, 48(%r13), %rax
    cmp     %rsi, %rax
    jb      51f
    or      $2, %ecx
51: imul    $3, (L + 16)(%rsp), %rax
    cmp     %rsi, %rax
    jb      52f
    or      $1, %ecx
52: mov     (BeaconState_previous_justified_checkpoint + Checkpoint_epoch)(%rbx), %r9
    mov     (BeaconState_current_justified_checkpoint + Checkpoint_epoch)(%rbx), %r10
    mov     %ecx, %eax                      # the four rules in spec order: bits[1:4], bits[1:3], bits[0:3], bits[0:2]
    and     $0xe, %eax
    cmp     $0xe, %eax
    jne     53f
    lea     3(%r9), %rax
    cmp     %r8, %rax
    cmove   %r9, %rdx
53: mov     %ecx, %eax
    and     $0x6, %eax
    cmp     $0x6, %eax
    jne     54f
    lea     2(%r9), %rax
    cmp     %r8, %rax
    cmove   %r9, %rdx
54: mov     %ecx, %eax
    and     $0x7, %eax
    cmp     $0x7, %eax
    jne     55f
    lea     2(%r10), %rax
    cmp     %r8, %rax
    cmove   %r10, %rdx
55: mov     %ecx, %eax
    and     $0x3, %eax
    cmp     $0x3, %eax
    jne     6f
    lea     1(%r10), %rax
    cmp     %r8, %rax
    cmove   %r10, %rdx
6:  mov     (%r13), %rax                    # get_finality_delay, and the leak
    sub     %rdx, %rax
    mov     %rax, 8(%r13)
    xor     %ecx, %ecx
    cmp     $MIN_EPOCHS_TO_INACTIVITY_PENALTY, %rax
    seta    %cl
    mov     %rcx, 16(%r13)
    xor     %eax, %eax
99: mov     S7(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 32
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 32
SPEC_END node_reward_totals

.if FORK == FORK_PHASE0
/* The vote's item at ioff: base_reward in a leak, else base_reward * its attesting increments // the active increments. */
.macro IDEAL_VOTE boff, ioff
    mov     \boff(%rdi), %rax
    xor     %edx, %edx
    div     %r9
    imul    %rcx, %rax
    xor     %edx, %edx
    div     %r10
    test    %r11, %r11
    cmovnz  %rcx, %rax
    mov     %rax, \ioff(%r8)
.endm
.else
/* The flag's item at ioff: 0 in a leak, else base_reward * weight * its increments // (active_increments * WEIGHT_DENOMINATOR). */
.macro IDEAL_FLAG boff, weight, ioff
    mov     \boff(%rdi), %rax
    xor     %edx, %edx
    div     %r9
    imul    $\weight, %rcx, %rsi
    imul    %rsi, %rax
    xor     %edx, %edx
    div     %r10
    xor     %esi, %esi
    test    %r11, %r11
    cmovnz  %rsi, %rax
    mov     %rax, \ioff(%r8)
.endm
.endif

/*
 * (totals, effective_balance, out) -> rax: the item of a validator of the effective balance that
 * voted for all three in time (node.md, lantern_node_ideal_reward). A leaf: uses rcx, rdx, rsi, r8-r11.
 */
SPEC_FUNCTION node_ideal_reward
    UNWIND_END_PROLOGUE
    mov     %rdx, %r8
    mov     %rsi, 40(%r8)
    MOVQ    %r9, EFFECTIVE_BALANCE_INCREMENT
    mov     24(%rdi), %rax
    xor     %edx, %edx
    div     %r9
    mov     %rax, %r10                      # the active increments
    mov     16(%rdi), %r11                  # the leak
.if FORK == FORK_PHASE0
    imul    $BASE_REWARD_FACTOR, %rsi, %rax # get_base_reward
    xor     %edx, %edx
    divq    32(%rdi)
    shr     $2, %rax
    mov     %rax, %rcx
    mov     %rcx, %rsi
    shr     $3, %rsi                        # get_proposer_reward: // PROPOSER_REWARD_QUOTIENT
    IDEAL_VOTE 56, 0
    IDEAL_VOTE 48, 8
    IDEAL_VOTE 40, 16
    mov     %rcx, %rax                      # inclusion_delay at a delay of 1
    sub     %rsi, %rax
    mov     %rax, 24(%r8)
    lea     (,%rcx,4), %rax                 # inactivity in a leak: -(BASE_REWARDS_PER_EPOCH * base_reward - the proposer's)
    sub     %rsi, %rax
    neg     %rax
    xor     %edx, %edx
    test    %r11, %r11
    cmovz   %rdx, %rax
    mov     %rax, 32(%r8)
.else
    mov     %rsi, %rax                      # base_reward: increments * get_base_reward_per_increment
    xor     %edx, %edx
    div     %r9
    imul    32(%rdi), %rax
    mov     %rax, %rcx
    shl     $6, %r10
    IDEAL_FLAG 56, TIMELY_HEAD_WEIGHT, 0
    IDEAL_FLAG 48, TIMELY_TARGET_WEIGHT, 8
    IDEAL_FLAG 40, TIMELY_SOURCE_WEIGHT, 16
    movq    $0, 24(%r8)
    movq    $0, 32(%r8)
.endif
    xor     %eax, %eax
    ret
SPEC_END node_ideal_reward

.if FORK == FORK_PHASE0
/* Each validator of the window among the attesting indices of the attestations of getter: its status byte takes bit; with lowest 1, its delay byte the lowest inclusion_delay. */
.macro WINDOW_MARK getter, bit, lowest
    mov     %rbx, %rdi
    mov     %r12, %rsi
    mov     S8(%rsp), %rdx
    call    \getter
    test    %rax, %rax
    jnz     99f
    mov     S8(%rsp), %rax
    mov     LIST_COUNT(%rax), %rcx
    add     $LIST_FIXED, %rax
    mov     %rax, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
71: mov     (L + 16)(%rsp), %rax
    cmpq    $0, (L + 24)(%rsp)
    je      79f
    mov     (%rax), %rsi
    add     $8, %rax
    mov     %rax, (L + 16)(%rsp)
    decq    (L + 24)(%rsp)
    add     %rbx, %rsi
    mov     %rsi, (L + 32)(%rsp)
    mov     S10(%rsp), %rax
    mov     S9(%rsp), %rdx
    SCRATCH_GIVE %r15, %rax, 2, %rdx
    mov     %rbx, %rdi
    mov     (L + 32)(%rsp), %rsi
    mov     %rbp, %rdx
    mov     %r15, %rcx
    mov     S10(%rsp), %rax
    mov     S9(%rsp), %r9
    SCRATCH_LIST %r8, %r15, %rax, 1, %r9
    call    lantern_get_attesting_indices
    mov     S10(%rsp), %rcx
    mov     %rcx, (%r15)
    test    %rax, %rax
    jnz     99f
    mov     (L + 32)(%rsp), %rax
    mov     PendingAttestation_inclusion_delay(%rax), %r9
    mov     S10(%rsp), %rax
    mov     S9(%rsp), %rdx
    SCRATCH_LIST %rsi, %r15, %rax, 1, %rdx
    mov     LIST_COUNT(%rsi), %rcx
    add     $LIST_FIXED, %rsi
    mov     (L + 40)(%rsp), %rdi            # the status bytes
72: test    %rcx, %rcx
    jz      71b
    mov     (%rsi), %rax
    add     $8, %rsi
    dec     %rcx
    sub     %r13, %rax
    jb      72b
    cmp     %r14, %rax
    jae     72b
    orb     $\bit, (%rdi,%rax,2)
.if \lowest
    movzbl  1(%rdi,%rax,2), %edx
    cmp     %rdx, %r9
    jae     72b
    mov     %r9b, 1(%rdi,%rax,2)
.endif
    jmp     72b
79:
.endm

/* The vote's item at ioff: an attester, base_reward in a leak, else base_reward * its attesting increments // the active increments; another, -base_reward. */
.macro WINDOW_VOTE bit, boff, ioff
    test    $(1 << \bit), %cl
    jz      91f
    cmpq    $0, (L + 56)(%rsp)
    jne     92f
    mov     \boff(%r12), %rax
    xor     %edx, %edx
    MOVQ    %r10, EFFECTIVE_BALANCE_INCREMENT
    div     %r10
    imul    %rdi, %rax
    xor     %edx, %edx
    divq    (L + 48)(%rsp)
    mov     %rax, \ioff(%r8)
    jmp     93f
92: mov     %rdi, \ioff(%r8)
    jmp     93f
91: mov     %rdi, %rax
    neg     %rax
    mov     %rax, \ioff(%r8)
93:
.endm
.else
/* The flag's item at ioff: participating, 0 in a leak, else base_reward * weight * its increments // (active_increments * WEIGHT_DENOMINATOR); not, with penal, -(base_reward * weight // WEIGHT_DENOMINATOR). */
.macro REWARD_FLAG bit, weight, boff, ioff, penal
    test    $(1 << \bit), %cl
    jz      91f
    cmpq    $0, (L + 56)(%rsp)
    jne     92f
    mov     \boff(%r12), %rax
    xor     %edx, %edx
    MOVQ    %r10, EFFECTIVE_BALANCE_INCREMENT
    div     %r10
    imul    $\weight, %rdi, %r10
    imul    %r10, %rax
    xor     %edx, %edx
    divq    (L + 48)(%rsp)
    mov     %rax, \ioff(%r8)
    jmp     92f
91:
.if \penal
    imul    $\weight, %rdi, %rax
    shr     $6, %rax
    neg     %rax
    mov     %rax, \ioff(%r8)
.endif
92:
.endm
.endif

/*
 * (state, config, totals, first, count, scratch, out) -> rax: the attestation rewards of the
 * validators first to first + count - 1 (node.md, lantern_node_attestation_rewards). rbx state,
 * rbp the CommitteeCache, r12 totals, r13 first, r14 count, r15 scratch; S7 out, S8 the validators
 * (phase0: first the matching attestations), S9 the validator count, S10 the scratch's size.
 * Locals: L and L+8 the previous epoch's participation (from altair) and its count, L+16 and L+24
 * the inactivity scores and their count (phase0: a list's cursor and count), L+32 an attestation,
 * L+40 (phase0) a status and a delay byte for each validator of the window, L+48 the active
 * increments (from altair * WEIGHT_DENOMINATOR), L+56 the leak, L+64 the place in the window,
 * L+72 the effective balance.
 */
SPEC_FUNCTION node_attestation_rewards
    ENTER 80
    mov     %rdi, %rbx
    mov     CONFIG_COMMITTEE_CACHE(%rsi), %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    mov     (80 + 96)(%rsp), %rax           # the seventh argument
    mov     %rax, S7(%rsp)
    mov     (BeaconState_validators + 8)(%rbx), %rax
    mov     %rax, S9(%rsp)
    mov     %r13, %rcx
    add     %r14, %rcx
    jc      96f
    cmp     %rax, %rcx
    ja      96f
    mov     (%r15), %rax
    mov     %rax, S10(%rsp)
.if FORK == FORK_PHASE0
    NEED_SCRATCH_B %r15, %rbx, 6, PENDING_REFS_BYTES, 97f
    TAKE_REFS %rax, %r15, %rcx              # S10: the scratch's size before the matching attestations
    mov     %rax, S8(%rsp)
    mov     %rcx, S10(%rsp)
    mov     S9(%rsp), %rdx
    SCRATCH_LIST %rdi, %r15, %rcx, 0, %rdx  # the window's bytes: no vote, no delay
    add     $LIST_FIXED, %rdi
    mov     %rdi, (L + 40)(%rsp)
    mov     %r14, %rcx
    mov     $0xff00, %eax
1:  test    %rcx, %rcx
    jz      2f
    mov     %ax, (%rdi)
    add     $2, %rdi
    dec     %rcx
    jmp     1b
2:  WINDOW_MARK lantern_get_matching_source_attestations, 1, 1
    WINDOW_MARK lantern_get_matching_target_attestations, 2, 0
    WINDOW_MARK lantern_get_matching_head_attestations, 4, 0
.else
    NEED_SCRATCH %r15, %rbx, 1, 97f
    PART    %rax, %rcx, %rbx, BeaconState_previous_epoch_participation
    mov     %rax, L(%rsp)
    mov     %rcx, (L + 8)(%rsp)
    PART    %rax, %rcx, %rbx, BeaconState_inactivity_scores
    mov     %rax, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
.endif
    PART    %rax, %rcx, %rbx, BeaconState_validators
    mov     %rax, S8(%rsp)
    mov     24(%r12), %rax
    xor     %edx, %edx
    MOVQ    %rcx, EFFECTIVE_BALANCE_INCREMENT
    div     %rcx                            # the active increments
.if FORK >= FORK_ALTAIR
    shl     $6, %rax                        # * WEIGHT_DENOMINATOR
.endif
    mov     %rax, (L + 48)(%rsp)
    mov     16(%r12), %rax                  # the leak
    mov     %rax, (L + 56)(%rsp)
    movq    $0, (L + 64)(%rsp)
3:  mov     (L + 64)(%rsp), %rax
    cmp     %r14, %rax
    jae     8f
    lea     (%r13,%rax), %rsi               # the validator
    imul    $48, %rax, %r8
    add     S7(%rsp), %r8                   # the item: 0
    xor     %edx, %edx
    mov     %rdx, (%r8)
    mov     %rdx, 8(%r8)
    mov     %rdx, 16(%r8)
    mov     %rdx, 24(%r8)
    mov     %rdx, 32(%r8)
    mov     %rdx, 40(%r8)
    mov     %rsi, %r9
    shl     $7, %r9
    add     S8(%rsp), %r9
    mov     (%r12), %rdx                    # eligible: active in the previous epoch, or slashed and not yet withdrawable
    cmp     Validator_activation_epoch(%r9), %rdx
    jb      4f
    cmp     Validator_exit_epoch(%r9), %rdx
    jb      5f
4:  cmpb    $0, Validator_slashed(%r9)
    je      7f
    lea     1(%rdx), %rax
    cmp     Validator_withdrawable_epoch(%r9), %rax
    jae     7f
5:  movq    $1, 40(%r8)
    mov     Validator_effective_balance(%r9), %rax
    mov     %rax, (L + 72)(%rsp)
.if FORK == FORK_PHASE0
    imul    $BASE_REWARD_FACTOR, %rax, %rax # get_base_reward
    xor     %edx, %edx
    divq    32(%r12)
    shr     $2, %rax
    mov     %rax, %rdi
    mov     (L + 40)(%rsp), %r10
    mov     (L + 64)(%rsp), %rax
    movzbl  (%r10,%rax,2), %ecx             # the window's status: 1 source, 2 target, 4 head
    movzbl  1(%r10,%rax,2), %r11d           # the lowest delay
    cmpb    $0, Validator_slashed(%r9)      # unslashed attesters only
    je      55f
    xor     %ecx, %ecx
55: WINDOW_VOTE 0, 40, 16
    WINDOW_VOTE 1, 48, 8
    WINDOW_VOTE 2, 56, 0
    mov     %rdi, %r10
    shr     $3, %r10                        # get_proposer_reward
    test    $1, %cl
    jz      61f
    mov     %rdi, %rax                      # inclusion_delay: the attester's part, // its lowest delay
    sub     %r10, %rax
    xor     %edx, %edx
    div     %r11
    mov     %rax, 24(%r8)
61: cmpq    $0, (L + 56)(%rsp)              # inactivity, in a leak
    je      7f
    lea     (,%rdi,4), %r11
    sub     %r10, %r11
    test    $2, %cl
    jnz     62f
    mov     (L + 72)(%rsp), %rax            # not a target attester: effective_balance * finality_delay // INACTIVITY_PENALTY_QUOTIENT
    imul    8(%r12), %rax
    xor     %edx, %edx
    MOVQ    %r10, INACTIVITY_PENALTY_QUOTIENT
    div     %r10
    add     %rax, %r11
62: neg     %r11
    mov     %r11, 32(%r8)
.else
    xor     %edx, %edx                      # base_reward
    MOVQ    %rcx, EFFECTIVE_BALANCE_INCREMENT
    div     %rcx
    imul    32(%r12), %rax
    mov     %rax, %rdi
    xor     %ecx, %ecx                      # the flags, of an unslashed validator
    cmp     (L + 8)(%rsp), %rsi
    jae     51f
    mov     L(%rsp), %r10
    movzbl  (%r10,%rsi), %ecx
51: cmpb    $0, Validator_slashed(%r9)
    je      52f
    xor     %ecx, %ecx
52: REWARD_FLAG TIMELY_SOURCE_FLAG_INDEX, TIMELY_SOURCE_WEIGHT, 40, 16, 1
    REWARD_FLAG TIMELY_TARGET_FLAG_INDEX, TIMELY_TARGET_WEIGHT, 48, 8, 1
    REWARD_FLAG TIMELY_HEAD_FLAG_INDEX, TIMELY_HEAD_WEIGHT, 56, 0, 0
    test    $(1 << TIMELY_TARGET_FLAG_INDEX), %cl   # inactivity: not a timely target
    jnz     7f
    xor     %eax, %eax
    cmp     (L + 24)(%rsp), %rsi
    jae     56f
    mov     (L + 16)(%rsp), %r10
    mov     (%r10,%rsi,8), %rax
56: cmpq    $0, 64(%r12)                    # mode 1: its score as process_inactivity_updates leaves it
    je      57f
    add     80(%r12), %rax
    cmpq    $0, (L + 56)(%rsp)
    jne     57f
    mov     88(%r12), %r10
    cmp     %r10, %rax
    cmovb   %rax, %r10
    sub     %r10, %rax
57: imul    (L + 72)(%rsp), %rax
    mov     80(%r12), %r10
    MOVQ    %r11, FORK_INACTIVITY_PENALTY_QUOTIENT
    imul    %r11, %r10
    xor     %edx, %edx
    div     %r10
    neg     %rax
    mov     %rax, 32(%r8)
.endif
7:  incq    (L + 64)(%rsp)
    jmp     3b
8:  xor     %eax, %eax
99:
.if FORK == FORK_PHASE0
    MOVQ    %rcx, PENDING_REFS_BYTES        # the scratch's size on entry
    add     S10(%rsp), %rcx
    mov     %rcx, (%r15)
.else
    mov     S10(%rsp), %rcx
    mov     %rcx, (%r15)
.endif
    LEAVE 80
96: mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE 80
97: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 80
SPEC_END node_attestation_rewards

/* rdi = the fork's TypeDescriptor of the NODE_JSON_* kind r10, or 0. Uses rdi. */
LOCAL_FUNCTION lantern_node_type_of_kind
    UNWIND_END_PROLOGUE
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
    cmp     $NODE_JSON_BLOCK, %r10
    je      9f
    ADDRESS %rdi, lantern_type_BeaconState
    cmp     $NODE_JSON_STATE, %r10
    je      9f
    ADDRESS %rdi, lantern_type_SignedVoluntaryExit
    cmp     $NODE_JSON_EXIT, %r10
    je      9f
    ADDRESS %rdi, lantern_type_ProposerSlashing
    cmp     $NODE_JSON_PROPOSER_SLASHING, %r10
    je      9f
    ADDRESS %rdi, lantern_type_AttesterSlashing
    cmp     $NODE_JSON_ATTESTER_SLASHING, %r10
    je      9f
.if FORK >= FORK_CAPELLA
    ADDRESS %rdi, lantern_type_SignedBLSToExecutionChange
    cmp     $NODE_JSON_BLS_CHANGE, %r10
    je      9f
.endif
    ADDRESS %rdi, lantern_type_Attestation
    cmp     $NODE_JSON_ATTESTATION, %r10
    je      9f
    ADDRESS %rdi, lantern_type_Attestations
    cmp     $NODE_JSON_ATTESTATIONS, %r10
    je      9f
    ADDRESS %rdi, lantern_type_SignedAggregateAndProof
    cmp     $NODE_JSON_AGGREGATE_AND_PROOF, %r10
    je      9f
.if FORK >= FORK_ALTAIR
    ADDRESS %rdi, lantern_type_SyncCommitteeMessage
    cmp     $NODE_JSON_SYNC_COMMITTEE_MESSAGE, %r10
    je      9f
    ADDRESS %rdi, lantern_type_SyncCommitteeContribution
    cmp     $NODE_JSON_SYNC_CONTRIBUTION, %r10
    je      9f
    ADDRESS %rdi, lantern_type_SignedContributionAndProof
    cmp     $NODE_JSON_CONTRIBUTION_AND_PROOF, %r10
    je      9f
    ADDRESS %rdi, lantern_type_SyncCommitteeSubscription
    cmp     $NODE_JSON_SYNC_SUBSCRIPTION, %r10
    je      9f
    ADDRESS %rdi, lantern_type_LightClientBootstrap
    cmp     $NODE_JSON_LC_BOOTSTRAP, %r10
    je      9f
    ADDRESS %rdi, lantern_type_LightClientUpdate
    cmp     $NODE_JSON_LC_UPDATE, %r10
    je      9f
    ADDRESS %rdi, lantern_type_LightClientFinalityUpdate
    cmp     $NODE_JSON_LC_FINALITY_UPDATE, %r10
    je      9f
    ADDRESS %rdi, lantern_type_LightClientOptimisticUpdate
    cmp     $NODE_JSON_LC_OPTIMISTIC_UPDATE, %r10
    je      9f
.endif
    ADDRESS %rdi, lantern_type_BeaconCommitteeSubscription
    cmp     $NODE_JSON_COMMITTEE_SUBSCRIPTION, %r10
    je      9f
    ADDRESS %rdi, lantern_type_ProposerPreparation
    cmp     $NODE_JSON_PROPOSER_PREPARATION, %r10
    je      9f
    ADDRESS %rdi, lantern_type_SignedValidatorRegistrationV1
    cmp     $NODE_JSON_VALIDATOR_REGISTRATION, %r10
    je      9f
    ADDRESS %rdi, lantern_type_BeaconBlock
    cmp     $NODE_JSON_BEACON_BLOCK, %r10
    je      9f
.if FORK >= FORK_DENEB
    ADDRESS %rdi, lantern_type_BlockContents
    cmp     $NODE_JSON_BLOCK_CONTENTS, %r10
    je      9f
.endif
.if FORK <= FORK_FULU                           # gloas has no blinded blocks (beacon-APIs v5)
.if FORK >= FORK_BELLATRIX
    ADDRESS %rdi, lantern_type_SignedBlindedBeaconBlock
.else
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
.endif
    cmp     $NODE_JSON_BLINDED_BLOCK, %r10
    je      9f
.endif
.if FORK >= FORK_ELECTRA
    ADDRESS %rdi, lantern_type_SingleAttestation
    cmp     $NODE_JSON_SINGLE_ATTESTATION, %r10
    je      9f
.endif
.if FORK >= FORK_DENEB && FORK < FORK_FULU
    ADDRESS %rdi, lantern_type_BlobSidecar
    cmp     $NODE_JSON_BLOB_SIDECAR, %r10
    je      9f
.endif
.if FORK >= FORK_FULU
    ADDRESS %rdi, lantern_type_DataColumnSidecar
    cmp     $NODE_JSON_DATA_COLUMN_SIDECAR, %r10
    je      9f
.endif
.if FORK >= FORK_GLOAS
    ADDRESS %rdi, lantern_type_SignedExecutionPayloadEnvelope
    cmp     $NODE_JSON_ENVELOPE, %r10
    je      9f
    ADDRESS %rdi, lantern_type_PayloadAttestationMessage
    cmp     $NODE_JSON_PAYLOAD_ATTESTATION_MESSAGE, %r10
    je      9f
    ADDRESS %rdi, lantern_type_PayloadAttestation
    cmp     $NODE_JSON_PAYLOAD_ATTESTATION, %r10
    je      9f
    ADDRESS %rdi, lantern_type_SignedExecutionPayloadBid
    cmp     $NODE_JSON_EXECUTION_PAYLOAD_BID, %r10
    je      9f
    ADDRESS %rdi, lantern_type_SignedProposerPreferences
    cmp     $NODE_JSON_PROPOSER_PREFERENCES, %r10
    je      9f
    ADDRESS %rdi, lantern_type_ExecutionPayloadEnvelope
    cmp     $NODE_JSON_EXECUTION_PAYLOAD_ENVELOPE, %r10
    je      9f
.endif
.if FORK <= FORK_FULU                           # gloas: no blinded blocks, no builder-specs bids
.if FORK >= FORK_BELLATRIX
    ADDRESS %rdi, lantern_type_BlindedBeaconBlock
.else
    ADDRESS %rdi, lantern_type_BeaconBlock
.endif
    cmp     $NODE_JSON_BLINDED_BEACON_BLOCK, %r10
    je      9f
.if FORK >= FORK_BELLATRIX
    ADDRESS %rdi, lantern_type_SignedBuilderBid
    cmp     $NODE_JSON_BUILDER_BID, %r10
    je      9f
.endif
.endif
    xor     %edi, %edi
9:  ret
END_FUNCTION lantern_node_type_of_kind

/* (kind, ssz, cursor, out): lantern_json_encode_ssz with the fork's type of the NODE_JSON_* kind. */
SPEC_FUNCTION node_json
    FRAME 0
    mov     %rdi, %r10
    call    lantern_node_type_of_kind
    test    %rdi, %rdi
    jz      8f
    CALL_GLOBAL lantern_json_encode_ssz
    UNFRAME 0
8:  mov     $LANTERN_INVALID_EVENT, %eax
    UNFRAME 0
SPEC_END node_json

/*
 * (kind, json, scratch, out, fault): lantern_json_decode with the fork's type of the NODE_JSON_*
 * kind (node.md, NODE_WORK_API_SUBMIT); LANTERN_INVALID_JSON for a kind of no type in the fork.
 */
SPEC_FUNCTION node_json_decode
    FRAME 0
    mov     %rdi, %r10
    call    lantern_node_type_of_kind
    test    %rdi, %rdi
    jz      8f
    CALL_GLOBAL lantern_json_decode
    UNFRAME 0
8:  mov     $LANTERN_INVALID_JSON, %eax
    UNFRAME 0
SPEC_END node_json_decode

/*
 * rax = the bytes of the SSZ default value of the type node rsi of the TypeDescriptor rdi, written
 * at rdx: zero bytes for a fixed size type, none for a list, the byte 1 for a bitlist, and for a
 * variable container or vector its fixed part with the offsets, then each variable part. rbx the
 * descriptor, rbp the node, r12 out, r13 a field or element, r14 their end, r15 the bytes, S7
 * the first field or an index, S8 a size or a place in the fixed part.
 */
LOCAL_FUNCTION lantern_node_ssz_default
    ENTER 16
    mov     %rdi, %rbx
    mov     %rdx, %r12
    imul    $SSZ_NODE_STRIDE, %rsi, %rbp
    add     SSZ_DESC_NODES_OFFSET(%rbx), %rbp
    add     %rbx, %rbp
    mov     SSZ_NODE_SSZ_SIZE(%rbp), %r15
    test    %r15, %r15
    jz      1f
    mov     %r12, %rdi                      # a fixed size type: zero bytes
    mov     %r15, %rsi
    ZERO_SPAN %rdi, %rsi, (L)
    jmp     9f
1:  mov     SSZ_NODE_KIND(%rbp), %rax
    cmp     $SSZ_KIND_BIT_LIST, %rax
    jne     2f
    movb    $1, (%r12)                      # a bitlist: its delimiter bit
    mov     $1, %r15d
    jmp     9f
2:  cmp     $SSZ_KIND_CONTAINER, %rax
    je      5f
    cmp     $SSZ_KIND_VECTOR, %rax
    je      3f
    xor     %r15d, %r15d                    # a list: empty
    jmp     9f
3:  mov     SSZ_NODE_LENGTH(%rbp), %r14     # a vector of variable elements: N offsets, then each element
    mov     SSZ_NODE_ELEMENT(%rbp), %r13
    lea     (,%r14,4), %r15
    movq    $0, S7(%rsp)
4:  mov     S7(%rsp), %rax
    cmp     %r14, %rax
    jae     9f
    mov     %r15d, (%r12,%rax,4)
    mov     %rbx, %rdi
    mov     %r13, %rsi
    lea     (%r12,%r15), %rdx
    call    lantern_node_ssz_default
    add     %rax, %r15
    incq    S7(%rsp)
    jmp     4b
5:  mov     SSZ_NODE_ELEMENT(%rbp), %r13    # a variable container: the fixed part
    mov     %r13, S7(%rsp)
    mov     SSZ_NODE_LENGTH(%rbp), %r14
    add     %r13, %r14
    xor     %r15d, %r15d
6:  cmp     %r14, %r13
    jae     7f
    mov     %r13, %rax
    shl     $5, %rax
    add     SSZ_DESC_FIELDS_OFFSET(%rbx), %rax
    add     %rbx, %rax
    mov     $4, %ecx                        # a variable field: its offset, written below
    testq   $SSZ_FIELD_VARIABLE, SSZ_FIELD_FLAGS(%rax)
    jnz     61f
    imul    $SSZ_NODE_STRIDE, SSZ_FIELD_NODE(%rax), %rcx
    add     SSZ_DESC_NODES_OFFSET(%rbx), %rcx
    mov     SSZ_NODE_SSZ_SIZE(%rbx,%rcx), %rcx
    mov     %rcx, S8(%rsp)
    lea     (%r12,%r15), %rdi
    mov     %rcx, %rsi
    ZERO_SPAN %rdi, %rsi, (L)
    mov     S8(%rsp), %rcx
61: add     %rcx, %r15
    inc     %r13
    jmp     6b
7:  mov     S7(%rsp), %r13                  # then each variable field, after its offset
    movq    $0, S8(%rsp)
71: cmp     %r14, %r13
    jae     9f
    mov     %r13, %rax
    shl     $5, %rax
    add     SSZ_DESC_FIELDS_OFFSET(%rbx), %rax
    add     %rbx, %rax
    testq   $SSZ_FIELD_VARIABLE, SSZ_FIELD_FLAGS(%rax)
    jnz     72f
    imul    $SSZ_NODE_STRIDE, SSZ_FIELD_NODE(%rax), %rcx
    add     SSZ_DESC_NODES_OFFSET(%rbx), %rcx
    mov     SSZ_NODE_SSZ_SIZE(%rbx,%rcx), %rcx
    add     %rcx, S8(%rsp)
    jmp     73f
72: mov     S8(%rsp), %rcx
    mov     %r15d, (%r12,%rcx)
    addq    $4, S8(%rsp)
    mov     %rbx, %rdi
    mov     SSZ_FIELD_NODE(%rax), %rsi
    lea     (%r12,%r15), %rdx
    call    lantern_node_ssz_default
    add     %rax, %r15
73: inc     %r13
    jmp     71b
9:  mov     %r15, %rax
    LEAVE 16
END_FUNCTION lantern_node_ssz_default

/*
 * (data, room, scratch, state, block): the anchor state and block of the genesis state in data.
 * rbx data, rbp room, r12 scratch, r13 state, r14 block, r15 the decoded state, then the block's
 * SSZ ByteList, S7 the default body's bytes, then a bid's ByteList, S8 the scratch size, restored
 * on return. Gloas: when the default body is not the header's, the body of the test genesis
 * (consensus-specs tests/.../helpers/genesis.py): the default body with the state's
 * latest_execution_payload_bid as its bid's message. Locals: L SizeBounds or a size, L+16 a root,
 * L+48 the block's room, L+56 1 once the gloas body was tried.
 */
SPEC_FUNCTION node_anchor
    ENTER 64
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     (%r14), %rax                    # the block's room, for a second decode (gloas)
    mov     %rax, (L + 48)(%rsp)
    movq    $0, (L + 56)(%rsp)
    mov     (%r12), %rax
    mov     %rax, S8(%rsp)
    ADDRESS %rdi, lantern_type_BeaconState  # the state, decoded at the end of scratch, then copied with room
    mov     %rbx, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      7f
    mov     %rdx, %r15
    mov     %r15, %rdi
    mov     %rbp, %rsi
    lea     L(%rsp), %rdx
    call    lantern_beacon_state_copy_size
    mov     L(%rsp), %rax
    cmp     %rax, (%r13)
    jb      8f
    mov     %r15, %rdi
    mov     %rbp, %rsi
    mov     %r13, %rdx
    call    lantern_beacon_state_copy
    test    %rax, %rax
    jnz     8f
    mov     S8(%rsp), %rax
    mov     %rax, (%r12)
    ADDRESS %rdi, lantern_type_BeaconBlockBody  # the default body's bytes: the least SSZ size of the type
    lea     L(%rsp), %rsi
    CALL_GLOBAL lantern_ssz_size_bounds
    mov     L(%rsp), %rax
    mov     %rax, S7(%rsp)
    lea     (24 + 84 + 7)(%rax), %rcx       # the block's SSZ bytes, a ByteList at the end of scratch
    and     $-8, %rcx
    lea     8(%rcx), %rdx
    mov     S8(%rsp), %rax
    cmp     %rdx, %rax
    jb      8f
    sub     %rcx, %rax
    mov     %rax, (%r12)
    lea     (%r12,%rax), %r15
    mov     %rcx, (%r15)
    movq    $24, 8(%r15)
    mov     S7(%rsp), %rax
    add     $84, %rax
    mov     %rax, 16(%r15)
    lea     BeaconState_latest_block_header(%r13), %rsi
    mov     BeaconBlockHeader_slot(%rsi), %rax
    mov     %rax, 24(%r15)
    mov     BeaconBlockHeader_proposer_index(%rsi), %rax
    mov     %rax, 32(%r15)
    lea     40(%r15), %rdi
    add     $BeaconBlockHeader_parent_root, %rsi
    mov     $32, %edx
    call    lantern_copy
    lea     (BeaconState_latest_block_header + BeaconBlockHeader_state_root)(%r13), %rsi
    mov     (%rsi), %rax                    # state_root: the header's, or hash_tree_root of the state
    or      8(%rsi), %rax
    or      16(%rsi), %rax
    or      24(%rsi), %rax
    jz      1f
    lea     72(%r15), %rdi
    mov     $32, %edx
    call    lantern_copy
    jmp     2f
1:  ADDRESS %rdi, lantern_type_BeaconState
    mov     %r13, %rsi
    mov     %r12, %rdx
    lea     72(%r15), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     8f
2:  movl    $84, (24 + 80)(%r15)            # the body's offset, then the default body
    ADDRESS %rdi, lantern_type_BeaconBlockBody
    mov     SSZ_DESC_ROOT(%rdi), %rsi
    lea     (24 + 84)(%r15), %rdx
    call    lantern_node_ssz_default
4:  ADDRESS %rdi, lantern_type_BeaconBlock
    mov     %r15, %rsi
    mov     %r12, %rdx
    mov     %r14, %rcx
    CALL_GLOBAL ssz_deserialize
    test    %rax, %rax
    jnz     8f
    PART    %rsi, %rax, %r14, BeaconBlock_body  # the default body must be the header's
    ADDRESS %rdi, lantern_type_BeaconBlockBody
    mov     %r12, %rdx
    lea     (L + 16)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     8f
    lea     (BeaconState_latest_block_header + BeaconBlockHeader_body_root)(%r13), %rsi
    xor     %ecx, %ecx
3:  mov     (%rsi,%rcx), %rax
    cmp     (L + 16)(%rsp,%rcx), %rax
    jne     6f
    add     $8, %ecx
    cmp     $32, %ecx
    jb      3b
    xor     %eax, %eax
    jmp     99f
6:
.if FORK >= FORK_GLOAS
    cmpq    $0, (L + 56)(%rsp)              # then the body of the test genesis (genesis.py): its bid the state's latest_execution_payload_bid
    jne     61f
    movq    $1, (L + 56)(%rsp)
    ADDRESS %rdi, lantern_type_ExecutionPayloadBid
    PART    %rsi, %rax, %r13, BeaconState_latest_execution_payload_bid
    mov     %r12, %rdx
    lea     L(%rsp), %rcx
    CALL_GLOBAL ssz_serialize_size
    test    %rax, %rax
    jnz     8f
    mov     L(%rsp), %rcx                   # the bytes of a bid with no commitments: the default bid's
    cmp     $(24 + ExecutionPayloadBid_execution_requests_root__ssz + 32), %rcx
    jne     61f
    mov     (%r12), %rax
    lea     8(%rcx), %rdx
    cmp     %rdx, %rax
    jb      8f
    sub     %rcx, %rax
    and     $-8, %rax
    mov     %rax, (%r12)
    lea     (%r12,%rax), %rdx               # its ByteList at the end of scratch
    mov     %rdx, S7(%rsp)
    mov     %rcx, (%rdx)
    movq    $24, 8(%rdx)
    movq    $0, 16(%rdx)
    ADDRESS %rdi, lantern_type_ExecutionPayloadBid
    PART    %rsi, %rax, %r13, BeaconState_latest_execution_payload_bid
    mov     %r12, %rdx
    mov     S7(%rsp), %rcx
    CALL_GLOBAL ssz_serialize
    test    %rax, %rax
    jnz     8f
    lea     (24 + 84)(%r15), %rsi           # into the body's bytes: the bid's message
    mov     BeaconBlockBody_signed_execution_payload_bid__ssz(%rsi), %eax
    add     %rax, %rsi
    mov     (%rsi), %eax
    lea     (%rsi,%rax), %rdi
    mov     S7(%rsp), %rax
    mov     16(%rax), %rdx
    lea     24(%rax), %rsi
    call    lantern_copy
    mov     %r15, %rax                      # the scratch back: up to the block's bytes
    sub     %r12, %rax
    mov     %rax, (%r12)
    mov     (L + 48)(%rsp), %rax
    mov     %rax, (%r14)
    jmp     4b
61:
.endif
    mov     $LANTERN_INVALID_ANCHOR, %eax
    jmp     99f
7:  mov     $LANTERN_INVALID_ENCODING, %eax
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 64
SPEC_END node_anchor

/*
 * (state, node, epoch, count): node.md, lantern_node_custody: get_validators_custody_requirement of
 * the state and the validators of the node's NodeProposer entries live at the epoch; 0 with none.
 * A leaf: uses rax, r8-r11, and the argument registers.
 */
SPEC_FUNCTION node_custody
    UNWIND_END_PROLOGUE
    mov     (%rdx), %r8                     # the epoch
    mov     Node_proposers(%rsi), %r9
    add     %rsi, %r9
    mov     (Node_proposers + 8)(%rsi), %r10
    xor     %eax, %eax                      # the balance
    xor     %r11d, %r11d                    # the validators
1:  test    %r10, %r10
    jz      3f
    cmp     NodeProposer_until_epoch(%r9), %r8
    jae     2f
    mov     $1, %r11d
    mov     NodeProposer_validator_index(%r9), %rdx
    cmp     (BeaconState_validators + 8)(%rdi), %rdx
    jae     2f
    shl     $7, %rdx
    add     BeaconState_validators(%rdi), %rdx
    add     %rdi, %rdx
    add     Validator_effective_balance(%rdx), %rax
    jc      6f
2:  add     $NodeProposer__mem, %r9
    dec     %r10
    jmp     1b
3:  test    %r11, %r11
    jz      8f
    mov     (Node_config + CONFIG_NUMBER_OF_CUSTODY_GROUPS)(%rsi), %r10
    mov     (Node_config + CONFIG_BALANCE_PER_ADDITIONAL_CUSTODY_GROUP)(%rsi), %r9
    test    %r9, %r9
    jz      7f
    xor     %edx, %edx
    div     %r9
    mov     %rax, %r11
    mov     (Node_config + CONFIG_VALIDATOR_CUSTODY_REQUIREMENT)(%rsi), %r9
    cmp     %r9, %r11
    cmovb   %r9, %r11
    cmp     %r10, %r11
    cmova   %r10, %r11
    mov     %r11, (%rcx)
    xor     %eax, %eax
    ret
8:  movq    $0, (%rcx)
    xor     %eax, %eax
    ret
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
7:  mov     $LANTERN_INVALID_CONFIG, %eax
    ret
SPEC_END node_custody

/*
 * (bytes, room, scratch, state): node.md, NODE_WORK_ARCHIVE_LOAD: the BeaconState of the SSZ bytes,
 * decoded as node_anchor_block decodes its state, into state with room; nothing changed when it
 * is short. rbp room, r12 scratch, r13 state, r15 the decoded state, S8 the scratch's size,
 * restored on return. Locals: L a size.
 */
SPEC_FUNCTION node_archive_state
    ENTER 16
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     (%r12), %rax
    mov     %rax, S8(%rsp)
    mov     %rdi, %rsi
    ADDRESS %rdi, lantern_type_BeaconState
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      7f
    mov     %rdx, %r15
    mov     %r15, %rdi
    mov     %rbp, %rsi
    lea     L(%rsp), %rdx
    call    lantern_beacon_state_copy_size
    mov     L(%rsp), %rax
    cmp     %rax, (%r13)
    jb      8f
    mov     %r15, %rdi
    mov     %rbp, %rsi
    mov     %r13, %rdx
    call    lantern_beacon_state_copy
    test    %rax, %rax
    jnz     8f
    xor     %eax, %eax
    jmp     99f
7:  mov     $LANTERN_INVALID_ENCODING, %eax
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 16
SPEC_END node_archive_state

/*
 * (data, room, scratch, state, block): the anchor of a start from the node's own history: data
 * holds two ByteLists, the second at the first multiple of 8 after the first: the SSZ bytes of a
 * BeaconState, then those of the message of its block, with the state's slot and root. state:
 * the state with room; block: the message. rbp room, r12 scratch, r13 state, r14 block, r15 the
 * decoded state, then the block's ByteList, S7 data's bytes, S8 the scratch size, restored on
 * return, S9 their count, S10 the block's place. Locals: L a size, L+16 a root.
 */
SPEC_FUNCTION node_anchor_block
    ENTER 48
    mov     8(%rdi), %rax
    add     %rdi, %rax
    mov     %rax, S7(%rsp)
    mov     16(%rdi), %rax
    mov     %rax, S9(%rsp)
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     (%r12), %rax
    mov     %rax, S8(%rsp)
    mov     S9(%rsp), %rdx                  # the state's ByteList: offset 24, size 24 + count, inside
    cmp     $24, %rdx
    jb      7f
    mov     S7(%rsp), %rsi
    cmpq    $24, 8(%rsi)
    jne     7f
    mov     16(%rsi), %rcx
    cmp     %rdx, %rcx
    ja      7f
    add     $24, %rcx
    cmp     %rcx, (%rsi)
    jne     7f
    cmp     %rdx, %rcx
    ja      7f
    add     $7, %rcx
    and     $-8, %rcx
    mov     %rcx, S10(%rsp)
    ADDRESS %rdi, lantern_type_BeaconState  # decoded, then copied with room
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      7f
    mov     %rdx, %r15
    mov     %r15, %rdi
    mov     %rbp, %rsi
    lea     L(%rsp), %rdx
    call    lantern_beacon_state_copy_size
    mov     L(%rsp), %rax
    cmp     %rax, (%r13)
    jb      8f
    mov     %r15, %rdi
    mov     %rbp, %rsi
    mov     %r13, %rdx
    call    lantern_beacon_state_copy
    test    %rax, %rax
    jnz     8f
    mov     S8(%rsp), %rax
    mov     %rax, (%r12)
    mov     S10(%rsp), %rax                 # the block's ByteList, the same way
    lea     24(%rax), %rcx
    cmp     S9(%rsp), %rcx
    ja      7f
    mov     S7(%rsp), %r15
    add     %rax, %r15
    mov     S9(%rsp), %rdx
    sub     %rax, %rdx
    cmpq    $24, 8(%r15)
    jne     7f
    mov     16(%r15), %rcx
    cmp     %rdx, %rcx
    ja      7f
    add     $24, %rcx
    cmp     %rcx, (%r15)
    jne     7f
    cmp     %rdx, %rcx
    ja      7f
    ADDRESS %rdi, lantern_type_BeaconBlock
    mov     %r15, %rsi
    mov     %r12, %rdx
    mov     %r14, %rcx
    CALL_GLOBAL ssz_deserialize
    mov     S8(%rsp), %rcx
    mov     %rcx, (%r12)
    cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     7f
    mov     BeaconBlock_slot(%r14), %rax    # its slot and state_root are the state's
    cmp     NODE_STATE_SLOT(%r13), %rax
    jne     6f
    ADDRESS %rdi, lantern_type_BeaconState
    mov     %r13, %rsi
    mov     %r12, %rdx
    lea     (L + 16)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    mov     S8(%rsp), %rcx
    mov     %rcx, (%r12)
    test    %rax, %rax
    jnz     8f
    lea     BeaconBlock_state_root(%r14), %rdi
    lea     (L + 16)(%rsp), %rsi
    NE32    %rdi, %rsi, 6f
    xor     %eax, %eax
    jmp     99f
6:  mov     $LANTERN_INVALID_ANCHOR, %eax
    jmp     99f
7:  mov     $LANTERN_INVALID_ENCODING, %eax
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 48
SPEC_END node_anchor_block

/*
 * (state, scratch, out, size): size: the bytes of a ByteList of the state's SSZ bytes, 24 + their
 * count; out: that ByteList, when its size field holds at least size. rbx state, rbp scratch,
 * r12 out, r13 size, r14 the scratch size, restored on return.
 */
SPEC_FUNCTION node_state_bytes
    ENTER 0
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     (%rbp), %r14
    ADDRESS %rdi, lantern_type_BeaconState
    mov     %rbx, %rsi
    mov     %rbp, %rdx
    mov     %r13, %rcx
    CALL_GLOBAL ssz_serialize_size
    mov     %r14, (%rbp)
    test    %rax, %rax
    jnz     8f
    mov     (%r13), %rax
    cmp     %rax, (%r12)
    jb      8f
    ADDRESS %rdi, lantern_type_BeaconState
    mov     %rbx, %rsi
    mov     %rbp, %rdx
    mov     %r12, %rcx
    CALL_GLOBAL ssz_serialize
    mov     %r14, (%rbp)
    test    %rax, %rax
    jnz     8f
    xor     %eax, %eax
    LEAVE 0
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 0
SPEC_END node_state_bytes

/* (pre, room, config, scratch, out): upgrade_to_<fork> of the object's fork; phase0 has none. */
SPEC_FUNCTION node_upgrade
    ENTER 0
.if FORK == FORK_ALTAIR
    call    lantern_upgrade_to_altair
.elseif FORK == FORK_BELLATRIX
    call    lantern_upgrade_to_bellatrix
.elseif FORK == FORK_CAPELLA
    call    lantern_upgrade_to_capella
.elseif FORK == FORK_DENEB
    call    lantern_upgrade_to_deneb
.elseif FORK == FORK_ELECTRA
    call    lantern_upgrade_to_electra
.elseif FORK == FORK_FULU
    call    lantern_upgrade_to_fulu
.elseif FORK == FORK_GLOAS
    call    lantern_upgrade_to_gloas
.else
    mov     $LANTERN_INVALID_SLOT, %eax
.endif
    LEAVE 0
SPEC_END node_upgrade

/*
 * (data, state, config, scratch, result): the post-state again of a block the node imported:
 * state_transition of the SignedBeaconBlock in data with validate_result 0 and slots_done 1.
 * rbx data, rbp state, r12 config, r13 scratch, r14 result, S10 the scratch size. Locals: L
 * TransitionOptions.
 */
SPEC_FUNCTION node_replay
    ENTER 32
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     (%r13), %rax
    mov     %rax, S10(%rsp)
    movq    $0, (%r14)
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
    mov     %rbx, %rsi
    mov     %r13, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    movq    $0, L(%rsp)                     # validate_result 0, execution_valid 1, slots_done 1
    movq    $1, (L + 8)(%rsp)
    movq    $1, (L + 16)(%rsp)
    mov     %rbp, %rdi
    mov     %rdx, %rsi
    lea     L(%rsp), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    mov     %r14, %r9
    call    lantern_state_transition
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r14)
    xor     %eax, %eax
99: mov     S10(%rsp), %rcx
    mov     %rcx, (%r13)
    LEAVE 32
SPEC_END node_replay

/*
 * (data, state, config, root, scratch, result): the proposer signature of the block in data, of
 * any fork, with the validators of state and the fork version of the block's epoch (node.md,
 * lantern_node_backfill). rbx data, rbp state, r12 config, r13 root, r14 scratch, r15 result, S8
 * the block's bytes, S9 the validator. Locals: L the epoch, L+8 the fork version, L+16 the domain
 * type, L+24 a ByteList header, L+48 the signing root, L+80 the root, L+112 the domain.
 */
SPEC_FUNCTION node_backfill
    ENTER 144
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    cmpq    $(100 + 84), 16(%rbx)
    jb      7f
    mov     8(%rbx), %rax
    add     %rbx, %rax
    mov     %rax, S8(%rsp)
    mov     100(%rax), %rcx                 # the genesis block has no proposer
    test    %rcx, %rcx
    jz      5f
    mov     108(%rax), %rdx
    cmp     (BeaconState_validators + 8)(%rbp), %rdx
    jae     6f
    VALIDATOR %rax, %rbp, %rdx
    mov     %rax, S9(%rsp)
    shr     $LOG2_SLOTS_PER_EPOCH, %rcx
    mov     %rcx, L(%rsp)
    lea     L(%rsp), %rdi                   # compute_fork_version(the block's epoch)
    mov     %r12, %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_compute_fork_version
    movl    $DOMAIN_BEACON_PROPOSER, (L + 16)(%rsp)
    lea     (L + 16)(%rsp), %rdi
    lea     (L + 8)(%rsp), %rsi
    lea     BeaconState_genesis_validators_root(%rbp), %rdx
    mov     %r14, %rcx
    lea     (L + 112)(%rsp), %r8
    call    lantern_compute_domain
    test    %rax, %rax
    jnz     99f
    lea     (L + 80)(%rsp), %rax            # compute_signing_root: hash_tree_root(SigningData(root, domain))
    COPY32  %rax, %r13
    lea     (L + 80)(%rsp), %rdi
    ADDRESS %rsi, .Lsha256_length_64
    lea     (L + 48)(%rsp), %rdx
    call    lantern_sha256_short
    mov     S9(%rsp), %rdi
    add     $Validator_pubkey, %rdi
    mov     S8(%rsp), %rsi
    add     $4, %rsi
    lea     (L + 24)(%rsp), %rdx
    mov     %r14, %rcx
    call    lantern_verify_root_signature
    test    %rax, %rax
    jnz     99f
    test    %rdx, %rdx
    jz      8f
5:  movq    $0, (%r15)                      # LANTERN_VALID
    xor     %eax, %eax
    jmp     99f
6:  mov     $LANTERN_INVALID_PROPOSER_INDEX, %ecx
    jmp     9f
7:  mov     $LANTERN_INVALID_ENCODING, %ecx
    jmp     9f
8:  mov     $LANTERN_INVALID_BLOCK_SIGNATURE, %ecx
9:  mov     %rcx, (%r15)
    xor     %eax, %eax
99: LEAVE 144
SPEC_END node_backfill

/*
 * (store, data, is_from_block, state, scratch, result, target): validate_on_attestation of the
 * Attestation in data; with no target checkpoint state (state 0) the result is
 * LANTERN_NEED_TARGET_STATE and target holds the target checkpoint, else on_attestation.
 * rbx store, rbp data then the attestation, r12 is_from_block, r13 state, r14 scratch,
 * r15 result, S7 target, S8 the scratch size, restored on return.
 */
SPEC_FUNCTION node_attestation
    ENTER 0
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    mov     (0 + 96)(%rsp), %rax            # the seventh argument
    mov     %rax, S7(%rsp)
    mov     (%r14), %rax
    mov     %rax, S8(%rsp)
    movq    $0, (%r15)
    ADDRESS %rdi, lantern_type_Attestation
    mov     %rbp, %rsi
    mov     %r14, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rdx, %rbp
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_validate_on_attestation
    test    %rax, %rax
    jz      1f
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      8f
    mov     %rax, (%r15)                    # a failed check
    xor     %eax, %eax
    jmp     99f
1:  test    %r13, %r13
    jnz     2f
    mov     S7(%rsp), %rdi
    mov     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rax
    mov     %rax, (%rdi)
    lea     (Attestation_data + AttestationData_target + Checkpoint_root)(%rbp), %rsi
    add     $8, %rdi
    COPY32  %rdi, %rsi
    movq    $LANTERN_NEED_TARGET_STATE, (%r15)
    xor     %eax, %eax
    jmp     99f
2:  mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    mov     %r15, %r9
    call    lantern_on_attestation
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r15)
    xor     %eax, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r14)
    LEAVE 0
SPEC_END node_attestation

/*
 * (store, data, state, scratch, result): on_attester_slashing of the AttesterSlashing in data.
 * rbx store, rbp data, r12 state, r13 scratch, r14 result, S8 the scratch size, restored on return.
 */
SPEC_FUNCTION node_attester_slashing
    ENTER 0
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     (%r13), %rax
    mov     %rax, S8(%rsp)
    movq    $0, (%r14)
    ADDRESS %rdi, lantern_type_AttesterSlashing
    mov     %rbp, %rsi
    mov     %r13, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rbx, %rdi
    mov     %rdx, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    mov     %r14, %r8
    call    lantern_on_attester_slashing
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r14)
    xor     %eax, %eax
99: mov     S8(%rsp), %rcx
    mov     %rcx, (%r13)
    LEAVE 0
SPEC_END node_attester_slashing

/*
 * (state rdi, epoch rsi, out rdx) -> rax: get_randao_mix of the epoch (2^64 - 1: the state's
 * epoch) when the state holds it, from the state's epoch - EPOCHS_PER_HISTORICAL_VECTOR + 1 to its
 * epoch; else LANTERN_NO_STATE_ANSWER (node.md, lantern_node_randao).
 */
SPEC_FUNCTION node_randao
    FRAME 0
    mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     $-1, %rsi
    cmove   %rax, %rsi
    cmp     %rax, %rsi
    ja      8f
    sub     %rsi, %rax
    cmp     $EPOCHS_PER_HISTORICAL_VECTOR, %rax
    jae     8f
    and     $(EPOCHS_PER_HISTORICAL_VECTOR - 1), %rsi
    shl     $5, %rsi
    lea     BeaconState_randao_mixes(%rdi,%rsi), %rsi
    mov     %rdx, %rdi
    mov     $32, %edx
    call    lantern_copy
    xor     %eax, %eax
    UNFRAME 0
8:  mov     $LANTERN_NO_STATE_ANSWER, %eax
    UNFRAME 0
SPEC_END node_randao

/*
 * (store, scratch, out, all) -> status: get_weight of each node of the store, in node order, a u64 a
 * node at out, as lantern_get_head computes them all at once (node.md, lantern_node_weights); gloas:
 * the weight of each block's pending node. all 1: 24 bytes a node, gloas the weights of its pending,
 * empty and full nodes (0 for the last two of a block of the slot before the store's: is_previous_slot_
 * payload_decision), before gloas the weight and two zeros. rbx store, rbp scratch, r12 out, r13 node
 * count, r14 the flags at the end of scratch, then in gloas the 24 bytes a node of lantern_weights; r15 all.
 */
SPEC_FUNCTION node_weights
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r15
    NEED_BALANCES %rbx, 8f
    mov     (Store_blocks + 8)(%rbx), %r13
    mov     (%rbp), %rax
.if FORK >= FORK_GLOAS
    mov     %r13, %rcx
    shl     $5, %rcx
.else
    lea     (,%r13,8), %rcx
.endif
    lea     LANTERN_SCRATCH_FIXED(%rcx), %rdx
    cmp     %rdx, %rax
    jb      9f
    sub     %rcx, %rax
    lea     (%rbp,%rax), %r14
    mov     %r14, %rdi
    mov     %rcx, %rsi
    ZERO_SPAN %rdi, %rsi, (L)
    mov     %rbx, %rdi
.if FORK >= FORK_GLOAS
    lea     (%r14,%r13,8), %rsi
    test    %r15, %r15
    cmovnz  %r12, %rsi                      # all: lantern_weights's 24 bytes a node into out
.else
    mov     %r12, %rsi
.endif
    mov     %r14, %rdx
    call    lantern_weights
    test    %rax, %rax
    jnz     7f
.if FORK >= FORK_GLOAS
    test    %r15, %r15
    jnz     4f
    lea     (%r14,%r13,8), %rdx             # each pending node's weight: the first of its 24 bytes
    xor     %ecx, %ecx
2:  cmp     %r13, %rcx
    jae     3f
    mov     (%rdx), %rsi
    mov     %rsi, (%r12,%rcx,8)
    add     $24, %rdx
    inc     %rcx
    jmp     2b
4:  STORE_SLOT %rbx, 6f                     # all: a block of the slot before the store's, 0 for its empty and full nodes
    mov     %rax, %r8
    xor     %eax, %eax                      # LANTERN_OK, as lantern_weights gave it
    xor     %ecx, %ecx
5:  cmp     %r13, %rcx
    jae     3f
    NODE    %rdx, %rbx, %rcx
    mov     BlockNode_slot(%rdx), %rdx
    add     $1, %rdx
    jc      6f
    cmp     %r8, %rdx
    jne     51f
    lea     (%rcx,%rcx,2), %rdx
    lea     (%r12,%rdx,8), %rdx
    movq    $0, 8(%rdx)
    movq    $0, 16(%rdx)
    andq    $~(F_OVERFLOW_E | F_OVERFLOW_F), (%r14,%rcx,8)  # and no overflow of theirs
51: inc     %rcx
    jmp     5b
3:
.else
    test    %r15, %r15                      # all: each weight, then two zeros, from the last node down
    jz      3f
    mov     %r13, %rcx
4:  test    %rcx, %rcx
    jz      3f
    dec     %rcx
    mov     (%r12,%rcx,8), %rsi
    lea     (%rcx,%rcx,2), %rdx
    lea     (%r12,%rdx,8), %rdx
    mov     %rsi, (%rdx)
    movq    $0, 8(%rdx)
    movq    $0, 16(%rdx)
    jmp     4b
3:
.endif
    mov     $F_OVERFLOW, %edx               # a sum past 2^64 - 1; all, gloas: of any of the three
.if FORK >= FORK_GLOAS
    test    %r15, %r15
    jz      11f
    mov     $(F_OVERFLOW | F_OVERFLOW_E | F_OVERFLOW_F), %edx
11:
.endif
    xor     %ecx, %ecx
1:  cmp     %r13, %rcx
    jae     7f
    test    %rdx, (%r14,%rcx,8)
    lea     1(%rcx), %rcx
    jz      1b
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
7:  LEAVE 16
8:  mov     $LANTERN_NEED_JUSTIFIED_STATE, %eax
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END node_weights
.if EPOCHS_PER_HISTORICAL_VECTOR & (EPOCHS_PER_HISTORICAL_VECTOR - 1)
.error "lantern_node_randao takes EPOCHS_PER_HISTORICAL_VECTOR as a power of two"
.endif

/*
 * (state rdi, epoch rsi, scratch rdx, out rcx) -> rax: the index of each member of the state's
 * sync committee of the epoch (2^64 - 1: the state's epoch), current_sync_committee for the
 * period of the state's epoch, next_sync_committee for the next, by lantern_find_pubkeys with its table at
 * the end of scratch (node.md, lantern_node_sync_committee). Before altair, or another period:
 * LANTERN_NO_STATE_ANSWER.
 */
SPEC_FUNCTION node_sync_committee
    FRAME 0
.if FORK >= FORK_ALTAIR
    mov     %rdx, %r8
    mov     BeaconState_slot(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     $-1, %rsi
    cmove   %rax, %rsi
    mov     $EPOCHS_PER_SYNC_COMMITTEE_PERIOD, %r9d
    xor     %edx, %edx
    div     %r9
    mov     %rax, %r10
    mov     %rsi, %rax
    xor     %edx, %edx
    div     %r9
    mov     $(BeaconState_current_sync_committee + SyncCommittee_pubkeys), %esi
    cmp     %r10, %rax
    je      1f
    inc     %r10
    cmp     %r10, %rax
    jne     8f
    mov     $(BeaconState_next_sync_committee + SyncCommittee_pubkeys), %esi
1:  mov     (%r8), %rax                     # the key table at the end of scratch
    sub     $(SYNC_TABLE_BYTES + 24), %rax
    jb      9f
    add     %rdi, %rsi
    mov     %rcx, %rdx
    lea     (%r8,%rax), %rcx
    call    lantern_find_pubkeys
    test    %rax, %rax
    jnz     7f
    UNFRAME 0
7:  mov     $LANTERN_INVALID_ENCODING, %eax
    UNFRAME 0
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    UNFRAME 0
8:
.endif
    mov     $LANTERN_NO_STATE_ANSWER, %eax
    UNFRAME 0
SPEC_END node_sync_committee

/* lantern_node_blinded_block: the end of the offsets in a body's fixed part, the last of them that of the last variable field */
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
.if FORK >= FORK_ELECTRA
.set BLINDED_BODY_OFFSETS_END, BeaconBlockBody_execution_requests__ssz + 4
.elseif FORK >= FORK_DENEB
.set BLINDED_BODY_OFFSETS_END, BeaconBlockBody_blob_kzg_commitments__ssz + 4
.elseif FORK >= FORK_CAPELLA
.set BLINDED_BODY_OFFSETS_END, BeaconBlockBody_bls_to_execution_changes__ssz + 4
.else
.set BLINDED_BODY_OFFSETS_END, BeaconBlockBody_execution_payload__ssz + 4
.endif
.endif

/*
 * (block rdi, scratch rsi, out rdx) -> rax: the SSZ bytes of the SignedBlindedBeaconBlock of the
 * SignedBeaconBlock in the ByteList block, in the ByteList out (node.md,
 * lantern_node_blinded_block); before bellatrix the bytes of block; gloas blocks have no blinded
 * form. rbx the block's bytes, rbp
 * their count, r12 the body's place in them, r13 out, r14 scratch, r15 the payload's place.
 * Locals: L the scratch's size, L+8 the header's SSZ ByteList, L+16 block, L+24 the header's
 * bytes less the payload's, L+32 the payload's end, L+40 the header's value.
 */
SPEC_FUNCTION node_blinded_block
    ENTER 48
.if FORK >= FORK_GLOAS
    mov     $LANTERN_INVALID_EVENT, %eax
    LEAVE 48
.endif
    mov     %rdi, (L + 16)(%rsp)
    mov     8(%rdi), %rbx
    add     %rdi, %rbx
    mov     16(%rdi), %rbp
    mov     %rdx, %r13
    mov     %rsi, %r14
    mov     (%r14), %rax
    mov     %rax, L(%rsp)
.if FORK < FORK_BELLATRIX || FORK >= FORK_GLOAS
    lea     24(%rbp), %rax                  # before bellatrix: the block's bytes
    cmp     (%r13), %rax
    ja      8f
    movq    $24, 8(%r13)
    mov     %rbp, 16(%r13)
    lea     24(%r13), %rdi
    mov     %rbx, %rsi
    mov     %rbp, %rdx
    call    lantern_copy
    jmp     7f
.else
    cmp     $100, %rbp                      # the message at the offset at byte 0, its body at the offset in it
    jb      91f
    mov     (%rbx), %eax
    lea     84(%rax), %rcx
    cmp     %rbp, %rcx
    ja      91f
    mov     BeaconBlock_body__ssz(%rbx,%rax), %ecx
    lea     (%rax,%rcx), %r12
    lea     BLINDED_BODY_OFFSETS_END(%r12), %rcx
    cmp     %rbp, %rcx
    ja      91f
    mov     BeaconBlockBody_execution_payload__ssz(%rbx,%r12), %eax  # the payload: from its offset to the next field's, else to the end
    lea     (%r12,%rax), %r15
.if FORK >= FORK_CAPELLA
    mov     BeaconBlockBody_bls_to_execution_changes__ssz(%rbx,%r12), %eax
    add     %r12, %rax
.else
    mov     %rbp, %rax
.endif
    mov     %rax, (L + 32)(%rsp)
    cmp     %rax, %r15
    ja      91f
    cmp     %rbp, %rax
    ja      91f
    ADDRESS %rdi, lantern_type_SignedBeaconBlock    # the decoded block's payload
    mov     (L + 16)(%rsp), %rsi
    mov     %r14, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      91f
    PART    %rax, %rcx, %rdx, SignedBeaconBlock_message
    PART    %rsi, %rcx, %rax, BeaconBlock_body
    PART    %rax, %rcx, %rsi, BeaconBlockBody_execution_payload
    mov     (%r14), %rcx                    # its header, as process_execution_payload builds it
    TX_BYTES %rdx, %rax
    add     $(LANTERN_SCRATCH_FIXED + HEADER_ROOM + 24 + PAYLOAD_WLIST_BYTES + 1024), %rdx
    cmp     %rdx, %rcx
    jb      8f
    lea     -HEADER_ROOM(%r14,%rcx), %rdi
    mov     %rdi, (L + 40)(%rsp)
    mov     %rax, %rsi
    mov     %r14, %rdx
    call    lantern_build_payload_header
    test    %rax, %rax
    jnz     6f
    mov     (L + 40)(%rsp), %rax            # its SSZ bytes, in a ByteList of 1024 bytes below it
    sub     %r14, %rax
    sub     $1024, %rax
    lea     (%r14,%rax), %rcx
    movq    $1024, (%rcx)
    mov     %rcx, (L + 8)(%rsp)
    mov     %rax, (%r14)
    ADDRESS %rdi, lantern_type_ExecutionPayloadHeader
    mov     (L + 40)(%rsp), %rsi
    mov     %r14, %rdx
    CALL_GLOBAL ssz_serialize
    test    %rax, %rax
    jnz     6f
    mov     (L + 8)(%rsp), %rax             # out: the block's bytes to the payload, the header's, the block's after the payload
    mov     16(%rax), %rcx
    mov     (L + 32)(%rsp), %rdx
    sub     %r15, %rdx
    sub     %rdx, %rcx
    mov     %rcx, (L + 24)(%rsp)
    lea     (%rbp,%rcx), %rax
    lea     24(%rax), %rdx
    cmp     (%r13), %rdx
    ja      8f
    movq    $24, 8(%r13)
    mov     %rax, 16(%r13)
    lea     24(%r13), %rdi
    mov     %rbx, %rsi
    mov     %r15, %rdx
    call    lantern_copy
    mov     (L + 8)(%rsp), %rax
    lea     24(%r13,%r15), %rdi
    mov     8(%rax), %rsi
    add     %rax, %rsi
    mov     16(%rax), %rdx
    call    lantern_copy
    mov     (L + 8)(%rsp), %rax
    lea     24(%r13,%r15), %rdi
    add     16(%rax), %rdi
    mov     (L + 32)(%rsp), %rsi
    mov     %rbp, %rdx
    sub     %rsi, %rdx
    add     %rbx, %rsi
    call    lantern_copy
.if FORK >= FORK_CAPELLA
    mov     (L + 24)(%rsp), %rcx            # the offsets after the payload's grow by the header's bytes less the payload's
    lea     24(%r13,%r12), %rax
    add     %ecx, BeaconBlockBody_bls_to_execution_changes__ssz(%rax)
.if FORK >= FORK_DENEB
    add     %ecx, BeaconBlockBody_blob_kzg_commitments__ssz(%rax)
.endif
.if FORK >= FORK_ELECTRA
    add     %ecx, BeaconBlockBody_execution_requests__ssz(%rax)
.endif
.endif
.endif
7:  mov     L(%rsp), %rax
    mov     %rax, (%r14)
    xor     %eax, %eax
    LEAVE 48
6:  cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    je      8f
91: mov     L(%rsp), %rax
    mov     %rax, (%r14)
    mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE 48
8:  mov     L(%rsp), %rax
    mov     %rax, (%r14)
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 48
SPEC_END node_blinded_block

/*
 * (state, kind pointer, out) -> status. The view is the state-relative offset, count and stride
 * of the selected pending list (node.md, lantern_node_pending).
 */
SPEC_LEAF node_pending
.if FORK >= FORK_ELECTRA
    mov     (%rsi), %rsi
    test    %rsi, %rsi
    je      1f
    cmp     $1, %rsi
    je      2f
    cmp     $2, %rsi
    je      3f
.if FORK >= FORK_GLOAS
    cmp     $3, %rsi
    je      4f
    cmp     $4, %rsi
    je      5f
.endif
.endif
    mov     $LANTERN_NO_STATE_ANSWER, %eax
    ret
.if FORK >= FORK_ELECTRA
1:  mov     $BeaconState_pending_deposits, %eax
    mov     $PendingDeposit__mem, %esi
    jmp     6f
2:  mov     $BeaconState_pending_partial_withdrawals, %eax
    mov     $PendingPartialWithdrawal__mem, %esi
    jmp     6f
3:  mov     $BeaconState_pending_consolidations, %eax
    mov     $PendingConsolidation__mem, %esi
.if FORK >= FORK_GLOAS
    jmp     6f
4:  mov     $BeaconState_builder_pending_payments, %eax
    mov     $(2 * SLOTS_PER_EPOCH), %ecx
    mov     $BuilderPendingPayment__mem, %esi
    jmp     7f
5:  mov     $BeaconState_builder_pending_withdrawals, %eax
    mov     $BuilderPendingWithdrawal__mem, %esi
.endif
6:  mov     (%rdi,%rax), %r8
    mov     8(%rdi,%rax), %rcx
    mov     %r8, %rax
7:  mov     %rax, (%rdx)
    mov     %rcx, 8(%rdx)
    mov     %rsi, 16(%rdx)
    xor     %eax, %eax
    ret
.endif
SPEC_END node_pending
.if FORK >= FORK_ELECTRA
.if PendingDeposit__mem != 192 || PendingPartialWithdrawal__mem != 24 || PendingConsolidation__mem != 16
.error "lantern_node_pending: an item is its SSZ encoding"
.endif
.endif
.if FORK >= FORK_GLOAS
.if BuilderPendingPayment__mem != 56 || BuilderPendingPayment_withdrawal != 8 || BuilderPendingPayment_proposer_index != 48 || BuilderPendingWithdrawal__mem != 40 || BuilderPendingWithdrawal_fee_recipient != 0 || BuilderPendingWithdrawal_amount != 24 || BuilderPendingWithdrawal_builder_index != 32
.error "lantern_node_pending: the builder items as lantern_api_pending_item and lantern_api_pending_ssz read them"
.endif
.endif

/*
 * (state rdi, out rsi) -> rax: the state's builders, at out their state-relative offset, at out + 8 their count, at
 * out + 16 the bytes of one; before gloas LANTERN_NO_STATE_ANSWER (node.md, lantern_node_builders).
 */
SPEC_LEAF node_builders
.if FORK >= FORK_GLOAS
    mov     (BeaconState_builders + 8)(%rdi), %rcx
    mov     BeaconState_builders(%rdi), %rax
    mov     %rax, (%rsi)
    mov     %rcx, 8(%rsi)
    movq    $Builder__mem, 16(%rsi)
    xor     %eax, %eax
.else
    mov     $LANTERN_NO_STATE_ANSWER, %eax
.endif
    ret
SPEC_END node_builders
.if FORK >= FORK_GLOAS
.if Builder__mem != 96 || Builder_pubkey != 0 || Builder_version != 48 || Builder_execution_address != 49 || Builder_balance != 72 || Builder_deposit_epoch != 80 || Builder_withdrawable_epoch != 88
.error "lantern_node_builders: a Builder as lantern_api_builder_item and lantern_api_builder_status read it"
.endif
.endif

/*
 * (state rdi, slot rsi, config rdx, out rcx) -> rax: the slot and get_ptc(state, slot), 8 + 8 *
 * PTC_SIZE bytes: the SSZ bytes of getStatePtc's Container{slot, validators}; before gloas, or a slot
 * get_ptc asserts on, LANTERN_NO_STATE_ANSWER (node.md, lantern_node_ptc). r10 out.
 */
SPEC_FUNCTION node_ptc
    FRAME 64
.if FORK >= FORK_GLOAS
    mov     %rcx, %r10
    mov     %rsi, (%r10)
    mov     %r10, 56(%rsp)
    PTC_ADDRESS 0
    mov     56(%rsp), %r10
    test    %rax, %rax
    jnz     8f
    lea     8(%r10), %rdi
    MOVQ    %rdx, PayloadTimelinessCommittee__mem
    call    lantern_copy
    xor     %eax, %eax
    UNFRAME 64
8:
.endif
    mov     $LANTERN_NO_STATE_ANSWER, %eax
    UNFRAME 64
SPEC_END node_ptc
.if FORK >= FORK_GLOAS
.if PayloadTimelinessCommittee__mem != 8 * PTC_SIZE
.error "lantern_node_ptc: a PayloadTimelinessCommittee is PTC_SIZE u64"
.endif
.endif

/*
 * (state rdi, out rsi) -> rax: the state's proposer_lookahead, (MIN_SEED_LOOKAHEAD + 1) *
 * SLOTS_PER_EPOCH u64; before fulu LANTERN_NO_STATE_ANSWER (node.md, lantern_node_proposer_lookahead).
 */
/* Fixed-length inline copy with separate code for the two presets. */
SPEC_LEAF node_proposer_lookahead
.if FORK >= FORK_FULU
    .irp    pos, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184, 192, 200, 208, 216, 224, 232, 240, 248, 256, 264, 272, 280, 288, 296, 304, 312, 320, 328, 336, 344, 352, 360, 368, 376, 384, 392, 400, 408, 416, 424, 432, 440, 448, 456, 464, 472, 480, 488, 496, 504
.if \pos < 8 * API_LOOKAHEAD_SLOTS
    mov     (BeaconState_proposer_lookahead + \pos)(%rdi), %rax
    mov     %rax, \pos(%rsi)
.endif
    .endr
    RETURN_OK
.else
    mov     $LANTERN_NO_STATE_ANSWER, %eax
    ret
.endif
SPEC_END node_proposer_lookahead

/*
 * rax = a status: in the root r14 of lantern_node_gossip for the valid beacon_attestation rbp,
 * its data.slot, its committee index, its member and 0 (node.md): from electra, the member is the
 * place of attester_index in lantern_get_beacon_committee of the head state of the args rbx, +
 * 2^16 times the committee's length, the committee a list at the end of the scratch r12; before
 * electra, 0. r13 the list, r15 the scratch's size. Locals: L the slot, L+8 the index.
 */
LOCAL_FUNCTION lantern_node_gossip_member
    ENTER 16
.if FORK >= FORK_ELECTRA
    mov     (SingleAttestation_data + AttestationData_slot)(%rbp), %rax
    mov     SingleAttestation_committee_index(%rbp), %rcx
.else
    mov     (Attestation_data + AttestationData_slot)(%rbp), %rax
    mov     (Attestation_data + AttestationData_index)(%rbp), %rcx
.endif
    mov     %rax, (%r14)
    mov     %rcx, 8(%r14)
    movq    $0, 16(%r14)
    movq    $0, 24(%r14)
.if FORK >= FORK_ELECTRA
    mov     %rax, L(%rsp)
    mov     %rcx, (L + 8)(%rsp)
    mov     (%r12), %r15                    # the committee's list at the end of scratch
    mov     $(LIST_FIXED + 8 * MAX_VALIDATORS_PER_COMMITTEE), %edx
    mov     %r15, %rax
    sub     %rdx, %rax
    jb      8f
    mov     %rax, (%r12)
    lea     (%r12,%rax), %r13
    mov     %rdx, (%r13)
    movq    $LIST_FIXED, LIST_OFFSET(%r13)
    movq    $0, LIST_COUNT(%r13)
    mov     NodeGossip_head(%rbx), %rdi
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     NodeGossip_config(%rbx), %rcx
    mov     CONFIG_COMMITTEE_CACHE(%rcx), %rcx
    mov     %r12, %r8
    mov     %r13, %r9
    call    lantern_get_beacon_committee
    mov     %r15, (%r12)
    test    %rax, %rax
    jnz     9f
    mov     LIST_OFFSET(%r13), %rdx         # the attester's place
    add     %r13, %rdx
    mov     LIST_COUNT(%r13), %rcx
    mov     SingleAttestation_attester_index(%rbp), %rsi
    xor     %eax, %eax
1:  cmp     %rcx, %rax
    jae     7f
    cmp     %rsi, (%rdx,%rax,8)
    je      2f
    inc     %rax
    jmp     1b
2:  shl     $16, %rcx
    or      %rcx, %rax
    mov     %rax, 16(%r14)
.endif
7:  xor     %eax, %eax
9:  LEAVE 16
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
END_FUNCTION lantern_node_gossip_member

/* Reuse the block lookup temporary in node_gossip. Select the full
 * Store view if the state is absent, otherwise an empty view. Only
 * a match writes IGNORE and takes the caller's success exit. */
.macro GOSSIP_HELD
    lea     176(%rsp), %rdx
    COPY32  %rdx, %rdi
    mov     NodeGossip_store(%rbx), %rdi
    mov     (Store_blocks + 8)(%rdi), %rcx
    add     Store_blocks(%rdi), %rdi
    xor     %eax, %eax
    test    %rsi, %rsi
    cmovnz  %rax, %rcx
    mov     %rcx, 32(%rdx)
    movq    $BlockNode__mem, 40(%rdx)
    mov     %rdx, %rsi
    lea     48(%rdx), %rdx
    call    lantern_node_gossip_held
    cmpq    $-1, 224(%rsp)
    je      96f
    movq    $LANTERN_GOSSIP_IGNORE, (%r13)
    jmp     97f
96:
.endm

/*
 * (seen, store, gossip, head, proposer, justified, settings, config, data, scratch, result, root,
 * index): the gossip validation of the topic gossip.topic for
 * the message in data, decoded with the fork's type. For beacon_block, blob_sidecar and
 * data_column_sidecar (to fulu), execution_payload_bid and proposer_preferences the proposer
 * state first gets process_slots to the message's slot. A valid beacon_block gives its root and
 * blob count, and at index + 8 its bid's NODE_BID_BYTES (gloas; else zero); a valid blob_sidecar
 * the root of its block header and its index; a valid gloas data_column_sidecar or
 * execution_payload its beacon_block_root (and a column its index); a valid execution_payload_bid
 * its value at index; valid proposer_preferences their proposal_slot at index. rbx args, rbp
 * the message, r12 scratch, r13 result, r14 root, r15 the topic; S7-S10 the arguments past the sixth. Locals: L a slot, L+8 a result, L+16 the proposer
 * state, L+24 the scratch size, restored on return, L+32 index, L+40 a decoded envelope, L+48 its
 * inputs, in a table of its own (a NodeGossip, in rbx).
 */
SPEC_FUNCTION node_gossip
    ENTER 240
    lea     (L + 48)(%rsp), %rbx            # its inputs, in a table of its own
    mov     %rdi, NodeGossip_seen(%rbx)
    mov     %rsi, NodeGossip_store(%rbx)
    mov     (%rdx), %rax                    # the values: time_ms, topic, subnet
    mov     %rax, NodeGossip_time_ms(%rbx)
    mov     8(%rdx), %rax
    mov     %rax, NodeGossip_topic(%rbx)
    mov     16(%rdx), %rax
    mov     %rax, NodeGossip_subnet(%rbx)
.if FORK >= FORK_GLOAS
    mov     NodeGossip_topic(%rbx), %rax    # gloas bid and preferences: the head node and the envelope
    cmp     $GOSSIP_EXECUTION_PAYLOAD_BID, %rax
    je      102f
    cmp     $GOSSIP_PROPOSER_PREFERENCES, %rax
    jne     103f
.elseif FORK >= FORK_FULU
    mov     NodeGossip_topic(%rbx), %rax    # fulu: preferences of the epoch before the gloas fork
    cmp     $GOSSIP_PROPOSER_PREFERENCES, %rax
    jne     103f
.endif
.if FORK >= FORK_FULU
102: mov    (NodeGossip_fc_head - NodeGossip_time_ms)(%rdx), %rax
    mov     %rax, NodeGossip_fc_head(%rbx)
    mov     (NodeGossip_fc_head - NodeGossip_time_ms + 8)(%rdx), %rax
    mov     %rax, (NodeGossip_fc_head + 8)(%rbx)
    mov     (NodeGossip_envelope - NodeGossip_time_ms)(%rdx), %rax
    mov     %rax, NodeGossip_envelope(%rbx)
103:
.endif
    mov     %rcx, NodeGossip_head(%rbx)
    mov     %r8, NodeGossip_proposer(%rbx)
    mov     %r9, NodeGossip_justified(%rbx)
    mov     (240 + 96)(%rsp), %rax          # the seventh and eighth arguments: settings, config
    mov     %rax, NodeGossip_settings(%rbx)
    mov     (240 + 96 + 8)(%rsp), %rax
    mov     %rax, NodeGossip_config(%rbx)
    mov     (240 + 96 + 16)(%rsp), %rbp     # data, scratch, result, root, index
    mov     (240 + 96 + 24)(%rsp), %r12
    mov     (240 + 96 + 32)(%rsp), %r13
    mov     (240 + 96 + 40)(%rsp), %r14
    mov     (240 + 96 + 48)(%rsp), %r9
    mov     %r9, (L + 32)(%rsp)
    movq    $0, (%r9)
    pxor    %xmm0, %xmm0                    # the bid fields after index: zero but for a valid gloas block
    movdqu  %xmm0, 8(%r9)
    movdqu  %xmm0, 24(%r9)
    movdqu  %xmm0, 40(%r9)
    movdqu  %xmm0, 56(%r9)
    movq    $0, 72(%r9)
    mov     (%r12), %rax
    mov     %rax, (L + 24)(%rsp)
    movq    $0, (%r13)
    mov     NodeGossip_topic(%rbx), %r15
    ADDRESS %rdi, lantern_type_SignedBeaconBlock    # the type of the topic
    cmp     $GOSSIP_BEACON_BLOCK, %r15
    je      1f
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
    ADDRESS %rdi, lantern_type_SignedBlindedBeaconBlock # lantern's blinded block: publishBlindedBlockV2's checks
    cmp     $GOSSIP_BLINDED_BLOCK, %r15
    je      1f
.endif
    ADDRESS %rdi, lantern_type_SignedAggregateAndProof
    cmp     $GOSSIP_BEACON_AGGREGATE_AND_PROOF, %r15
    je      1f
.if FORK >= FORK_ELECTRA
    ADDRESS %rdi, lantern_type_SingleAttestation
.else
    ADDRESS %rdi, lantern_type_Attestation
.endif
    cmp     $GOSSIP_BEACON_ATTESTATION, %r15
    je      1f
    ADDRESS %rdi, lantern_type_SignedVoluntaryExit
    cmp     $GOSSIP_VOLUNTARY_EXIT, %r15
    je      1f
    ADDRESS %rdi, lantern_type_ProposerSlashing
    cmp     $GOSSIP_PROPOSER_SLASHING, %r15
    je      1f
    ADDRESS %rdi, lantern_type_AttesterSlashing
    cmp     $GOSSIP_ATTESTER_SLASHING, %r15
    je      1f
.if FORK >= FORK_ALTAIR
    ADDRESS %rdi, lantern_type_SignedContributionAndProof
    cmp     $GOSSIP_SYNC_COMMITTEE_CONTRIBUTION_AND_PROOF, %r15
    je      1f
    ADDRESS %rdi, lantern_type_SyncCommitteeMessage
    cmp     $GOSSIP_SYNC_COMMITTEE, %r15
    je      1f
.endif
.if FORK >= FORK_CAPELLA
    ADDRESS %rdi, lantern_type_SignedBLSToExecutionChange
    cmp     $GOSSIP_BLS_TO_EXECUTION_CHANGE, %r15
    je      1f
.endif
.if FORK == FORK_DENEB || FORK == FORK_ELECTRA
    ADDRESS %rdi, lantern_type_BlobSidecar
    cmp     $GOSSIP_BLOB_SIDECAR, %r15
    je      1f
.endif
.if FORK >= FORK_FULU
    ADDRESS %rdi, lantern_type_DataColumnSidecar
    cmp     $GOSSIP_DATA_COLUMN_SIDECAR, %r15
    je      1f
.endif
.if FORK >= FORK_GLOAS
    ADDRESS %rdi, lantern_type_SignedExecutionPayloadBid
    cmp     $GOSSIP_EXECUTION_PAYLOAD_BID, %r15
    je      1f
    ADDRESS %rdi, lantern_type_SignedExecutionPayloadEnvelope
    cmp     $GOSSIP_EXECUTION_PAYLOAD, %r15
    je      1f
    ADDRESS %rdi, lantern_type_PayloadAttestationMessage
    cmp     $GOSSIP_PAYLOAD_ATTESTATION_MESSAGE, %r15
    je      1f
.endif
.if FORK >= FORK_FULU
    ADDRESS %rdi, lantern_type_SignedProposerPreferences
    cmp     $GOSSIP_PROPOSER_PREFERENCES, %r15
    je      1f
.endif
    movq    $LANTERN_GOSSIP_IGNORE, (%r13)  # a topic of no type in this fork
    xor     %eax, %eax
    jmp     99f
1:  mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      7f
    mov     %rdx, %rbp
    mov     NodeGossip_proposer(%rbx), %rax # the proposer state at the message's slot
    mov     %rax, (L + 16)(%rsp)
    test    %rax, %rax
    jz      20f
    cmp     $GOSSIP_BEACON_BLOCK, %r15
    je      101f
    cmp     $GOSSIP_BLINDED_BLOCK, %r15
    jne     11f
101: PART   %rcx, %rdx, %rbp, SignedBeaconBlock_message
    mov     BeaconBlock_slot(%rcx), %rax
    jmp     14f
11:
.if FORK == FORK_DENEB || FORK == FORK_ELECTRA
    cmp     $GOSSIP_BLOB_SIDECAR, %r15
    jne     12f
    mov     (BlobSidecar_signed_block_header + SignedBeaconBlockHeader_message + BeaconBlockHeader_slot)(%rbp), %rax
    jmp     14f
12:
.endif
.if FORK == FORK_FULU
    cmp     $GOSSIP_DATA_COLUMN_SIDECAR, %r15
    jne     13f
    mov     (DataColumnSidecar_signed_block_header + SignedBeaconBlockHeader_message + BeaconBlockHeader_slot)(%rbp), %rax
    jmp     14f
13:
.endif
.if FORK >= FORK_GLOAS
    cmp     $GOSSIP_EXECUTION_PAYLOAD_BID, %r15 # a bid: its slot
    jne     15f
    PART    %rcx, %rdx, %rbp, SignedExecutionPayloadBid_message
    mov     ExecutionPayloadBid_slot(%rcx), %rax
    jmp     14f
15:
.endif
.if FORK >= FORK_FULU
    cmp     $GOSSIP_PROPOSER_PREFERENCES, %r15  # preferences: compute_shuffling_lookahead_start_slot of the proposal epoch
    jne     20f
    mov     (SignedProposerPreferences_message + ProposerPreferences_proposal_slot)(%rbp), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    sub     $MIN_SEED_LOOKAHEAD, %rax
    jae     16f
    xor     %eax, %eax
16: shl     $LOG2_SLOTS_PER_EPOCH, %rax
    jmp     14f
.endif
    jmp     20f
14: mov     %rax, L(%rsp)
    mov     (L + 16)(%rsp), %rdi
    cmp     NODE_STATE_SLOT(%rdi), %rax
    jbe     20f
    lea     L(%rsp), %rsi
    mov     NodeGossip_config(%rbx), %rdx
    mov     %r12, %rcx
    lea     (L + 8)(%rsp), %r8
    call    lantern_process_slots
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     99f
    cmpq    $0, (L + 8)(%rsp)
    je      20f
    movq    $LANTERN_GOSSIP_IGNORE, (%r13)  # the slots do not run: no answer of the spec
    jmp     99f
20: mov     NodeGossip_seen(%rbx), %rdi     # the check of the topic
    mov     NodeGossip_store(%rbx), %rsi
    mov     %rbp, %rdx
    lea     NodeGossip_time_ms(%rbx), %rcx
    mov     NodeGossip_head(%rbx), %rax
    cmpq    $0, (L + 16)(%rsp)
    jne     21f
    mov     %rax, (L + 16)(%rsp)
21: cmp     $GOSSIP_BEACON_BLOCK, %r15
    je      211f
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
    cmp     $GOSSIP_BLINDED_BLOCK, %r15     # the blinded block: its result only
    jne     30f
    mov     %rax, %r8
    mov     (L + 16)(%rsp), %r9
.if FORK == FORK_BELLATRIX
    mov     NodeGossip_justified(%rbx), %r10
    test    %r10, %r10
    cmovz   %rax, %r10
    mov     %r10, S7(%rsp)
    mov     %r12, S8(%rsp)
    mov     %r13, S9(%rsp)
.else
    mov     %r12, S7(%rsp)
    mov     %r13, S8(%rsp)
.endif
    call    lantern_validate_blinded_block_gossip
    jmp     98f
.else
    jmp     30f
.endif
211: mov    %rax, %r8
    mov     (L + 16)(%rsp), %r9
.if FORK == FORK_BELLATRIX
    mov     NodeGossip_justified(%rbx), %r10
    test    %r10, %r10
    cmovz   %rax, %r10
    mov     %r10, S7(%rsp)
    mov     %r12, S8(%rsp)
    mov     %r13, S9(%rsp)
.else
    mov     %r12, S7(%rsp)
    mov     %r13, S8(%rsp)
.endif
    call    lantern_validate_beacon_block_gossip
    test    %rax, %rax
    jnz     98f
    cmpq    $0, (%r13)                      # a valid block: its root and blob count
    jne     99f
    PART    %rsi, %rax, %rbp, SignedBeaconBlock_message
.if FORK >= FORK_GLOAS
    PART    %rcx, %rax, %rsi, BeaconBlock_body  # gloas: the commitments of its bid
    PART    %rdi, %rax, %rcx, BeaconBlockBody_signed_execution_payload_bid
    PART    %rcx, %rax, %rdi, SignedExecutionPayloadBid_message
    mov     (ExecutionPayloadBid_blob_kzg_commitments + 8)(%rcx), %rax
    mov     (L + 32)(%rsp), %rdi
    mov     %rax, (%rdi)
    add     $8, %rdi
    BID_FIELDS %rdi, %rcx
.elseif FORK >= FORK_DENEB
    PART    %rcx, %rax, %rsi, BeaconBlock_body
    mov     (BeaconBlockBody_blob_kzg_commitments + 8)(%rcx), %rax
    mov     (L + 32)(%rsp), %rcx
    mov     %rax, (%rcx)
.endif
    ADDRESS %rdi, lantern_type_BeaconBlock
    mov     %r12, %rdx
    mov     %r14, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    je      8f
    jmp     99f
30: cmp     $GOSSIP_BEACON_AGGREGATE_AND_PROOF, %r15
    jne     31f
    mov     %rax, %r8
    mov     %r12, %r9
    mov     %r13, S7(%rsp)
    call    lantern_validate_beacon_aggregate_and_proof_gossip
    jmp     98f
31: cmp     $GOSSIP_BEACON_ATTESTATION, %r15
    jne     32f
    lea     NodeGossip_subnet(%rbx), %r8
    mov     %rax, %r9
    mov     %r12, S7(%rsp)
    mov     %r13, S8(%rsp)
    call    lantern_validate_beacon_attestation_gossip
    test    %rax, %rax
    jnz     98f
    cmpq    $0, (%r13)                      # a valid attestation: its slot, committee index and member
    jne     99f
    call    lantern_node_gossip_member
    jmp     98f
32: cmp     $GOSSIP_VOLUNTARY_EXIT, %r15
    jne     33f
    mov     %rax, %r8
    mov     %r12, %r9
    mov     %r13, S7(%rsp)
    call    lantern_validate_voluntary_exit_gossip
    jmp     98f
33: cmp     $GOSSIP_PROPOSER_SLASHING, %r15
    jne     34f
    mov     %rax, %rcx
    mov     %r12, %r8
    mov     %r13, %r9
    call    lantern_validate_proposer_slashing_gossip
    jmp     98f
34: cmp     $GOSSIP_ATTESTER_SLASHING, %r15
    jne     35f
    mov     %rax, %rcx
    mov     %r12, %r8
    mov     %r13, %r9
    call    lantern_validate_attester_slashing_gossip
    jmp     98f
35:
.if FORK >= FORK_ALTAIR
    cmp     $GOSSIP_SYNC_COMMITTEE_CONTRIBUTION_AND_PROOF, %r15
    jne     36f
    mov     %rax, %r8
    mov     %r12, %r9
    mov     %r13, S7(%rsp)
    call    lantern_validate_sync_committee_contribution_and_proof_gossip
    jmp     98f
36: cmp     $GOSSIP_SYNC_COMMITTEE, %r15
    jne     37f
    lea     NodeGossip_subnet(%rbx), %r8
    mov     %rax, %r9
    mov     %r12, S7(%rsp)
    mov     %r13, S8(%rsp)
    call    lantern_validate_sync_committee_message_gossip
    test    %rax, %rax
    jnz     98f
    cmpq    $0, (%r13)                      # a valid message: its slot and its subnet's bit
    jne     99f
    mov     SyncCommitteeMessage_slot(%rbp), %rdx
    mov     %rdx, (%r14)
    mov     NodeGossip_subnet(%rbx), %rcx
    mov     $1, %edx
    shl     %cl, %rdx
    mov     %rdx, 8(%r14)
    movq    $0, 16(%r14)
    movq    $0, 24(%r14)
    jmp     99f
37:
.endif
.if FORK >= FORK_CAPELLA
    cmp     $GOSSIP_BLS_TO_EXECUTION_CHANGE, %r15
    jne     38f
    mov     %rax, %r8
    mov     %r12, %r9
    mov     %r13, S7(%rsp)
    call    lantern_validate_bls_to_execution_change_gossip
    jmp     98f
38:
.endif
.if FORK == FORK_DENEB || FORK == FORK_ELECTRA
    cmp     $GOSSIP_BLOB_SIDECAR, %r15
    jne     39f
    lea     NodeGossip_subnet(%rbx), %r8
    mov     %rax, %r9
    mov     (L + 16)(%rsp), %rax
    mov     %rax, S7(%rsp)
    mov     NodeGossip_settings(%rbx), %rax
    mov     %rax, S8(%rsp)
    mov     %r12, S9(%rsp)
    mov     %r13, S10(%rsp)
    call    lantern_validate_blob_sidecar_gossip
    test    %rax, %rax
    jnz     98f
    cmpq    $0, (%r13)                      # a valid sidecar: the root of its block header, its index
    jne     99f
    mov     BlobSidecar_index(%rbp), %rax
    mov     (L + 32)(%rsp), %rcx
    mov     %rax, (%rcx)
    ADDRESS %rdi, lantern_type_BeaconBlockHeader
    lea     (BlobSidecar_signed_block_header + SignedBeaconBlockHeader_message)(%rbp), %rsi
    mov     %r12, %rdx
    mov     %r14, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    je      8f
    jmp     99f
39:
.endif
.if FORK >= FORK_GLOAS
    cmp     $GOSSIP_DATA_COLUMN_SIDECAR, %r15   # gloas: the post-state of the sidecar's block, its root
    jne     40f
    lea     DataColumnSidecar_beacon_block_root(%rbp), %rdi
    mov     NodeGossip_justified(%rbx), %rsi
    GOSSIP_HELD
    mov     NodeGossip_seen(%rbx), %rdi
    mov     NodeGossip_store(%rbx), %rsi
    mov     %rbp, %rdx
    lea     NodeGossip_time_ms(%rbx), %rcx
    lea     NodeGossip_subnet(%rbx), %r8
    mov     NodeGossip_justified(%rbx), %r9
    mov     NodeGossip_settings(%rbx), %rax
    mov     %rax, S7(%rsp)
    mov     %r12, S8(%rsp)
    mov     %r13, S9(%rsp)
    call    lantern_validate_data_column_sidecar_gossip
    test    %rax, %rax
    jnz     98f
    cmpq    $0, (%r13)
    jne     99f
    mov     DataColumnSidecar_index(%rbp), %rax
    mov     (L + 32)(%rsp), %rcx
    mov     %rax, (%rcx)
    lea     DataColumnSidecar_beacon_block_root(%rbp), %rsi
    COPY32  %r14, %rsi
    xor     %eax, %eax
    jmp     99f
40: cmp     $GOSSIP_EXECUTION_PAYLOAD, %r15     # the envelope: the post-state of its block
    jne     41f
    PART    %rcx, %rax, %rbp, SignedExecutionPayloadEnvelope_message
    lea     ExecutionPayloadEnvelope_beacon_block_root(%rcx), %rdi
    mov     NodeGossip_justified(%rbx), %rsi
    GOSSIP_HELD
    mov     NodeGossip_seen(%rbx), %rdi
    mov     NodeGossip_store(%rbx), %rsi
    mov     %rbp, %rdx
    mov     NodeGossip_justified(%rbx), %rcx
    mov     %r12, %r8
    mov     %r13, %r9
    call    lantern_validate_execution_payload_envelope_gossip
    test    %rax, %rax
    jnz     98f
    cmpq    $0, (%r13)                      # a valid envelope: its beacon_block_root
    jne     99f
    PART    %rcx, %rax, %rbp, SignedExecutionPayloadEnvelope_message
    lea     ExecutionPayloadEnvelope_beacon_block_root(%rcx), %rsi
    COPY32  %r14, %rsi
    xor     %eax, %eax
    jmp     99f
41: cmp     $GOSSIP_PAYLOAD_ATTESTATION_MESSAGE, %r15  # a PTC message: the head state
    jne     42f
    mov     NodeGossip_head(%rbx), %r8
    mov     %r12, %r9
    mov     %r13, S7(%rsp)
    call    lantern_validate_payload_attestation_message_gossip
    jmp     98f
42: cmp     $GOSSIP_EXECUTION_PAYLOAD_BID, %r15 # a bid: the parent's post-state at head, the bid state, the parent's envelope
    jne     44f
    PART    %rcx, %rax, %rbp, SignedExecutionPayloadBid_message
    lea     ExecutionPayloadBid_parent_block_root(%rcx), %rdi
    xor     %esi, %esi
    cmpq    $0, NodeGossip_proposer(%rbx)
    je      421f
    mov     NodeGossip_head(%rbx), %rsi
421: GOSSIP_HELD
    movq    $0, (L + 40)(%rsp)              # the envelope, decoded
    mov     NodeGossip_envelope(%rbx), %rsi
    test    %rsi, %rsi
    jz      43f
    ADDRESS %rdi, lantern_type_SignedExecutionPayloadEnvelope
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      43f                             # bytes of no envelope: as none
    mov     %rdx, (L + 40)(%rsp)
43: mov     NodeGossip_seen(%rbx), %rdi
    mov     NodeGossip_store(%rbx), %rsi
    mov     %rbp, %rdx
    lea     NodeGossip_time_ms(%rbx), %rcx
    lea     NodeGossip_fc_head(%rbx), %r8
    mov     NodeGossip_head(%rbx), %r9
    mov     NodeGossip_proposer(%rbx), %rax
    mov     %rax, S7(%rsp)
    mov     (L + 40)(%rsp), %rax
    mov     %rax, S8(%rsp)
    mov     %r12, S9(%rsp)
    mov     %r13, S10(%rsp)
    call    lantern_validate_execution_payload_bid_gossip
    test    %rax, %rax
    jnz     98f
    cmpq    $0, (%r13)                      # a valid bid: its value at index
    jne     99f
    PART    %rcx, %rax, %rbp, SignedExecutionPayloadBid_message
    mov     ExecutionPayloadBid_value(%rcx), %rax
    mov     (L + 32)(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
    jmp     99f
.elseif FORK >= FORK_FULU
    cmp     $GOSSIP_DATA_COLUMN_SIDECAR, %r15
    jne     44f
    lea     NodeGossip_subnet(%rbx), %r8
    mov     %rax, %r9
    mov     (L + 16)(%rsp), %rax
    mov     %rax, S7(%rsp)
    mov     NodeGossip_settings(%rbx), %rax
    mov     %rax, S8(%rsp)
    mov     %r12, S9(%rsp)
    mov     %r13, S10(%rsp)
    call    lantern_validate_data_column_sidecar_gossip
    test    %rax, %rax
    jnz     98f
    cmpq    $0, (%r13)                      # a valid sidecar: the root of its block header, its index
    jne     99f
    mov     DataColumnSidecar_index(%rbp), %rax
    mov     (L + 32)(%rsp), %rcx
    mov     %rax, (%rcx)
    ADDRESS %rdi, lantern_type_BeaconBlockHeader
    lea     (DataColumnSidecar_signed_block_header + SignedBeaconBlockHeader_message)(%rbp), %rsi
    mov     %r12, %rdx
    mov     %r14, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    je      8f
    jmp     99f
.endif
.if FORK >= FORK_FULU
44: cmp     $GOSSIP_PROPOSER_PREFERENCES, %r15  # preferences: the dependent state
    jne     45f
    cmpq    $0, NodeGossip_proposer(%rbx)
    jne     441f
    mov     NodeGossip_store(%rbx), %rdi    # none: IGNORE when the spec reads it (a node at or below the dependent slot)
    mov     NodeGossip_seen(%rbx), %rsi
    lea     (SignedProposerPreferences_message + ProposerPreferences_dependent_root)(%rbp), %rdx
    LOOKUP_BLOCK 176
    cmp     $2, %rdx
    jne     441f
    mov     (SignedProposerPreferences_message + ProposerPreferences_proposal_slot)(%rbp), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # compute_shuffling_dependent_slot of the proposal epoch
    sub     $MIN_SEED_LOOKAHEAD, %rax
    jae     442f
    xor     %eax, %eax
442: shl    $LOG2_SLOTS_PER_EPOCH, %rax
    sub     $1, %rax
    jae     443f
    xor     %eax, %eax
443: cmp    %rax, %r8
    ja      441f
    movq    $LANTERN_GOSSIP_IGNORE, (%r13)
    jmp     97f
441: mov    NodeGossip_seen(%rbx), %rdi
    mov     NodeGossip_store(%rbx), %rsi
    mov     %rbp, %rdx
    lea     NodeGossip_time_ms(%rbx), %rcx
    lea     NodeGossip_fc_head(%rbx), %r8
    mov     NodeGossip_proposer(%rbx), %r9
    mov     %r12, S7(%rsp)
    mov     %r13, S8(%rsp)
    call    lantern_validate_proposer_preferences_gossip
    test    %rax, %rax
    jnz     98f
    cmpq    $0, (%r13)                      # valid preferences: their proposal_slot at index
    jne     99f
    mov     (SignedProposerPreferences_message + ProposerPreferences_proposal_slot)(%rbp), %rax
    mov     (L + 32)(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
    jmp     99f
45:
.endif
    movq    $LANTERN_GOSSIP_IGNORE, (%r13)
    xor     %eax, %eax
    jmp     99f
98: cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      8f
    jmp     99f
7:  movq    $LANTERN_GOSSIP_REJECT, (%r13)  # no SSZ encoding of the type
97: xor     %eax, %eax
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
99: mov     (L + 24)(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 240
SPEC_END node_gossip

.if FORK >= FORK_GLOAS
/* Locate a Store node requiring unavailable state. An available state
 * gives an empty candidate view. The output is a row or UINT64_MAX. */
LOCAL_FUNCTION lantern_node_gossip_held
    UNWIND_END_PROLOGUE
    ROOT_LOOKUP
END_FUNCTION lantern_node_gossip_held
.endif

.if FORK == FORK_DENEB || FORK == FORK_ELECTRA
/*
 * (data, config, settings, scratch, result, root): the checks a reader of a blob sidecar response
 * makes: the index below the fork's limit, verify_blob_sidecar_inclusion_proof and
 * verify_blob_kzg_proof; then hash_tree_root of its block header. rbx config, rbp the sidecar,
 * r12 scratch, r13 result, r14 root, r15 settings. Locals: L an out, L+8 the scratch size,
 * restored on return.
 */
SPEC_FUNCTION node_blob_sidecar
    ENTER 16
    mov     %rdi, %rbp
    mov     %rsi, %rbx
    mov     %rdx, %r15
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    mov     (%r12), %rax
    mov     %rax, (L + 8)(%rsp)
    movq    $0, (%r13)
    ADDRESS %rdi, lantern_type_BlobSidecar
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rdx, %rbp
    mov     BlobSidecar_index(%rbp), %rax   # the index is below the blob limit
.if FORK == FORK_ELECTRA
    cmp     CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA(%rbx), %rax
.else
    cmp     CONFIG_MAX_BLOBS_PER_BLOCK(%rbx), %rax
.endif
    jae     6f
    mov     %rbp, %rdi                      # verify_blob_sidecar_inclusion_proof
    lea     L(%rsp), %rsi
    call    lantern_verify_blob_sidecar_inclusion_proof
    test    %rax, %rax
    jnz     99f
    cmpq    $0, L(%rsp)
    je      6f
    mov     %r15, %rdi                      # verify_blob_kzg_proof(blob, kzg_commitment, kzg_proof)
    lea     BlobSidecar_blob(%rbp), %rsi
    lea     BlobSidecar_kzg_commitment(%rbp), %rdx
    lea     BlobSidecar_kzg_proof(%rbp), %rcx
    mov     %r12, %r8
    lea     L(%rsp), %r9
    CALL_GLOBAL crypto_kzg_verify_blob_kzg_proof
    cmp     $CRYPTO_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     6f                              # an input that does not decode
    cmpq    $0, L(%rsp)
    je      6f
    ADDRESS %rdi, lantern_type_BeaconBlockHeader
    lea     (BlobSidecar_signed_block_header + SignedBeaconBlockHeader_message)(%rbp), %rsi
    mov     %r12, %rdx
    mov     %r14, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    je      8f
    jmp     99f
6:  movq    $LANTERN_INVALID_BLOB_SIDECAR, (%r13)
    xor     %eax, %eax
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r13)
    xor     %eax, %eax
99: mov     (L + 8)(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 16
SPEC_END node_blob_sidecar
.endif

.if FORK >= FORK_GLOAS
/*
 * (data, config, settings, scratch, result, root, state): the checks a reader of a column sidecar
 * response makes in gloas: verify_data_column_sidecar and verify_data_column_sidecar_kzg_proofs
 * with the commitments of state.latest_execution_payload_bid, state the post-state of the
 * sidecar's block; then its beacon_block_root. rbx the bid, rbp the sidecar, r12 scratch, r13
 * result, r14 root, r15 settings. Locals: L an out, L+8 the scratch size, restored on return.
 */
SPEC_FUNCTION node_column_sidecar
    ENTER 16
    mov     %rdi, %rbp
    mov     %rdx, %r15
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    mov     (16 + 96)(%rsp), %rax           # the seventh argument: its bid
    PART    %rbx, %rcx, %rax, BeaconState_latest_execution_payload_bid
    mov     (%r12), %rax
    mov     %rax, (L + 8)(%rsp)
    movq    $0, (%r13)
    ADDRESS %rdi, lantern_type_DataColumnSidecar
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rdx, %rbp
    mov     %rbp, %rdi                      # verify_data_column_sidecar
    mov     %rbx, %rsi
    lea     L(%rsp), %rdx
    call    lantern_verify_data_column_sidecar
    test    %rax, %rax
    jnz     99f
    cmpq    $0, L(%rsp)
    je      6f
    mov     %rbp, %rdi                      # verify_data_column_sidecar_kzg_proofs
    mov     %rbx, %rsi
    mov     %r15, %rdx
    mov     %r12, %rcx
    lea     L(%rsp), %r8
    call    lantern_verify_data_column_sidecar_kzg_proofs
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     99f
    cmpq    $0, L(%rsp)
    je      6f
    lea     DataColumnSidecar_beacon_block_root(%rbp), %rsi
    COPY32  %r14, %rsi
    xor     %eax, %eax
    jmp     99f
6:  movq    $LANTERN_INVALID_COLUMN_SIDECAR, (%r13)
    xor     %eax, %eax
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r13)
    xor     %eax, %eax
99: mov     (L + 8)(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 16
SPEC_END node_column_sidecar

.elseif FORK >= FORK_FULU
/*
 * (data, config, settings, scratch, result, root): the checks a reader of a column sidecar
 * response makes: verify_data_column_sidecar, verify_data_column_sidecar_inclusion_proof and
 * verify_data_column_sidecar_kzg_proofs; then hash_tree_root of its block header. rbx config,
 * rbp the sidecar, r12 scratch, r13 result, r14 root, r15 settings. Locals: L an out, L+8 the
 * scratch size, restored on return.
 */
SPEC_FUNCTION node_column_sidecar
    ENTER 16
    mov     %rdi, %rbp
    mov     %rsi, %rbx
    mov     %rdx, %r15
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    mov     (%r12), %rax
    mov     %rax, (L + 8)(%rsp)
    movq    $0, (%r13)
    ADDRESS %rdi, lantern_type_DataColumnSidecar
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rdx, %rbp
    mov     %rbp, %rdi                      # verify_data_column_sidecar
    mov     %rbx, %rsi
    lea     L(%rsp), %rdx
    call    lantern_verify_data_column_sidecar
    test    %rax, %rax
    jnz     99f
    cmpq    $0, L(%rsp)
    je      6f
    mov     %rbp, %rdi                      # verify_data_column_sidecar_inclusion_proof
    mov     %r12, %rsi
    lea     L(%rsp), %rdx
    call    lantern_verify_data_column_sidecar_inclusion_proof
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     99f
    cmpq    $0, L(%rsp)
    je      6f
    mov     %rbp, %rdi                      # verify_data_column_sidecar_kzg_proofs
    mov     %r15, %rsi
    mov     %r12, %rdx
    lea     L(%rsp), %rcx
    call    lantern_verify_data_column_sidecar_kzg_proofs
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     99f
    cmpq    $0, L(%rsp)
    je      6f
    ADDRESS %rdi, lantern_type_BeaconBlockHeader
    lea     (DataColumnSidecar_signed_block_header + SignedBeaconBlockHeader_message)(%rbp), %rsi
    mov     %r12, %rdx
    mov     %r14, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    je      8f
    jmp     99f
6:  movq    $LANTERN_INVALID_COLUMN_SIDECAR, (%r13)
    xor     %eax, %eax
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r13)
    xor     %eax, %eax
99: mov     (L + 8)(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 16
SPEC_END node_column_sidecar
.endif

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/*
 * (data, node, id, scratch, out, result): the HTTP request of engine_newPayload for the
 * SignedBeaconBlock in data: the JSON of lantern_engine_new_payload, the JWT of the node's secret
 * at time_ms / 1000, lantern_http_post to the node's engine_host. A payload whose block_hash and
 * parent_hash are zero gives LANTERN_NO_PAYLOAD. rbx node, rbp the block, r12 scratch, r13 out,
 * r14 result, r15 id, S7 the JSON, S8 the token, S9 the host, S10 the scratch size, restored on
 * return. Locals: L the time in seconds, L+8 the JSON's size.
 */
SPEC_FUNCTION node_new_payload
    ENTER 16
    mov     %rdi, %rbp
    mov     %rsi, %rbx
    mov     %rdx, %r15
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    mov     (%r12), %rax
    mov     %rax, S10(%rsp)
    movq    $0, (%r14)
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    PART    %rbp, %rax, %rdx, SignedBeaconBlock_message
    PART    %rcx, %rax, %rbp, BeaconBlock_body
    PART    %rsi, %rax, %rcx, BeaconBlockBody_execution_payload
    mov     ExecutionPayload_block_hash(%rsi), %rax     # no payload: zero block_hash and parent_hash
    or      (ExecutionPayload_block_hash + 8)(%rsi), %rax
    or      (ExecutionPayload_block_hash + 16)(%rsi), %rax
    or      (ExecutionPayload_block_hash + 24)(%rsi), %rax
    or      ExecutionPayload_parent_hash(%rsi), %rax
    or      (ExecutionPayload_parent_hash + 8)(%rsi), %rax
    or      (ExecutionPayload_parent_hash + 16)(%rsi), %rax
    or      (ExecutionPayload_parent_hash + 24)(%rsi), %rax
    jnz     1f
    movq    $LANTERN_NO_PAYLOAD, (%r14)
    xor     %eax, %eax
    jmp     99f
1:  mov     %rbp, %rdi                      # the JSON's room, then the three lists at the end of scratch
    lea     (L + 8)(%rsp), %rsi
    call    lantern_engine_new_payload_size
    test    %rax, %rax
    jnz     99f
    mov     (L + 8)(%rsp), %rcx
    add     $(24 + 7), %rcx
    and     $-8, %rcx
    lea     (280 + 88)(%rcx), %rdx
    mov     (%r12), %rax
    lea     4096(%rdx), %rsi
    cmp     %rsi, %rax
    jb      8f
    sub     %rdx, %rax
    mov     %rax, (%r12)
    lea     (%r12,%rax), %rdi
    mov     %rdi, S7(%rsp)
    mov     %rcx, (%rdi)
    movq    $24, 8(%rdi)
    movq    $0, 16(%rdi)
    add     %rcx, %rdi
    mov     %rdi, S8(%rsp)
    movq    $280, (%rdi)
    movq    $24, 8(%rdi)
    movq    $0, 16(%rdi)
    add     $280, %rdi
    mov     %rdi, S9(%rsp)
    movq    $88, (%rdi)
    movq    $24, 8(%rdi)
    mov     Node_engine_host_len(%rbx), %rdx
    mov     %rdx, 16(%rdi)
    add     $24, %rdi
    lea     Node_engine_host(%rbx), %rsi
    call    lantern_copy
    mov     %rbp, %rdi                      # the JSON
    mov     %r15, %rsi
    mov     %r12, %rdx
    mov     S7(%rsp), %rcx
    call    lantern_engine_new_payload
    test    %rax, %rax
    jnz     99f
    mov     Node_time_ms(%rbx), %rax        # the JWT
    xor     %edx, %edx
    mov     $1000, %ecx
    div     %rcx
    mov     %rax, L(%rsp)
    lea     Node_jwt_secret(%rbx), %rdi
    lea     L(%rsp), %rsi
    mov     %r12, %rdx
    mov     S8(%rsp), %rcx
    CALL_GLOBAL lantern_jwt_token
    test    %rax, %rax
    jnz     99f
    mov     S9(%rsp), %rdi                  # the HTTP request
    mov     S8(%rsp), %rsi
    mov     S7(%rsp), %rdx
    mov     %r13, %rcx
    CALL_GLOBAL lantern_http_post
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r14)
    xor     %eax, %eax
99: mov     S10(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 16
SPEC_END node_new_payload

.elseif FORK >= FORK_GLOAS
/*
 * (data, node, id, scratch, out, result, state): the HTTP request of engine_newPayloadV5 for the
 * SignedExecutionPayloadEnvelope in data, with the bid of state, the post-state of its block: the
 * JSON of lantern_engine_new_payload, the JWT of the node's secret at time_ms / 1000,
 * lantern_http_post to the node's engine_host. rbx node, rbp the envelope, r12 scratch, r13 out,
 * r14 result, r15 id, S7 the JSON, S8 the token, S9 the host, S10 the scratch size, restored on
 * return. Locals: L the time in seconds, L+8 the JSON's size, L+16 the bid.
 */
SPEC_FUNCTION node_new_payload
    ENTER 32
    mov     %rdi, %rbp
    mov     %rsi, %rbx
    mov     %rdx, %r15
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    mov     (32 + 96)(%rsp), %rax           # the seventh argument: the state, for its bid
    PART    %rcx, %rdx, %rax, BeaconState_latest_execution_payload_bid
    mov     %rcx, (L + 16)(%rsp)
    mov     (%r12), %rax
    mov     %rax, S10(%rsp)
    movq    $0, (%r14)
    ADDRESS %rdi, lantern_type_SignedExecutionPayloadEnvelope
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    PART    %rbp, %rax, %rdx, SignedExecutionPayloadEnvelope_message
    mov     %rbp, %rdi                      # the JSON's room, then the three lists at the end of scratch
    mov     (L + 16)(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_engine_new_payload_size
    test    %rax, %rax
    jnz     99f
    mov     (L + 8)(%rsp), %rcx
    add     $(24 + 7), %rcx
    and     $-8, %rcx
    lea     (280 + 88)(%rcx), %rdx
    mov     (%r12), %rax
    lea     4096(%rdx), %rsi
    cmp     %rsi, %rax
    jb      8f
    sub     %rdx, %rax
    mov     %rax, (%r12)
    lea     (%r12,%rax), %rdi
    mov     %rdi, S7(%rsp)
    mov     %rcx, (%rdi)
    movq    $24, 8(%rdi)
    movq    $0, 16(%rdi)
    add     %rcx, %rdi
    mov     %rdi, S8(%rsp)
    movq    $280, (%rdi)
    movq    $24, 8(%rdi)
    movq    $0, 16(%rdi)
    add     $280, %rdi
    mov     %rdi, S9(%rsp)
    movq    $88, (%rdi)
    movq    $24, 8(%rdi)
    mov     Node_engine_host_len(%rbx), %rdx
    mov     %rdx, 16(%rdi)
    add     $24, %rdi
    lea     Node_engine_host(%rbx), %rsi
    call    lantern_copy
    mov     %rbp, %rdi                      # the JSON
    mov     (L + 16)(%rsp), %rsi
    mov     %r15, %rdx
    mov     %r12, %rcx
    mov     S7(%rsp), %r8
    call    lantern_engine_new_payload
    test    %rax, %rax
    jnz     99f
    mov     Node_time_ms(%rbx), %rax        # the JWT
    xor     %edx, %edx
    mov     $1000, %ecx
    div     %rcx
    mov     %rax, L(%rsp)
    lea     Node_jwt_secret(%rbx), %rdi
    lea     L(%rsp), %rsi
    mov     %r12, %rdx
    mov     S8(%rsp), %rcx
    CALL_GLOBAL lantern_jwt_token
    test    %rax, %rax
    jnz     99f
    mov     S9(%rsp), %rdi                  # the HTTP request
    mov     S8(%rsp), %rsi
    mov     S7(%rsp), %rdx
    mov     %r13, %rcx
    CALL_GLOBAL lantern_http_post
    jmp     99f
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
9:  movq    $LANTERN_INVALID_ENCODING, (%r14)
    xor     %eax, %eax
99: mov     S10(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 32
SPEC_END node_new_payload
.endif

/* Apply the three builder thresholds without incrementing a u64 slot. */
LOCAL_FUNCTION lantern_produce_health
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    xor     %r8d, %r8d
    mov     $1, %r9d
    mov     8(%rdi), %rdx
    sub     %rdx, %rax
    cmovb   %r8, %rax
    cmp     $(BUILDER_FALLBACK_SKIPS + 2), %rax
    cmovae  %r8, %r9
    mov     16(%rdi), %rax
    mov     24(%rdi), %rdx
    sub     %rdx, %rax
    cmovb   %r8, %rax
    cmp     $(BUILDER_FALLBACK_EPOCHS_SINCE_FINALIZATION + 1), %rax
    cmovae  %r8, %r9
    mov     32(%rdi), %rax
    cmp     $(BUILDER_FALLBACK_SKIPS_PER_EPOCH + 1), %rax
    cmovae  %r8, %r9
    mov     %r9, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_produce_health

/*
 * (state, request, scratch, out): node.md, lantern_node_produce_check. rbx state, rbp request, r12
 * scratch, r13 out, r14 the scratch size, r15 the proposer's Validator. Locals: L epoch, L+8 the
 * proposer, L+16 domain type, L+24 domain (32), L+56 the signing root after a ByteList header (56).
 */
SPEC_FUNCTION node_produce_check
    ENTER 112
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
.if FORK >= FORK_FULU
    NEED_SCRATCH %r12, %rbx, 0, 9f
.else
    NEED_SCRATCH %r12, %rbx, 2, 9f              # get_beacon_proposer_index takes S(2)
.endif
    mov     (%r12), %r14
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     %rbx, %rdi
.if FORK >= FORK_FULU
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_beacon_proposer_index
.else
    mov     %r12, %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_get_beacon_proposer_index
    mov     %r14, (%r12)
.endif
    test    %rax, %rax
    jnz     7f
    mov     (L + 8)(%rsp), %rax
    mov     %rax, (%r13)
    # Count skips over the bounded historical window. The epoch is at L.
    mov     BeaconState_slot(%rbx), %r8
    mov     %r8, %r9                        # the slots from max(S - SLOTS_PER_EPOCH, 0): a skip has the root before it
    sub     $SLOTS_PER_EPOCH, %r9
    jae     3f
    xor     %r9d, %r9d
3:  xor     %r10d, %r10d
    lea     BeaconState_block_roots(%rbx), %r11
4:  cmp     %r8, %r9
    jae     6f
    test    %r9, %r9
    jz      5f
    mov     %r9, %rsi
    and     $(SLOTS_PER_HISTORICAL_ROOT - 1), %rsi
    shl     $5, %rsi
    add     %r11, %rsi
    lea     -1(%r9), %rdi
    and     $(SLOTS_PER_HISTORICAL_ROOT - 1), %rdi
    shl     $5, %rdi
    add     %r11, %rdi
    mov     (%rsi), %rax
    xor     (%rdi), %rax
    mov     8(%rsi), %rcx
    xor     8(%rdi), %rcx
    or      %rcx, %rax
    mov     16(%rsi), %rcx
    xor     16(%rdi), %rcx
    or      %rcx, %rax
    mov     24(%rsi), %rcx
    xor     24(%rdi), %rcx
    or      %rcx, %rax
    jnz     5f
    inc     %r10
5:  inc     %r9
    jmp     4b
6:  mov     %r8, (L + 16)(%rsp)
    mov     (BeaconState_latest_block_header + BeaconBlockHeader_slot)(%rbx), %rax
    mov     %rax, (L + 24)(%rsp)
    mov     L(%rsp), %rax
    mov     %rax, (L + 32)(%rsp)
    mov     (BeaconState_finalized_checkpoint + Checkpoint_epoch)(%rbx), %rax
    mov     %rax, (L + 40)(%rsp)
    mov     %r10, (L + 48)(%rsp)
    lea     (L + 16)(%rsp), %rdi
    lea     8(%r13), %rsi
    call    lantern_produce_health
    test    %rax, %rax
    jnz     7f
    cmpq    $0, 128(%rbp)                   # skip_randao_verification: the point at infinity
    je      1f
    cmpb    $0xc0, (%rbp)
    jne     5f
    mov     $1, %ecx
2:  cmpb    $0, (%rbp,%rcx)
    jne     5f
    inc     %rcx
    cmp     $96, %rcx
    jb      2b
    jmp     3f
1:  mov     (L + 8)(%rsp), %rcx             # else the check of process_randao, no mix
    PART    %r15, %rdx, %rbx, BeaconState_validators
    mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    cmp     %rdx, %rcx
    jae     7f
    shl     $7, %rcx
    add     %rcx, %r15
    movl    $DOMAIN_RANDAO, (L + 16)(%rsp)
    mov     %rbx, %rdi
    lea     (L + 16)(%rsp), %rsi
    lea     L(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 24)(%rsp), %r8
    call    lantern_get_domain
    test    %rax, %rax
    jnz     7f
    ADDRESS %rdi, lantern_type_Uint64
    lea     L(%rsp), %rsi
    lea     (L + 24)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 80)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     7f
    lea     Validator_pubkey(%r15), %rdi
    mov     %rbp, %rsi
    lea     (L + 56)(%rsp), %rdx
    mov     %r12, %rcx
    call    lantern_verify_root_signature
    test    %rax, %rax
    jnz     7f
    test    %rdx, %rdx
    jz      5f
3:  xor     %eax, %eax                      # the deposits are the eth1 phase's (lantern_node_produce_eth1)
7:  LEAVE 112
5:  mov     $LANTERN_INVALID_RANDAO_REVEAL, %eax
    LEAVE 112
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 112
SPEC_END node_produce_check

.if FORK >= FORK_BELLATRIX
/* (json, scratch, out, fault): node.md, lantern_node_payload_result. */
SPEC_FUNCTION node_payload_result
    FRAME 0
    mov     %rcx, %r8
    mov     %rdx, %rcx
    mov     %rsi, %rdx
    mov     %rdi, %rsi
.if FORK == FORK_BELLATRIX
    ADDRESS %rdi, lantern_type_ExecutionPayload
.else
    ADDRESS %rdi, lantern_type_GetPayloadResult
.endif
    CALL_GLOBAL lantern_engine_json_decode
    UNFRAME 0
SPEC_END node_payload_result
.endif

/*
 * (state, entry, draft, arg, scratch, config): node.md, lantern_node_produce_fold. rbx state, rbp
 * the entry's bytes, r12 their count, r13 the draft, r14 arg, r15 scratch; S7 the topic, S8 the
 * entry's fork, S9 an aggregate, S10 the place. Locals: L data, L+8 signature, L+16 length, L+24
 * the committee index, L+40 the parent root (32), L+72 config, L+80 1 once a payload attestation
 * message joined.
 */
SPEC_FUNCTION node_produce_fold
    ENTER 160
    mov     %r9, (L + 72)(%rsp)
    mov     %rdi, %rbx
    mov     8(%rsi), %rax
    mov     16(%rsi), %r12
    lea     (%rsi,%rax), %rbp
    mov     8(%rdx), %rax
    lea     (%rdx,%rax), %r13
    mov     %rcx, %r14
    mov     %r8, %r15
    movzbl  %r14b, %eax
    mov     %rax, S7(%rsp)
    mov     %r14, %rcx
    shr     $8, %rcx
    movzbl  %cl, %ecx
    mov     %rcx, S8(%rsp)
    cmp     $GOSSIP_BEACON_ATTESTATION, %rax
    je      100f
.if FORK >= FORK_ALTAIR
    cmp     $GOSSIP_SYNC_COMMITTEE, %rax
    je      200f
.endif
.if FORK >= FORK_GLOAS
    cmp     $GOSSIP_PAYLOAD_ATTESTATION_MESSAGE, %rax
    je      300f
.endif
    mov     $MAX_VOLUNTARY_EXITS, %r9d      # an operation: a record, while its kind has room
    cmp     $GOSSIP_VOLUNTARY_EXIT, %rax
    je      1f
    mov     $MAX_PROPOSER_SLASHINGS, %r9d
    cmp     $GOSSIP_PROPOSER_SLASHING, %rax
    je      1f
.if FORK >= FORK_CAPELLA
    mov     $MAX_BLS_TO_EXECUTION_CHANGES, %r9d
    cmp     $GOSSIP_BLS_TO_EXECUTION_CHANGE, %rax
    je      1f
.endif
    cmp     $GOSSIP_ATTESTER_SLASHING, %rax
    jne     8f
    cmpq    $FORK_ELECTRA, S8(%rsp)         # an attester slashing of the fork's type
.if FORK >= FORK_ELECTRA
    jb      8f
    mov     $MAX_ATTESTER_SLASHINGS_ELECTRA, %r9d
.else
    jae     8f
    mov     $MAX_ATTESTER_SLASHINGS, %r9d
.endif
1:  mov     ProduceDraft_ops(%r13), %rcx
    lea     PRODUCE_DRAFT_OPS(%r13), %rdx
    lea     (%rdx,%rcx), %rsi               # the end of the records
    xor     %r8d, %r8d
2:  cmp     %rsi, %rdx                      # the records of the topic
    jae     3f
    mov     (%rdx), %rax
    cmp     S7(%rsp), %rax
    jne     21f
    inc     %r8
21: mov     8(%rdx), %rax
    add     $(16 + 7), %rax
    and     $-8, %rax
    add     %rax, %rdx
    jmp     2b
3:  cmp     %r9, %r8
    jae     8f
    cmpq    $GOSSIP_ATTESTER_SLASHING, S7(%rsp)  # the clashes, with the kinds folded before
    jne     4f
    mov     %rsi, %rcx
    lea     PRODUCE_DRAFT_OPS(%r13), %rdx
    mov     %rbp, %rdi
    mov     %r12, %rsi
    call    lantern_produce_takes_slashing
    test    %rax, %rax
    jz      8f
4:  cmpq    $GOSSIP_VOLUNTARY_EXIT, S7(%rsp)
    jne     5f
    mov     8(%rbp), %rdi
    lea     PRODUCE_DRAFT_OPS(%r13), %rsi
    mov     ProduceDraft_ops(%r13), %rdx
    add     %rsi, %rdx
    call    lantern_produce_slashed
    test    %rax, %rax
    jnz     8f
5:  mov     ProduceDraft_ops(%r13), %rcx
    lea     PRODUCE_DRAFT_OPS(%r13,%rcx), %rsi
    lea     (16 + 7)(%r12), %rax
    and     $-8, %rax
    add     %rcx, %rax
    MOVQ    %rdx, PRODUCE_DRAFT_OPS_ROOM
    cmp     %rdx, %rax
    ja      8f
    mov     S7(%rsp), %rdx
    mov     %rdx, (%rsi)
    mov     %r12, 8(%rsi)
    mov     %rax, ProduceDraft_ops(%r13)
    lea     16(%rsi), %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_copy
    xor     %eax, %eax
    LEAVE 160
8:  mov     $LANTERN_INVALID_ENCODING, %eax  # left out
    LEAVE 160
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 160

    /* An attestation of the fork's type: its data, signature, committee, length and place. */
100: cmpq   $FORK_ELECTRA, S8(%rsp)
.if FORK >= FORK_ELECTRA
    jb      8b
    cmp     $240, %r12                      # a SingleAttestation: committee_index 0, data at 16, signature at 144
    jne     8b
    lea     16(%rbp), %rax
    mov     %rax, L(%rsp)
    lea     144(%rbp), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     (%rbp), %rax
    mov     %rax, (L + 24)(%rsp)
    mov     %r14, %rax                      # member: the place, + 2^16 x the length
    shr     $16, %rax
    movzwl  %ax, %ecx
    mov     %rcx, S10(%rsp)
    shr     $16, %rax
    mov     %rax, (L + 16)(%rsp)
    cmpq    $0, (16 + 8)(%rbp)              # data.index 0
    jne     8b
.else
    jae     8b
    cmp     $(228 + 1), %r12                # an Attestation: offset 228, data at 4, signature at 132, its bits
    jb      8b
    cmp     $(228 + MAX_VALIDATORS_PER_COMMITTEE / 8 + 1), %r12
    ja      8b
    cmpl    $228, (%rbp)
    jne     8b
    lea     4(%rbp), %rax
    mov     %rax, L(%rsp)
    lea     132(%rbp), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     (4 + 8)(%rbp), %rax
    mov     %rax, (L + 24)(%rsp)
    lea     228(%rbp), %rsi
    lea     -229(%r12), %rdx                # the last byte: its highest bit is the length's
    movzbl  (%rsi,%rdx), %ecx
    test    %ecx, %ecx
    jz      8b
    bsr     %ecx, %ecx
    lea     (%rcx,%rdx,8), %r8
    mov     %r8, (L + 16)(%rsp)
    xor     %ecx, %ecx                      # the place: the first bit set
101: cmp    %r8, %rcx
    jae     8b
    bt      %rcx, (%rsi)
    jc      102f
    inc     %rcx
    jmp     101b
102: mov    %rcx, S10(%rsp)
.endif
    mov     (L + 16)(%rsp), %r8
    cmp     $MAX_VALIDATORS_PER_COMMITTEE, %r8
    ja      8b
    cmp     %r8, S10(%rsp)
    jae     8b
    mov     L(%rsp), %rsi                   # process_attestation's checks of slot, target and source
    mov     (%rsi), %r8                     # data.slot
    mov     88(%rsi), %r9                   # target.epoch
    mov     BeaconState_slot(%rbx), %rdi
    mov     %rdi, %rax
    xor     %edx, %edx
    mov     $SLOTS_PER_EPOCH, %ecx
    div     %rcx
    mov     %rax, %r10                      # the current epoch
    mov     %r8, %rax
    xor     %edx, %edx
    div     %rcx
    cmp     %r9, %rax
    jne     8b
    cmp     %r10, %r9
    je      103f
    test    %r10, %r10
    jz      8b
    lea     -1(%r10), %rax
    cmp     %rax, %r9
    jne     8b
103: lea    MIN_ATTESTATION_INCLUSION_DELAY(%r8), %rax
    cmp     %rdi, %rax
    ja      8b
.if FORK < FORK_DENEB
    lea     SLOTS_PER_EPOCH(%r8), %rax
    cmp     %rax, %rdi
    ja      8b
.endif
    lea     BeaconState_current_justified_checkpoint(%rbx), %rcx
    cmp     %r10, %r9
    je      104f
    lea     BeaconState_previous_justified_checkpoint(%rbx), %rcx
104: mov    48(%rsi), %rax                  # source: epoch, root
    cmp     (%rcx), %rax
    jne     8b
    lea     56(%rsi), %rdx
    lea     8(%rcx), %rax
    NE32    %rdx, %rax, 8b
    lea     PRODUCE_DRAFT_AGGREGATES(%r13), %rax  # its aggregate: of the same data and committee
    mov     %rax, S9(%rsp)
    xor     %ecx, %ecx
105: cmp    ProduceDraft_aggregates(%r13), %rcx
    jae     110f
    mov     S9(%rsp), %rdi
    mov     DraftAggregate_committee_index(%rdi), %rax
    cmp     (L + 24)(%rsp), %rax
    jne     107f
    mov     L(%rsp), %rsi
    xor     %edx, %edx
106: mov    (%rdi,%rdx), %rax
    cmp     (%rsi,%rdx), %rax
    jne     107f
    add     $8, %rdx
    cmp     $128, %rdx
    jb      106b
    jmp     120f
107: addq   $DraftAggregate__mem, S9(%rsp)
    inc     %rcx
    jmp     105b
110: mov    ProduceDraft_aggregates(%r13), %rax  # a new aggregate: its data, committee, length, order, signature
    cmp     $PRODUCE_DRAFT_AGGREGATE_COUNT, %rax
    jae     8b
    lea     1(%rax), %rcx
    mov     %rcx, ProduceDraft_aggregates(%r13)
    mov     S9(%rsp), %rdi
    mov     L(%rsp), %rsi
    mov     $128, %edx
    call    lantern_copy
    mov     S9(%rsp), %rdi
    mov     (L + 24)(%rsp), %rax
    mov     %rax, DraftAggregate_committee_index(%rdi)
    mov     (L + 16)(%rsp), %rax
    mov     %rax, DraftAggregate_length(%rdi)
    mov     ProduceDraft_aggregates(%r13), %rax
    dec     %rax
    mov     %rax, DraftAggregate_order(%rdi)
    add     $DraftAggregate_signature, %rdi
    mov     (L + 8)(%rsp), %rsi
    mov     $96, %edx
    call    lantern_copy
    jmp     130f
120: mov    S9(%rsp), %rdi                  # the same length, a place not taken, the signatures added
    mov     DraftAggregate_length(%rdi), %rax
    cmp     (L + 16)(%rsp), %rax
    jne     8b
    mov     S10(%rsp), %rcx
    bt      %rcx, DraftAggregate_bits(%rdi)
    jc      8b
    add     $DraftAggregate_signature, %rdi
    mov     (L + 8)(%rsp), %rsi
    mov     %r15, %rdx
    call    lantern_produce_add_signature
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      9b
    test    %rax, %rax
    jnz     8b
130: mov    S9(%rsp), %rdi                  # its place's bit
    mov     S10(%rsp), %rcx
    bts     %rcx, DraftAggregate_bits(%rdi)
    xor     %eax, %eax
    LEAVE 160

.if FORK >= FORK_ALTAIR
    /*
     * A SyncCommitteeMessage of the state's slot - 1 and the block's parent root: each place of its
     * validator's public key in the state's current_sync_committee not set yet, its signature added.
     */
200: cmp    $144, %r12
    jne     8b
    mov     (%rbp), %rax
    inc     %rax
    cmp     BeaconState_slot(%rbx), %rax
    jne     8b
    ADDRESS %rdi, lantern_type_BeaconBlockHeader  # the parent root: hash_tree_root(state.latest_block_header)
    lea     BeaconState_latest_block_header(%rbx), %rsi
    mov     %r15, %rdx
    lea     (L + 40)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     9b
    lea     8(%rbp), %rax
    lea     (L + 40)(%rsp), %rcx
    NE32    %rax, %rcx, 8b
    mov     40(%rbp), %rcx                  # its validator's public key
    PART    %rdx, %rax, %rbx, BeaconState_validators
    cmp     %rax, %rcx
    jae     8b
    shl     $7, %rcx
    lea     Validator_pubkey(%rdx,%rcx), %rax
    mov     %rax, S9(%rsp)
    lea     (BeaconState_current_sync_committee + SyncCommittee_pubkeys)(%rbx), %rax
    mov     %rax, S8(%rsp)
    movq    $0, S10(%rsp)
201: mov    S10(%rsp), %rcx
    cmp     $SYNC_COMMITTEE_SIZE, %rcx
    jae     209f
    imul    $48, %rcx, %rsi
    add     S8(%rsp), %rsi
    mov     S9(%rsp), %rdi
    xor     %edx, %edx
202: mov    (%rsi,%rdx), %rax
    cmp     (%rdi,%rdx), %rax
    jne     208f
    add     $8, %rdx
    cmp     $48, %rdx
    jb      202b
    bt      %rcx, ProduceDraft_sync_bits(%r13)  # a place not set: the signature added, then the place set
    jc      208f
    cmpq    $0, ProduceDraft_sync_set(%r13)
    jne     203f
    movq    $1, ProduceDraft_sync_set(%r13)
    lea     ProduceDraft_sync_signature(%r13), %rdi
    lea     48(%rbp), %rsi
    mov     $96, %edx
    call    lantern_copy
    jmp     204f
203: lea    ProduceDraft_sync_signature(%r13), %rdi
    lea     48(%rbp), %rsi
    mov     %r15, %rdx
    call    lantern_produce_add_signature
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      9b
    test    %rax, %rax
    jnz     208f
204: mov    S10(%rsp), %rcx
    bts     %rcx, ProduceDraft_sync_bits(%r13)
208: incq   S10(%rsp)
    jmp     201b
209: xor    %eax, %eax
    LEAVE 160
.endif
.if FORK >= FORK_GLOAS
    /*
     * A PayloadAttestationMessage of the parent's data: each position of its validator in
     * get_ptc(state, data.slot) not set yet, in the draft's entry of its payload_present and
     * blob_data_available, its signature added. S8 the entry, S9 the ptc, S10 the position.
     */
300: cmp    $146, %r12
    jne     8b
    movzbl  48(%rbp), %eax                  # payload_present and blob_data_available, each 0 or 1: its entry 2 * one + the other
    movzbl  49(%rbp), %ecx
    mov     %eax, %edx
    or      %ecx, %edx
    cmp     $1, %edx
    ja      8b
    lea     (%rcx,%rax,2), %rax
    mov     %rax, S8(%rsp)
    mov     40(%rbp), %rax                  # data.slot: the state's slot - 1, the slot of the latest block header
    inc     %rax
    cmp     BeaconState_slot(%rbx), %rax
    jne     8b
    mov     (BeaconState_latest_block_header + BeaconBlockHeader_slot)(%rbx), %rax
    inc     %rax
    cmp     BeaconState_slot(%rbx), %rax
    jne     8b
    ADDRESS %rdi, lantern_type_BeaconBlockHeader  # data.beacon_block_root: the parent root, hash_tree_root(state.latest_block_header)
    lea     BeaconState_latest_block_header(%rbx), %rsi
    mov     %r15, %rdx
    lea     (L + 40)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     9b
    lea     8(%rbp), %rax
    lea     (L + 40)(%rsp), %rcx
    NE32    %rax, %rcx, 8b
    mov     %rbx, %rdi                      # get_ptc(state, data.slot)
    mov     40(%rbp), %rsi
    mov     (L + 72)(%rsp), %rdx
    PTC_ADDRESS 128
    test    %rax, %rax
    jnz     8b
    mov     %rsi, S9(%rsp)
    imul    $PRODUCE_DRAFT_PTC_ENTRY, S8(%rsp), %rax  # the draft's entry of the data
    lea     PRODUCE_DRAFT_PTC(%r13,%rax), %rax
    mov     %rax, S8(%rsp)
    movq    $0, (L + 80)(%rsp)
    movq    $0, S10(%rsp)
301: mov    S10(%rsp), %rcx
    cmp     $PTC_SIZE, %rcx
    jae     309f
    mov     S9(%rsp), %rax
    mov     (%rax,%rcx,8), %rax
    cmp     (%rbp), %rax                    # validator_index
    jne     308f
    mov     S8(%rsp), %rdi                  # a position not set: the signature added, then the position set
    bt      %rcx, 8(%rdi)
    jc      308f
    cmpq    $0, (%rdi)
    jne     303f
    movq    $1, (%rdi)                      # the first message: the entry's data and signature
    add     $(8 + PTC_SIZE / 8), %rdi
    lea     8(%rbp), %rsi
    mov     $(42 + 96), %edx
    call    lantern_copy
    jmp     304f
303: add    $(8 + PTC_SIZE / 8 + 42), %rdi
    lea     50(%rbp), %rsi
    mov     %r15, %rdx
    call    lantern_produce_add_signature
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      9b
    test    %rax, %rax
    jnz     308f
304: mov    S8(%rsp), %rdi
    mov     S10(%rsp), %rcx
    bts     %rcx, 8(%rdi)
    movq    $1, (L + 80)(%rsp)
308: incq   S10(%rsp)
    jmp     301b
309: cmpq   $0, (L + 80)(%rsp)
    je      8b
    xor     %eax, %eax
    LEAVE 160
.endif
SPEC_END node_produce_fold

/*
 * The signature rsi added to the aggregate rdi with crypto_bls_aggregate, through a list of the
 * two at the end of scratch rdx: rax = LANTERN_OK, a status of crypto_bls_aggregate, or
 * LANTERN_BUFFER_TOO_SMALL. Locals: rsp+0 the aggregate, +8 the signature, +16 the list.
 */
LOCAL_FUNCTION lantern_produce_add_signature
    FRAME 32
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     (%rdx), %rax
    cmp     $(24 + 2 * 96 + 8), %rax
    jb      9f
    sub     $(24 + 2 * 96), %rax
    and     $-8, %rax
    add     %rdx, %rax
    mov     %rax, 16(%rsp)
    movq    $(24 + 2 * 96), (%rax)
    movq    $24, 8(%rax)
    movq    $2, 16(%rax)
    lea     24(%rax), %rdi
    mov     (%rsp), %rsi
    mov     $96, %edx
    call    lantern_copy
    mov     16(%rsp), %rdi
    add     $(24 + 96), %rdi
    mov     8(%rsp), %rsi
    mov     $96, %edx
    call    lantern_copy
    mov     16(%rsp), %rdi
    mov     (%rsp), %rsi
    CALL_GLOBAL crypto_bls_aggregate
    UNFRAME 32
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    UNFRAME 32
END_FUNCTION lantern_produce_add_signature

/* ---------------------------------------------------------------- produceBlockV3: the builder's bid */

/* Compare two aligned 32-byte keys. The third argument receives 1 on mismatch. */
LOCAL_FUNCTION lantern_produce_differ
    UNWIND_END_PROLOGUE
    xor     %ecx, %ecx
1:  mov     (%rdi,%rcx), %rax
    cmp     (%rsi,%rcx), %rax
    jne     9f
    add     $8, %rcx
    cmp     $32, %rcx
    jb      1b
    xor     %eax, %eax
    mov     %rax, (%rdx)
    ret
9:  mov     $1, %eax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_produce_differ

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/* BuilderBid's SSZ: value and pubkey after the offsets of its variable fields */
.if FORK >= FORK_ELECTRA
.set BID_VALUE, 12
.elseif FORK >= FORK_DENEB
.set BID_VALUE, 8
.else
.set BID_VALUE, 4
.endif
.set BID_PUBKEY, BID_VALUE + 32
/* ExecutionPayloadHeader's SSZ: the fields the bid's checks and the blinded block read */
.set EPH_FEE_RECIPIENT, 32
.set EPH_PREV_RANDAO, 372
.set EPH_TIMESTAMP, 428
.set EPH_EXTRA_DATA, 436
.set EPH_TRANSACTIONS_ROOT, 504
.set EPH_WITHDRAWALS_ROOT, 536
.set EPH_BLOB_GAS_USED, 568
.if FORK >= FORK_DENEB
.set EPH_FIXED, 584
.set EPP_FIXED, 528                             /* ExecutionPayload's fixed part */
.elseif FORK >= FORK_CAPELLA
.set EPH_FIXED, 568
.set EPP_FIXED, 512
.else
.set EPH_FIXED, 536
.set EPP_FIXED, 508
.endif

/*
 * (state, bid, request, config, scratch, out): node.md, lantern_node_produce_bid. rbx state, rbp the
 * bid's JSON, r12 its table of the request and the config at L+320, r13 scratch, r14 out, r15 the message's bytes; S7 the header's bytes, S8 the
 * scratch size, S9 the expected withdrawals, S10 the message's count. Locals: L a JsonFault (128),
 * L+128 the epoch, L+136 the domain type, L+144 the domain (32), L+176 the time, L+184 the signing
 * root after a ByteList header (56), L+240 a mix or the blob parameters (32), L+272 a zero root,
 * then a root (32).
 */
SPEC_FUNCTION node_produce_bid
    ENTER 336
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     (L + 320)(%rsp), %r12           # the request and the config, in a table of its own
    mov     %rdx, (%r12)
    mov     %rcx, 8(%r12)
    mov     %r8, %r13
    mov     %r9, %r14
    mov     (%r13), %rax
    mov     %rax, S8(%rsp)
    ADDRESS %rdi, lantern_type_SignedBuilderBid   # the bid's SSZ bytes in out
    mov     %rbp, %rsi
    mov     %r13, %rdx
    mov     %r14, %rcx
    lea     L(%rsp), %r8
    CALL_GLOBAL lantern_json_decode
    mov     S8(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     99f
    mov     8(%r14), %rax                   # the message: from the offset at byte 0 to the end
    lea     (%r14,%rax), %rcx
    mov     16(%r14), %rdx
    mov     (%rcx), %eax
    lea     (%rcx,%rax), %r15
    sub     %rax, %rdx
    mov     %rdx, S10(%rsp)
    mov     (%r15), %eax                    # the header: from the offset at byte 0 of the message
    add     %r15, %rax
    mov     %rax, S7(%rsp)
    /* process_bid: parent_hash, the registration's fee recipient, the signature */
    mov     BeaconState_latest_execution_payload_header(%rbx), %rcx
    lea     ExecutionPayloadHeader_block_hash(%rbx,%rcx), %rcx
    NE32    %rax, %rcx, 96f
    mov     (%r12), %rcx
    mov     S7(%rsp), %rax
    /* Stage both fee recipients in the as-yet unused signing workspace. */
    lea     (L + 144)(%rsp), %rdi
    lea     (L + 176)(%rsp), %rsi
    movdqu  EPH_FEE_RECIPIENT(%rax), %xmm0
    movdqu  %xmm0, (%rdi)
    mov     (EPH_FEE_RECIPIENT + 16)(%rax), %edx
    mov     %rdx, 16(%rdi)
    movq    $0, 24(%rdi)
    movdqu  PRODUCE_FEE(%rcx), %xmm0
    movdqu  %xmm0, (%rsi)
    mov     (PRODUCE_FEE + 16)(%rcx), %edx
    mov     %rdx, 16(%rsi)
    movq    $0, 24(%rsi)
    lea     (L + 304)(%rsp), %rdx
    call    lantern_produce_differ
    mov     (L + 304)(%rsp), %rax
    test    %rax, %rax
    jne     96f
    movl    $DOMAIN_APPLICATION_BUILDER, (L + 136)(%rsp)    # compute_domain(DOMAIN_APPLICATION_BUILDER): GENESIS_FORK_VERSION, a zero root
    xorps   %xmm0, %xmm0
    movdqu  %xmm0, (L + 272)(%rsp)
    movdqu  %xmm0, (L + 288)(%rsp)
    lea     (L + 136)(%rsp), %rdi
    mov     8(%r12), %rsi
    add     $CONFIG_GENESIS_FORK_VERSION, %rsi
    lea     (L + 272)(%rsp), %rdx
    mov     %r13, %rcx
    lea     (L + 144)(%rsp), %r8
    call    lantern_compute_domain
    test    %rax, %rax
    jnz     99f
    ADDRESS %rdi, lantern_type_SignedBuilderBid   # the signing root of the decoded message
    mov     %r14, %rsi
    mov     %r13, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      98f
    test    %rax, %rax
    jnz     95f
    PART    %rsi, %rcx, %rdx, SignedBuilderBid_message
    ADDRESS %rdi, lantern_type_BuilderBid
    lea     (L + 144)(%rsp), %rdx
    mov     %r13, %rcx
    lea     (L + 208)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     97f
    lea     BID_PUBKEY(%r15), %rdi          # bls.Verify of the bid's pubkey and its signature at byte 4
    mov     8(%r14), %rsi
    lea     4(%r14,%rsi), %rsi
    lea     (L + 184)(%rsp), %rdx
    mov     %r13, %rcx
    call    lantern_verify_root_signature
    mov     S8(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     99f
    test    %rdx, %rdx
    jz      96f
    /* the checks of process_execution_payload with no transactions: prev_randao, timestamp */
    mov     %rbx, %rdi
    lea     (L + 128)(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     %rbx, %rdi
    lea     (L + 128)(%rsp), %rsi
    lea     (L + 240)(%rsp), %rdx
    call    lantern_get_randao_mix
    test    %rax, %rax
    jnz     99f
    mov     S7(%rsp), %rax
    add     $EPH_PREV_RANDAO, %rax
    lea     (L + 240)(%rsp), %rcx
    NE32    %rax, %rcx, 96f
    lea     BeaconState_genesis_time(%rbx), %rdi
    lea     BeaconState_slot(%rbx), %rsi
    mov     8(%r12), %rdx
    lea     (L + 176)(%rsp), %rcx
    call    lantern_compute_time_at_slot
    test    %rax, %rax
    jnz     99f
    mov     S7(%rsp), %rax
    mov     EPH_TIMESTAMP(%rax), %rcx
    cmp     (L + 176)(%rsp), %rcx
    jne     96f
.if FORK >= FORK_CAPELLA
    mov     S8(%rsp), %rax                  # withdrawals_root: of get_expected_withdrawals
    MOVQ    %rcx, EXPECTED_SCRATCH + SWEEP_BYTES
    cmp     %rcx, %rax
    jb      98f
    sub     $SWEEP_BYTES, %rax
    lea     (%r13,%rax), %rcx
    mov     %rcx, S9(%rsp)
    mov     %rax, (%r13)
    mov     %rbx, %rdi
    mov     %r13, %rsi
    mov     %rcx, %rdx
    call    lantern_get_expected_withdrawals
    test    %rax, %rax
    jnz     97f
    ADDRESS %rdi, lantern_type_Withdrawals
    mov     S9(%rsp), %rsi
    add     $16, %rsi
    mov     %r13, %rdx
    lea     (L + 272)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    mov     S8(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     98f
    mov     S7(%rsp), %rax
    add     $EPH_WITHDRAWALS_ROOT, %rax
    lea     (L + 272)(%rsp), %rcx
    NE32    %rax, %rcx, 96f
.endif
.if FORK >= FORK_DENEB
.if FORK >= FORK_FULU                           /* the commitments: at most the fork's limit */
    lea     (L + 128)(%rsp), %rdi
    mov     8(%r12), %rsi
    lea     (L + 240)(%rsp), %rdx
    call    lantern_get_blob_parameters
    mov     (L + 248)(%rsp), %r8
.elseif FORK == FORK_ELECTRA
    mov     8(%r12), %rax
    mov     CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA(%rax), %r8
.else
    mov     8(%r12), %rax
    mov     CONFIG_MAX_BLOBS_PER_BLOCK(%rax), %r8
.endif
    mov     4(%r15), %ecx
.if FORK >= FORK_ELECTRA
    mov     8(%r15), %eax
.else
    mov     S10(%rsp), %rax
.endif
    sub     %rcx, %rax
    xor     %edx, %edx
    mov     $48, %ecx
    div     %rcx
    cmp     %r8, %rax
    ja      96f
.endif
    xor     %eax, %eax
99: LEAVE 336
95: mov     S8(%rsp), %rcx
    mov     %rcx, (%r13)
    mov     $LANTERN_INVALID_JSON, %eax
    LEAVE 336
96: mov     $LANTERN_INVALID_BID, %eax
    LEAVE 336
97: mov     S8(%rsp), %rcx
    mov     %rcx, (%r13)
    LEAVE 336
98: mov     S8(%rsp), %rcx
    mov     %rcx, (%r13)
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 336
SPEC_END node_produce_bid
.else
/* Before bellatrix and from gloas: no bid (node.md, lantern_node_produce_bid). */
SPEC_FUNCTION node_produce_bid
    FRAME 0
    mov     $LANTERN_INVALID_BID, %eax
    UNFRAME 0
SPEC_END node_produce_bid
.endif

/* ---------------------------------------------------------------- produceBlockV3: the block */

.if Eth1Data_block_hash != 40 || Eth1Data__mem != 72
.error "node_produce_block copies Eth1Data as its 72 SSZ bytes"
.endif
.set PB_FIXED, 84                               /* BeaconBlock: slot, proposer_index, parent_root, state_root, the body's offset */
.set PB_SYNC, 220                               /* the body's offsets: proposer_slashings at 200 to voluntary_exits at 216 */
.if FORK >= FORK_ALTAIR
.set PB_PAYLOAD, PB_SYNC + SYNC_COMMITTEE_SIZE / 8 + 96
.else
.set PB_PAYLOAD, PB_SYNC
.endif
.if FORK >= FORK_BELLATRIX
.set PB_BLS, PB_PAYLOAD + 4
.else
.set PB_BLS, PB_PAYLOAD
.endif
.if FORK >= FORK_CAPELLA
.set PB_COMMITMENTS, PB_BLS + 4
.else
.set PB_COMMITMENTS, PB_BLS
.endif
.if FORK >= FORK_DENEB
.set PB_REQUESTS, PB_COMMITMENTS + 4
.else
.set PB_REQUESTS, PB_COMMITMENTS
.endif
.if FORK >= FORK_ELECTRA
.set PB_BODY_FIXED, PB_REQUESTS + 4
.set PB_MAX_ATTESTATIONS, MAX_ATTESTATIONS_ELECTRA
.else
.set PB_BODY_FIXED, PB_REQUESTS
.set PB_MAX_ATTESTATIONS, MAX_ATTESTATIONS
.endif

/* The offset of the body's field at pos: the write position r15 from the body S8. Uses rax, rcx. */
.macro PB_OFFSET pos
    mov     S8(%rsp), %rcx
    mov     %r15, %rax
    sub     %rcx, %rax
    mov     %eax, \pos(%rcx)
.endm

/* The locals of node_produce_block a bid uses (node.md, lantern_node_produce_block, with a bid); S7 and S8 are 32 and 24 below them. */
.set PBL_BID, 112                               /* the bid's ByteList when it wins, else 0 */
.set PBL_MESSAGE, 120                           /* its message's bytes */
.set PBL_HEADER, 128                            /* its header's bytes and their count */
.set PBL_HEADER_LEN, 136
.set PBL_COMMITMENTS, 144                       /* its commitments' bytes and their count (deneb) */
.set PBL_COMMITMENTS_LEN, 152
.set PBL_REQUESTS, 160                          /* its requests' bytes and their count (electra) */
.set PBL_REQUESTS_LEN, 168
.if FORK >= FORK_CAPELLA && FORK <= FORK_FULU
.set PB_STANDIN_ROOM, (EPP_FIXED + MAX_EXTRA_DATA_BYTES + 44 * MAX_WITHDRAWALS_PER_PAYLOAD + 7) & ~7
.set PB_SWEEP, SWEEP_BYTES                      /* the ExpectedWithdrawals, and the scratch of get_expected_withdrawals */
.set PB_EXPECTED, EXPECTED_SCRATCH
.elseif FORK == FORK_BELLATRIX
.set PB_STANDIN_ROOM, (EPP_FIXED + MAX_EXTRA_DATA_BYTES + 7) & ~7
.set PB_SWEEP, 0
.set PB_EXPECTED, 0
.endif

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/*
 * rax = 1 when the bid at 40(r12) wins the choice (beacon-api.md, produceBlockV3): the
 * engine's block_value (0 in bellatrix or with no result) below builder_boost_factor * (the bid's
 * value // 100), the product saturating at 2^256 - 1; else 0. r12 params. Uses rcx, rdx, rsi,
 * rdi, r8-r11.
 */
LOCAL_FUNCTION lantern_produce_choice
    UNWIND_END_PROLOGUE
    mov     40(%r12), %rsi                  # the bid's value: in its message, from the offset at byte 0
    mov     8(%rsi), %rax
    add     %rax, %rsi
    mov     (%rsi), %eax
    add     %rax, %rsi
    add     $BID_VALUE, %rsi
    mov     $100, %ecx                      # // 100, from the top limb
    xor     %edx, %edx
    mov     24(%rsi), %rax
    div     %rcx
    mov     %rax, %r11
    mov     16(%rsi), %rax
    div     %rcx
    mov     %rax, %r10
    mov     8(%rsi), %rax
    div     %rcx
    mov     %rax, %r9
    mov     (%rsi), %rax
    div     %rcx
    mov     %rax, %r8
    mov     (%r12), %rcx                    # times builder_boost_factor
    mov     PRODUCE_BOOST(%rcx), %rcx
    mov     %r8, %rax
    mul     %rcx
    mov     %rax, %r8
    mov     %rdx, %rsi
    mov     %r9, %rax
    mul     %rcx
    add     %rsi, %rax
    adc     $0, %rdx
    mov     %rax, %r9
    mov     %rdx, %rsi
    mov     %r10, %rax
    mul     %rcx
    add     %rsi, %rax
    adc     $0, %rdx
    mov     %rax, %r10
    mov     %rdx, %rsi
    mov     %r11, %rax
    mul     %rcx
    add     %rsi, %rax
    adc     $0, %rdx
    mov     %rax, %r11
    test    %rdx, %rdx
    jz      1f
    mov     $-1, %r8                        # saturating
    mov     %r8, %r9
    mov     %r8, %r10
    mov     %r8, %r11
1:  xor     %eax, %eax                      # the engine's value: block_value at byte 4 of its result
    xor     %ecx, %ecx
    xor     %edx, %edx
    xor     %edi, %edi
.if FORK >= FORK_CAPELLA
    mov     16(%r12), %rsi
    test    %rsi, %rsi
    jz      2f
    mov     8(%rsi), %rax
    lea     4(%rsi,%rax), %rsi
    mov     (%rsi), %rax
    mov     8(%rsi), %rcx
    mov     16(%rsi), %rdx
    mov     24(%rsi), %rdi
2:
.endif
    cmp     %r11, %rdi                      # the local block when its value is at least the product
    ja      8f
    jb      9f
    cmp     %r10, %rdx
    ja      8f
    jb      9f
    cmp     %r9, %rcx
    ja      8f
    jb      9f
    cmp     %r8, %rax
    jae     8f
9:  mov     $1, %eax
    ret
8:  xor     %eax, %eax
    ret
END_FUNCTION lantern_produce_choice

/*
 * Split a validated SignedBuilderBid. Absent fields start at the end of
 * the message. All returned offsets are relative to the signed bid.
 */
LOCAL_FUNCTION lantern_produce_bid_parts
    UNWIND_END_PROLOGUE
    /* Message and variable fields relative to the signed bid. */
    mov     (%rdi), %rdx
    mov     8(%rdi), %r9
    mov     16(%rdi), %r8
    mov     24(%rdi), %rcx
    mov     32(%rdi), %rax
    mov     %r8, %r10
    sub     %r9, %r10
    mov     %rcx, %r11
    sub     %r8, %r11
    add     %rdx, %r9
    add     %rdx, %r8
    add     %rdx, %rcx
    sub     %rcx, %rax
    mov     %rdx, 0(%rsi)
    mov     %r9, 8(%rsi)
    mov     %r10, 16(%rsi)
    mov     %r8, 24(%rsi)
    mov     %r11, 32(%rsi)
    mov     %rcx, 40(%rsi)
    mov     %rax, 48(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_produce_bid_parts

/*
 * The stand-in payload of the winning bid (node.md, lantern_node_produce_block, with a bid),
 * at the end of the scratch r13 below its expected withdrawals, whose size then drops below both:
 * the header's fields, its extra_data, no transactions, from capella the expected withdrawals in
 * SSZ. Its bytes and their count at 24 of the locals rdi. rax = 0, or LANTERN_BUFFER_TOO_SMALL,
 * or another code. rbx state. Locals: 0 the locals, 8 the stand-in, 16 the withdrawals, 24 the
 * extra_data's bytes.
 */
LOCAL_FUNCTION lantern_produce_standin
    FRAME 32
    mov     %rdi, (%rsp)
    mov     (%r13), %rax
    MOVQ    %rcx, PB_STANDIN_ROOM + PB_SWEEP + PB_EXPECTED
    cmp     %rcx, %rax
    jb      98f
    sub     $PB_SWEEP, %rax                 # the expected withdrawals at the end, the stand-in below them
    lea     (%r13,%rax), %rcx
    mov     %rcx, 16(%rsp)
    sub     $PB_STANDIN_ROOM, %rax
    lea     (%r13,%rax), %rdx
    mov     %rdx, 8(%rsp)
    mov     %rax, (%r13)
.if FORK >= FORK_CAPELLA
    mov     %rbx, %rdi
    mov     %r13, %rsi
    mov     %rcx, %rdx
    call    lantern_get_expected_withdrawals
    test    %rax, %rax
    jnz     99f
.endif
    mov     (%rsp), %rax                    # parent_hash to timestamp
    mov     PBL_HEADER(%rax), %rsi
    mov     8(%rsp), %rdi
    mov     $EPH_EXTRA_DATA, %edx
    call    lantern_copy
    mov     (%rsp), %rax                    # base_fee_per_gas and block_hash
    mov     PBL_HEADER(%rax), %rsi
    add     $(EPH_EXTRA_DATA + 4), %rsi
    mov     8(%rsp), %rdi
    add     $(EPH_EXTRA_DATA + 4), %rdi
    mov     $(EPH_TRANSACTIONS_ROOT - EPH_EXTRA_DATA - 4), %edx
    call    lantern_copy
    mov     (%rsp), %rax                    # extra_data: from its offset to the header's end
    mov     PBL_HEADER(%rax), %rsi
    mov     PBL_HEADER_LEN(%rax), %rcx
    mov     EPH_EXTRA_DATA(%rsi), %eax
    cmp     %rcx, %rax
    ja      97f
    mov     %rcx, %rdx
    sub     %rax, %rdx
    cmp     $MAX_EXTRA_DATA_BYTES, %rdx
    ja      97f
    mov     %rdx, 24(%rsp)
    mov     8(%rsp), %rdi                   # the offsets: extra_data, transactions, from capella withdrawals
    movl    $EPP_FIXED, EPH_EXTRA_DATA(%rdi)
    lea     EPP_FIXED(%rdx), %r8
    mov     %r8d, EPH_TRANSACTIONS_ROOT(%rdi)
.if FORK >= FORK_CAPELLA
    mov     %r8d, (EPH_TRANSACTIONS_ROOT + 4)(%rdi)
.endif
.if FORK >= FORK_DENEB
    movdqu  EPH_BLOB_GAS_USED(%rsi), %xmm0  # blob_gas_used and excess_blob_gas
    movdqu  %xmm0, (EPH_TRANSACTIONS_ROOT + 8)(%rdi)
.endif
    add     %rax, %rsi
    add     $EPP_FIXED, %rdi
    call    lantern_copy
    mov     24(%rsp), %rcx                  # the stand-in's bytes so far
    add     $EPP_FIXED, %rcx
.if FORK >= FORK_CAPELLA
    mov     8(%rsp), %rdi                   # the withdrawals in SSZ: index, validator_index, address, amount
    add     %rcx, %rdi
    mov     16(%rsp), %rsi
    mov     (16 + LIST_COUNT)(%rsi), %r8
    add     $(16 + LIST_FIXED), %rsi
1:  test    %r8, %r8
    jz      2f
    mov     (%rsi), %rax
    mov     %rax, (%rdi)
    mov     8(%rsi), %rax
    mov     %rax, 8(%rdi)
    mov     Withdrawal_address(%rsi), %rax
    mov     %rax, 16(%rdi)
    mov     (Withdrawal_address + 8)(%rsi), %rax
    mov     %rax, 24(%rdi)
    mov     (Withdrawal_address + 16)(%rsi), %eax
    mov     %eax, 32(%rdi)
    mov     Withdrawal_amount(%rsi), %rax
    mov     %rax, 36(%rdi)
    add     $44, %rdi
    add     $44, %rcx
    add     $Withdrawal__mem, %rsi
    dec     %r8
    jmp     1b
2:
.endif
    mov     (%rsp), %rax
    mov     8(%rsp), %rdx
    mov     %rdx, 24(%rax)
    mov     %rcx, 32(%rax)
    xor     %eax, %eax
99: UNFRAME 32
97: mov     $LANTERN_INVALID_ENCODING, %eax
    UNFRAME 32
98: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    UNFRAME 32
END_FUNCTION lantern_produce_standin

/*
 * The BlindedBeaconBlock of the block in out r14 (S7 of the locals rdi its bytes, S8 its body):
 * the header of the winning bid in the payload's place, the tail after it moved through the end of
 * the scratch r13, the body's offsets after the payload's grown by the difference. rax = 0, or
 * LANTERN_BUFFER_TOO_SMALL. Locals: 0 the locals, 8 the payload's place, 16 its end, 24 the tail's
 * copy, 32 its bytes, 40 the body.
 */
LOCAL_FUNCTION lantern_produce_blind
    FRAME 48
    mov     %rdi, (%rsp)
    mov     -24(%rdi), %rsi                 # the body, and the block
    mov     -32(%rdi), %rdx
    mov     %rsi, 40(%rsp)
    mov     PB_PAYLOAD(%rsi), %eax          # the payload: to the next field's offset, else to the block's end
    lea     (%rsi,%rax), %r8
    mov     16(%r14), %rcx
    lea     (%rdx,%rcx), %r9
.if FORK >= FORK_CAPELLA
    mov     PB_BLS(%rsi), %eax
    lea     (%rsi,%rax), %r10
.else
    mov     %r9, %r10
.endif
    mov     %r8, 8(%rsp)
    mov     %r10, 16(%rsp)
    mov     %r9, %r11                       # the tail, at the end of scratch
    sub     %r10, %r11
    mov     (%r13), %rax
    cmp     %r11, %rax
    jb      98f
    sub     %r11, %rax
    add     %r13, %rax
    and     $-8, %rax
    cmp     %r13, %rax
    jb      98f
    mov     %rax, 24(%rsp)
    mov     %r11, 32(%rsp)
    mov     (%rsp), %rcx                    # the room of out for the new length
    mov     PBL_HEADER_LEN(%rcx), %rcx
    mov     16(%r14), %rax
    add     %rcx, %rax
    mov     %r10, %rdx
    sub     %r8, %rdx
    sub     %rdx, %rax
    add     $24, %rax
    cmp     (%r14), %rax
    ja      98f
    mov     24(%rsp), %rdi
    mov     16(%rsp), %rsi
    mov     32(%rsp), %rdx
    call    lantern_copy
    mov     (%rsp), %rax                    # the header in the payload's place
    mov     PBL_HEADER(%rax), %rsi
    mov     PBL_HEADER_LEN(%rax), %rdx
    mov     8(%rsp), %rdi
    call    lantern_copy
    mov     (%rsp), %rax                    # then the tail
    mov     PBL_HEADER_LEN(%rax), %rdi
    add     8(%rsp), %rdi
    mov     24(%rsp), %rsi
    mov     32(%rsp), %rdx
    call    lantern_copy
    mov     (%rsp), %rax                    # the difference: the length and the later offsets
    mov     PBL_HEADER_LEN(%rax), %rcx
    mov     16(%rsp), %rdx
    sub     8(%rsp), %rdx
    sub     %rdx, %rcx
    add     %rcx, 16(%r14)
    mov     40(%rsp), %rsi
.if FORK >= FORK_CAPELLA
    add     %ecx, PB_BLS(%rsi)
.endif
.if FORK >= FORK_DENEB
    add     %ecx, PB_COMMITMENTS(%rsi)
.endif
.if FORK >= FORK_ELECTRA
    add     %ecx, PB_REQUESTS(%rsi)
.endif
    xor     %eax, %eax
    UNFRAME 48
98: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    UNFRAME 48
END_FUNCTION lantern_produce_blind

/*
 * The state root of the blinded block in out r14 (S7 of the locals rdi its bytes), as
 * process_block of the builder's full block gives it: the state rbx's latest_block_header.body_root
 * becomes the hash_tree_root of the blinded body (the full body's), its
 * latest_execution_payload_header's transactions_root the bid's header's; then lantern_state_root
 * into the block's state_root. rax = 0, or a status. r13 scratch. Locals: 0 the locals.
 */
LOCAL_FUNCTION lantern_produce_blind_root
    FRAME 16
    mov     %rdi, (%rsp)
    ADDRESS %rdi, lantern_type_BlindedBeaconBlock
    mov     %r14, %rsi
    mov     %r13, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      98f
    test    %rax, %rax
    jnz     97f
    PART    %rsi, %rcx, %rdx, BlindedBeaconBlock_body
    ADDRESS %rdi, lantern_type_BlindedBeaconBlockBody
    mov     %r13, %rdx
    lea     (BeaconState_latest_block_header + BeaconBlockHeader_body_root)(%rbx), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    mov     (%rsp), %rcx                    # the scratch's size back
    mov     80(%rcx), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     98f
    mov     BeaconState_latest_execution_payload_header(%rbx), %rax
    lea     ExecutionPayloadHeader_transactions_root(%rbx,%rax), %rdi
    mov     (%rsp), %rax
    mov     PBL_HEADER(%rax), %rsi
    add     $EPH_TRANSACTIONS_ROOT, %rsi
    COPY32  %rdi, %rsi
    mov     %rbx, %rdi
    xor     %esi, %esi
    mov     %r13, %rdx
    mov     (%rsp), %rcx
    mov     -32(%rcx), %rcx
    add     $48, %rcx
    call    lantern_state_root
    UNFRAME 16
97: mov     (%rsp), %rcx
    mov     80(%rcx), %rcx
    mov     %rcx, (%r13)
    mov     $LANTERN_INVALID_ENCODING, %eax
    UNFRAME 16
98: mov     (%rsp), %rcx
    mov     80(%rcx), %rcx
    mov     %rcx, (%r13)
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    UNFRAME 16
END_FUNCTION lantern_produce_blind_root
.endif

.if FORK <= FORK_FULU
/*
 * (state, draft, request, config, result, bid, scratch, out, values): node.md,
 * lantern_node_produce_block. rbx state, rbp the draft, r12 its params at L+288: request, config,
 * result, payload_value, block_value, bid, blinded (the last three in values), r13 scratch, r14 out, r15 the write position; S7 the block, S8 the body.
 * Locals: L proposer, L+8 the result's bytes, L+16 their count, L+24 the payload, L+32 its count,
 * L+40 the bundle, L+48 its count, L+56 balance before, L+64 1, L+72 a Result, L+80 the scratch
 * size, L+88 a ByteList view of the request lists (electra), L+256 24 bytes kept aside, L+288 the
 * params (56 bytes).
 */
SPEC_FUNCTION node_produce_block
    ENTER (352 + 16)
    mov     %rdi, %rbx
    mov     8(%rsi), %rax
    lea     (%rsi,%rax), %rbp
    lea     (L + 288)(%rsp), %r12           # its params, in a table of its own
    mov     %rdx, (%r12)                    # request
    mov     %rcx, 8(%r12)                   # config
    mov     %r8, 16(%r12)                   # result
    mov     %r9, 40(%r12)                   # bid
    mov     (368 + 96 + 16)(%rsp), %rax     # the ninth argument: values
    mov     %rax, 48(%r12)                  # blinded
    lea     8(%rax), %rcx
    mov     %rcx, 24(%r12)                  # payload_value
    lea     40(%rax), %rcx
    mov     %rcx, 32(%r12)                  # block_value
    mov     (368 + 96)(%rsp), %r13          # the seventh and eighth arguments: scratch, out
    mov     (368 + 96 + 8)(%rsp), %r14
    mov     (%r13), %rax
    mov     %rax, (L + 80)(%rsp)
    mov     (%r12), %rax                    # execution_valid 1, + 2 with skip_randao_verification
    mov     128(%rax), %rax
    lea     1(%rax,%rax), %rax
    mov     %rax, (L + 64)(%rsp)
    mov     48(%r12), %rax                  # not blinded so far
    movq    $0, (%rax)
    movq    $0, (L + PBL_BID)(%rsp)
    movq    $24, 8(%r14)                    # out: the block from offset 24, as large as its room
    movq    $0, 16(%r14)
    lea     24(%r14), %rax
    mov     %rax, S7(%rsp)
    mov     %rbx, %rdi                      # the proposer
.if FORK >= FORK_FULU
    lea     L(%rsp), %rsi
    call    lantern_get_beacon_proposer_index
.else
    mov     %r13, %rsi
    lea     L(%rsp), %rdx
    call    lantern_get_beacon_proposer_index
    mov     (L + 80)(%rsp), %rcx
    mov     %rcx, (%r13)
.endif
    test    %rax, %rax
    jnz     99f
    mov     L(%rsp), %rcx                   # its balance before
    PART    %rdx, %rax, %rbx, BeaconState_balances
    cmp     %rax, %rcx
    jae     97f
    mov     (%rdx,%rcx,8), %rax
    mov     %rax, (L + 56)(%rsp)
    xor     %eax, %eax                      # the engine's result: the payload, and from deneb the bundle
    mov     %rax, (L + 8)(%rsp)
    mov     %rax, (L + 16)(%rsp)
    mov     %rax, (L + 24)(%rsp)
    mov     %rax, (L + 32)(%rsp)
    mov     %rax, (L + 40)(%rsp)
    mov     %rax, (L + 48)(%rsp)
    mov     16(%r12), %rsi
    test    %rsi, %rsi
    jz      5f
    mov     8(%rsi), %rcx
    add     %rsi, %rcx
    mov     16(%rsi), %rdx
    mov     %rcx, (L + 8)(%rsp)
    mov     %rdx, (L + 16)(%rsp)
.if FORK == FORK_BELLATRIX
    mov     %rcx, (L + 24)(%rsp)            # the result is the payload
    mov     %rdx, (L + 32)(%rsp)
.else
    cmp     $(4 + 32), %rdx                 # GetPayloadResult: the payload's offset, block_value at 4
    jb      96f
    mov     (%rcx), %r8d
.if FORK >= FORK_DENEB
    mov     36(%rcx), %r9d                  # blobs_bundle's offset
.else
    mov     %rdx, %r9
.endif
    cmp     %r9, %r8
    ja      96f
    cmp     %rdx, %r9
    ja      96f
    lea     (%rcx,%r8), %rax
    mov     %rax, (L + 24)(%rsp)
    mov     %r9, %rax
    sub     %r8, %rax
    mov     %rax, (L + 32)(%rsp)
.if FORK >= FORK_DENEB
.if FORK >= FORK_ELECTRA
    mov     41(%rcx), %r10d                 # execution_requests' offset: the bundle up to it
.else
    mov     %rdx, %r10
.endif
    cmp     %r10, %r9
    ja      96f
    cmp     %rdx, %r10
    ja      96f
    lea     (%rcx,%r9), %rax
    mov     %rax, (L + 40)(%rsp)
    mov     %r10, %rax
    sub     %r9, %rax
    mov     %rax, (L + 48)(%rsp)
.endif
.endif
5:
.if FORK >= FORK_BELLATRIX
    cmpq    $0, 40(%r12)                    # a bid: the choice, then the stand-in payload of the winner
    je      51f
    call    lantern_produce_choice
    test    %rax, %rax
    jz      51f
    mov     40(%r12), %rax
    mov     %rax, (L + PBL_BID)(%rsp)
    /* Expand the checked SSZ offsets at L+184 and save the byte base at L+224. */
    mov     8(%rax), %rcx
    add     %rax, %rcx
    mov     %rcx, (L + 224)(%rsp)
    mov     16(%rax), %rdx
    mov     %rdx, (L + 216)(%rsp)
    mov     (%rcx), %eax
    mov     %rax, (L + 184)(%rsp)
    add     %rax, %rcx
    sub     %rax, %rdx
    mov     0(%rcx), %eax
    mov     %rax, (L + 192)(%rsp)
.if FORK >= FORK_DENEB
    mov     4(%rcx), %eax
    mov     %rax, (L + 200)(%rsp)
.else
    mov     %rdx, (L + 200)(%rsp)
.endif
.if FORK >= FORK_ELECTRA
    mov     8(%rcx), %eax
    mov     %rax, (L + 208)(%rsp)
.else
    mov     %rdx, (L + 208)(%rsp)
.endif
    lea     (L + 184)(%rsp), %rdi
    lea     (L + PBL_MESSAGE)(%rsp), %rsi
    call    lantern_produce_bid_parts
    /* Only this caller turns relative offsets into stack-local pointers. */
    mov     (L + 224)(%rsp), %rcx
    add     %rcx, (L + PBL_MESSAGE)(%rsp)
    add     %rcx, (L + PBL_HEADER)(%rsp)
    add     %rcx, (L + PBL_COMMITMENTS)(%rsp)
    add     %rcx, (L + PBL_REQUESTS)(%rsp)
    lea     L(%rsp), %rdi
    call    lantern_produce_standin
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      98f
    test    %rax, %rax
    jnz     95f
51:
.endif
    mov     (%r14), %rax                    # room: the fixed parts of the block and the body
    cmp     $(PB_FIXED + PB_BODY_FIXED + 24), %rax
    jb      98f
    mov     S7(%rsp), %rdi
    mov     BeaconState_slot(%rbx), %rax
    mov     %rax, (%rdi)
    mov     L(%rsp), %rax
    mov     %rax, 8(%rdi)
    ADDRESS %rdi, lantern_type_BeaconBlockHeader  # parent_root: hash_tree_root(state.latest_block_header)
    lea     BeaconState_latest_block_header(%rbx), %rsi
    mov     %r13, %rdx
    mov     S7(%rsp), %rcx
    add     $16, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     99f
    mov     S7(%rsp), %rdi
    xorps   %xmm0, %xmm0                    # state_root, written last
    movdqu  %xmm0, 48(%rdi)
    movdqu  %xmm0, 64(%rdi)
    movl    $PB_FIXED, 80(%rdi)
    lea     PB_FIXED(%rdi), %rax
    mov     %rax, S8(%rsp)
    mov     %rax, %rdi                      # randao_reveal, eth1_data (an empty eth1 chain's vote), graffiti
    mov     (%r12), %rsi
    mov     $96, %edx
    call    lantern_copy
    mov     S8(%rsp), %rdi                  # the draft's vote with eth1_set, else the state's eth1_data
    add     $96, %rdi
    lea     BeaconState_eth1_data(%rbx), %rsi
    cmpq    $0, PRODUCE_DRAFT_ETH1(%rbp)
    je      1f
    lea     (PRODUCE_DRAFT_ETH1 + 8)(%rbp), %rsi
1:  mov     $72, %edx
    call    lantern_copy
    mov     S8(%rsp), %rdi
    add     $168, %rdi
    mov     (%r12), %rsi
    add     $96, %rsi
    mov     $32, %edx
    call    lantern_copy
.if FORK >= FORK_ALTAIR
    mov     S8(%rsp), %rdi                  # the draft's sync aggregate; with none, no bit and the point at infinity
    add     $PB_SYNC, %rdi
    lea     ProduceDraft_sync_bits(%rbp), %rsi
    mov     $(SYNC_COMMITTEE_SIZE / 8 + 96), %edx
    call    lantern_copy
    cmpq    $0, ProduceDraft_sync_set(%rbp)
    jne     6f
    mov     S8(%rsp), %rdi
    add     $(PB_SYNC + SYNC_COMMITTEE_SIZE / 8), %rdi
    mov     $96, %esi
    ZERO_SPAN %rdi, %rsi, (L + 352)
    mov     S8(%rsp), %rdi
    movb    $0xc0, (PB_SYNC + SYNC_COMMITTEE_SIZE / 8)(%rdi)
6:
.endif
    mov     S8(%rsp), %r15
    add     $PB_BODY_FIXED, %r15
    /* proposer_slashings, attester_slashings: the draft's records, which the folds kept free of clashes */
    PB_OFFSET 200
    mov     $GOSSIP_PROPOSER_SLASHING, %edi
    mov     %r15, %rsi
    call    lantern_produce_records
    mov     %rdx, %r15
    test    %rax, %rax
    jnz     98f
    PB_OFFSET 204
    mov     %r15, %rdi
    call    lantern_produce_attester_slashings
    mov     %rdx, %r15
    test    %rax, %rax
    jnz     98f
    /* attestations: the draft's aggregates */
    PB_OFFSET 208
    lea     L(%rsp), %rdi
    mov     %r15, %rsi
    call    lantern_produce_attestations
    mov     %rdx, %r15
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      98f
    test    %rax, %rax
    jnz     99f
    /* deposits: the draft's with eth1_set; voluntary_exits */
    PB_OFFSET 212
    cmpq    $0, PRODUCE_DRAFT_ETH1(%rbp)
    je      2f
    imul    $PRODUCE_DRAFT_DEPOSIT, (PRODUCE_DRAFT_ETH1 + 80)(%rbp), %rsi
    mov     %r15, %rdi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    imul    $PRODUCE_DRAFT_DEPOSIT, (PRODUCE_DRAFT_ETH1 + 80)(%rbp), %rdx
    mov     %r15, %rdi
    lea     (PRODUCE_DRAFT_ETH1 + 88)(%rbp), %rsi
    add     %rdx, %r15
    call    lantern_copy
2:  PB_OFFSET 216
    mov     $GOSSIP_VOLUNTARY_EXIT, %edi
    mov     %r15, %rsi
    call    lantern_produce_records
    mov     %rdx, %r15
    test    %rax, %rax
    jnz     98f
.if FORK >= FORK_BELLATRIX
    PB_OFFSET PB_PAYLOAD                    /* the payload, the empty one before the merge */
    cmpq    $0, (L + 24)(%rsp)
    jne     7f
.if FORK == FORK_BELLATRIX
    mov     %r15, %rdi                      # ExecutionPayload.empty(): the offsets of extra_data and transactions at 508
    mov     $508, %esi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     %r15, %rdi
    mov     $508, %esi
    ZERO_SPAN %rdi, %rsi, (L + 352)
    movl    $508, 436(%r15)
    movl    $508, 504(%r15)
    add     $508, %r15
    jmp     71f
.else
    jmp     96f
.endif
7:  mov     %r15, %rdi
    mov     (L + 32)(%rsp), %rsi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     %r15, %rdi
    mov     (L + 24)(%rsp), %rsi
    mov     (L + 32)(%rsp), %rdx
    mov     %r15, (L + 24)(%rsp)            # the payload: its copy in the block from now on
    add     %rdx, %r15
    call    lantern_copy
71:
.endif
.if FORK >= FORK_CAPELLA
    PB_OFFSET PB_BLS
    mov     $GOSSIP_BLS_TO_EXECUTION_CHANGE, %edi
    mov     %r15, %rsi
    call    lantern_produce_records
    mov     %rdx, %r15
    test    %rax, %rax
    jnz     98f
.endif
.if FORK >= FORK_DENEB
    PB_OFFSET PB_COMMITMENTS                /* the bundle's commitments, or the winning bid's */
    cmpq    $0, (L + PBL_BID)(%rsp)
    je      72f
    mov     (L + PBL_COMMITMENTS)(%rsp), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     (L + PBL_COMMITMENTS_LEN)(%rsp), %r9
    mov     %r9, (L + 16)(%rsp)
    jmp     73f
72: mov     (L + 40)(%rsp), %rcx
    mov     (L + 48)(%rsp), %rdx
    cmp     $12, %rdx
    jb      96f
    mov     (%rcx), %r8d
    mov     4(%rcx), %r9d
    cmp     %r9, %r8
    ja      96f
    cmp     %rdx, %r9
    ja      96f
    lea     (%rcx,%r8), %rax
    mov     %rax, (L + 8)(%rsp)
    sub     %r8, %r9
    mov     %r9, (L + 16)(%rsp)
73: mov     %r15, %rdi
    mov     %r9, %rsi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     %r15, %rdi
    mov     (L + 8)(%rsp), %rsi
    mov     (L + 16)(%rsp), %rdx
    add     %rdx, %r15
    call    lantern_copy
.endif
.if FORK >= FORK_ELECTRA
    PB_OFFSET PB_REQUESTS                   /* lantern_get_execution_requests of the result's request lists, or the bid's */
    cmpq    $0, (L + PBL_BID)(%rsp)
    je      74f
    mov     %r15, %rdi
    mov     (L + PBL_REQUESTS_LEN)(%rsp), %rsi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     %r15, %rdi
    mov     (L + PBL_REQUESTS)(%rsp), %rsi
    mov     (L + PBL_REQUESTS_LEN)(%rsp), %rdx
    add     %rdx, %r15
    call    lantern_copy
    jmp     75f
74: mov     16(%r12), %rcx
    mov     8(%rcx), %rdx
    mov     16(%rcx), %r8
    add     %rcx, %rdx
    mov     41(%rdx), %r9d
    cmp     %r8, %r9
    ja      96f
    lea     (L + 112)(%rsp), %rsi           # a ByteList view of them in the locals
    lea     (%rdx,%r9), %rax
    sub     %rsi, %rax                      # its offset: from the view at L+88 to the lists
    add     $24, %rax
    mov     %r8, %rcx
    sub     %r9, %rcx                       # their count
    mov     %rax, -16(%rsi)
    mov     %rcx, -8(%rsi)
    add     %rcx, %rax
    mov     %rax, -24(%rsi)
    mov     -24(%r15), %rax                 # the requests' room: the rest of out, as a ByteList at the write position less 24
    mov     %rax, (L + 256)(%rsp)
    mov     -16(%r15), %rax
    mov     %rax, (L + 264)(%rsp)
    mov     -8(%r15), %rax
    mov     %rax, (L + 272)(%rsp)
    mov     (%r14), %rax
    add     %r14, %rax
    sub     $24, %rax
    lea     -24(%r15), %rsi
    sub     %rsi, %rax
    mov     %rax, (%rsi)
    movq    $24, 8(%rsi)
    movq    $0, 16(%rsi)
    lea     (L + 88)(%rsp), %rdi
    call    lantern_get_execution_requests
    mov     -8(%r15), %rcx                  # the bytes written; the 24 bytes before them back
    mov     (L + 256)(%rsp), %rdx
    mov     %rdx, -24(%r15)
    mov     (L + 264)(%rsp), %rdx
    mov     %rdx, -16(%r15)
    mov     (L + 272)(%rsp), %rdx
    mov     %rdx, -8(%r15)
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      98f
    test    %rax, %rax
    jnz     96f
    add     %rcx, %r15
75:
.endif
.if FORK >= FORK_DENEB
    cmpq    $0, (L + PBL_BID)(%rsp)         # BlockContents: room for three offsets and the bundle's proofs and blobs before process_block changes the state
    jne     76f
    mov     (L + 40)(%rsp), %rcx
    mov     (L + 48)(%rsp), %rsi
    cmp     $12, %rsi
    jb      76f
    mov     4(%rcx), %edx
    cmp     %rsi, %rdx
    ja      76f
    sub     %rdx, %rsi
    add     $12, %rsi
    mov     %r15, %rdi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
76:
.endif
    mov     %r15, %rax                      # the block's bytes
    sub     S7(%rsp), %rax
    mov     %rax, 16(%r14)
    ADDRESS %rdi, lantern_type_BeaconBlock  # the state root: process_block of the decoded block, then the state's root
    mov     %r14, %rsi
    mov     %r13, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      98f
    ja      96f
    mov     %rbx, %rdi
    mov     %rdx, %rsi
    lea     (L + 64)(%rsp), %rdx
    mov     8(%r12), %rcx
    mov     %r13, %r8
    lea     (L + 72)(%rsp), %r9
    call    lantern_process_block
    mov     (L + 80)(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     99f
    mov     (L + 72)(%rsp), %rax
    test    %rax, %rax
    jnz     99f
.if FORK >= FORK_BELLATRIX
    cmpq    $0, (L + PBL_BID)(%rsp)         # a winning bid: the state root after the blinded block, below
    jne     78f
.endif
    mov     %rbx, %rdi
    xor     %esi, %esi
    mov     %r13, %rdx
    mov     S7(%rsp), %rcx
    add     $48, %rcx
    call    lantern_state_root
    test    %rax, %rax
    jnz     99f
78:
    mov     L(%rsp), %rcx                   # consensus_block_value: the balance after less before, plus the proposer's withdrawals
    PART    %rdx, %rax, %rbx, BeaconState_balances
    mov     (%rdx,%rcx,8), %r8
    sub     (L + 56)(%rsp), %r8
.if FORK >= FORK_CAPELLA
    mov     (L + 24)(%rsp), %rsi            # the payload's withdrawals: from the offset at 508, 44 bytes each
    test    %rsi, %rsi
    jz      81f
    mov     (L + 32)(%rsp), %rdi
    mov     508(%rsi), %edx
    cmp     %rdi, %rdx
    ja      81f
80: lea     44(%rdx), %rax
    cmp     %rdi, %rax
    ja      81f
    cmp     %rcx, 8(%rsi,%rdx)
    jne     801f
    add     36(%rsi,%rdx), %r8
801: add    $44, %rdx
    jmp     80b
81:
.endif
    xor     %eax, %eax
    test    %r8, %r8
    cmovs   %rax, %r8
    mov     32(%r12), %rax
    mov     %r8, (%rax)
    mov     24(%r12), %rdi                  # execution_payload_value: the result's block_value, else 0
    xorps   %xmm0, %xmm0
    movdqu  %xmm0, (%rdi)
    movdqu  %xmm0, 16(%rdi)
.if FORK >= FORK_CAPELLA
    cmpq    $0, (L + 8)(%rsp)
    je      82f
    mov     16(%r12), %rsi
    mov     8(%rsi), %rax
    lea     4(%rsi,%rax), %rsi
    COPY32  %rdi, %rsi
82:
.endif
.if FORK >= FORK_BELLATRIX
    cmpq    $0, (L + PBL_BID)(%rsp)         # a winning bid: its value, and the blinded block
    je      77f
    mov     24(%r12), %rdi
    mov     (L + PBL_MESSAGE)(%rsp), %rsi
    add     $BID_VALUE, %rsi
    COPY32  %rdi, %rsi
    lea     L(%rsp), %rdi
    call    lantern_produce_blind
    test    %rax, %rax
    jnz     98f
    lea     L(%rsp), %rdi
    call    lantern_produce_blind_root
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      98f
    test    %rax, %rax
    jnz     99f
    mov     48(%r12), %rax
    movq    $1, (%rax)
    xor     %eax, %eax
    LEAVE (352 + 16)
77:
.endif
.if FORK >= FORK_DENEB
    lea     L(%rsp), %rdi                   # BlockContents: the block, the bundle's proofs and blobs
    call    lantern_produce_contents
    test    %rax, %rax
    jnz     98f
.endif
    xor     %eax, %eax
99: LEAVE (352 + 16)
95: mov     (L + 80)(%rsp), %rcx
    mov     %rcx, (%r13)
    LEAVE (352 + 16)
96: mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE (352 + 16)
97: mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    LEAVE (352 + 16)
98: mov     (L + 80)(%rsp), %rcx
    mov     %rcx, (%r13)
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE (352 + 16)
SPEC_END node_produce_block
.else
.if ExecutionRequests__ssz_at != 20
.error "node_produce_block writes ExecutionRequests.empty() as five offsets"
.endif
/*
 * (state, draft, request, config, result, envelope, scratch, out, values): node.md,
 * lantern_node_produce_block, gloas. rbx state, rbp the draft, r12 its params at L+288: request,
 * config, result, payload_value, block_value, envelope, blinded (the last three in values), r13
 * scratch, r14 out, r15 the write position; S7 the block, S8 the body, S9 and S10 work. Locals: L
 * proposer, L+8 the commitments, L+16 their count, L+24 the payload, L+32 its count, L+40 the
 * bundle, L+48 its count, L+56 balance before, L+64 the flags of process_block, L+72 a Result,
 * L+80 the scratch size, L+88 a ByteList view of the request lists, L+112 24 bytes kept aside,
 * L+136 1 on full, L+144 the bid's message, L+152 the envelope, L+176 a BeaconBlockHeader (112),
 * L+288 the params (56 bytes).
 */
SPEC_FUNCTION node_produce_block
    ENTER (352 + 16)
    mov     %rdi, %rbx
    mov     8(%rsi), %rax
    lea     (%rsi,%rax), %rbp
    lea     (L + 288)(%rsp), %r12           # its params, in a table of its own
    mov     %rdx, (%r12)                    # request
    mov     %rcx, 8(%r12)                   # config
    mov     %r8, 16(%r12)                   # result
    mov     %r9, 40(%r12)                   # envelope
    mov     (368 + 96 + 16)(%rsp), %rax     # the ninth argument: values
    mov     %rax, 48(%r12)                  # blinded
    lea     8(%rax), %rcx
    mov     %rcx, 24(%r12)                  # payload_value
    lea     40(%rax), %rcx
    mov     %rcx, 32(%r12)                  # block_value
    mov     (368 + 96)(%rsp), %r13          # the seventh and eighth arguments: scratch, out
    mov     (368 + 96 + 8)(%rsp), %r14
    mov     (%r13), %rax
    mov     %rax, (L + 80)(%rsp)
    mov     (%r12), %rax                    # execution_valid 1, + 2 with skip_randao_verification
    mov     128(%rax), %rax
    lea     1(%rax,%rax), %rax
    mov     %rax, (L + 64)(%rsp)
    mov     48(%r12), %rax                  # no blinded block in gloas
    movq    $0, (%rax)
    movq    $24, 8(%r14)                    # out: the BlockContents from offset 24, the block after its four offsets
    movq    $0, 16(%r14)
    lea     (24 + 16)(%r14), %rax
    mov     %rax, S7(%rsp)
    mov     %rbx, %rdi                      # the proposer
    lea     L(%rsp), %rsi
    call    lantern_get_beacon_proposer_index
    test    %rax, %rax
    jnz     99f
    mov     L(%rsp), %rcx                   # its balance before
    PART    %rdx, %rax, %rbx, BeaconState_balances
    cmp     %rax, %rcx
    jae     97f
    mov     (%rdx,%rcx,8), %rax
    mov     %rax, (L + 56)(%rsp)
    mov     16(%r12), %rsi                  # the engine's result: the payload [o0, o36), the bundle [o36, o41), the request lists from o41
    test    %rsi, %rsi
    jz      96f
    mov     8(%rsi), %rcx
    add     %rsi, %rcx
    mov     16(%rsi), %rdx
    cmp     $45, %rdx
    jb      96f
    mov     (%rcx), %r8d
    mov     36(%rcx), %r9d
    mov     41(%rcx), %r10d
    cmp     %r9, %r8
    ja      96f
    cmp     %r10, %r9
    ja      96f
    cmp     %rdx, %r10
    ja      96f
    mov     %r9, %rax
    sub     %r8, %rax
    cmp     $ExecutionPayload__ssz_at, %rax
    jb      96f
    lea     (%rcx,%r8), %rsi
    mov     %rsi, (L + 24)(%rsp)
    mov     %rax, (L + 32)(%rsp)
    lea     (%rcx,%r9), %rsi
    mov     %r10, %rax
    sub     %r9, %rax
    mov     %rsi, (L + 40)(%rsp)
    mov     %rax, (L + 48)(%rsp)
    cmp     $12, %rax                       # the bundle: commitments [c0, c1), proofs and blobs [c1, n)
    jb      96f
    mov     (%rsi), %r8d
    mov     4(%rsi), %r9d
    mov     8(%rsi), %r10d
    cmp     %r9, %r8
    ja      96f
    cmp     %r10, %r9
    ja      96f
    cmp     %rax, %r10
    ja      96f
    lea     (%rsi,%r8), %rcx
    mov     %rcx, (L + 8)(%rsp)
    sub     %r8, %r9
    mov     %r9, (L + 16)(%rsp)
    mov     (L + 24)(%rsp), %rdi            # on full: the payload's parent_hash is the state's bid's block_hash; on empty its parent_block_hash
    PART    %rsi, %rax, %rbx, BeaconState_latest_execution_payload_bid
    mov     %rsi, S9(%rsp)
    add     $ExecutionPayloadBid_block_hash, %rsi
    movq    $1, (L + 136)(%rsp)
    NE32    %rdi, %rsi, 1f
    jmp     2f
1:  mov     S9(%rsp), %rsi
    add     $ExecutionPayloadBid_parent_block_hash, %rsi
    movq    $0, (L + 136)(%rsp)
    NE32    %rdi, %rsi, 94f
2:  mov     (%r14), %rax                    # room: the offsets, the fixed parts of the block and the body
    cmp     $(24 + 16 + PB_FIXED + BeaconBlockBody__ssz_at), %rax
    jb      98f
    mov     S7(%rsp), %rdi
    mov     BeaconState_slot(%rbx), %rax
    mov     %rax, (%rdi)
    mov     L(%rsp), %rax
    mov     %rax, 8(%rdi)
    ADDRESS %rdi, lantern_type_BeaconBlockHeader  # parent_root: hash_tree_root(state.latest_block_header)
    lea     BeaconState_latest_block_header(%rbx), %rsi
    mov     %r13, %rdx
    mov     S7(%rsp), %rcx
    add     $16, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     99f
    mov     S7(%rsp), %rdi
    xorps   %xmm0, %xmm0                    # state_root, written last
    movdqu  %xmm0, 48(%rdi)
    movdqu  %xmm0, 64(%rdi)
    movl    $PB_FIXED, 80(%rdi)
    lea     PB_FIXED(%rdi), %rax
    mov     %rax, S8(%rsp)
    mov     %rax, %rdi                      # randao_reveal, eth1_data (an empty eth1 chain's vote), graffiti
    mov     (%r12), %rsi
    mov     $96, %edx
    call    lantern_copy
    mov     S8(%rsp), %rdi                  # the draft's vote with eth1_set, else the state's eth1_data
    add     $96, %rdi
    lea     BeaconState_eth1_data(%rbx), %rsi
    cmpq    $0, PRODUCE_DRAFT_ETH1(%rbp)
    je      1f
    lea     (PRODUCE_DRAFT_ETH1 + 8)(%rbp), %rsi
1:  mov     $72, %edx
    call    lantern_copy
    mov     S8(%rsp), %rdi
    add     $168, %rdi
    mov     (%r12), %rsi
    add     $96, %rsi
    mov     $32, %edx
    call    lantern_copy
    mov     S8(%rsp), %rdi                  # the draft's sync aggregate; with none, no bit and the point at infinity
    add     $PB_SYNC, %rdi
    lea     ProduceDraft_sync_bits(%rbp), %rsi
    mov     $(SYNC_COMMITTEE_SIZE / 8 + 96), %edx
    call    lantern_copy
    cmpq    $0, ProduceDraft_sync_set(%rbp)
    jne     6f
    mov     S8(%rsp), %rdi
    add     $(PB_SYNC + SYNC_COMMITTEE_SIZE / 8), %rdi
    mov     $96, %esi
    ZERO_SPAN %rdi, %rsi, (L + 352)
    mov     S8(%rsp), %rdi
    movb    $0xc0, (PB_SYNC + SYNC_COMMITTEE_SIZE / 8)(%rdi)
6:  mov     S8(%rsp), %r15
    add     $BeaconBlockBody__ssz_at, %r15
    /* proposer_slashings, attester_slashings: the draft's records, which the folds kept free of clashes */
    PB_OFFSET 200
    mov     $GOSSIP_PROPOSER_SLASHING, %edi
    mov     %r15, %rsi
    call    lantern_produce_records
    mov     %rdx, %r15
    test    %rax, %rax
    jnz     98f
    PB_OFFSET 204
    mov     %r15, %rdi
    call    lantern_produce_attester_slashings
    mov     %rdx, %r15
    test    %rax, %rax
    jnz     98f
    /* attestations: the draft's aggregates */
    PB_OFFSET 208
    lea     L(%rsp), %rdi
    mov     %r15, %rsi
    call    lantern_produce_attestations
    mov     %rdx, %r15
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      98f
    test    %rax, %rax
    jnz     99f
    /* deposits: the draft's with eth1_set; voluntary_exits, bls_to_execution_changes */
    PB_OFFSET 212
    cmpq    $0, PRODUCE_DRAFT_ETH1(%rbp)
    je      2f
    imul    $PRODUCE_DRAFT_DEPOSIT, (PRODUCE_DRAFT_ETH1 + 80)(%rbp), %rsi
    mov     %r15, %rdi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    imul    $PRODUCE_DRAFT_DEPOSIT, (PRODUCE_DRAFT_ETH1 + 80)(%rbp), %rdx
    mov     %r15, %rdi
    lea     (PRODUCE_DRAFT_ETH1 + 88)(%rbp), %rsi
    add     %rdx, %r15
    call    lantern_copy
2:  PB_OFFSET 216
    mov     $GOSSIP_VOLUNTARY_EXIT, %edi
    mov     %r15, %rsi
    call    lantern_produce_records
    mov     %rdx, %r15
    test    %rax, %rax
    jnz     98f
    PB_OFFSET BeaconBlockBody_bls_to_execution_changes__ssz
    mov     $GOSSIP_BLS_TO_EXECUTION_CHANGE, %edi
    mov     %r15, %rsi
    call    lantern_produce_records
    mov     %rdx, %r15
    test    %rax, %rax
    jnz     98f
    /* signed_execution_payload_bid: the self-build bid, its signature the point at infinity */
    PB_OFFSET BeaconBlockBody_signed_execution_payload_bid__ssz
    mov     (L + 16)(%rsp), %rsi
    add     $(100 + ExecutionPayloadBid__ssz_at), %rsi
    mov     %r15, %rdi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     %r15, %rdi
    mov     $(100 + ExecutionPayloadBid__ssz_at), %esi
    ZERO_SPAN %rdi, %rsi, (L + 352)
    movl    $100, (%r15)
    movb    $0xc0, 4(%r15)
    lea     100(%r15), %rdi                 # the message
    mov     %rdi, (L + 144)(%rsp)
    mov     (L + 24)(%rsp), %rsi            # the payload
    lea     ExecutionPayloadBid_parent_block_hash__ssz(%rdi), %rax  # parent_block_hash: the payload's parent_hash
    lea     ExecutionPayload_parent_hash__ssz(%rsi), %rcx
    COPY32  %rax, %rcx
    lea     ExecutionPayloadBid_parent_block_root__ssz(%rdi), %rax  # parent_block_root: the block's parent_root
    mov     S7(%rsp), %rcx
    add     $16, %rcx
    COPY32  %rax, %rcx
    lea     ExecutionPayloadBid_block_hash__ssz(%rdi), %rax
    lea     ExecutionPayload_block_hash__ssz(%rsi), %rcx
    COPY32  %rax, %rcx
    lea     ExecutionPayloadBid_prev_randao__ssz(%rdi), %rax
    lea     ExecutionPayload_prev_randao__ssz(%rsi), %rcx
    COPY32  %rax, %rcx
    mov     ExecutionPayload_gas_limit__ssz(%rsi), %rax
    mov     %rax, ExecutionPayloadBid_gas_limit__ssz(%rdi)
    movq    $-1, ExecutionPayloadBid_builder_index__ssz(%rdi)   # builder_index: BUILDER_INDEX_SELF_BUILD; value and execution_payment 0
    mov     BeaconState_slot(%rbx), %rax
    mov     %rax, ExecutionPayloadBid_slot__ssz(%rdi)
    movl    $ExecutionPayloadBid__ssz_at, ExecutionPayloadBid_blob_kzg_commitments__ssz(%rdi)
    add     $ExecutionPayloadBid_fee_recipient__ssz, %rdi
    add     $ExecutionPayload_fee_recipient__ssz, %rsi
    mov     $20, %edx
    call    lantern_copy
    mov     (L + 144)(%rsp), %rdi           # blob_kzg_commitments: the bundle's; execution_requests_root once the envelope's requests are written
    add     $ExecutionPayloadBid__ssz_at, %rdi
    mov     (L + 8)(%rsp), %rsi
    mov     (L + 16)(%rsp), %rdx
    lea     (%rdi,%rdx), %r15
    call    lantern_copy
    /* payload_attestations: the draft's ptc entries with a message, in entry order */
    PB_OFFSET BeaconBlockBody_payload_attestations__ssz
    lea     PRODUCE_DRAFT_PTC(%rbp), %rax
    mov     %rax, S9(%rsp)
    movq    $0, S10(%rsp)
3:  cmpq    $MAX_PAYLOAD_ATTESTATIONS, S10(%rsp)
    jae     4f
    mov     S9(%rsp), %rax
    cmpq    $0, (%rax)
    je      31f
    mov     %r15, %rdi
    mov     $PayloadAttestation__ssz, %esi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     %r15, %rdi
    mov     S9(%rsp), %rsi
    add     $8, %rsi
    mov     $PayloadAttestation__ssz, %edx
    add     %rdx, %r15
    call    lantern_copy
31: addq    $PRODUCE_DRAFT_PTC_ENTRY, S9(%rsp)
    incq    S10(%rsp)
    jmp     3b
    /* parent_execution_requests: on full those of the parent's envelope, empty for a parent before gloas; on empty, empty */
4:  PB_OFFSET BeaconBlockBody_parent_execution_requests__ssz
    cmpq    $0, (L + 136)(%rsp)
    je      5f
    mov     (BeaconState_latest_block_header + BeaconBlockHeader_slot)(%rbx), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     8(%r12), %rcx
    cmp     CONFIG_GLOAS_FORK_EPOCH(%rcx), %rax
    jb      5f
    mov     40(%r12), %rsi                  # the SignedExecutionPayloadEnvelope: its message from the offset at 0, the requests from the message's offset at 4 to the end
    test    %rsi, %rsi
    jz      93f
    mov     8(%rsi), %rcx
    add     %rsi, %rcx
    mov     16(%rsi), %rdx
    cmp     $(100 + ExecutionPayloadEnvelope__ssz_at), %rdx
    jb      96f
    mov     (%rcx), %r8d
    lea     ExecutionPayloadEnvelope__ssz_at(%r8), %rax
    cmp     %rdx, %rax
    ja      96f
    lea     (%rcx,%r8), %rax
    mov     ExecutionPayloadEnvelope_execution_requests__ssz(%rax), %r9d
    add     %r8, %r9
    cmp     %rdx, %r9
    ja      96f
    lea     (%rcx,%r9), %rax
    mov     %rax, S9(%rsp)
    sub     %r9, %rdx
    mov     %rdx, S10(%rsp)
    mov     %r15, %rdi
    mov     %rdx, %rsi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     %r15, %rdi
    mov     S9(%rsp), %rsi
    mov     S10(%rsp), %rdx
    add     %rdx, %r15
    call    lantern_copy
    jmp     7f
5:  mov     %r15, %rdi                      # ExecutionRequests.empty(): each of the five offsets the fixed size
    mov     $ExecutionRequests__ssz_at, %esi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     $ExecutionRequests__ssz_at, %eax
    mov     %eax, (%r15)
    mov     %eax, 4(%r15)
    mov     %eax, 8(%r15)
    mov     %eax, 12(%r15)
    mov     %eax, 16(%r15)
    add     $ExecutionRequests__ssz_at, %r15
    /* the envelope: its fixed part, the payload, the requests of lantern_get_execution_requests of the result's lists */
7:  mov     %r15, (L + 152)(%rsp)
    mov     (L + 32)(%rsp), %rsi
    add     $ExecutionPayloadEnvelope__ssz_at, %rsi
    mov     %r15, %rdi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     %r15, %rdi
    mov     $ExecutionPayloadEnvelope__ssz_at, %esi
    ZERO_SPAN %rdi, %rsi, (L + 352)
    movl    $ExecutionPayloadEnvelope__ssz_at, ExecutionPayloadEnvelope_payload__ssz(%r15)
    mov     (L + 32)(%rsp), %rax
    add     $ExecutionPayloadEnvelope__ssz_at, %eax
    mov     %eax, ExecutionPayloadEnvelope_execution_requests__ssz(%r15)
    movq    $-1, ExecutionPayloadEnvelope_builder_index__ssz(%r15)  # builder_index: BUILDER_INDEX_SELF_BUILD
    lea     ExecutionPayloadEnvelope_parent_beacon_block_root__ssz(%r15), %rax  # parent_beacon_block_root: the block's parent_root
    mov     S7(%rsp), %rcx
    add     $16, %rcx
    COPY32  %rax, %rcx
    lea     ExecutionPayloadEnvelope__ssz_at(%r15), %rdi
    mov     (L + 24)(%rsp), %rsi
    mov     (L + 32)(%rsp), %rdx
    lea     (%rdi,%rdx), %r15
    call    lantern_copy
    mov     16(%r12), %rcx                  # the request lists [o41, n) of the result, as a view at L+88
    mov     8(%rcx), %rdx
    mov     16(%rcx), %r8
    add     %rcx, %rdx
    mov     41(%rdx), %r9d
    lea     (L + 88)(%rsp), %rsi
    lea     (%rdx,%r9), %rax
    sub     %rsi, %rax                      # its offset: from the view to the lists
    mov     %r8, %rcx
    sub     %r9, %rcx                       # their count
    mov     %rax, 8(%rsi)
    mov     %rcx, 16(%rsi)
    add     %rcx, %rax
    mov     %rax, (%rsi)
    mov     -24(%r15), %rax                 # the requests: a ByteList at the write position less 24, the rest of out; those 24 bytes kept aside
    mov     %rax, (L + 112)(%rsp)
    mov     -16(%r15), %rax
    mov     %rax, (L + 120)(%rsp)
    mov     -8(%r15), %rax
    mov     %rax, (L + 128)(%rsp)
    mov     (%r14), %rax
    add     %r14, %rax
    lea     -24(%r15), %rsi
    sub     %rsi, %rax
    mov     %rax, (%rsi)
    movq    $24, 8(%rsi)
    movq    $0, 16(%rsi)
    lea     (L + 88)(%rsp), %rdi
    call    lantern_get_execution_requests
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      92f
    test    %rax, %rax
    jnz     91f
    ADDRESS %rdi, lantern_type_ExecutionRequests  # the bid's execution_requests_root: hash_tree_root of them
    lea     -24(%r15), %rsi
    mov     %r13, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      92f
    ja      91f
    ADDRESS %rdi, lantern_type_ExecutionRequests
    mov     %rdx, %rsi
    mov     %r13, %rdx
    mov     (L + 144)(%rsp), %rcx
    add     $ExecutionPayloadBid_execution_requests_root__ssz, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    mov     (L + 80)(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     92f
    mov     -8(%r15), %rcx                  # the requests' bytes; the 24 bytes before them back
    mov     (L + 112)(%rsp), %rax
    mov     %rax, -24(%r15)
    mov     (L + 120)(%rsp), %rax
    mov     %rax, -16(%r15)
    mov     (L + 128)(%rsp), %rax
    mov     %rax, -8(%r15)
    add     %rcx, %r15
    mov     (L + 40)(%rsp), %rcx            # room for the bundle's proofs and blobs [c1, n) before process_block changes the state
    mov     (L + 48)(%rsp), %rsi
    mov     4(%rcx), %edx
    sub     %rdx, %rsi
    mov     %r15, %rdi
    sub     %r14, %rdi
    mov     %rdi, (L + 352)(%rsp)
    mov     %rsi, (L + 360)(%rsp)
    lea     (L + 352)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     (L + 152)(%rsp), %rax           # the block's bytes, as a ByteList at out + 16
    sub     S7(%rsp), %rax
    lea     16(%r14), %rsi
    lea     24(%rax), %rcx
    mov     %rcx, (%rsi)
    movq    $24, 8(%rsi)
    mov     %rax, 16(%rsi)
    ADDRESS %rdi, lantern_type_BeaconBlock  # the state root: process_block of the decoded block, then the state's root
    lea     16(%r14), %rsi
    mov     %r13, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      98f
    ja      96f
    mov     %rbx, %rdi
    mov     %rdx, %rsi
    lea     (L + 64)(%rsp), %rdx
    mov     8(%r12), %rcx
    mov     %r13, %r8
    lea     (L + 72)(%rsp), %r9
    call    lantern_process_block
    mov     (L + 80)(%rsp), %rcx
    mov     %rcx, (%r13)
    test    %rax, %rax
    jnz     99f
    mov     (L + 72)(%rsp), %rax
    test    %rax, %rax
    jnz     99f
    mov     %rbx, %rdi
    xor     %esi, %esi
    mov     %r13, %rdx
    mov     S7(%rsp), %rcx
    add     $48, %rcx
    call    lantern_state_root
    test    %rax, %rax
    jnz     99f
    lea     (L + 176)(%rsp), %rdi           # the envelope's beacon_block_root: hash_tree_root of the state's latest_block_header with the state root
    lea     BeaconState_latest_block_header(%rbx), %rsi
    mov     $BeaconBlockHeader__mem, %edx
    call    lantern_copy
    lea     (L + 176 + BeaconBlockHeader_state_root)(%rsp), %rax
    mov     S7(%rsp), %rcx
    add     $48, %rcx
    COPY32  %rax, %rcx
    ADDRESS %rdi, lantern_type_BeaconBlockHeader
    lea     (L + 176)(%rsp), %rsi
    mov     %r13, %rdx
    mov     (L + 152)(%rsp), %rcx
    add     $ExecutionPayloadEnvelope_beacon_block_root__ssz, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     99f
    mov     (L + 40)(%rsp), %rcx            # kzg_proofs and blobs: the bundle's [c1, n), proofs to c2
    mov     (L + 48)(%rsp), %rax
    mov     4(%rcx), %edx
    sub     %rdx, %rax
    mov     %rax, S9(%rsp)
    lea     24(%r14), %rdi                  # the four offsets
    movl    $16, (%rdi)
    mov     (L + 152)(%rsp), %rax
    sub     %rdi, %rax
    mov     %eax, 4(%rdi)
    mov     %r15, %rax
    sub     %rdi, %rax
    mov     %eax, 8(%rdi)
    mov     (L + 40)(%rsp), %rcx
    mov     4(%rcx), %esi
    mov     8(%rcx), %edx
    sub     %rsi, %rdx
    add     %rdx, %rax
    mov     %eax, 12(%rdi)
    mov     %r15, %rdi
    add     %rcx, %rsi
    mov     S9(%rsp), %rdx
    add     %rdx, %r15
    call    lantern_copy
    movq    $24, 8(%r14)                    # out's bytes: the BlockContents
    mov     %r15, %rax
    sub     %r14, %rax
    sub     $24, %rax
    mov     %rax, 16(%r14)
    mov     L(%rsp), %rcx                   # consensus_block_value: the balance after less before, on full plus the proposer's withdrawals of the payload
    PART    %rdx, %rax, %rbx, BeaconState_balances
    mov     (%rdx,%rcx,8), %r8
    sub     (L + 56)(%rsp), %r8
    cmpq    $0, (L + 136)(%rsp)
    je      81f
    mov     (L + 24)(%rsp), %rsi            # the payload's withdrawals [w0, w1), 44 bytes each, w1 at most its count
    mov     (L + 32)(%rsp), %rdi
    mov     ExecutionPayload_withdrawals__ssz(%rsi), %edx
    mov     ExecutionPayload_block_access_list__ssz(%rsi), %r9d
    cmp     %rdi, %r9
    cmova   %rdi, %r9
80: lea     44(%rdx), %rax
    cmp     %r9, %rax
    ja      81f
    cmp     %rcx, 8(%rsi,%rdx)
    jne     801f
    add     36(%rsi,%rdx), %r8
801: add    $44, %rdx
    jmp     80b
81: xor     %eax, %eax
    test    %r8, %r8
    cmovs   %rax, %r8
    mov     32(%r12), %rax
    mov     %r8, (%rax)
    mov     24(%r12), %rdi                  # execution_payload_value: the result's block_value
    mov     16(%r12), %rsi
    mov     8(%rsi), %rax
    lea     4(%rsi,%rax), %rsi
    COPY32  %rdi, %rsi
    xor     %eax, %eax
99: LEAVE (352 + 16)
91: mov     $LANTERN_INVALID_ENCODING, %eax # the 24 bytes before the requests back, then the status
    jmp     90f
92: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
90: mov     (L + 112)(%rsp), %rcx
    mov     %rcx, -24(%r15)
    mov     (L + 120)(%rsp), %rcx
    mov     %rcx, -16(%r15)
    mov     (L + 128)(%rsp), %rcx
    mov     %rcx, -8(%r15)
    mov     (L + 80)(%rsp), %rcx
    mov     %rcx, (%r13)
    LEAVE (352 + 16)
93: mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    LEAVE (352 + 16)
94: mov     $LANTERN_INVALID_PARENT_PAYLOAD, %eax
    LEAVE (352 + 16)
96: mov     (L + 80)(%rsp), %rcx
    mov     %rcx, (%r13)
    mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE (352 + 16)
97: mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    LEAVE (352 + 16)
98: mov     (L + 80)(%rsp), %rcx
    mov     %rcx, (%r13)
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE (352 + 16)
SPEC_END node_produce_block
.endif

/* (state, out): node.md, lantern_node_eth1_check. */
SPEC_FUNCTION node_eth1_check
    ENTER 0
    mov     BeaconState_eth1_deposit_index(%rdi), %rax
    mov     $1, %ecx                        # open before electra; in electra while the index is not deposit_requests_start_index; never from fulu
.if FORK >= FORK_FULU
    xor     %ecx, %ecx
.elseif FORK >= FORK_ELECTRA
    xor     %ecx, %ecx
    cmp     BeaconState_deposit_requests_start_index(%rdi), %rax
    setne   %cl
.endif
    mov     %rcx, (%rsi)
    mov     %rax, 8(%rsi)
    xor     %eax, %eax
    LEAVE 0
SPEC_END node_eth1_check

/* Compare public Eth1 keys (count, hash, root). Store the flag and return OK. */
LOCAL_FUNCTION lantern_e1v_match
    UNWIND_END_PROLOGUE
    xor     %ecx, %ecx
1:  mov     (%rdi,%rcx), %rax
    cmp     (%rsi,%rcx), %rax
    jne     9f
    add     $8, %rcx
    cmp     $Eth1Data__mem, %rcx
    jb      1b
    mov     $1, %eax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
9:  xor     %eax, %eax
    mov     %rax, (%rdx)
    ret
END_FUNCTION lantern_e1v_match

/* Compare 72 public bytes. Write the equality flag through the third pointer. */
LOCAL_FUNCTION lantern_e1v_same
    UNWIND_END_PROLOGUE
    xor     %ecx, %ecx
1:  mov     (%rdi,%rcx), %rax
    cmp     (%rsi,%rcx), %rax
    jne     9f
    add     $8, %rcx
    cmp     $Eth1Data__mem, %rcx
    jb      1b
    mov     $1, %eax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
9:  xor     %eax, %eax
    mov     %rax, (%rdx)
    ret
END_FUNCTION lantern_e1v_same

/*
 * rax = 1 when the Eth1Data at rdi is the data of a block of votes_to_consider (phase0
 * get_eth1_vote): a candidate block (its timestamp + S * F at most the period start, + 2 * S * F
 * at least it) whose deposit_count is at least the state's. The blocks at rsi, their count rdx, the
 * period start and S * F at rcx, the state's deposit_count r8. Uses r9-r11.
 */
LOCAL_FUNCTION lantern_e1v_consider
    FRAME 96
    /* Pack the vote once in Eth1Block field order before scanning candidates. */
    mov     32(%rdi), %rax
    mov     %rax, 24(%rsp)
    mov     40(%rdi), %rax
    mov     %rax, 32(%rsp)
    mov     48(%rdi), %rax
    mov     %rax, 40(%rsp)
    mov     56(%rdi), %rax
    mov     %rax, 48(%rsp)
    mov     64(%rdi), %rax
    mov     %rax, 56(%rsp)
    mov     0(%rdi), %rax
    mov     %rax, 64(%rsp)
    mov     8(%rdi), %rax
    mov     %rax, 72(%rsp)
    mov     16(%rdi), %rax
    mov     %rax, 80(%rsp)
    mov     24(%rdi), %rax
    mov     %rax, 88(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rcx, %r10
    mov     %r8, %r11
1:  cmpq    $0, 16(%rsp)
    je      8f
    mov     8(%rsp), %rsi
    mov     Eth1Block_timestamp(%rsi), %r9
    add     8(%r10), %r9
    cmp     (%r10), %r9
    ja      2f
    add     8(%r10), %r9
    cmp     (%r10), %r9
    jb      2f
    cmp     Eth1Block_deposit_count(%rsi), %r11
    ja      2f
    lea     24(%rsp), %rdi
    add     $Eth1Block_deposit_count, %rsi
    mov     %rsp, %rdx
    call    lantern_e1v_match
    mov     (%rsp), %rax
    test    %rax, %rax
    jnz     9f
2:  addq    $Eth1Block__mem, 8(%rsp)
    decq    16(%rsp)
    jmp     1b
8:  xor     %eax, %eax
9:  UNFRAME 96
END_FUNCTION lantern_e1v_consider

/*
 * (state, draft, snapshot, config, scratch): node.md, lantern_node_produce_eth1. rbx state, rbp the
 * draft, r12 the snapshot, r13 the vote, S7 the votes, S8 their count, S9 an index, S10 the best
 * count. Locals: L the period start, L+8 S * F, L+16 config, L+24 a count, L+32 an index, L+40 the
 * scratch, L+48 the default vote (72), L+120 the vote's data after it (72), L+192 the leaves'
 * ByteList (24), L+216 the deposits, L+224 the count, L+232 a saved index.
 */
SPEC_FUNCTION node_produce_eth1
    ENTER 240
    mov     %rdi, %rbx
    mov     8(%rsi), %rax
    lea     (%rsi,%rax), %rbp
    mov     8(%rdx), %rax
    lea     (%rdx,%rax), %r12
    mov     %rcx, (L + 16)(%rsp)
    mov     %r8, (L + 40)(%rsp)
    lea     BeaconState_eth1_data(%rbx), %r13   # the vote: the state's eth1_data unless the votes give another
.if FORK >= FORK_FULU
    jmp     20f                             # fulu deprecates get_eth1_vote: the state's
.elseif FORK >= FORK_ELECTRA
    mov     BeaconState_eth1_deposit_index(%rbx), %rax  # the bridge closed: the state's
    cmp     BeaconState_deposit_requests_start_index(%rbx), %rax
    je      20f
.endif
    mov     BeaconState_slot(%rbx), %rax    # the period start: voting_period_start_time
    xor     %edx, %edx
    mov     $(EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH), %ecx
    div     %rcx
    imul    %rcx, %rax
    mov     (L + 16)(%rsp), %rcx
    imul    CONFIG_SLOT_DURATION_MS(%rcx), %rax
    imul    $1000, BeaconState_genesis_time(%rbx), %rdx
    add     %rdx, %rax
    xor     %edx, %edx
    mov     $1000, %ecx
    div     %rcx
    mov     %rax, L(%rsp)
    mov     (L + 16)(%rsp), %rcx
    mov     CONFIG_SECONDS_PER_ETH1_BLOCK(%rcx), %rax
    imul    CONFIG_ETH1_FOLLOW_DISTANCE(%rcx), %rax
    mov     %rax, (L + 8)(%rsp)
    lea     (L + 48)(%rsp), %rdi            # default_vote: the last of votes_to_consider, else the state's
    mov     %r13, %rsi
    mov     $Eth1Data__mem, %edx
    call    lantern_copy
    mov     Eth1Snapshot_blocks(%r12), %rax
    mov     %rax, S9(%rsp)
1:  cmpq    $0, S9(%rsp)
    je      3f
    decq    S9(%rsp)
    imul    $Eth1Block__mem, S9(%rsp), %rsi
    lea     Eth1Snapshot__fixed(%r12,%rsi), %rsi
    mov     Eth1Block_timestamp(%rsi), %rax
    add     (L + 8)(%rsp), %rax
    cmp     L(%rsp), %rax
    ja      1b
    add     (L + 8)(%rsp), %rax
    cmp     L(%rsp), %rax
    jb      1b
    mov     Eth1Block_deposit_count(%rsi), %rax
    cmp     (BeaconState_eth1_data + Eth1Data_deposit_count)(%rbx), %rax
    jb      1b
    lea     (L + 48)(%rsp), %rdi            # get_eth1_data of it
    lea     Eth1Block_deposit_root(%rsi), %rcx
    COPY32  %rdi, %rcx
    mov     %rax, (L + 48 + Eth1Data_deposit_count)(%rsp)
    lea     (L + 48 + Eth1Data_block_hash)(%rsp), %rdi
    lea     Eth1Block_hash(%rsi), %rcx
    COPY32  %rdi, %rcx
3:  lea     (L + 48)(%rsp), %r13
    movq    $0, S10(%rsp)                   # the valid votes: the most often, then the first
    PART    %rax, %rcx, %rbx, BeaconState_eth1_data_votes
    mov     %rax, S7(%rsp)
    mov     %rcx, S8(%rsp)
    movq    $0, S9(%rsp)
4:  mov     S9(%rsp), %rax
    cmp     S8(%rsp), %rax
    jae     20f
    imul    $Eth1Data__mem, %rax, %rdi
    add     S7(%rsp), %rdi
    lea     Eth1Snapshot__fixed(%r12), %rsi
    mov     Eth1Snapshot_blocks(%r12), %rdx
    lea     L(%rsp), %rcx
    mov     (BeaconState_eth1_data + Eth1Data_deposit_count)(%rbx), %r8
    call    lantern_e1v_consider                    # a valid vote
    test    %rax, %rax
    jz      7f
    movq    $0, (L + 32)(%rsp)              # its first: no equal vote before it
5:  mov     (L + 32)(%rsp), %rax
    cmp     S9(%rsp), %rax
    jae     51f
    imul    $Eth1Data__mem, %rax, %rdi
    add     S7(%rsp), %rdi
    imul    $Eth1Data__mem, S9(%rsp), %rsi
    add     S7(%rsp), %rsi
    lea     (L + 232)(%rsp), %rdx
    call    lantern_e1v_same
    mov     (L + 232)(%rsp), %rax
    test    %rax, %rax
    jnz     7f
    incq    (L + 32)(%rsp)
    jmp     5b
51: mov     S9(%rsp), %rax                  # its count among the votes from it on
    mov     %rax, (L + 32)(%rsp)
    movq    $0, (L + 24)(%rsp)
6:  mov     (L + 32)(%rsp), %rax
    cmp     S8(%rsp), %rax
    jae     61f
    imul    $Eth1Data__mem, %rax, %rdi
    add     S7(%rsp), %rdi
    imul    $Eth1Data__mem, S9(%rsp), %rsi
    add     S7(%rsp), %rsi
    lea     (L + 232)(%rsp), %rdx
    call    lantern_e1v_same
    mov     (L + 232)(%rsp), %rax
    add     %rax, (L + 24)(%rsp)
    incq    (L + 32)(%rsp)
    jmp     6b
61: mov     (L + 24)(%rsp), %rax            # more than the best so far: the vote
    cmp     S10(%rsp), %rax
    jbe     7f
    mov     %rax, S10(%rsp)
    imul    $Eth1Data__mem, S9(%rsp), %r13
    add     S7(%rsp), %r13
7:  incq    S9(%rsp)
    jmp     4b
20: lea     (PRODUCE_DRAFT_ETH1 + 8)(%rbp), %rdi    # the draft's vote
    mov     %r13, %rsi
    mov     $Eth1Data__mem, %edx
    call    lantern_copy
    lea     (PRODUCE_DRAFT_ETH1 + 8)(%rbp), %r13
    PART    %rax, %rcx, %rbx, BeaconState_eth1_data_votes  # the data after it: the vote's count + 1, times 2, above the period's slots
    mov     %rax, S7(%rsp)
    mov     %rcx, S8(%rsp)
    movq    $1, (L + 24)(%rsp)
8:  cmpq    $0, S8(%rsp)
    je      81f
    mov     S7(%rsp), %rdi
    mov     %r13, %rsi
    lea     (L + 232)(%rsp), %rdx
    call    lantern_e1v_same
    mov     (L + 232)(%rsp), %rax
    add     %rax, (L + 24)(%rsp)
    addq    $Eth1Data__mem, S7(%rsp)
    decq    S8(%rsp)
    jmp     8b
81: mov     (L + 24)(%rsp), %rax
    shl     $1, %rax
    lea     (L + 120)(%rsp), %rdi
    mov     %r13, %rsi
    cmp     $(EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH), %rax
    ja      82f
    lea     BeaconState_eth1_data(%rbx), %rsi
82: mov     $Eth1Data__mem, %edx
    call    lantern_copy
    xor     %eax, %eax                      # the deposits' count
.if FORK < FORK_ELECTRA
    mov     (L + 120 + Eth1Data_deposit_count)(%rsp), %rax
    sub     BeaconState_eth1_deposit_index(%rbx), %rax
    jae     83f
    xor     %eax, %eax
83:
.elseif FORK == FORK_ELECTRA
    mov     (L + 120 + Eth1Data_deposit_count)(%rsp), %rax  # get_eth1_pending_deposit_count
    mov     BeaconState_deposit_requests_start_index(%rbx), %rcx
    cmp     %rcx, %rax
    cmova   %rcx, %rax
    sub     BeaconState_eth1_deposit_index(%rbx), %rax
    jae     83f
    xor     %eax, %eax
83:
.endif
    cmp     $MAX_DEPOSITS, %rax
    jbe     84f
    mov     $MAX_DEPOSITS, %eax
84: mov     %rax, (PRODUCE_DRAFT_ETH1 + 80)(%rbp)
    mov     %rax, (L + 224)(%rsp)
    test    %rax, %rax
    jz      90f
    mov     Eth1Snapshot_leaves(%r12), %rax # the leaves: at least the deposit count
    cmp     (L + 120 + Eth1Data_deposit_count)(%rsp), %rax
    jb      97f
    imul    $Eth1Block__mem, Eth1Snapshot_blocks(%r12), %rax    # the deposits, then the leaves' ByteList
    lea     Eth1Snapshot__fixed(%r12,%rax), %rax
    mov     %rax, (L + 216)(%rsp)
    imul    $Eth1Deposit__mem, Eth1Snapshot_deposits(%r12), %rcx
    add     %rcx, %rax
    lea     (L + 192)(%rsp), %rdx
    sub     %rdx, %rax
    mov     %rax, 8(%rdx)
    mov     Eth1Snapshot_leaves(%r12), %rcx
    shl     $5, %rcx
    mov     %rcx, 16(%rdx)
    add     %rcx, %rax
    mov     %rax, (%rdx)
    movq    $0, S9(%rsp)                    # each deposit: its proof, then its data
9:  mov     S9(%rsp), %rax
    cmp     (L + 224)(%rsp), %rax
    jae     90f
    add     BeaconState_eth1_deposit_index(%rbx), %rax
    mov     %rax, (L + 232)(%rsp)
    cmpq    $0, Eth1Snapshot_deposits(%r12) # the snapshot's deposit of that index
    je      97f
    mov     (L + 216)(%rsp), %rcx
    sub     Eth1Deposit_index(%rcx), %rax
    jb      97f
    cmp     Eth1Snapshot_deposits(%r12), %rax
    jae     97f
    imul    $Eth1Deposit__mem, %rax, %rax
    add     %rcx, %rax
    mov     %rax, S10(%rsp)
    imul    $PRODUCE_DRAFT_DEPOSIT, S9(%rsp), %r8
    lea     (PRODUCE_DRAFT_ETH1 + 88)(%rbp,%r8), %r8
    mov     %r8, S7(%rsp)
    lea     (L + 192)(%rsp), %rdi
    lea     (L + 120 + Eth1Data_deposit_count)(%rsp), %rsi
    lea     (L + 232)(%rsp), %rdx
    mov     (L + 40)(%rsp), %rcx
    CALL_GLOBAL lantern_deposit_proof
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      99f
    test    %rax, %rax
    jnz     97f
    mov     S7(%rsp), %rdi
    add     $(33 * 32), %rdi
    mov     S10(%rsp), %rsi
    add     $Eth1Deposit_data, %rsi
    mov     $184, %edx
    call    lantern_copy
    incq    S9(%rsp)
    jmp     9b
90: movq    $1, PRODUCE_DRAFT_ETH1(%rbp)
    xor     %eax, %eax
    LEAVE 240
97: mov     $LANTERN_INVALID_DEPOSITS, %eax
    LEAVE 240
99: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 240
SPEC_END node_produce_eth1

/* Check the relative end offset against capacity, rejecting unsigned wrap. */
LOCAL_FUNCTION lantern_produce_room
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    mov     8(%rsi), %rsi
    mov     (%rdi), %rdi
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    add     %rsi, %rcx
    jc      1f
    cmp     %rcx, %rdi
    jb      1f
    xor     %eax, %eax
1:  ret
END_FUNCTION lantern_produce_room

/* Three pointers: validator index, drafted attester slashing, result flag.
 * Search both SSZ index lists. Write one exactly when both contain the index. */
LOCAL_FUNCTION lantern_produce_in_slashing
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rdi
    mov     8(%rsi), %r8                    # its length
    add     $16, %rsi
    cmp     $8, %r8
    jb      9f
    mov     (%rsi), %ecx                    # the attestations: [o1, o2), then [o2, end)
    mov     4(%rsi), %r10d
    mov     %r10, %r9
    xor     %r11d, %r11d
1:  cmp     %r9, %rcx
    jae     9f
    mov     (%rsi,%rcx), %eax               # its indices, from its offset
    add     %rcx, %rax
2:  lea     8(%rax), %rcx
    cmp     %r9, %rcx
    ja      9f
    cmp     %rdi, (%rsi,%rax)
    je      3f
    add     $8, %rax
    jmp     2b
3:  test    %r11, %r11                      # in the first: then the second
    jnz     4f
    mov     $1, %r11d
    mov     %r10, %rcx
    mov     %r8, %r9
    jmp     1b
4:  mov     $1, %eax
    jmp     5f
9:  xor     %eax, %eax
5:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_produce_in_slashing

/*
 * (topic rdi, write position rsi) -> rax = 0, or 1 for a short out; rdx = the write position.
 * The SSZ bytes of the draft's records of the topic in their order, back to back. rbx the topic,
 * r12 a record, r13 the records' end, r15 the position.
 */
LOCAL_FUNCTION lantern_produce_records
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %r15
    mov     ProduceDraft_ops(%rbp), %rax
    lea     PRODUCE_DRAFT_OPS(%rbp), %r12
    lea     (%r12,%rax), %r13
1:  cmp     %r13, %r12
    jae     8f
    cmp     %rbx, (%r12)
    jne     5f
    mov     %r15, %rdi
    mov     8(%r12), %rsi
    sub     %r14, %rdi
    mov     %rdi, (L + 0)(%rsp)
    mov     %rsi, (L + 8)(%rsp)
    lea     (L + 0)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     9f
    mov     %r15, %rdi
    lea     16(%r12), %rsi
    mov     8(%r12), %rdx
    add     %rdx, %r15
    call    lantern_copy
5:  mov     8(%r12), %rax
    add     $(16 + 7), %rax
    and     $-8, %rax
    add     %rax, %r12
    jmp     1b
8:  xor     %eax, %eax
    mov     %r15, %rdx
    LEAVE 16
9:  mov     $1, %eax
    mov     %r15, %rdx
    LEAVE 16
END_FUNCTION lantern_produce_records

/*
 * (write position rdi) -> rax = 0, or 1 for a short out; rdx = the write position. The draft's
 * attester slashing records as an SSZ list: their offsets, then their bytes. rbx the next offset,
 * r12 a record, r13 the end, r15 the position; S7 the next offset's place.
 */
LOCAL_FUNCTION lantern_produce_attester_slashings
    ENTER 16
    mov     %rdi, %r15
    mov     ProduceDraft_ops(%rbp), %rax
    lea     PRODUCE_DRAFT_OPS(%rbp), %r12
    lea     (%r12,%rax), %r13
    xor     %ebx, %ebx                      # their count
    mov     %r12, %rcx
1:  cmp     %r13, %rcx
    jae     2f
    cmpq    $GOSSIP_ATTESTER_SLASHING, (%rcx)
    jne     11f
    inc     %rbx
11: mov     8(%rcx), %rax
    add     $(16 + 7), %rax
    and     $-8, %rax
    add     %rax, %rcx
    jmp     1b
2:  shl     $2, %rbx                        # the offsets, the first slashing after them
    mov     %r15, %rdi
    mov     %rbx, %rsi
    sub     %r14, %rdi
    mov     %rdi, (L + 0)(%rsp)
    mov     %rsi, (L + 8)(%rsp)
    lea     (L + 0)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     9f
    mov     %r15, S7(%rsp)
    add     %rbx, %r15
3:  cmp     %r13, %r12
    jae     8f
    cmpq    $GOSSIP_ATTESTER_SLASHING, (%r12)
    jne     4f
    mov     S7(%rsp), %rax
    mov     %ebx, (%rax)
    addq    $4, S7(%rsp)
    add     8(%r12), %rbx
    mov     %r15, %rdi
    mov     8(%r12), %rsi
    sub     %r14, %rdi
    mov     %rdi, (L + 0)(%rsp)
    mov     %rsi, (L + 8)(%rsp)
    lea     (L + 0)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     9f
    mov     %r15, %rdi
    lea     16(%r12), %rsi
    mov     8(%r12), %rdx
    add     %rdx, %r15
    call    lantern_copy
4:  mov     8(%r12), %rax
    add     $(16 + 7), %rax
    and     $-8, %rax
    add     %rax, %r12
    jmp     3b
8:  xor     %eax, %eax
    mov     %r15, %rdx
    LEAVE 16
9:  mov     $1, %eax
    mov     %r15, %rdx
    LEAVE 16
END_FUNCTION lantern_produce_attester_slashings

/*
 * (index rdi, records rsi, their end rdx) -> rax = 1 when a proposer slashing record of
 * [rsi, rdx) has the index as its proposer, or an attester slashing record has it in both
 * attestations; else 0. rbx the index, rbp a record, r12 the end.
 */
LOCAL_FUNCTION lantern_produce_slashed
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
1:  cmp     %r12, %rbp
    jae     8f
    mov     (%rbp), %rax
    cmp     $GOSSIP_PROPOSER_SLASHING, %rax
    jne     2f
    cmp     %rbx, (16 + 8)(%rbp)            # signed_header_1.message.proposer_index
    je      9f
    jmp     3f
2:  cmp     $GOSSIP_ATTESTER_SLASHING, %rax
    jne     3f
    mov     %rbx, L(%rsp)
    lea     L(%rsp), %rdi
    mov     %rbp, %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_produce_in_slashing
    cmpq    $0, (L + 8)(%rsp)
    jnz     9f
3:  mov     8(%rbp), %rax
    add     $(16 + 7), %rax
    and     $-8, %rax
    add     %rax, %rbp
    jmp     1b
8:  xor     %eax, %eax
    LEAVE 16
9:  mov     $1, %eax
    LEAVE 16
END_FUNCTION lantern_produce_slashed

/*
 * (the attester slashing's bytes rdi, their count rsi, records rdx, their end rcx) -> rax = 1
 * when an index is in both attestations (whose indices are sorted, as is_valid_indexed_attestation
 * holds them) and no proposer slashing record of [rdx, rcx) has it as its proposer; else 0. rbx
 * the bytes, rbp a place in the first list, r12 its end, r13 a place in the second, rsi its end,
 * r14 the records, r15 their end.
 */
LOCAL_FUNCTION lantern_produce_takes_slashing
    ENTER 0
    mov     %rdi, %rbx
    mov     %rdx, %r14
    mov     %rcx, %r15
    cmp     $8, %rsi
    jb      8f
    mov     (%rbx), %eax                    # the attestations: [o1, o2), [o2, count)
    mov     4(%rbx), %ecx
    cmp     %rcx, %rax
    ja      8f
    cmp     %rsi, %rcx
    ja      8f
    lea     228(%rax), %rdx
    cmp     %rcx, %rdx
    ja      8f
    lea     228(%rcx), %rdx
    cmp     %rsi, %rdx
    ja      8f
    mov     (%rbx,%rax), %edx               # each one's indices: from its offset to its end
    lea     (%rax,%rdx), %rbp
    mov     %rcx, %r12
    mov     (%rbx,%rcx), %edx
    lea     (%rcx,%rdx), %r13
1:  lea     8(%rbp), %rax
    cmp     %r12, %rax
    ja      8f
    lea     8(%r13), %rax
    cmp     %rsi, %rax
    ja      8f
    mov     (%rbx,%rbp), %rax
    mov     (%rbx,%r13), %rdx
    cmp     %rdx, %rax
    jb      2f
    ja      3f
    mov     %r14, %rcx                      # in both: a proposer slashing's proposer?
4:  cmp     %r15, %rcx
    jae     9f
    cmpq    $GOSSIP_PROPOSER_SLASHING, (%rcx)
    jne     5f
    cmp     %rax, (16 + 8)(%rcx)
    je      6f
5:  mov     8(%rcx), %rdx
    add     $(16 + 7), %rdx
    and     $-8, %rdx
    add     %rdx, %rcx
    jmp     4b
6:  add     $8, %r13
2:  add     $8, %rbp
    jmp     1b
3:  add     $8, %r13
    jmp     1b
8:  xor     %eax, %eax
    LEAVE 0
9:  mov     $1, %eax
    LEAVE 0
END_FUNCTION lantern_produce_takes_slashing

.set PB_COMMITTEE_BITS, (MAX_COMMITTEES_PER_SLOT + 7) / 8
/* An Attestation's fixed bytes: the bits' offset, data, signature, and from electra committee_bits */
.if FORK >= FORK_ELECTRA
.set PB_ATT_COMMITTEE, PB_COMMITTEE_BITS
.else
.set PB_ATT_COMMITTEE, 0
.endif
.set PB_ATT_FIXED, 228 + PB_ATT_COMMITTEE

/* Compare 128 public bytes. Write the equality flag through the third pointer. */
LOCAL_FUNCTION lantern_produce_same_data
    UNWIND_END_PROLOGUE
    xor     %ecx, %ecx
1:  mov     (%rdi,%rcx), %rax
    cmp     (%rsi,%rcx), %rax
    jne     9f
    add     $8, %rcx
    cmp     $128, %rcx
    jb      1b
    mov     $1, %eax
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
9:  xor     %eax, %eax
    mov     %rax, (%rdx)
    ret
END_FUNCTION lantern_produce_same_data

/*
 * (the block's locals rdi, write position rsi) -> rax = 0, 1 for a short out or scratch, or a
 * status of crypto_bls_aggregate; rdx = the write position. The draft's aggregates chosen by
 * data.slot descending, then order, at most the fork's limit; before electra an Attestation of
 * each, from electra one Attestation for each data of the aggregates of every committee
 * (compute_on_chain_aggregate). The list: offsets, then the attestations. rbx the aggregates'
 * count, r12 the aggregates, r13 scratch, r15 the position; S7 the chosen indices (in scratch,
 * after a flag byte for each aggregate), S8 the chosen count, S9 the chosen aggregate, S10 an
 * aggregate. Locals: L the scratch size, L+8 an index, L+16 the bits' cursor, L+24 a committee.
 */
LOCAL_FUNCTION lantern_produce_attestations
    ENTER (32 + 16)
    mov     %rsi, %r15
    mov     ProduceDraft_aggregates(%rbp), %rbx
    lea     PRODUCE_DRAFT_AGGREGATES(%rbp), %r12
    mov     (%r13), %rax                    # the flags and the chosen at the end of scratch
    mov     %rax, L(%rsp)
    lea     (8 * PB_MAX_ATTESTATIONS + 7)(%rbx), %rcx
    and     $-8, %rcx
    lea     1024(%rcx), %rdx
    cmp     %rdx, %rax
    jb      97f
    sub     %rcx, %rax
    mov     %rax, (%r13)
    lea     (%r13,%rax), %rdi
    mov     %rdi, S7(%rsp)
    mov     %rbx, %rsi
    ZERO_SPAN %rdi, %rsi, (L + 32)
    mov     S7(%rsp), %rax                  # the chosen indices after the flags
    add     %rbx, %rax
    add     $7, %rax
    and     $-8, %rax
    mov     %rax, S7(%rsp)
    movq    $0, S8(%rsp)
1:  cmpq    $PB_MAX_ATTESTATIONS, S8(%rsp)  # the next: of the highest slot, then the lowest order
    jae     3f
    mov     $-1, %r8
    xor     %ecx, %ecx
    xor     %r9d, %r9d                      # the best's slot
    mov     (%r13), %rsi
    add     %r13, %rsi                      # the flags
2:  cmp     %rbx, %rcx
    jae     21f
    cmpb    $0, (%rsi,%rcx)
    jne     22f
    imul    $DraftAggregate__mem, %rcx, %rdx
    mov     (%r12,%rdx), %rax               # data.slot
    cmp     $-1, %r8
    je      23f
    cmp     %r9, %rax
    jbe     22f
23: mov     %rcx, %r8
    mov     %rax, %r9
22: inc     %rcx
    jmp     2b
21: cmp     $-1, %r8
    je      3f
    mov     S7(%rsp), %rax
    mov     S8(%rsp), %rcx
    mov     %r8, (%rax,%rcx,8)
    incq    S8(%rsp)
    movb    $1, (%rsi,%r8)                  # chosen: its flag, from electra those of its data too
.if FORK >= FORK_ELECTRA
    imul    $DraftAggregate__mem, %r8, %rdi
    add     %r12, %rdi
    mov     %rdi, (L + 8)(%rsp)
    xor     %ecx, %ecx
24: cmp     %rbx, %rcx
    jae     1b
    imul    $DraftAggregate__mem, %rcx, %rsi
    add     %r12, %rsi
    mov     (L + 8)(%rsp), %rdi
    mov     %rcx, (L + 16)(%rsp)
    lea     (L + 32)(%rsp), %rdx
    call    lantern_produce_same_data
    mov     (L + 32)(%rsp), %rax
    mov     (L + 16)(%rsp), %rcx
    test    %rax, %rax
    jz      25f
    mov     (%r13), %rsi
    add     %r13, %rsi
    movb    $1, (%rsi,%rcx)
25: inc     %rcx
    jmp     24b
.else
    jmp     1b
.endif
3:  mov     S8(%rsp), %rax                  # the offsets: the size of each attestation
    shl     $2, %rax
    mov     %rax, (L + 24)(%rsp)
    mov     %r15, %rdi
    mov     %rax, %rsi
    sub     %r14, %rdi
    mov     %rdi, (L + 32)(%rsp)
    mov     %rsi, (L + 40)(%rsp)
    lea     (L + 32)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    mov     (L + 24)(%rsp), %rax
    mov     %rax, (L + 16)(%rsp)            # the next offset
    movq    $0, (L + 8)(%rsp)
4:  mov     (L + 8)(%rsp), %rcx
    cmp     S8(%rsp), %rcx
    jae     5f
    mov     (L + 16)(%rsp), %rax
    mov     %eax, (%r15,%rcx,4)
    mov     S7(%rsp), %rax
    mov     (%rax,%rcx,8), %rdi
    imul    $DraftAggregate__mem, %rdi, %rsi
    add     %r12, %rsi
.if FORK >= FORK_ELECTRA
    mov     %r12, %rdi
    mov     %rbx, (L + 32)(%rsp)
.else
    mov     %rsi, %rdi
    movq    $1, (L + 32)(%rsp)
.endif
    lea     (L + 32)(%rsp), %rdx
    lea     (L + 40)(%rsp), %rcx
    call    lantern_produce_att_bits
    mov     (L + 40)(%rsp), %rax
    add     $8, %rax                  # the bits: (length + 1 end bit) rounded up to bytes
    shr     $3, %rax
    add     $PB_ATT_FIXED, %rax
    add     %rax, (L + 16)(%rsp)
    incq    (L + 8)(%rsp)
    jmp     4b
5:  add     (L + 24)(%rsp), %r15
    movq    $0, (L + 8)(%rsp)
6:  mov     (L + 8)(%rsp), %rcx             # each attestation
    cmp     S8(%rsp), %rcx
    jae     8f
    mov     S7(%rsp), %rax
    mov     (%rax,%rcx,8), %rdi
    imul    $DraftAggregate__mem, %rdi, %rax
    add     %r12, %rax
    mov     %rax, S9(%rsp)                  # the chosen aggregate
    imul    $DraftAggregate__mem, %rdi, %rsi
    add     %r12, %rsi
.if FORK >= FORK_ELECTRA
    mov     %r12, %rdi
    mov     %rbx, (L + 32)(%rsp)
.else
    mov     %rsi, %rdi
    movq    $1, (L + 32)(%rsp)
.endif
    lea     (L + 32)(%rsp), %rdx
    lea     (L + 40)(%rsp), %rcx
    call    lantern_produce_att_bits
    mov     (L + 40)(%rsp), %rax
    add     $8, %rax
    shr     $3, %rax
    add     $PB_ATT_FIXED, %rax
    mov     %r15, %rdi
    mov     %rax, %rsi
    sub     %r14, %rdi
    mov     %rdi, (L + 32)(%rsp)
    mov     %rsi, (L + 40)(%rsp)
    lea     (L + 32)(%rsp), %rsi
    mov     %r14, %rdi
    call    lantern_produce_room
    test    %rax, %rax
    jnz     98f
    movl    $PB_ATT_FIXED, (%r15)
    lea     4(%r15), %rdi                   # data
    mov     S9(%rsp), %rsi
    mov     $128, %edx
    call    lantern_copy
    lea     132(%r15), %rdi                 # signature: the first's
    mov     S9(%rsp), %rsi
    add     $DraftAggregate_signature, %rsi
    mov     $96, %edx
    call    lantern_copy
    mov     (L + 8)(%rsp), %rcx             # from electra the committee bits; the aggregation bits, zero
    mov     S7(%rsp), %rax
    mov     (%rax,%rcx,8), %rdi
    imul    $DraftAggregate__mem, %rdi, %rsi
    add     %r12, %rsi
.if FORK >= FORK_ELECTRA
    mov     %r12, %rdi
    mov     %rbx, (L + 32)(%rsp)
.else
    mov     %rsi, %rdi
    movq    $1, (L + 32)(%rsp)
.endif
    lea     (L + 32)(%rsp), %rdx
    lea     (L + 40)(%rsp), %rcx
    call    lantern_produce_att_bits
    mov     (L + 40)(%rsp), %rax
    lea     8(%rax), %rsi
    shr     $3, %rsi
    add     $PB_ATT_COMMITTEE, %rsi
    lea     228(%r15), %rdi
    ZERO_SPAN %rdi, %rsi, (L + 32)
    lea     PB_ATT_FIXED(%r15), %rax
    and     $7, %eax                        # include the prefix before the bitlist in the cursor
    shl     $3, %rax
    mov     %rax, (L + 16)(%rsp)
.if FORK >= FORK_ELECTRA
    movq    $0, (L + 24)(%rsp)              # each committee in order: its aggregate of the data
61: cmpq    $MAX_COMMITTEES_PER_SLOT, (L + 24)(%rsp)
    jae     7f
    movq    $0, S10(%rsp)
62: mov     S10(%rsp), %r8
    cmp     %rbx, %r8
    jae     66f
    imul    $DraftAggregate__mem, %r8, %rsi
    add     %r12, %rsi
    mov     (L + 24)(%rsp), %rcx
    cmp     %rcx, DraftAggregate_committee_index(%rsi)
    jne     65f
    mov     S9(%rsp), %rdi
    lea     (L + 32)(%rsp), %rdx
    call    lantern_produce_same_data
    mov     (L + 32)(%rsp), %rax
    test    %rax, %rax
    jz      65f
    mov     S10(%rsp), %r8
    imul    $DraftAggregate__mem, %r8, %rsi
    add     %r12, %rsi
    mov     (L + 24)(%rsp), %rcx            # its committee's bit
    bts     %rcx, 228(%r15)
    cmp     S9(%rsp), %rsi                  # its signature, after the first's
    je      63f
    mov     %rsi, S10(%rsp)
    lea     132(%r15), %rdi
    add     $DraftAggregate_signature, %rsi
    mov     %r13, %rdx
    call    lantern_produce_add_signature
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      97f
    test    %rax, %rax
    jnz     96f
    mov     S10(%rsp), %rsi
63: mov     %rsi, %rdi
    lea     PB_ATT_FIXED(%r15), %rsi
    and     $-8, %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_produce_copy_bits
    jmp     66f
65: incq    S10(%rsp)
    jmp     62b
66: incq    (L + 24)(%rsp)
    jmp     61b
.else
    mov     S9(%rsp), %rdi
    lea     PB_ATT_FIXED(%r15), %rsi
    and     $-8, %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_produce_copy_bits
.endif
7:  mov     (L + 16)(%rsp), %rcx            # the end bit
    lea     PB_ATT_FIXED(%r15), %rdi
    mov     %edi, %eax
    and     $7, %eax
    shl     $3, %rax
    sub     %rax, %rcx
    mov     %rcx, %rax
    shr     $3, %rax
    and     $7, %ecx
    mov     $1, %edx
    shl     %cl, %edx
    or      %dl, (%rdi,%rax)
    mov     %rax, %rcx
    lea     1(%rdi,%rcx), %r15
    incq    (L + 8)(%rsp)
    jmp     6b
8:  mov     L(%rsp), %rax
    mov     %rax, (%r13)
    xor     %eax, %eax
    mov     %r15, %rdx
    LEAVE (32 + 16)
96: mov     L(%rsp), %rcx
    mov     %rcx, (%r13)
    mov     %r15, %rdx
    LEAVE (32 + 16)
97: mov     L(%rsp), %rax
    mov     %rax, (%r13)
98: mov     $1, %eax
    mov     %r15, %rdx
    LEAVE (32 + 16)
END_FUNCTION lantern_produce_attestations

/* Sum aggregation bit lengths for matching AttestationData. Before Electra
 * the caller supplies just the selected aggregate as a one-row table. */
LOCAL_FUNCTION lantern_produce_att_bits
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
    xor     %r8d, %r8d
1:  cmp     (%rdx), %rax
    jae     4f
    xor     %r10d, %r10d
2:  mov     (%rdi,%r10), %r9
    cmp     (%rsi,%r10), %r9
    jne     3f
    add     $8, %r10
    cmp     $128, %r10
    jb      2b
    add     DraftAggregate_length(%rdi), %r8
3:  add     $DraftAggregate__mem, %rdi
    add     $1, %rax
    jmp     1b
4:  mov     %r8, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_produce_att_bits

/* (aggregate, bits, cursor) -> status. OR the declared bits into the
 * aligned buffer, then advance the bit index by the aggregate length. */
LOCAL_FUNCTION lantern_produce_copy_bits
    UNWIND_END_PROLOGUE
    mov     DraftAggregate_length(%rdi), %r8
    mov     (%rdx), %r9
    xor     %r10d, %r10d
1:  cmp     %r8, %r10
    jae     2f
    mov     %r10, %rax
    shr     $3, %rax
    movzbq  DraftAggregate_bits(%rdi,%rax), %rax
    mov     %r10, %rcx
    and     $7, %rcx
    shr     %cl, %rax
    and     $1, %rax
    lea     (%r9,%r10), %rcx
    mov     %rcx, %r11
    shr     $3, %r11
    and     $7, %rcx
    shl     %cl, %rax
    or      %al, (%rsi,%r11)
    add     $1, %r10
    jmp     1b
2:  add     %r8, %r9
    mov     %r9, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_produce_copy_bits

.if FORK >= FORK_DENEB && FORK <= FORK_FULU
/*
 * (the block's locals rdi) -> rax = 0, or 1 for a short out: out r14 holds the block from
 * offset 24; it becomes the BlockContents: the block moved 12 bytes on, the three offsets, the
 * bundle's proofs and blobs (the bundle at locals + 40, its bytes at + 48). Locals: rsp+0 the
 * bundle, +8 the blobs' offset, +16 the proofs' bytes, +24 the blobs' bytes.
 */
LOCAL_FUNCTION lantern_produce_contents
    FRAME 32
    mov     40(%rdi), %rsi                  # the bundle: its offsets of commitments, proofs, blobs
    mov     48(%rdi), %rdx
    cmp     $12, %rdx
    jb      9f
    mov     4(%rsi), %r8d
    mov     8(%rsi), %r9d
    cmp     %r9, %r8
    ja      9f
    cmp     %rdx, %r9
    ja      9f
    mov     %rsi, (%rsp)
    mov     %r9, 8(%rsp)
    mov     %r9, %r10                       # the proofs' bytes, then the blobs'
    sub     %r8, %r10
    mov     %r10, 16(%rsp)
    mov     %rdx, %r11
    sub     %r9, %r11
    mov     %r11, 24(%rsp)
    mov     16(%r14), %rcx                  # the block's
    lea     12(%rcx,%r10), %rax
    add     %r11, %rax
    mov     (%r14), %rdx
    sub     $24, %rdx
    cmp     %rdx, %rax
    ja      9f
    mov     %rax, 16(%r14)
    lea     24(%r14), %rdi                  # the block on by 12, from its end
    mov     %rcx, %rax
1:  test    %rax, %rax
    jz      2f
    dec     %rax
    movzbl  (%rdi,%rax), %edx
    mov     %dl, 12(%rdi,%rax)
    jmp     1b
2:  movl    $12, (%rdi)
    lea     12(%rcx), %rax
    mov     %eax, 4(%rdi)
    add     16(%rsp), %rax
    mov     %eax, 8(%rdi)
    lea     12(%rdi,%rcx), %rdi             # the proofs, then the blobs
    mov     (%rsp), %rsi
    add     %r8, %rsi
    mov     16(%rsp), %rdx
    call    lantern_copy
    mov     16(%r14), %rcx
    lea     24(%r14,%rcx), %rdi
    sub     24(%rsp), %rdi
    mov     (%rsp), %rsi
    add     8(%rsp), %rsi
    mov     24(%rsp), %rdx
    call    lantern_copy
    xor     %eax, %eax
    UNFRAME 32
9:  mov     $1, %eax
    UNFRAME 32
END_FUNCTION lantern_produce_contents
.endif

/* ---------------------------------------------------------------- publishBlockV2 */


/*
 * (body, json, scratch, out, facts): node.md, lantern_node_publish_decode. rbx body, rbp json,
 * r12 scratch, r13 out, r14 the type then the facts, r15 the value's bytes. Locals: L a JsonFault
 * (128), L+128 the facts, L+136 the scratch size.
 */
SPEC_FUNCTION node_publish_decode
    ENTER 144
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, (L + 128)(%rsp)
    mov     (%r12), %rax
    mov     %rax, (L + 136)(%rsp)
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
    test    $2, %rbp                        # a blinded block
    jnz     50f
.endif
.if FORK >= FORK_GLOAS
    test    $4, %rbp                        # an envelope
    jnz     60f
.endif
.if FORK >= FORK_DENEB && FORK <= FORK_FULU
    ADDRESS %r14, lantern_type_SignedBlockContents
.else
    ADDRESS %r14, lantern_type_SignedBeaconBlock
.endif
    movq    $24, 8(%r13)
    movq    $0, 16(%r13)
    test    %rbp, %rbp
    jz      1f
    mov     %r14, %rdi                      # JSON: its SSZ bytes
    mov     %rbx, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    lea     L(%rsp), %r8
    CALL_GLOBAL lantern_json_decode
    mov     (L + 136)(%rsp), %rcx
    mov     %rcx, (%r12)
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      9f
    test    %rax, %rax
    jnz     8f
    jmp     2f
1:  mov     8(%rbx), %rsi                   # SSZ: the bytes as they are
    mov     16(%rbx), %rdx
    lea     24(%rdx), %rax
    cmp     (%r13), %rax
    ja      9f
    mov     %rdx, 16(%r13)
    lea     24(%r13), %rdi
    add     %rbx, %rsi
    call    lantern_copy
2:  mov     %r14, %rdi                      # a value of the type
    mov     %r13, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    mov     (L + 136)(%rsp), %rcx
    mov     %rcx, (%r12)
    cmp     $1, %rax
    je      9f
    test    %rax, %rax
    jnz     8f
    lea     24(%r13), %r15
    mov     (L + 128)(%rsp), %r14
.if FORK >= FORK_DENEB && FORK <= FORK_FULU
    mov     (%r15), %esi                    # SignedBlockContents: the block [o0, o1), kzg_proofs [o1, o2), blobs [o2, n)
    mov     4(%r15), %edi
    mov     8(%r15), %r8d
    mov     (%r15,%rsi), %eax               # the block's message, its body: offsets checked by the decode
    add     %rsi, %rax
    mov     80(%r15,%rax), %ecx
    add     %rcx, %rax                      # the body's place
    mov     PB_COMMITMENTS(%r15,%rax), %ecx # blob_kzg_commitments: [c0, c1) of the body
.if FORK >= FORK_ELECTRA
    mov     PB_REQUESTS(%r15,%rax), %r9d
.else
    mov     %rdi, %r9
    sub     %rax, %r9
.endif
    sub     %rcx, %r9
    mov     %r9, %rax
    xor     %edx, %edx
    mov     $48, %ecx
    div     %rcx
    mov     %rax, %r9                       # the blob count
    mov     %r8, %rax                       # the proofs' count
    sub     %rdi, %rax
    xor     %edx, %edx
    div     %rcx
.if FORK >= FORK_FULU
    imul    $CELLS_PER_EXT_BLOB, %r9, %rcx
    cmp     %rcx, %rax
.else
    cmp     %r9, %rax
.endif
    jne     8f
    mov     16(%r13), %rax                  # the blobs' count
    sub     %r8, %rax
    xor     %edx, %edx
    mov     $PUB_BLOB_BYTES, %ecx
    div     %rcx
    cmp     %r9, %rax
    jne     8f
    mov     %r9, 8(%r14)
    mov     %rdi, %rdx                      # the signed block to the front
    sub     %rsi, %rdx
    mov     %rdx, 16(%r13)
    add     %r15, %rsi
    mov     %r15, %rdi
    call    lantern_copy
.else
    movq    $0, 8(%r14)
.endif
    mov     (%r15), %eax                    # facts: the slot, the blob count, 0
    mov     (%r15,%rax), %rax
    mov     %rax, (%r14)
    movq    $0, 16(%r14)
    xor     %eax, %eax
    LEAVE 144
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
50: and     $1, %ebp                        # blinded: a SignedBlindedBeaconBlock, its root in facts at 24
    ADDRESS %r14, lantern_type_SignedBlindedBeaconBlock
    movq    $24, 8(%r13)
    movq    $0, 16(%r13)
    test    %rbp, %rbp
    jz      51f
    mov     %r14, %rdi                      # JSON: its SSZ bytes
    mov     %rbx, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    lea     L(%rsp), %r8
    CALL_GLOBAL lantern_json_decode
    mov     (L + 136)(%rsp), %rcx
    mov     %rcx, (%r12)
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      9f
    test    %rax, %rax
    jnz     8f
    jmp     52f
51: mov     8(%rbx), %rsi                   # SSZ: the bytes as they are
    mov     16(%rbx), %rdx
    lea     24(%rdx), %rax
    cmp     (%r13), %rax
    ja      9f
    mov     %rdx, 16(%r13)
    lea     24(%r13), %rdi
    add     %rbx, %rsi
    call    lantern_copy
52: mov     %r14, %rdi                      # a value of the type, and the root of its message
    mov     %r13, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      59f
    test    %rax, %rax
    jnz     58f
    PART    %rsi, %rax, %rdx, SignedBlindedBeaconBlock_message
    ADDRESS %rdi, lantern_type_BlindedBeaconBlock
    mov     %r12, %rdx
    mov     (L + 128)(%rsp), %rcx
    add     $24, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    mov     (L + 136)(%rsp), %rcx
    mov     %rcx, (%r12)
    test    %rax, %rax
    jnz     9f
    lea     24(%r13), %r15                  # the message, its body, its header: offsets checked by the decode
    mov     (L + 128)(%rsp), %r14
    mov     (%r15), %eax
    lea     (%r15,%rax), %rsi
    mov     (%rsi), %rax                    # facts: the slot
    mov     %rax, (%r14)
    mov     80(%rsi), %eax
    add     %rax, %rsi
    mov     PB_PAYLOAD(%rsi), %eax          # a header's block_hash of zero: no blinded block of lantern
    lea     472(%rsi,%rax), %rax
    mov     (%rax), %rcx
    or      8(%rax), %rcx
    or      16(%rax), %rcx
    or      24(%rax), %rcx
    jz      8f
.if FORK >= FORK_DENEB
    mov     PB_COMMITMENTS(%rsi), %ecx      # the blob count: blob_kzg_commitments [c0, c1) of the body
    add     %rsi, %rcx
.if FORK >= FORK_ELECTRA
    mov     PB_REQUESTS(%rsi), %eax
    add     %rsi, %rax
.else
    mov     16(%r13), %rax
    add     %r15, %rax
.endif
    sub     %rcx, %rax
    xor     %edx, %edx
    mov     $48, %ecx
    div     %rcx
    mov     %rax, 8(%r14)
.else
    movq    $0, 8(%r14)
.endif
    movq    $0, 16(%r14)
    xor     %eax, %eax
    LEAVE 144
58: mov     (L + 136)(%rsp), %rcx
    mov     %rcx, (%r12)
    jmp     8f
59: mov     (L + 136)(%rsp), %rcx
    mov     %rcx, (%r12)
    jmp     9f
.endif
.if FORK >= FORK_GLOAS
60: ADDRESS %r14, lantern_type_SignedExecutionPayloadEnvelope    # an envelope: alone, or with 8 its Contents
    test    $8, %rbp
    jz      61f
    ADDRESS %r14, lantern_type_SignedExecutionPayloadEnvelopeContents
61: and     $1, %ebp
    movq    $24, 8(%r13)
    movq    $0, 16(%r13)
    test    %rbp, %rbp
    jz      62f
    mov     %r14, %rdi                      # JSON: its SSZ bytes
    mov     %rbx, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    lea     L(%rsp), %r8
    CALL_GLOBAL lantern_json_decode
    mov     (L + 136)(%rsp), %rcx
    mov     %rcx, (%r12)
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      9f
    test    %rax, %rax
    jnz     8f
    jmp     63f
62: mov     8(%rbx), %rsi                   # SSZ: the bytes as they are
    mov     16(%rbx), %rdx
    lea     24(%rdx), %rax
    cmp     (%r13), %rax
    ja      9f
    mov     %rdx, 16(%r13)
    lea     24(%r13), %rdi
    add     %rbx, %rsi
    call    lantern_copy
63: mov     %r14, %rdi                      # a value of the type
    mov     %r13, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    mov     (L + 136)(%rsp), %rcx
    mov     %rcx, (%r12)
    cmp     $1, %rax
    je      9f
    test    %rax, %rax
    jnz     8f
    lea     24(%r13), %r15
    mov     (L + 128)(%rsp), %rbx           # the facts (the body is read no more)
    movq    $0, 8(%rbx)
    ADDRESS %rax, lantern_type_SignedExecutionPayloadEnvelopeContents
    cmp     %rax, %r14
    jne     64f
    mov     (%r15), %esi                    # Contents: the envelope [o0, o1), kzg_proofs [o1, o2), blobs [o2, n)
    mov     4(%r15), %edi
    mov     8(%r15), %r8d
    mov     %r8, %rax                       # the proofs' count: CELLS_PER_EXT_BLOB for each blob
    sub     %rdi, %rax
    xor     %edx, %edx
    mov     $48, %ecx
    div     %rcx
    mov     %rax, %r9
    mov     16(%r13), %rax                  # the blobs' count
    sub     %r8, %rax
    xor     %edx, %edx
    mov     $PUB_BLOB_BYTES, %ecx
    div     %rcx
    mov     %rax, 8(%rbx)
    imul    $CELLS_PER_EXT_BLOB, %rax, %rax
    cmp     %rax, %r9
    jne     8f
    sub     %rsi, %rdi                      # the envelope to the front
    mov     %rdi, 16(%r13)
    mov     %rdi, %rdx
    add     %r15, %rsi
    mov     %r15, %rdi
    call    lantern_copy
64: mov     (NODE_ENVELOPE_SLOT_END - 8)(%r15), %rax   # facts: its payload's slot_number, the blob count, 0, beacon_block_root
    mov     %rax, (%rbx)
    movq    $0, 16(%rbx)
    lea     24(%rbx), %rdi
    lea     (100 + 16)(%r15), %rsi
    COPY32  %rdi, %rsi
    xor     %eax, %eax
    LEAVE 144
.endif
8:  mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE 144
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 144
SPEC_END node_publish_decode

/*
 * (seen, store, gossip, head, proposer, justified, settings, config, block, sidecars, level,
 * scratch): node.md, lantern_node_publish_check. rbx its inputs, in a table of its own: a
 * NodeGossip at L+128,
 * rbp block, r12 sidecars, r13 level, r14 scratch, r15 a sidecar. Locals: L a Result, L+8 a root
 * (32), L+40 the sidecars' end, L+48 execution_valid 1, L+56 the scratch size, L+64 the counts
 * of seen's parts (48).
 */
SPEC_FUNCTION node_publish_check
    ENTER (208 + 64)
    lea     (L + 128)(%rsp), %rbx           # its inputs, in a table of its own
    mov     %rdi, NodeGossip_seen(%rbx)
    mov     %rsi, NodeGossip_store(%rbx)
    mov     (%rdx), %rax                    # the values: time_ms, topic, subnet
    mov     %rax, NodeGossip_time_ms(%rbx)
    mov     8(%rdx), %rax
    mov     %rax, NodeGossip_topic(%rbx)
    mov     16(%rdx), %rax
    mov     %rax, NodeGossip_subnet(%rbx)
    mov     %rcx, NodeGossip_head(%rbx)
    mov     %r8, NodeGossip_proposer(%rbx)
    mov     %r9, NodeGossip_justified(%rbx)
    mov     (272 + 96)(%rsp), %rax          # the seventh and eighth arguments: settings, config
    mov     %rax, NodeGossip_settings(%rbx)
    mov     (272 + 96 + 8)(%rsp), %rax
    mov     %rax, NodeGossip_config(%rbx)
    mov     (272 + 96 + 16)(%rsp), %rbp     # block, sidecars, level, scratch
    mov     (272 + 96 + 24)(%rsp), %r12
    mov     (272 + 96 + 32)(%rsp), %r13
    mov     (272 + 96 + 40)(%rsp), %r14
    mov     (%r14), %rax
    mov     %rax, (L + 56)(%rsp)
    mov     NodeGossip_seen(%rbx), %rcx     # the counts of seen's parts, for a check that fails
    mov     (Seen_keys + 8)(%rcx), %rax
    mov     %rax, (L + 64)(%rsp)
    mov     (Seen_bits + 8)(%rcx), %rax
    mov     %rax, (L + 72)(%rsp)
    mov     (Seen_blocks + 8)(%rcx), %rax
    mov     %rax, (L + 80)(%rsp)
    mov     (Seen_headers + 8)(%rcx), %rax
    mov     %rax, (L + 88)(%rsp)
    mov     Seen_header_bytes(%rcx), %rax
    mov     %rax, (L + 96)(%rsp)
    mov     (Seen_roots + 8)(%rcx), %rax
    mov     %rax, (L + 104)(%rsp)
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
    bt      $8, %r13                        # a blinded block
    jc      60f
.endif
.if FORK >= FORK_GLOAS
    bt      $9, %r13                        # an envelope
    jc      70f
.endif
    movq    $GOSSIP_BEACON_BLOCK, NodeGossip_topic(%rbx)    # the beacon_block topic's checks
    movq    $0, NodeGossip_subnet(%rbx)
    mov     %rbp, %rdi
    mov     %r14, %rsi
    call    lantern_publish_gossip
    test    %rax, %rax
    jnz     99f
.if FORK >= FORK_DENEB && FORK <= FORK_FULU
    test    %r12, %r12                      # each sidecar's, on its subnet
    jz      5f
    mov     8(%r12), %r15
    add     %r12, %r15
    mov     16(%r12), %rax
    add     %r15, %rax
    mov     %rax, (L + 40)(%rsp)
1:  cmp     (L + 40)(%rsp), %r15
    jae     5f
    mov     8(%r15), %rax
    mov     (%r15,%rax), %rax               # its index, at byte 0 of its bytes
    mov     NodeGossip_config(%rbx), %rcx
.if FORK >= FORK_FULU
    mov     $GOSSIP_DATA_COLUMN_SIDECAR, %esi
    mov     CONFIG_DATA_COLUMN_SIDECAR_SUBNET_COUNT(%rcx), %rcx
.elseif FORK >= FORK_ELECTRA
    mov     $GOSSIP_BLOB_SIDECAR, %esi
    mov     CONFIG_BLOB_SIDECAR_SUBNET_COUNT_ELECTRA(%rcx), %rcx
.else
    mov     $GOSSIP_BLOB_SIDECAR, %esi
    mov     CONFIG_BLOB_SIDECAR_SUBNET_COUNT(%rcx), %rcx
.endif
    test    %rcx, %rcx
    jz      8f
    xor     %edx, %edx
    div     %rcx
    mov     %rsi, NodeGossip_topic(%rbx)
    mov     %rdx, NodeGossip_subnet(%rbx)
    mov     %r15, %rdi
    mov     %r14, %rsi
    call    lantern_publish_gossip
    test    %rax, %rax
    jnz     99f
    add     (%r15), %r15
    jmp     1b
5:
.endif
    cmp     $2, %r13                        # consensus: process_block on the parent's post-state at the slot
    jb      7f
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
    mov     %rbp, %rsi
    mov     %r14, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      6f
    ja      8f
    mov     SignedBeaconBlock_message(%rdx), %rbp
    add     %rdx, %rbp                      # the block, decoded
    movq    $1, (L + 48)(%rsp)
    mov     NodeGossip_proposer(%rbx), %rdi
    mov     %rbp, %rsi
    lea     (L + 48)(%rsp), %rdx
    mov     NodeGossip_config(%rbx), %rcx
    mov     %r14, %r8
    lea     L(%rsp), %r9
    call    lantern_process_block
    test    %rax, %rax
    jnz     4f
    mov     L(%rsp), %rax
    test    %rax, %rax
    jnz     4f
    mov     NodeGossip_proposer(%rbx), %rdi
    mov     NodeGossip_config(%rbx), %rsi
    mov     CONFIG_STATE_CACHE(%rsi), %rsi
    mov     %r14, %rdx
    lea     (L + 8)(%rsp), %rcx
    call    lantern_state_root
    test    %rax, %rax
    jnz     4f
    lea     BeaconBlock_state_root(%rbp), %rdi
    lea     (L + 8)(%rsp), %rsi
    NE32    %rdi, %rsi, 3f
    jmp     7f
3:  mov     $LANTERN_INVALID_STATE_ROOT, %eax
4:  mov     (L + 56)(%rsp), %rcx
    mov     %rcx, (%r14)
    jmp     99f
7:  mov     (L + 56)(%rsp), %rcx
    mov     %rcx, (%r14)
    xor     %eax, %eax
    LEAVE (208 + 64)
6:  mov     (L + 56)(%rsp), %rcx
    mov     %rcx, (%r14)
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     99f
8:  mov     (L + 56)(%rsp), %rcx
    mov     %rcx, (%r14)
    mov     $LANTERN_INVALID_ENCODING, %eax
99: mov     %rax, %r15                      # a check that fails, or no room: seen as it was
    mov     NodeGossip_seen(%rbx), %rdi
    lea     (L + 64)(%rsp), %rsi
    CALL_GLOBAL lantern_seen_restore
    mov     %r15, %rax
    LEAVE (208 + 64)
.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
60: and     $255, %r13                      # blinded: the checks of beacon_block on it, then its transition; seen as it was
    movq    $GOSSIP_BLINDED_BLOCK, NodeGossip_topic(%rbx)
    movq    $0, NodeGossip_subnet(%rbx)
    mov     %rbp, %rdi
    mov     %r14, %rsi
    call    lantern_publish_gossip
    test    %rax, %rax
    jnz     99b
    cmp     $2, %r13
    jb      99b
    mov     NodeGossip_proposer(%rbx), %rdi
    mov     NodeGossip_config(%rbx), %rsi
    mov     %rbp, %rdx
    mov     %r14, %rcx
    call    lantern_publish_blinded_transition
    jmp     99b
.endif
.if FORK >= FORK_GLOAS
70: and     $255, %r13                      # an envelope: the execution_payload topic's checks on its block's post-state
    mov     NodeGossip_proposer(%rbx), %rax
    mov     %rax, NodeGossip_justified(%rbx)
    movq    $GOSSIP_EXECUTION_PAYLOAD, NodeGossip_topic(%rbx)
    movq    $0, NodeGossip_subnet(%rbx)
    mov     %rbp, %rdi
    mov     %r14, %rsi
    call    lantern_publish_gossip
    test    %rax, %rax
    jnz     99b
    test    %r12, %r12                      # no sidecars: the block's bid has no commitments
    jnz     71f
    mov     NodeGossip_proposer(%rbx), %rcx
    PART    %rdx, %rax, %rcx, BeaconState_latest_execution_payload_bid
    mov     $LANTERN_INVALID_DATA_UNAVAILABLE, %eax
    cmpq    $0, (ExecutionPayloadBid_blob_kzg_commitments + 8)(%rdx)
    jne     99b
    jmp     73f
71: mov     8(%r12), %r15                   # each sidecar's checks, on its subnet
    add     %r12, %r15
    mov     16(%r12), %rax
    add     %r15, %rax
    mov     %rax, (L + 40)(%rsp)
72: cmp     (L + 40)(%rsp), %r15
    jae     73f
    mov     8(%r15), %rax
    mov     (%r15,%rax), %rax               # its index, at byte 0 of its bytes
    mov     NodeGossip_config(%rbx), %rcx
    mov     CONFIG_DATA_COLUMN_SIDECAR_SUBNET_COUNT(%rcx), %rcx
    test    %rcx, %rcx
    jz      8b
    xor     %edx, %edx
    div     %rcx
    movq    $GOSSIP_DATA_COLUMN_SIDECAR, NodeGossip_topic(%rbx)
    mov     %rdx, NodeGossip_subnet(%rbx)
    mov     %r15, %rdi
    mov     %r14, %rsi
    call    lantern_publish_gossip
    test    %rax, %rax
    jnz     99b
    add     (%r15), %r15
    jmp     72b
73: cmp     $3, %r13                        # consensus_and_equivocation: no other node of the block's slot and proposer
    jb      7b
    mov     NodeGossip_store(%rbx), %rdi
    mov     8(%rbp), %rsi
    lea     (100 + 16)(%rbp,%rsi), %rsi     # the envelope's beacon_block_root
    FIND_STORE_NODE (L + 208)
    cmp     $-1, %rax
    je      7b
    mov     NodeGossip_store(%rbx), %rcx
    PART    %rsi, %rdi, %rcx, Store_blocks
    imul    $BlockNode__mem, %rax, %rdx
    mov     BlockNode_slot(%rsi,%rdx), %r8
    mov     BlockNode_proposer_index(%rsi,%rdx), %r9
74: test    %rdi, %rdi
    jz      7b
    dec     %rdi
    cmp     %rax, %rdi
    je      74b
    imul    $BlockNode__mem, %rdi, %rdx
    cmp     BlockNode_slot(%rsi,%rdx), %r8
    jne     74b
    cmp     BlockNode_proposer_index(%rsi,%rdx), %r9
    jne     74b
    mov     $LANTERN_EQUIVOCATION, %eax
    jmp     99b
.endif
SPEC_END node_publish_check

.if FORK >= FORK_BELLATRIX && FORK <= FORK_FULU
/*
 * (blinded ByteList rdi, state rsi, scratch rdx) -> rax status, rdx: the SignedBeaconBlock of
 * the blinded block with the stand-in payload of its header (node.md, lantern_node_publish_check),
 * as a ByteList at the end of scratch, whose size drops below it and its expected withdrawals (the
 * caller restores it). rbx the blinded bytes, rbp their count, r12 scratch, r13 the state, r14
 * the header, r15 its count; S7 the body, S8 the full ByteList, S9 the expected withdrawals, S10
 * the payload's place in the full block. Locals: L the extra_data's bytes, L+8 the stand-in's
 * bytes, L+16 the header's offset in the blinded block.
 */
LOCAL_FUNCTION lantern_publish_unblind
    ENTER 32
    mov     8(%rdi), %rax
    lea     (%rdi,%rax), %rbx
    mov     16(%rdi), %rbp
    mov     %rsi, %r13
    mov     %rdx, %r12
    mov     (%rbx), %eax                    # the message, its body, the header: to the next field, else to the end
    add     %rbx, %rax
    mov     80(%rax), %ecx
    add     %rcx, %rax
    mov     %rax, S7(%rsp)
    mov     PB_PAYLOAD(%rax), %ecx
    lea     (%rax,%rcx), %r14
.if FORK >= FORK_CAPELLA
    mov     PB_BLS(%rax), %ecx
    add     %rax, %rcx
.else
    lea     (%rbx,%rbp), %rcx
.endif
    mov     %rcx, %r15
    sub     %r14, %r15
    mov     %r14, %rax
    sub     %rbx, %rax
    mov     %rax, (L + 16)(%rsp)
    mov     EPH_EXTRA_DATA(%r14), %eax      # extra_data: from its offset to the header's end
    cmp     %r15, %rax
    ja      97f
    mov     %r15, %rcx
    sub     %rax, %rcx
    cmp     $MAX_EXTRA_DATA_BYTES, %rcx
    ja      97f
    mov     %rcx, L(%rsp)
    mov     (%r12), %rax
.if FORK >= FORK_CAPELLA
    MOVQ    %rcx, SWEEP_BYTES + EXPECTED_SCRATCH
    cmp     %rcx, %rax
    jb      98f
    sub     $SWEEP_BYTES, %rax              # the expected withdrawals at the end of scratch
    mov     %rax, (%r12)
    lea     (%r12,%rax), %rdx
    mov     %rdx, S9(%rsp)
    mov     %r13, %rdi
    mov     %r12, %rsi
    call    lantern_get_expected_withdrawals
    test    %rax, %rax
    jnz     99f
    mov     S9(%rsp), %rax
    mov     (16 + LIST_COUNT)(%rax), %rax
    imul    $44, %rax, %rax
.else
    xor     %eax, %eax
.endif
    add     L(%rsp), %rax                   # the stand-in's bytes: the fixed part, extra_data, the withdrawals
    add     $EPP_FIXED, %rax
    mov     %rax, (L + 8)(%rsp)
    mov     %rbp, %rcx                      # the full block's: those of the blinded one, the stand-in for the header
    sub     %r15, %rcx
    add     %rax, %rcx
    lea     (24 + 7)(%rcx), %rdx
    and     $-8, %rdx
    mov     (%r12), %rax
    cmp     %rdx, %rax
    jb      98f
    sub     %rdx, %rax
    mov     %rax, (%r12)
    add     %r12, %rax
    mov     %rax, S8(%rsp)
    mov     %rdx, (%rax)
    movq    $24, 8(%rax)
    mov     %rcx, 16(%rax)
    lea     24(%rax), %rdi                  # the bytes before the header
    mov     %rbx, %rsi
    mov     (L + 16)(%rsp), %rdx
    call    lantern_copy
    mov     S8(%rsp), %rax
    lea     24(%rax), %rax
    add     (L + 16)(%rsp), %rax
    mov     %rax, S10(%rsp)
    mov     %rax, %rdi                      # the stand-in: parent_hash to timestamp, base_fee_per_gas and block_hash
    mov     %r14, %rsi
    mov     $EPH_EXTRA_DATA, %edx
    call    lantern_copy
    mov     S10(%rsp), %rdi
    add     $(EPH_EXTRA_DATA + 4), %rdi
    lea     (EPH_EXTRA_DATA + 4)(%r14), %rsi
    mov     $(EPH_TRANSACTIONS_ROOT - EPH_EXTRA_DATA - 4), %edx
    call    lantern_copy
    mov     S10(%rsp), %rdi                 # the offsets: extra_data, transactions, from capella withdrawals
    movl    $EPP_FIXED, EPH_EXTRA_DATA(%rdi)
    mov     L(%rsp), %rax
    add     $EPP_FIXED, %eax
    mov     %eax, EPH_TRANSACTIONS_ROOT(%rdi)
.if FORK >= FORK_CAPELLA
    mov     %eax, (EPH_TRANSACTIONS_ROOT + 4)(%rdi)
.endif
.if FORK >= FORK_DENEB
    movdqu  EPH_BLOB_GAS_USED(%r14), %xmm0  # blob_gas_used and excess_blob_gas
    movdqu  %xmm0, (EPH_TRANSACTIONS_ROOT + 8)(%rdi)
.endif
    add     $EPP_FIXED, %rdi                # extra_data
    mov     EPH_EXTRA_DATA(%r14), %esi
    add     %r14, %rsi
    mov     L(%rsp), %rdx
    call    lantern_copy
.if FORK >= FORK_CAPELLA
    mov     S10(%rsp), %rdi                 # the withdrawals in SSZ: index, validator_index, address, amount
    add     $EPP_FIXED, %rdi
    add     L(%rsp), %rdi
    mov     S9(%rsp), %rsi
    mov     (16 + LIST_COUNT)(%rsi), %r8
    add     $(16 + LIST_FIXED), %rsi
1:  test    %r8, %r8
    jz      2f
    mov     (%rsi), %rax
    mov     %rax, (%rdi)
    mov     8(%rsi), %rax
    mov     %rax, 8(%rdi)
    mov     Withdrawal_address(%rsi), %rax
    mov     %rax, 16(%rdi)
    mov     (Withdrawal_address + 8)(%rsi), %rax
    mov     %rax, 24(%rdi)
    mov     (Withdrawal_address + 16)(%rsi), %eax
    mov     %eax, 32(%rdi)
    mov     Withdrawal_amount(%rsi), %rax
    mov     %rax, 36(%rdi)
    add     $44, %rdi
    add     $Withdrawal__mem, %rsi
    dec     %r8
    jmp     1b
2:
.endif
    mov     S10(%rsp), %rdi                 # then the bytes after the header
    add     (L + 8)(%rsp), %rdi
    lea     (%r14,%r15), %rsi
    lea     (%rbx,%rbp), %rdx
    sub     %rsi, %rdx
    call    lantern_copy
    mov     (L + 8)(%rsp), %rcx             # the body's offsets after the payload grow by the difference
    sub     %r15, %rcx
    mov     S7(%rsp), %rax
    sub     %rbx, %rax
    mov     S8(%rsp), %rdx
    lea     24(%rdx,%rax), %rdx
.if FORK >= FORK_CAPELLA
    add     %ecx, PB_BLS(%rdx)
.endif
.if FORK >= FORK_DENEB
    add     %ecx, PB_COMMITMENTS(%rdx)
.endif
.if FORK >= FORK_ELECTRA
    add     %ecx, PB_REQUESTS(%rdx)
.endif
    xor     %eax, %eax
    mov     S8(%rsp), %rdx
99: LEAVE 32
97: mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE 32
98: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 32
END_FUNCTION lantern_publish_unblind

/*
 * (state rdi, config rsi, block rdx, scratch rcx) -> rax: the blinded transition of the blinded
 * block rdx on the proposer state rdi (node.md, lantern_node_publish_check): its body's root and
 * header's transactions_root, then process_block of the block with the stand-in payload, those
 * roots in the state, and its state root against the block's: LANTERN_OK, its result, or
 * LANTERN_INVALID_STATE_ROOT. Scratch as it was. rbx config, rbp block, r12 scratch, r13 the
 * state, r15 the scratch size. Locals: L the body's root, L+32 the transactions_root, L+64
 * execution_valid 1, L+72 a Result, L+80 the state root.
 */
LOCAL_FUNCTION lantern_publish_blinded_transition
    ENTER 112
    mov     %rdi, %r13
    mov     %rsi, %rbx
    mov     %rdx, %rbp
    mov     %rcx, %r12
    mov     (%r12), %r15
    ADDRESS %rdi, lantern_type_SignedBlindedBeaconBlock # the root of its body
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      98f
    test    %rax, %rax
    jnz     97f
    PART    %rax, %rcx, %rdx, SignedBlindedBeaconBlock_message
    PART    %rsi, %rcx, %rax, BlindedBeaconBlock_body
    ADDRESS %rdi, lantern_type_BlindedBeaconBlockBody
    mov     %r12, %rdx
    lea     L(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    mov     %r15, (%r12)
    test    %rax, %rax
    jnz     98f
    mov     8(%rbp), %rax                   # its header's transactions_root, in its bytes
    add     %rbp, %rax
    mov     (%rax), %ecx
    add     %rcx, %rax
    mov     80(%rax), %ecx
    add     %rcx, %rax
    mov     PB_PAYLOAD(%rax), %ecx
    add     %rcx, %rax
    lea     EPH_TRANSACTIONS_ROOT(%rax), %rsi
    lea     (L + 32)(%rsp), %rdi
    COPY32  %rdi, %rsi
    mov     %rbp, %rdi                      # the full block of the stand-in, decoded
    mov     %r13, %rsi
    mov     %r12, %rdx
    call    lantern_publish_unblind
    test    %rax, %rax
    jnz     96f
    ADDRESS %rdi, lantern_type_SignedBeaconBlock
    mov     %rdx, %rsi
    mov     %r12, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      98f
    test    %rax, %rax
    jnz     97f
    mov     SignedBeaconBlock_message(%rdx), %rsi
    add     %rdx, %rsi
    movq    $1, (L + 64)(%rsp)
    mov     %r13, %rdi
    lea     (L + 64)(%rsp), %rdx
    mov     %rbx, %rcx
    mov     %r12, %r8
    lea     (L + 72)(%rsp), %r9
    call    lantern_process_block
    mov     %r15, (%r12)
    test    %rax, %rax
    jnz     99f
    mov     (L + 72)(%rsp), %rax
    test    %rax, %rax
    jnz     99f
    lea     (BeaconState_latest_block_header + BeaconBlockHeader_body_root)(%r13), %rdi # the roots of the blinded block
    lea     L(%rsp), %rsi
    COPY32  %rdi, %rsi
    mov     BeaconState_latest_execution_payload_header(%r13), %rax
    lea     ExecutionPayloadHeader_transactions_root(%r13,%rax), %rdi
    lea     (L + 32)(%rsp), %rsi
    COPY32  %rdi, %rsi
    mov     %r13, %rdi
    xor     %esi, %esi
    mov     %r12, %rdx
    lea     (L + 80)(%rsp), %rcx
    call    lantern_state_root
    test    %rax, %rax
    jnz     99f
    mov     8(%rbp), %rax                   # against the block's state_root, at byte 48 of its message
    add     %rbp, %rax
    mov     (%rax), %ecx
    lea     48(%rax,%rcx), %rdi
    lea     (L + 80)(%rsp), %rsi
    NE32    %rdi, %rsi, 95f
    xor     %eax, %eax
99: LEAVE 112
95: mov     $LANTERN_INVALID_STATE_ROOT, %eax
    LEAVE 112
96: mov     %r15, (%r12)
    LEAVE 112
97: mov     %r15, (%r12)
    mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE 112
98: mov     %r15, (%r12)
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 112
END_FUNCTION lantern_publish_blinded_transition
.endif

/*
 * (data rdi, scratch rsi) -> rax: lantern_node_gossip of the data with the inputs of the table rbx
 * of lantern_node_publish_check, its result, root and index (then the bid's NODE_BID_BYTES) on
 * this frame: LANTERN_OK when the result holds, else its status or its result. Locals: a Result,
 * a root (32), an index, then the bid's NODE_BID_BYTES.
 */
LOCAL_FUNCTION lantern_publish_gossip
    FRAME 128
    mov     %rsp, %rax                      # result, root, index on this frame
    sub     $64, %rsp                       # the seventh to thirteenth arguments
    mov     %rdi, 16(%rsp)
    mov     %rsi, 24(%rsp)
    mov     %rax, 32(%rsp)
    lea     8(%rax), %rcx
    mov     %rcx, 40(%rsp)
    lea     40(%rax), %rcx
    mov     %rcx, 48(%rsp)
    mov     NodeGossip_settings(%rbx), %rdx
    mov     %rdx, (%rsp)
    mov     NodeGossip_config(%rbx), %rdx
    mov     %rdx, 8(%rsp)
    mov     NodeGossip_seen(%rbx), %rdi
    mov     NodeGossip_store(%rbx), %rsi
    lea     NodeGossip_time_ms(%rbx), %rdx
    mov     NodeGossip_head(%rbx), %rcx
    mov     NodeGossip_proposer(%rbx), %r8
    mov     NodeGossip_justified(%rbx), %r9
    call    lantern_node_gossip
    add     $64, %rsp
    test    %rax, %rax
    jnz     9f
    mov     (%rsp), %rax
9:  UNFRAME 128
END_FUNCTION lantern_publish_gossip

.if FORK >= FORK_DENEB && FORK <= FORK_FULU
/*
 * (body, json, scratch, out): node.md, lantern_node_publish_sidecars. rbx scratch, rbp out, r12 the
 * SignedBlockContents value, r13 its block's body, r14 the blob count, r15 a counter. Locals: L the
 * signed header (208), L+208 a GeneralizedIndex, L+216 a JsonFault (128), then a Branch of the
 * commitments' list (24 + 128), L+368 the KzgScratch, L+376 the cells, L+384 the stride, L+392 the
 * scratch size, L+400 a sidecar or a column.
 */
SPEC_FUNCTION node_publish_sidecars
    ENTER 416
    mov     %rdx, %rbx
    mov     %rcx, %rbp
    mov     (%rbx), %rax
    mov     %rax, (L + 392)(%rsp)
    mov     16(%rdi), %rcx                  # the SSZ bytes at the end of scratch: 24 + the body's length
    add     $(24 + 7), %rcx
    and     $-8, %rcx
    lea     64(%rcx), %rdx
    cmp     %rax, %rdx
    jae     8f
    sub     %rcx, %rax
    mov     %rax, (%rbx)
    lea     (%rbx,%rax), %r12
    mov     %rcx, (%r12)
    movq    $24, 8(%r12)
    movq    $0, 16(%r12)
    test    %rsi, %rsi
    jz      1f
    mov     %rdi, %rsi                      # JSON: its SSZ bytes
    ADDRESS %rdi, lantern_type_SignedBlockContents
    mov     %rbx, %rdx
    mov     %r12, %rcx
    lea     (L + 216)(%rsp), %r8
    CALL_GLOBAL lantern_json_decode
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     9f
    jmp     2f
1:  mov     8(%rdi), %rsi                   # SSZ: the bytes as they are
    mov     16(%rdi), %rdx
    mov     %rdx, 16(%r12)
    add     %rdi, %rsi
    lea     24(%r12), %rdi
    call    lantern_copy
2:  ADDRESS %rdi, lantern_type_SignedBlockContents   # its value
    mov     %r12, %rsi
    mov     %rbx, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rdx, %r12
    PART    %rsi, %rax, %r12, SignedBlockContents_signed_block   # compute_signed_block_header
    PART    %rdi, %rax, %rsi, SignedBeaconBlock_message
    mov     BeaconBlock_slot(%rdi), %rax
    mov     %rax, L(%rsp)
    mov     BeaconBlock_proposer_index(%rdi), %rax
    mov     %rax, (L + 8)(%rsp)
    PART    %r13, %rax, %rdi, BeaconBlock_body
    lea     BeaconBlock_parent_root(%rdi), %rax
    lea     (L + 16)(%rsp), %rcx
    COPY32  %rcx, %rax
    lea     BeaconBlock_state_root(%rdi), %rax
    lea     (L + 48)(%rsp), %rcx
    COPY32  %rcx, %rax
    lea     (L + 112)(%rsp), %rdi
    add     $SignedBeaconBlock_signature, %rsi
    mov     $96, %edx
    call    lantern_copy
    ADDRESS %rdi, lantern_type_BeaconBlockBody
    mov     %r13, %rsi
    mov     %rbx, %rdx
    lea     (L + 80)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     8f
    mov     (BeaconBlockBody_blob_kzg_commitments + 8)(%r13), %r14   # the blob count
.if FORK >= FORK_FULU
    movq    $0, 16(%rbp)                    # get_data_column_sidecars: none without commitments
    test    %r14, %r14
    jz      10f
    imul    $(PUB_CELL_BYTES + 96), %r14, %rax  # the stride: a ByteList of a column sidecar of the count
    add     $(PUB_COLUMN_FIXED + 24 + 7), %rax
    and     $-8, %rax
    mov     %rax, (L + 384)(%rsp)
    imul    $NUMBER_OF_COLUMNS, %rax, %rcx
    add     $24, %rcx
    cmp     (%rbp), %rcx
    ja      8f
    movq    $PUB_COMMITMENTS_GINDEX, (L + 208)(%rsp)    # the commitments' branch, the same for each column
    movq    $(24 + 32 * KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH), (L + 216)(%rsp)
    ADDRESS %rdi, lantern_type_BeaconBlockBody
    mov     %r13, %rsi
    lea     (L + 208)(%rsp), %rdx
    mov     %rbx, %rcx
    lea     (L + 216)(%rsp), %r8
    CALL_GLOBAL ssz_build_proof
    cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     9f
    xor     %r15d, %r15d                    # each column: its fixed part, the commitments and its proofs
3:  cmp     $NUMBER_OF_COLUMNS, %r15
    jae     4f
    mov     (L + 384)(%rsp), %rcx
    imul    %r15, %rcx
    lea     24(%rbp,%rcx), %rcx
    mov     %rcx, (L + 400)(%rsp)
    mov     (L + 384)(%rsp), %rax
    mov     %rax, (%rcx)
    movq    $24, 8(%rcx)
    imul    $(PUB_CELL_BYTES + 96), %r14, %rax
    add     $PUB_COLUMN_FIXED, %rax
    mov     %rax, 16(%rcx)
    mov     %r15, 24(%rcx)                  # index
    mov     $PUB_COLUMN_FIXED, %eax         # the offsets of column, kzg_commitments, kzg_proofs
    mov     %eax, 32(%rcx)
    imul    $PUB_CELL_BYTES, %r14, %rdx
    add     %rdx, %rax
    mov     %eax, 36(%rcx)
    imul    $48, %r14, %rdx
    add     %rdx, %rax
    mov     %eax, 40(%rcx)
    lea     44(%rcx), %rdi                  # signed_block_header
    lea     L(%rsp), %rsi
    mov     $PUB_HEADER_BYTES, %edx
    call    lantern_copy
    mov     (L + 400)(%rsp), %rcx
    lea     (44 + PUB_HEADER_BYTES)(%rcx), %rdi     # kzg_commitments_inclusion_proof
    lea     (L + 216 + 24)(%rsp), %rsi
    mov     $(32 * KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH), %edx
    call    lantern_copy
    mov     (L + 400)(%rsp), %rcx           # kzg_commitments: the body's
    mov     36(%rcx), %edi
    lea     24(%rcx,%rdi), %rdi
    PART    %rsi, %rax, %r13, BeaconBlockBody_blob_kzg_commitments
    imul    $48, %r14, %rdx
    call    lantern_copy
    xor     %r8d, %r8d                      # kzg_proofs: proof c of each blob
31: cmp     %r14, %r8
    jae     32f
    mov     (L + 400)(%rsp), %rcx
    mov     40(%rcx), %edi
    lea     24(%rcx,%rdi), %rdi
    imul    $48, %r8, %rax
    add     %rax, %rdi
    PART    %rsi, %rax, %r12, SignedBlockContents_kzg_proofs
    imul    $CELLS_PER_EXT_BLOB, %r8, %rax
    add     %r15, %rax
    imul    $48, %rax, %rax
    add     %rax, %rsi
    movdqu  (%rsi), %xmm0
    movdqu  16(%rsi), %xmm1
    movdqu  32(%rsi), %xmm2
    movdqu  %xmm0, (%rdi)
    movdqu  %xmm1, 16(%rdi)
    movdqu  %xmm2, 32(%rdi)
    inc     %r8
    jmp     31b
32: inc     %r15
    jmp     3b
4:  mov     (%rbx), %rax                    # the cells of each blob: a KzgScratch and the cells at the end of scratch
    mov     $(CRYPTO_KZG_SCRATCH + CELLS_PER_EXT_BLOB * PUB_CELL_BYTES + 64), %ecx
    cmp     %rcx, %rax
    jb      8f
    sub     %rcx, %rax
    mov     %rax, (%rbx)
    lea     63(%rbx,%rax), %rax
    and     $-64, %rax
    movq    $CRYPTO_KZG_SCRATCH, (%rax)
    mov     %rax, (L + 368)(%rsp)
    add     $CRYPTO_KZG_SCRATCH, %rax
    mov     %rax, (L + 376)(%rsp)
    xor     %r15d, %r15d                    # blob b: its cells, then cell c to column c's place b
5:  cmp     %r14, %r15
    jae     7f
    PART    %rdi, %rax, %r12, SignedBlockContents_blobs
    imul    $PUB_BLOB_BYTES, %r15, %rax
    add     %rax, %rdi
    mov     (L + 368)(%rsp), %rsi
    mov     (L + 376)(%rsp), %rdx
    CALL_GLOBAL crypto_kzg_compute_cells
    cmp     $CRYPTO_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     9f
    movq    $0, (L + 400)(%rsp)
6:  mov     (L + 400)(%rsp), %rax
    cmp     $NUMBER_OF_COLUMNS, %rax
    jae     61f
    imul    (L + 384)(%rsp), %rax
    lea     (24 + 24 + PUB_COLUMN_FIXED)(%rbp,%rax), %rdi
    imul    $PUB_CELL_BYTES, %r15, %rax
    add     %rax, %rdi
    mov     (L + 400)(%rsp), %rax
    imul    $PUB_CELL_BYTES, %rax, %rax
    mov     (L + 376)(%rsp), %rsi
    add     %rax, %rsi
    mov     $PUB_CELL_BYTES, %edx
    call    lantern_copy
    incq    (L + 400)(%rsp)
    jmp     6b
61: inc     %r15
    jmp     5b
7:  imul    $NUMBER_OF_COLUMNS, (L + 384)(%rsp), %rax
    mov     %rax, 16(%rbp)
.else
    imul    $(PUB_BLOB_SIDECAR + 24), %r14, %rax    # a BlobSidecar for each blob
    add     $24, %rax
    cmp     (%rbp), %rax
    ja      8f
    xor     %r15d, %r15d
3:  cmp     %r14, %r15
    jae     7f
    imul    $(PUB_BLOB_SIDECAR + 24), %r15, %rcx
    lea     24(%rbp,%rcx), %rcx
    mov     %rcx, (L + 400)(%rsp)
    movq    $(PUB_BLOB_SIDECAR + 24), (%rcx)
    movq    $24, 8(%rcx)
    movq    $PUB_BLOB_SIDECAR, 16(%rcx)
    mov     %r15, 24(%rcx)                  # index
    lea     32(%rcx), %rdi                  # blob
    PART    %rsi, %rax, %r12, SignedBlockContents_blobs
    imul    $PUB_BLOB_BYTES, %r15, %rax
    add     %rax, %rsi
    mov     $PUB_BLOB_BYTES, %edx
    call    lantern_copy
    mov     (L + 400)(%rsp), %rcx
    lea     (32 + PUB_BLOB_BYTES)(%rcx), %rdi   # kzg_commitment
    PART    %rsi, %rax, %r13, BeaconBlockBody_blob_kzg_commitments
    imul    $48, %r15, %rax
    add     %rax, %rsi
    mov     $48, %edx
    call    lantern_copy
    mov     (L + 400)(%rsp), %rcx
    lea     (32 + PUB_BLOB_BYTES + 48)(%rcx), %rdi  # kzg_proof
    PART    %rsi, %rax, %r12, SignedBlockContents_kzg_proofs
    imul    $48, %r15, %rax
    add     %rax, %rsi
    mov     $48, %edx
    call    lantern_copy
    mov     $(PUB_COMMITMENTS_GINDEX << 13), %eax   # the inclusion proof, its Branch header in the header's place
    add     %r15, %rax
    mov     %rax, (L + 208)(%rsp)
    mov     (L + 400)(%rsp), %r8
    add     $(32 + PUB_BLOB_BYTES + 96 + PUB_HEADER_BYTES - 24), %r8
    movq    $(24 + 32 * KZG_COMMITMENT_INCLUSION_PROOF_DEPTH), (%r8)
    ADDRESS %rdi, lantern_type_BeaconBlockBody
    mov     %r13, %rsi
    lea     (L + 208)(%rsp), %rdx
    mov     %rbx, %rcx
    CALL_GLOBAL ssz_build_proof
    cmp     $SSZ_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     9f
    mov     (L + 400)(%rsp), %rcx
    lea     (32 + PUB_BLOB_BYTES + 96)(%rcx), %rdi  # signed_block_header, over the Branch header
    lea     L(%rsp), %rsi
    mov     $PUB_HEADER_BYTES, %edx
    call    lantern_copy
    inc     %r15
    jmp     3b
7:  imul    $(PUB_BLOB_SIDECAR + 24), %r14, %rax
    mov     %rax, 16(%rbp)
.endif
10: mov     (L + 392)(%rsp), %rax
    mov     %rax, (%rbx)
    xor     %eax, %eax
    LEAVE 416
8:  mov     (L + 392)(%rsp), %rax
    mov     %rax, (%rbx)
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 416
9:  mov     (L + 392)(%rsp), %rax
    mov     %rax, (%rbx)
    mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE 416
SPEC_END node_publish_sidecars
.endif

.if FORK >= FORK_GLOAS

/*
 * (body, json, scratch, out): node.md, lantern_node_publish_sidecars of gloas: the column sidecars
 * of a SignedExecutionPayloadEnvelopeContents, or with json + 2 of the BlockContents of the produce
 * cache. rbx scratch, rbp out, r12 the value, r13 the envelope's message, r14 the blob count, r15
 * a counter. Locals: L the KzgScratch, L+8 the cells, L+16 the stride, L+24 a JsonFault (128),
 * then the proofs and at L+32 the blobs, L+152 the scratch size, L+160 a column, L+168 json.
 */
SPEC_FUNCTION node_publish_sidecars
    ENTER 176
    mov     %rdx, %rbx
    mov     %rcx, %rbp
    mov     %rsi, (L + 168)(%rsp)
    mov     (%rbx), %rax
    mov     %rax, (L + 152)(%rsp)
    mov     16(%rdi), %rcx                  # the SSZ bytes at the end of scratch: 24 + the body's length
    add     $(24 + 7), %rcx
    and     $-8, %rcx
    lea     64(%rcx), %rdx
    cmp     %rax, %rdx
    jae     8f
    sub     %rcx, %rax
    mov     %rax, (%rbx)
    lea     (%rbx,%rax), %r12
    mov     %rcx, (%r12)
    movq    $24, 8(%r12)
    movq    $0, 16(%r12)
    test    $1, %esi
    jz      1f
    mov     %rdi, %rsi                      # JSON: its SSZ bytes
    ADDRESS %rdi, lantern_type_SignedExecutionPayloadEnvelopeContents
    mov     %rbx, %rdx
    mov     %r12, %rcx
    lea     (L + 24)(%rsp), %r8
    CALL_GLOBAL lantern_json_decode
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     9f
    jmp     2f
1:  mov     8(%rdi), %rsi                   # SSZ: the bytes as they are
    mov     16(%rdi), %rdx
    mov     %rdx, 16(%r12)
    add     %rdi, %rsi
    lea     24(%r12), %rdi
    call    lantern_copy
2:  ADDRESS %rdi, lantern_type_SignedExecutionPayloadEnvelopeContents   # its value
    testq   $2, (L + 168)(%rsp)
    jz      21f
    ADDRESS %rdi, lantern_type_BlockContents
21: mov     %r12, %rsi
    mov     %rbx, %rdx
    call    lantern_node_decode
    cmp     $1, %rax
    je      8f
    ja      9f
    mov     %rdx, %r12
    testq   $2, (L + 168)(%rsp)
    jnz     22f
    PART    %rsi, %rax, %r12, SignedExecutionPayloadEnvelopeContents_signed_execution_payload_envelope
    PART    %r13, %rax, %rsi, SignedExecutionPayloadEnvelope_message
    PART    %rax, %rcx, %r12, SignedExecutionPayloadEnvelopeContents_kzg_proofs
    PART    %rdx, %r14, %r12, SignedExecutionPayloadEnvelopeContents_blobs   # the blob count
    jmp     23f
22: PART    %r13, %rax, %r12, BlockContents_execution_payload_envelope   # the cache's: the envelope itself
    PART    %rax, %rcx, %r12, BlockContents_kzg_proofs
    PART    %rdx, %r14, %r12, BlockContents_blobs
23: mov     %rax, (L + 24)(%rsp)            # the proofs and the blobs
    mov     %rdx, (L + 32)(%rsp)
    movq    $0, 16(%rbp)                    # get_data_column_sidecars: none without blobs
    test    %r14, %r14
    jz      10f
    imul    $(PUB_CELL_BYTES + 48), %r14, %rax  # the stride: a ByteList of a column sidecar of the count
    add     $(PUB_GLOAS_COLUMN_FIXED + 24 + 7), %rax
    and     $-8, %rax
    mov     %rax, (L + 16)(%rsp)
    imul    $NUMBER_OF_COLUMNS, %rax, %rcx
    add     $24, %rcx
    cmp     (%rbp), %rcx
    ja      8f
    xor     %r15d, %r15d                    # each column: its fixed part and its proofs
3:  cmp     $NUMBER_OF_COLUMNS, %r15
    jae     4f
    mov     (L + 16)(%rsp), %rcx
    imul    %r15, %rcx
    lea     24(%rbp,%rcx), %rcx
    mov     (L + 16)(%rsp), %rax
    mov     %rax, (%rcx)
    movq    $24, 8(%rcx)
    imul    $(PUB_CELL_BYTES + 48), %r14, %rax
    add     $PUB_GLOAS_COLUMN_FIXED, %rax
    mov     %rax, 16(%rcx)
    mov     %r15, 24(%rcx)                  # index
    mov     $PUB_GLOAS_COLUMN_FIXED, %eax   # the offsets of column and kzg_proofs
    mov     %eax, 32(%rcx)
    imul    $PUB_CELL_BYTES, %r14, %rdx
    add     %rdx, %rax
    mov     %eax, 36(%rcx)
    PART    %rsi, %rdx, %r13, ExecutionPayloadEnvelope_payload  # slot: the payload's slot_number
    mov     ExecutionPayload_slot_number(%rsi), %rdx
    mov     %rdx, 40(%rcx)
    lea     48(%rcx), %rdi                  # beacon_block_root
    lea     ExecutionPayloadEnvelope_beacon_block_root(%r13), %rsi
    COPY32  %rdi, %rsi
    xor     %r8d, %r8d                      # kzg_proofs: proof c of each blob
31: cmp     %r14, %r8
    jae     32f
    mov     36(%rcx), %edi
    lea     24(%rcx,%rdi), %rdi
    imul    $48, %r8, %rax
    add     %rax, %rdi
    mov     (L + 24)(%rsp), %rsi
    imul    $CELLS_PER_EXT_BLOB, %r8, %rax
    add     %r15, %rax
    imul    $48, %rax, %rax
    add     %rax, %rsi
    movdqu  (%rsi), %xmm0
    movdqu  16(%rsi), %xmm1
    movdqu  32(%rsi), %xmm2
    movdqu  %xmm0, (%rdi)
    movdqu  %xmm1, 16(%rdi)
    movdqu  %xmm2, 32(%rdi)
    inc     %r8
    jmp     31b
32: inc     %r15
    jmp     3b
4:  mov     (%rbx), %rax                    # the cells of each blob: a KzgScratch and the cells at the end of scratch
    mov     $(CRYPTO_KZG_SCRATCH + CELLS_PER_EXT_BLOB * PUB_CELL_BYTES + 64), %ecx
    cmp     %rcx, %rax
    jb      8f
    sub     %rcx, %rax
    mov     %rax, (%rbx)
    lea     63(%rbx,%rax), %rax
    and     $-64, %rax
    movq    $CRYPTO_KZG_SCRATCH, (%rax)
    mov     %rax, L(%rsp)
    add     $CRYPTO_KZG_SCRATCH, %rax
    mov     %rax, (L + 8)(%rsp)
    xor     %r15d, %r15d                    # blob b: its cells, then cell c to column c's place b
5:  cmp     %r14, %r15
    jae     7f
    mov     (L + 32)(%rsp), %rdi
    imul    $PUB_BLOB_BYTES, %r15, %rax
    add     %rax, %rdi
    mov     L(%rsp), %rsi
    mov     (L + 8)(%rsp), %rdx
    CALL_GLOBAL crypto_kzg_compute_cells
    cmp     $CRYPTO_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     9f
    movq    $0, (L + 160)(%rsp)
6:  mov     (L + 160)(%rsp), %rax
    cmp     $NUMBER_OF_COLUMNS, %rax
    jae     61f
    imul    (L + 16)(%rsp), %rax
    lea     (24 + 24 + PUB_GLOAS_COLUMN_FIXED)(%rbp,%rax), %rdi
    imul    $PUB_CELL_BYTES, %r15, %rax
    add     %rax, %rdi
    mov     (L + 160)(%rsp), %rax
    imul    $PUB_CELL_BYTES, %rax, %rax
    mov     (L + 8)(%rsp), %rsi
    add     %rax, %rsi
    mov     $PUB_CELL_BYTES, %edx
    call    lantern_copy
    incq    (L + 160)(%rsp)
    jmp     6b
61: inc     %r15
    jmp     5b
7:  imul    $NUMBER_OF_COLUMNS, (L + 16)(%rsp), %rax
    mov     %rax, 16(%rbp)
10: mov     (L + 152)(%rsp), %rax
    mov     %rax, (%rbx)
    xor     %eax, %eax
    LEAVE 176
8:  mov     (L + 152)(%rsp), %rax
    mov     %rax, (%rbx)
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 176
9:  mov     (L + 152)(%rsp), %rax
    mov     %rax, (%rbx)
    mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE 176
SPEC_END node_publish_sidecars
.endif

/*
 * (head, data, scratch, entry) -> rax status, rdx 1 when entry holds the inputs of the signature check
 * of the beacon_attestation message of the SSZ bytes data (a SingleAttestation, from electra): the
 * attester's key of head, compute_signing_root of its data with get_domain(head,
 * DOMAIN_BEACON_ATTESTER, data.target.epoch), and its signature, as a SigEntry of one key not checked
 * yet. Else 0. rbx head, rbp the bytes, r12 scratch, r13 entry. Locals: L the domain type, L+8 the domain.
 */
SPEC_FUNCTION node_attestation_sig
    ENTER 48
.if FORK >= FORK_ELECTRA
.if SingleAttestation_attester_index != 8 || SingleAttestation_data != 16 || SingleAttestation_signature != 144 || SingleAttestation__mem != 240
.error "node_attestation_sig reads a SingleAttestation's SSZ bytes as its value"
.endif
    mov     %rdi, %rbx
    mov     %rdx, %r12
    mov     %rcx, %r13
    cmpq    $SingleAttestation__mem, 16(%rsi)   # 240 bytes: a SingleAttestation's value
    jne     8f
    mov     8(%rsi), %rbp
    add     %rsi, %rbp
    mov     SingleAttestation_attester_index(%rbp), %rax
    cmp     (BeaconState_validators + 8)(%rbx), %rax
    jae     8f
    mov     BeaconState_validators(%rbx), %rcx  # the key
    add     %rbx, %rcx
    shl     $7, %rax
    lea     Validator_pubkey(%rcx,%rax), %rcx
    .irp o, 0, 8, 16, 24, 32, 40
    mov     \o(%rcx), %rax
    mov     %rax, (SigEntry_key + \o)(%r13)
    .endr
    .irp o, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88
    mov     (SingleAttestation_signature + \o)(%rbp), %rax
    mov     %rax, (SigEntry_signature + \o)(%r13)
    .endr
    movq    $SIG_UNKNOWN, SigEntry_valid(%r13)
    movq    $1, SigEntry_keys(%r13)
    movq    $56, SigEntry_message(%r13)     # the message: a ByteList of the 32 bytes of the root
    movq    $24, (SigEntry_message + 8)(%r13)
    movq    $32, (SigEntry_message + 16)(%r13)
    movl    $DOMAIN_BEACON_ATTESTER, L(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     (SingleAttestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rdx
    mov     %r12, %rcx
    lea     (L + 8)(%rsp), %r8
    call    lantern_get_domain
    test    %rax, %rax
    jnz     9f
    ADDRESS %rdi, lantern_type_AttestationData
    lea     SingleAttestation_data(%rbp), %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (SigEntry_message + 24)(%r13), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     9f
    mov     $1, %edx
    LEAVE 48
.endif
8:  xor     %eax, %eax
    xor     %edx, %edx
9:  LEAVE 48
SPEC_END node_attestation_sig
