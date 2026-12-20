/*
 * Fork choice, x86-64. Requirements: docs/reference/fork-choice.md.
 * A ForkChoiceNode is the index of its BlockNode in the store; in gloas, the index and a payload status.
 * A helper returns its status in rax and its value in rdx.
 */

.set FC_ATTEST_EXTRA, IndexedAttestation__fixed + 8 + CIDX_BYTES

/* get_head: the flags of each node, a u64 each at the end of scratch. */
.set F_SUBTREE, 1          # in the subtree of the justified node
.set F_CHILD, 2            # has a child
.set F_VIABLE, 4           # in get_filtered_node_tree
.set F_CHILD_VIABLE, 8     # has a child in get_filtered_node_tree
.set F_OVERFLOW, 16        # its weight passed 2^64 - 1
/* Gloas: F_CHILD is a child on the empty node, F_CHILD_VIABLE such a child in the tree, F_VIABLE the pending node in the tree. */
.set F_HAS_F, 32           # gloas: a child on the full node
.set F_FCHILD_VIABLE, 64   # gloas: such a child in the tree
.set F_VIABLE_E, 128       # gloas: the empty node in the tree
.set F_VIABLE_F, 256       # gloas: the full node in the tree
.set F_FULLOK, 512         # gloas: the full node exists: payload verified and not INVALIDATED
.set F_OVERFLOW_E, 1024    # gloas: the weight of the empty node passed 2^64 - 1
.set F_OVERFLOW_F, 2048    # gloas: the weight of the full node passed 2^64 - 1

.if StoreValidator__mem != 32 || Checkpoint__mem != 40 || Checkpoint_root != 8
.error "the fork choice code assumes the layouts of include/lantern.inc"
.endif
.if PAYLOAD_STATUS_EMPTY != 0 || PAYLOAD_STATUS_FULL != 1 || PAYLOAD_STATUS_PENDING != 2 || PTC_SIZE % 16 != 0
.error "the gloas fork choice code tests the payload statuses by value and reads the votes by byte"
.endif
.if PAYLOAD_STATUS_VALID != 0 || PAYLOAD_STATUS_INVALIDATED != 1
.error "the fork choice code tests PAYLOAD_STATUS_VALID as 0"
.endif
.if STORE_ACTIVE_UNSLASHED != 1 || STORE_EQUIVOCATING != 2 || STORE_IN_REGISTRY != 4 || STORE_PAYLOAD_PRESENT != 8 || STORE_BOOST_COMMITTEE != 16
.error "the fork choice code tests the StoreValidator flags by bit number"
.endif
.if CRYPTO_KZG_CELL_SIZE != BYTES_PER_FIELD_ELEMENT * FIELD_ELEMENTS_PER_CELL || CRYPTO_KZG_CELL_SIZE != 2048
.error "a Cell of the spec is not a 2048 byte cell of asm-crypto"
.endif

/* ---------------------------------------------------------------- Macros */

/* dst = the address of node idx of store st. Uses r11. */
.macro NODE dst, st, idx
    imul    $BlockNode__mem, \idx, %r11
    add     Store_blocks(\st), %r11
    lea     (\st,%r11), \dst
.endm

/* rax = get_current_slot(store st); branch to fail when time_ms is before genesis_time_ms. Uses rdx. */
.macro STORE_SLOT st, fail
    mov     Store_time_ms(\st), %rax
    sub     Store_genesis_time_ms(\st), %rax
    jb      \fail
    xor     %edx, %edx
    divq    (Store_config + CONFIG_SLOT_DURATION_MS)(\st)
.endm

/* The 40-byte Checkpoint at dst = the one at src. Uses xmm0, xmm1, r11. */
.macro COPY40 dst, src
    COPY32  \dst, \src
    mov     32(\src), %r11
    mov     %r11, 32(\dst)
.endm

/* Branch to label when the Checkpoints at a and at b differ. Uses xmm0-xmm2, r11. */
.macro NE40 a, b, label
    NE32    \a, \b, \label
    mov     32(\a), %r11
    cmp     32(\b), %r11
    jne     \label
.endm

/* Branch to fail when the balances of store st are not those of its justified checkpoint. Uses xmm0-xmm2, r11. */
.macro NEED_BALANCES st, fail
    movdqu  Store_balances_checkpoint(\st), %xmm0
    movdqu  Store_justified_checkpoint(\st), %xmm1
    pcmpeqb %xmm1, %xmm0
    movdqu  (Store_balances_checkpoint + 16)(\st), %xmm1
    movdqu  (Store_justified_checkpoint + 16)(\st), %xmm2
    pcmpeqb %xmm2, %xmm1
    pand    %xmm1, %xmm0
    pmovmskb %xmm0, %r11d
    cmp     $0xffff, %r11d
    jne     \fail
    mov     (Store_balances_checkpoint + 32)(\st), %r11
    cmp     (Store_justified_checkpoint + 32)(\st), %r11
    jne     \fail
.endm

/* The Checkpoint at dst = the one at src when src's epoch is greater (lantern_update_checkpoints). Uses r10, r11, xmm0, xmm1. */
.macro RAISE dst, src
    mov     Checkpoint_epoch(\src), %r10
    cmp     Checkpoint_epoch(\dst), %r10
    jbe     98f
    COPY40  \dst, \src
98:
.endm

/* One u64 of a root comparison: the bytes at a + k and b + k as a big endian number. Uses r10, r11. */
.macro ROOT_STEP a, b, k, gt, le
    mov     \k(\a), %r10
    mov     \k(\b), %r11
    bswap   %r10
    bswap   %r11
    cmp     %r11, %r10
    ja      \gt
    jb      \le
.endm

/* Branch to gt when the root at a is greater than the root at b as a byte string, else to le. */
.macro ROOT_GT a, b, gt, le
    ROOT_STEP \a, \b, 0, \gt, \le
    ROOT_STEP \a, \b, 8, \gt, \le
    ROOT_STEP \a, \b, 16, \gt, \le
    ROOT_STEP \a, \b, 24, \gt, \le
    jmp     \le
.endm

/* dst = 1 when validator v is active at epoch and not slashed, else 0. */
.macro ACTIVE_UNSLASHED dst, v, epoch
    xor     \dst, \dst
    cmp     \epoch, Validator_activation_epoch(\v)
    ja      96f                             # activation_epoch <= epoch
    cmp     \epoch, Validator_exit_epoch(\v)
    jbe     96f                             # epoch < exit_epoch
    cmpb    $0, Validator_slashed(\v)
    jne     96f
    mov     $1, \dst
96:
.endm

/* ---------------------------------------------------------------- Nodes */

/* Convert a newest-first distance back to the store's zero-based index. */
.macro FIND_STORE_NODE base
    lea     (\base)(%rsp), %rdx
    COPY32  %rdx, %rsi
    mov     %rdx, %rsi
    lea     56(%rsi), %rdx
    mov     (Store_blocks + 8)(%rdi), %rcx
    add     Store_blocks(%rdi), %rdi
    mov     %rcx, 32(%rsi)
    movq    $(-BlockNode__mem), 40(%rsi)
    xor     %eax, %eax
    sub     $1, %rcx
    cmovb   %rax, %rcx
    imul    $BlockNode__mem, %rcx, %rcx
    mov     %rcx, 48(%rsi)
    call    lantern_find_node
    mov     (\base + 56)(%rsp), %rax
    mov     (\base + 32)(%rsp), %rcx
    dec     %rcx
    sub     %rax, %rcx
    cmp     $-1, %rax
    cmovne  %rcx, %rax
.endm

/* BlockNode table, root and reverse traversal layout, distance or NODE_NONE. */
LOCAL_FUNCTION lantern_find_node
    UNWIND_END_PROLOGUE
    add     48(%rsi), %rdi
    ROOT_LOOKUP
END_FUNCTION lantern_find_node

/* An index and payload status occupy two words, including PENDING before Gloas. */
LOCAL_FUNCTION lantern_ancestor
    UNWIND_END_PROLOGUE
    mov     Store_blocks(%rdi), %r10
    add     %rdi, %r10
    mov     8(%rsi), %r9
    mov     (%rsi), %rsi
    mov     (%rdx), %rdx
1:  imul    $BlockNode__mem, %rsi, %r8
    add     %r10, %r8
    cmp     %rdx, BlockNode_slot(%r8)
    jbe     2f
.if FORK >= FORK_GLOAS
    mov     BlockNode_parent_payload(%r8), %r9
.else
    movq    $PAYLOAD_STATUS_PENDING, %r9
.endif
    mov     BlockNode_parent(%r8), %rsi
    cmp     $-1, %rsi
    jne     1b
    mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    ret
2:  mov     %rsi, (%rcx)
    mov     %r9, 8(%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_ancestor

/* Use 40 bytes of caller locals for two node values and a slot. */

.macro ANCESTOR_AT base
    mov     %rsi, (\base)(%rsp)
    movq    $PAYLOAD_STATUS_PENDING, (\base + 8)(%rsp)
    mov     %rdx, (\base + 16)(%rsp)
    lea     (\base)(%rsp), %rsi
    lea     (\base + 16)(%rsp), %rdx
    lea     (\base + 24)(%rsp), %rcx
    call    lantern_ancestor
    test    %rax, %rax
    jnz     91f
    mov     (\base + 24)(%rsp), %rdx
    mov     (\base + 32)(%rsp), %r9
91:
.endm

/* Caller locals at base hold the pending node, epoch and two-word checkpoint. */
.macro CHECKPOINT_AT base, fail
    mov     %rsi, (\base)(%rsp)
    movq    $PAYLOAD_STATUS_PENDING, (\base + 8)(%rsp)
    mov     %rdx, (\base + 16)(%rsp)
    lea     (\base)(%rsp), %rsi
    lea     (\base + 16)(%rsp), %rdx
    lea     (\base + 24)(%rsp), %rcx
    call    lantern_checkpoint_block
    test    %rax, %rax
    jnz     \fail
    mov     (\base + 24)(%rsp), %rdx
.endm

/* Compute the epoch's first slot in a local word. The walk writes the result directly. */
LOCAL_FUNCTION lantern_checkpoint_block
    FRAME 16
    mov     (%rdx), %rdx
    mov     %rdx, %rax
    shr     $(64 - LOG2_SLOTS_PER_EPOCH), %rax
    jnz     9f
    shl     $LOG2_SLOTS_PER_EPOCH, %rdx
    mov     %rdx, (%rsp)
    mov     %rsp, %rdx
    call    lantern_ancestor
    UNFRAME 16
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    UNFRAME 16
END_FUNCTION lantern_checkpoint_block

SPEC_LEAF get_current_slot
    STORE_SLOT %rdi, 9f
    mov     %rax, (%rsi)
    RETURN_OK
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END get_current_slot

SPEC_LEAF get_current_store_epoch
    STORE_SLOT %rdi, 9f
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (%rsi)
    RETURN_OK
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END get_current_store_epoch

SPEC_FUNCTION get_ancestor
.if FORK >= FORK_GLOAS
    FRAME 0
    call    lantern_ancestor
    UNFRAME 0
.else
    FRAME 48
    mov     %rcx, 40(%rsp)
    mov     (%rsi), %rsi
    mov     (%rdx), %rdx
    ANCESTOR_AT 0
    test    %rax, %rax
    jnz     1f
    mov     40(%rsp), %rcx
    mov     %rdx, (%rcx)
1:  UNFRAME 48
.endif
SPEC_END get_ancestor

/* ETHLIB checks the epoch before looking up the root. Search newest first,
 * follow parent indices, then publish all four root words on success. */
SPEC_FUNCTION get_checkpoint_block
    UNWIND_END_PROLOGUE
    mov     (%rdx), %r9
    mov     %r9, %rax
    shl     $LOG2_SLOTS_PER_EPOCH, %r9
    shr     $(64 - LOG2_SLOTS_PER_EPOCH), %rax
    jnz     4f
    mov     Store_blocks(%rdi), %r10
    add     %rdi, %r10
    mov     %rsi, %r11
    mov     (Store_blocks + 8)(%rdi), %rsi
5:  test    %rsi, %rsi
    jz      3f
    dec     %rsi
    imul    $BlockNode__mem, %rsi, %r8
    add     %r10, %r8
    mov     (%r8), %rdx
    xor     (%r11), %rdx
    mov     8(%r8), %rdi
    xor     8(%r11), %rdi
    or      %rdi, %rdx
    mov     16(%r8), %rdi
    xor     16(%r11), %rdi
    or      %rdi, %rdx
    mov     24(%r8), %rdi
    xor     24(%r11), %rdi
    or      %rdi, %rdx
    jne     5b
1:  imul    $BlockNode__mem, %rsi, %r8
    add     %r10, %r8
    cmp     %r9, BlockNode_slot(%r8)
    jbe     2f
    mov     BlockNode_parent(%r8), %rsi
    cmp     $-1, %rsi
    jne     1b
3:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    ret
4:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
2:  mov     (%r8), %rsi
    mov     8(%r8), %rdi
    mov     16(%r8), %rdx
    mov     24(%r8), %r9
    mov     %rsi, (%rcx)
    mov     %rdi, 8(%rcx)
    mov     %rdx, 16(%rcx)
    mov     %r9, 24(%rcx)
    xor     %eax, %eax
    ret
SPEC_END get_checkpoint_block

/* ---------------------------------------------------------------- Weights */

.if FORK >= FORK_GLOAS
/*
 * rax = status, rdx = get_attestation_score(store rdi, node (rsi, payload status rdx)) with the store's
 * balances. Uses rcx, r8-r10. An overflow is reported after the sum, as the spec's Gwei does.
 * r8 nodes, r9 the node's slot, rcx entry, r13 entries left, r14 sum, r15 carries, rbx flags, rax m,
 * rdx its node, rbp the status of the supported node on the way, r12 the node's status.
 */
LOCAL_FUNCTION lantern_attestation_score
    ENTER 0
    mov     Store_blocks(%rdi), %r8
    add     %rdi, %r8                       # the nodes
    imul    $BlockNode__mem, %rsi, %r9
    mov     BlockNode_slot(%r8,%r9), %r9    # store.blocks[node.root].slot
    mov     %rdx, %r12
    PART    %rcx, %r13, %rdi, Store_validators
    xor     %r14d, %r14d                    # the sum
    xor     %r15d, %r15d                    # carries
1:  test    %r13, %r13
    jz      5f
    dec     %r13
    mov     StoreValidator_flags(%rcx), %rbx
    mov     %ebx, %eax
    and     $(STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING), %eax
    cmp     $STORE_ACTIVE_UNSLASHED, %eax   # unslashed and active, not equivocating
    jne     4f
    mov     StoreValidator_latest_node(%rcx), %rax
    cmp     $-1, %rax                       # index in store.latest_messages
    je      4f
    imul    $BlockNode__mem, %rax, %rdx
    add     %r8, %rdx
    mov     $PAYLOAD_STATUS_PENDING, %ebp   # get_supported_node: FULL or EMPTY when the block is before the message's slot
    mov     StoreValidator_latest_epoch(%rcx), %r10
    cmp     %r10, BlockNode_slot(%rdx)
    jae     11f
    mov     %ebx, %ebp
    shr     $3, %ebp                        # STORE_PAYLOAD_PRESENT: FULL, else EMPTY
    and     $1, %ebp
11: mov     BlockNode_payload_parent(%rdx), %r10    # optimistic sync: not below a removed full node
    cmp     $-1, %r10
    je      12f
    imul    $BlockNode__mem, %r10, %r10
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%r8,%r10)
    je      4f
12: cmp     $PAYLOAD_STATUS_FULL, %ebp      # nor the full node of an INVALIDATED payload
    jne     2f
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%rdx)
    je      4f
2:  cmp     %r9, BlockNode_slot(%rdx)       # is_ancestor(supported node, node): get_ancestor to the node's slot
    jbe     3f
    mov     BlockNode_parent_payload(%rdx), %rbp
    mov     BlockNode_parent(%rdx), %rax
    cmp     $-1, %rax
    je      9f
    imul    $BlockNode__mem, %rax, %rdx
    add     %r8, %rdx
    jmp     2b
3:  cmp     %rsi, %rax                      # the same root, and the same status or a pending node
    jne     4f
    cmp     $PAYLOAD_STATUS_PENDING, %r12
    je      31f
    cmp     %r12, %rbp
    jne     4f
31: add     StoreValidator_effective_balance(%rcx), %r14
    adc     $0, %r15
4:  add     $StoreValidator__mem, %rcx
    jmp     1b
5:  test    %r15, %r15
    jnz     8f
    mov     %r14, %rdx
    xor     %eax, %eax
    LEAVE 0
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 0
9:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    LEAVE 0
END_FUNCTION lantern_attestation_score
.else
/*
 * rax = status, rdx = get_attestation_score(store rdi, node rsi) with the store's balances.
 * A leaf; uses rcx, rdi, r8-r11. An overflow is reported after the sum, as the spec's Gwei does.
 */
LOCAL_FUNCTION lantern_attestation_score
    UNWIND_END_PROLOGUE
    mov     Store_blocks(%rdi), %r8
    add     %rdi, %r8                       # the nodes
    imul    $BlockNode__mem, %rsi, %r9
    mov     BlockNode_slot(%r8,%r9), %r9    # store.blocks[node.root].slot
    PART    %rcx, %r10, %rdi, Store_validators
    xor     %r11d, %r11d                    # the sum
    xor     %edi, %edi                      # carries
1:  test    %r10, %r10
    jz      5f
    dec     %r10
    mov     StoreValidator_flags(%rcx), %rax
    and     $(STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING), %eax
    cmp     $STORE_ACTIVE_UNSLASHED, %eax   # unslashed and active, not equivocating
    jne     4f
    mov     StoreValidator_latest_node(%rcx), %rax
    cmp     $-1, %rax                       # index in store.latest_messages
    je      4f
    imul    $BlockNode__mem, %rax, %rdx     # not a vote for an INVALIDATED block (optimistic sync)
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%r8,%rdx)
    je      4f
2:  imul    $BlockNode__mem, %rax, %rdx     # is_ancestor(latest message node, node)
    add     %r8, %rdx
    cmp     %r9, BlockNode_slot(%rdx)
    jbe     3f
    mov     BlockNode_parent(%rdx), %rax
    cmp     $-1, %rax
    jne     2b
    mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    ret
3:  cmp     %rsi, %rax
    jne     4f
    add     StoreValidator_effective_balance(%rcx), %r11
    adc     $0, %rdi
4:  add     $StoreValidator__mem, %rcx
    jmp     1b
5:  test    %rdi, %rdi
    jnz     9f
    mov     %r11, %rdx
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_attestation_score
.endif

/* calculate_committee_fraction. Pointers to total balance, percent and output. */
LOCAL_FUNCTION lantern_committee_fraction
    UNWIND_END_PROLOGUE
    mov     %rdx, %r8
    mov     (%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     (%rsi), %rcx
    mul     %rcx
    jc      9f
    mov     $100, %ecx
    div     %rcx
    mov     %rax, (%r8)
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_committee_fraction

.if FORK >= FORK_GLOAS
.macro PTC_WORD pair
    mov     (\pair + 8)(%rdi), %rdx
    mov     32(%rdi), %rcx
    xor     %rcx, %rdx
    mov     \pair(%rdi), %rcx
    and     %rcx, %rdx
    mov     %rdx, %rcx
    shr     $1, %rcx
    mov     (%rdi), %r10
    and     %r10, %rcx
    and     %r10, %rdx
    add     %rcx, %rdx
    mov     %rdx, %rcx
    shr     $2, %rcx
    mov     8(%rdi), %r10
    and     %r10, %rcx
    and     %r10, %rdx
    add     %rcx, %rdx
    mov     %rdx, %rcx
    shr     $4, %rcx
    mov     16(%rdi), %r10
    and     %r10, %rcx
    and     %r10, %rdx
    add     %rcx, %rdx
    mov     %rdx, %rcx
    shr     $8, %rcx
    mov     24(%rdi), %r10
    and     %r10, %rcx
    and     %r10, %rdx
    add     %rcx, %rdx
.endm
/*
 * Count votes in parallel lanes. Two adjacent fields merge at each shift,
 * then eight partial counts accumulate without a carry out of any lane.
 */
LOCAL_FUNCTION lantern_payload_vote
    UNWIND_END_PROLOGUE
    PTC_WORD 56
    mov     %rdx, %rax
    PTC_WORD 72
    add     %rdx, %rax
    PTC_WORD 88
    add     %rdx, %rax
    PTC_WORD 104
    add     %rdx, %rax
    PTC_WORD 120
    add     %rdx, %rax
    PTC_WORD 136
    add     %rdx, %rax
    PTC_WORD 152
    add     %rdx, %rax
    PTC_WORD 168
    add     %rdx, %rax
    /* Sum the four 16-bit lanes. */
    mov     %rax, %rdx
    shr     $32, %rdx
    add     %rdx, %rax
    mov     %rax, %rdx
    shr     $16, %rdx
    add     %rdx, %rax
    shl     $48, %rax
    shr     $48, %rax
    /* Strict majority if verified, the negative side otherwise. */
    mov     48(%rdi), %rdx
    sub     %rax, %rdx
    shr     $63, %rdx
    mov     32(%rdi), %rcx
    shr     $63, %rcx
    xor     %rcx, %rdx
    mov     40(%rdi), %r10
    and     %r10, %rdx
    xor     %rcx, %rdx
    mov     %rdx, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_payload_vote

.macro CHECK_PTC base, votes, side
    mov     $0x5555555555555555, %rax
    mov     %rax, (\base + 0)(%rsp)
    mov     $0x3333333333333333, %rax
    mov     %rax, (\base + 8)(%rsp)
    mov     $0x0f0f0f0f0f0f0f0f, %rax
    mov     %rax, (\base + 16)(%rsp)
    mov     $0x00ff00ff00ff00ff, %rax
    mov     %rax, (\base + 24)(%rsp)
    mov     $(\side - 1), %rax
    mov     %rax, (\base + 32)(%rsp)
    mov     BlockNode_payload_verified(%rdi), %rax
    mov     %rax, (\base + 40)(%rsp)
    mov     $(PTC_SIZE / 2), %rax
    mov     %rax, (\base + 48)(%rsp)
.if PTC_SIZE == 512
    mov     (\votes + 0)(%rdi), %rax
    mov     %rax, (\base + 56)(%rsp)
    mov     (\votes + 64)(%rdi), %rax
    mov     %rax, (\base + 64)(%rsp)
    mov     (\votes + 8)(%rdi), %rax
    mov     %rax, (\base + 72)(%rsp)
    mov     (\votes + 72)(%rdi), %rax
    mov     %rax, (\base + 80)(%rsp)
    mov     (\votes + 16)(%rdi), %rax
    mov     %rax, (\base + 88)(%rsp)
    mov     (\votes + 80)(%rdi), %rax
    mov     %rax, (\base + 96)(%rsp)
    mov     (\votes + 24)(%rdi), %rax
    mov     %rax, (\base + 104)(%rsp)
    mov     (\votes + 88)(%rdi), %rax
    mov     %rax, (\base + 112)(%rsp)
    mov     (\votes + 32)(%rdi), %rax
    mov     %rax, (\base + 120)(%rsp)
    mov     (\votes + 96)(%rdi), %rax
    mov     %rax, (\base + 128)(%rsp)
    mov     (\votes + 40)(%rdi), %rax
    mov     %rax, (\base + 136)(%rsp)
    mov     (\votes + 104)(%rdi), %rax
    mov     %rax, (\base + 144)(%rsp)
    mov     (\votes + 48)(%rdi), %rax
    mov     %rax, (\base + 152)(%rsp)
    mov     (\votes + 112)(%rdi), %rax
    mov     %rax, (\base + 160)(%rsp)
    mov     (\votes + 56)(%rdi), %rax
    mov     %rax, (\base + 168)(%rsp)
    mov     (\votes + 120)(%rdi), %rax
    mov     %rax, (\base + 176)(%rsp)
.elseif PTC_SIZE == 16
    movzwq  (\votes + 0)(%rdi), %rax
    mov     %rax, (\base + 56)(%rsp)
    movzwq  (\votes + 2)(%rdi), %rax
    mov     %rax, (\base + 64)(%rsp)
    mov     $0, %rax
    mov     %rax, (\base + 72)(%rsp)
    mov     %rax, (\base + 80)(%rsp)
    mov     %rax, (\base + 88)(%rsp)
    mov     %rax, (\base + 96)(%rsp)
    mov     %rax, (\base + 104)(%rsp)
    mov     %rax, (\base + 112)(%rsp)
    mov     %rax, (\base + 120)(%rsp)
    mov     %rax, (\base + 128)(%rsp)
    mov     %rax, (\base + 136)(%rsp)
    mov     %rax, (\base + 144)(%rsp)
    mov     %rax, (\base + 152)(%rsp)
    mov     %rax, (\base + 160)(%rsp)
    mov     %rax, (\base + 168)(%rsp)
    mov     %rax, (\base + 176)(%rsp)
.else
.error "unsupported PTC size"
.endif
    lea     (\base + 0)(%rsp), %rdi
    lea     (\base + 184)(%rsp), %rsi
    call    lantern_payload_vote
    mov     (\base + 184)(%rsp), %rax
.endm

/* Extend a verified previous-slot payload given affirmative votes and boost facts. */
LOCAL_FUNCTION lantern_should_extend_payload
    UNWIND_END_PROLOGUE
    mov     8(%rdi), %rax
    and     16(%rdi), %rax
    mov     24(%rdi), %rcx
    xor     $1, %rcx
    or      32(%rdi), %rcx
    or      %rcx, %rax
    and     (%rdi), %rax
    mov     %rax, (%rsi)
    RETURN_OK
END_FUNCTION lantern_should_extend_payload

/* Resolved Gloas head, requested slot and the two negative PTC results. */
LOCAL_FUNCTION lantern_should_build_on_full
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    add     $1, %rax
    jc      9f
    mov     16(%rdi), %rcx
    cmp     8(%rdi), %rax
    jne     1f
    mov     24(%rdi), %rdx
    or      32(%rdi), %rdx
    xor     $1, %rdx
    and     %rdx, %rcx
1:  mov     %rcx, (%rsi)
    RETURN_OK
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_should_build_on_full

/* L+0 vote query, L+184 vote result, L+192 decision, L+232 answer, L+240 block pointer.
 * The callers already resolved the block. Skip both votes outside the previous full slot.
 */
.macro BUILD_ON_FULL fail
    mov     %r9, 272(%rsp)
    mov     BlockNode_slot(%r9), %rax
    mov     %rax, 224(%rsp)
    mov     %rdx, 232(%rsp)
    mov     %r8, 240(%rsp)
    movq    $0, 248(%rsp)
    movq    $0, 256(%rsp)
    add     $1, %rax
    jc      81f
    cmp     %rax, %rdx
    jne     81f
    test    %r8, %r8
    jz      81f
    mov     272(%rsp), %rdi
    CHECK_PTC 32, BlockNode_timeliness_set, 0
    mov     %rax, 248(%rsp)
    test    %rax, %rax
    jnz     81f
    mov     272(%rsp), %rdi
    CHECK_PTC 32, BlockNode_availability_set, 0
    mov     %rax, 256(%rsp)
81: lea     224(%rsp), %rdi
    lea     264(%rsp), %rsi
    call    lantern_should_build_on_full
    test    %rax, %rax
    jnz     \fail
    mov     264(%rsp), %rax
.endm

.endif

.if FORK >= FORK_FULU                           /* from fulu for the proposer_preferences of the epoch before the gloas fork */
/*
 * rax = is_valid_dependent_root(store rdi, node rsi, dependent_slot rdx) with rcx the node of get_head(store):
 * 1 when node rsi is the head, or a node whose parent is rsi has a slot above dependent_slot. A leaf;
 * uses r8, r9.
 */
LOCAL_FUNCTION lantern_is_valid_dependent_root
    UNWIND_END_PROLOGUE
    cmp     %rcx, %rsi
    je      9f
    PART    %r8, %r9, %rdi, Store_blocks
1:  test    %r9, %r9
    jz      8f
    cmp     BlockNode_parent(%r8), %rsi
    jne     2f
    cmp     BlockNode_slot(%r8), %rdx
    jb      9f
2:  add     $BlockNode__mem, %r8
    dec     %r9
    jmp     1b
8:  xor     %eax, %eax
    ret
9:  mov     $1, %eax
    ret
END_FUNCTION lantern_is_valid_dependent_root
.endif

.if FORK >= FORK_GLOAS

/*
 * should_apply_proposer_boost for a parent from the preceding slot.
 * Borrow the parent in the store's block array. The two-word input holds
 * the checked committee threshold and the pending score, in that order.
 * Skip the block scan for a strong head. Publish only on success.
 */
LOCAL_FUNCTION lantern_boost_applies
    UNWIND_END_PROLOGUE
    mov     8(%rdx), %r8
    mov     Store_validators(%rdi), %r9
    add     %rdi, %r9
    mov     (Store_validators + 8)(%rdi), %r10
1:  test    %r10, %r10
    jz      3f
    mov     StoreValidator_flags(%r9), %rax
    and     $(STORE_BOOST_COMMITTEE | STORE_EQUIVOCATING | STORE_IN_REGISTRY), %rax
    cmp     $(STORE_BOOST_COMMITTEE | STORE_EQUIVOCATING), %rax
    je      9f
    cmp     $(STORE_BOOST_COMMITTEE | STORE_EQUIVOCATING | STORE_IN_REGISTRY), %rax
    jne     2f
    mov     StoreValidator_effective_balance(%r9), %r11
    add     %r11, %r8
    jc      8f
2:  add     $StoreValidator__mem, %r9
    sub     $1, %r10
    jmp     1b
3:  mov     (%rdx), %rax
    cmp     %rax, %r8
    jae     6f
    mov     BlockNode_slot(%rsi), %rdx
    mov     BlockNode_proposer_index(%rsi), %r8
    mov     Store_blocks(%rdi), %r9
    add     %rdi, %r9
    mov     (Store_blocks + 8)(%rdi), %r10
4:  test    %r10, %r10
    jz      6f
    cmp     %rsi, %r9
    je      5f
    mov     BlockNode_timely(%r9), %rax
    and     $(1 << PTC_TIMELINESS_INDEX), %rax
    jz      5f
    mov     BlockNode_proposer_index(%r9), %rax
    cmp     %r8, %rax
    jne     5f
    mov     BlockNode_slot(%r9), %rax
    cmp     %rdx, %rax
    je      7f
5:  add     $BlockNode__mem, %r9
    sub     $1, %r10
    jmp     4b
6:  mov     $1, %eax
    mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
7:  xor     %eax, %eax
    mov     %rax, (%rcx)
    ret
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
9:  mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    ret
END_FUNCTION lantern_boost_applies

/*
 * (node, ptc, vote, count). The vote supplies four u64 words in order,
 * validator index, payload present, blob data available, write flag.
 * Count every occurrence, including repeats. Record both votes if requested.
 */
LOCAL_FUNCTION lantern_ptc_vote
    UNWIND_END_PROLOGUE
    mov     %rcx, %r11
    mov     8(%rdx), %rcx
    mov     16(%rdx), %r8
    mov     24(%rdx), %r9
    mov     (%rdx), %rdx
    xor     %eax, %eax
    xor     %r10d, %r10d
1:  cmp     $PTC_SIZE, %r10
    jae     9f
    cmp     %rdx, (%rsi,%r10,8)
    jne     3f
    inc     %rax
    test    %r9, %r9
    jz      3f
    bts     %r10, BlockNode_timeliness_set(%rdi)
    bts     %r10, BlockNode_availability_set(%rdi)
    btr     %r10, BlockNode_timeliness_value(%rdi)
    test    %rcx, %rcx
    jz      2f
    bts     %r10, BlockNode_timeliness_value(%rdi)
2:  btr     %r10, BlockNode_availability_value(%rdi)
    test    %r8, %r8
    jz      3f
    bts     %r10, BlockNode_availability_value(%rdi)
3:  inc     %r10
    jmp     1b
9:  mov     %rax, (%r11)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_ptc_vote

/*
 * rax = status, rdx = get_weight(store rdi, node (rsi, payload status rdx)) with the store's balances.
 * rbx store, rbp node, r12 status, r13 score, r14 the boosted node.
 */
LOCAL_FUNCTION lantern_weight
    ENTER (0 + 64)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    cmp     $PAYLOAD_STATUS_PENDING, %r12   # is_previous_slot_payload_decision: 0
    je      1f
    STORE_SLOT %rbx, 9f
    NODE    %rcx, %rbx, %rbp
    mov     BlockNode_slot(%rcx), %rcx
    inc     %rcx
    jz      9f
    cmp     %rax, %rcx
    jne     1f
    xor     %edx, %edx
    xor     %eax, %eax
    LEAVE (0 + 64)
1:  mov     %rbx, %rdi                      # get_attestation_score(store, node, state)
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_attestation_score
    test    %rax, %rax
    jnz     7f
    mov     %rdx, %r13
    lea     Store_proposer_boost_root(%rbx), %rsi   # should_apply_proposer_boost: a boost root
    mov     (%rsi), %rax
    or      8(%rsi), %rax
    or      16(%rsi), %rax
    or      24(%rsi), %rax
    jz      6f
    mov     %rbx, %rdi
    FIND_STORE_NODE (L + 0)
    cmp     $-1, %rax
    je      8f
    mov     %rax, %r14
    NODE    %rcx, %rbx, %r14                # no boost from a removed node (optimistic sync)
    mov     BlockNode_payload_parent(%rcx), %rax
    cmp     $-1, %rax
    je      2f
    NODE    %rdx, %rbx, %rax
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%rdx)
    je      6f
2:  mov     BlockNode_parent(%rcx), %rsi
    cmp     $-1, %rsi
    je      8f
    NODE    %rdx, %rbx, %rsi
    mov     BlockNode_slot(%rdx), %rax
    inc     %rax
    cmp     BlockNode_slot(%rcx), %rax
    jb      3f                              # parent.slot + 1 < slot: apply
    mov     %rdx, (L + 16)(%rsp)
    mov     %rbx, %rdi                      # else is_head_weak of the parent, with its pending score
    mov     $PAYLOAD_STATUS_PENDING, %edx
    call    lantern_attestation_score
    test    %rax, %rax
    jnz     7f
    mov     %rdx, (L + 8)(%rsp)
    lea     Store_balances_total(%rbx), %rdi
    lea     (Store_config + CONFIG_REORG_HEAD_WEIGHT_THRESHOLD)(%rbx), %rsi
    lea     L(%rsp), %rdx
    call    lantern_committee_fraction
    test    %rax, %rax
    jnz     7f
    lea     (L + 0)(%rsp), %rdx
    mov     (L + 16)(%rsp), %rsi
    lea     (L + 24)(%rsp), %rcx
    mov     %rbx, %rdi
    call    lantern_boost_applies
    test    %rax, %rax
    jnz     7f
    mov     (L + 24)(%rsp), %rdx
    test    %rdx, %rdx
    jz      6f
3:  mov     %rbx, %rdi                      # is_ancestor(store, (proposer_boost_root, PENDING), node)
    mov     %r14, %rsi
    NODE    %rcx, %rbx, %rbp
    mov     BlockNode_slot(%rcx), %rdx
    ANCESTOR_AT (L)
    test    %rax, %rax
    jnz     7f
    cmp     %rbp, %rdx
    jne     6f
    cmp     $PAYLOAD_STATUS_PENDING, %r12
    je      31f
    cmp     %r12, %r9
    jne     6f
31: lea     Store_balances_total(%rbx), %rdi
    lea     (Store_config + CONFIG_PROPOSER_SCORE_BOOST)(%rbx), %rsi
    lea     L(%rsp), %rdx
    call    lantern_committee_fraction
    test    %rax, %rax
    jnz     7f
    mov     L(%rsp), %rdx
    add     %rdx, %r13
    jc      9f
6:  mov     %r13, %rdx
    xor     %eax, %eax
7:  LEAVE (0 + 64)
8:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    LEAVE (0 + 64)
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE (0 + 64)
END_FUNCTION lantern_weight
.else
/* rax = status, rdx = get_weight(store rdi, node rsi) with the store's balances. rbx store, rbp node, r12 score. */
LOCAL_FUNCTION lantern_weight
    ENTER (0 + 64)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    call    lantern_attestation_score
    test    %rax, %rax
    jnz     7f
    mov     %rdx, %r12
    lea     Store_proposer_boost_root(%rbx), %rsi
    mov     (%rsi), %rax
    or      8(%rsi), %rax
    or      16(%rsi), %rax
    or      24(%rsi), %rax
    jz      6f                              # no proposer_boost_root: the attestation score
    mov     %rbx, %rdi
    FIND_STORE_NODE (L + 0)
    cmp     $-1, %rax
    je      8f
    NODE    %rcx, %rbx, %rax                # no boost from an INVALIDATED block (optimistic sync)
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%rcx)
    je      6f
    mov     %rax, %rsi                      # is_ancestor(store, proposer_boost_node, node)
    NODE    %rcx, %rbx, %rbp
    mov     BlockNode_slot(%rcx), %rdx
    mov     %rbx, %rdi
    ANCESTOR_AT (L)
    test    %rax, %rax
    jnz     7f
    cmp     %rbp, %rdx
    jne     6f
    lea     Store_balances_total(%rbx), %rdi
    lea     (Store_config + CONFIG_PROPOSER_SCORE_BOOST)(%rbx), %rsi
    lea     L(%rsp), %rdx
    call    lantern_committee_fraction
    test    %rax, %rax
    jnz     7f
    mov     L(%rsp), %rdx
    add     %rdx, %r12
    jc      9f
6:  mov     %r12, %rdx
    xor     %eax, %eax
7:  LEAVE (0 + 64)
8:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    LEAVE (0 + 64)
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE (0 + 64)
END_FUNCTION lantern_weight
.endif

SPEC_FUNCTION get_weight
    FRAME 16
    mov     %rdx, (%rsp)
    NEED_BALANCES %rdi, 8f
.if FORK >= FORK_GLOAS
    mov     8(%rsi), %rdx                   # the node and its payload status
.endif
    mov     (%rsi), %rsi
    call    lantern_weight
    test    %rax, %rax
    jnz     7f
    mov     (%rsp), %rcx
    mov     %rdx, (%rcx)
7:  UNFRAME 16
8:  mov     $LANTERN_NEED_JUSTIFIED_STATE, %eax
    UNFRAME 16
SPEC_END get_weight

/* ---------------------------------------------------------------- get_head */

.if FORK >= FORK_GLOAS
.if F_OVERFLOW_E != 1024 || F_OVERFLOW_F != 2048
.error "the gloas weights set F_OVERFLOW_E or F_OVERFLOW_F as (status + 1) << 10"
.endif

/* dst = F_FULLOK when the full node of the BlockNode at nd exists: its payload is verified and not INVALIDATED. Uses r10. */
.macro FULL_OK dst, nd
    xor     %r10d, %r10d
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(\nd)
    setne   %r10b
    mov     BlockNode_payload_verified(\nd), \dst
    and     %r10, \dst
    shl     $9, \dst                        # F_FULLOK
.endm

/*
 * (store, node index, current epoch, answer) -> status. Select the voting source
 * and check its epoch before walking to the finalized checkpoint. Even a failed
 * justification must propagate errors from the checkpoint walk.
 */
LOCAL_FUNCTION lantern_viable_leaf
    UNWIND_END_PROLOGUE
    mov     (%rdx), %r8
    mov     (%rsi), %r9
    imul    $BlockNode__mem, %r9, %r9
    mov     Store_blocks(%rdi), %r10
    add     %rdi, %r10
    add     %r10, %r9
    mov     BlockNode_slot(%r9), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     BlockNode_justified_checkpoint(%r9), %r10
    mov     BlockNode_unrealized_justified_checkpoint(%r9), %r9
    cmp     %rax, %r8
    cmova   %r9, %r10
    mov     $1, %r11d
    mov     Store_justified_checkpoint(%rdi), %rax
    test    %rax, %rax
    jz      3f
    cmp     %rax, %r10
    je      3f
    add     $2, %r10
    jc      4f
    cmp     %r8, %r10
    jae     3f
    xor     %r11d, %r11d
3:  lea     Store_finalized_checkpoint(%rdi), %rdx
    mov     (%rdx), %r9
    mov     %r9, %rax
    shl     $LOG2_SLOTS_PER_EPOCH, %r9
    shr     $(64 - LOG2_SLOTS_PER_EPOCH), %rax
    jnz     4f
    mov     Store_blocks(%rdi), %r10
    add     %rdi, %r10
    mov     (%rsi), %rsi
1:  imul    $BlockNode__mem, %rsi, %r8
    add     %r10, %r8
    cmp     %r9, BlockNode_slot(%r8)
    jbe     2f
    mov     BlockNode_parent(%r8), %rsi
    cmp     $-1, %rsi
    jne     1b
    mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    ret
4:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
2:  mov     (%r8), %rsi
    xor     8(%rdx), %rsi
    mov     8(%r8), %rdi
    xor     16(%rdx), %rdi
    or      %rdi, %rsi
    mov     16(%r8), %rdi
    xor     24(%rdx), %rdi
    or      %rdi, %rsi
    mov     24(%r8), %rdi
    xor     32(%rdx), %rdi
    or      %rdi, %rsi
    sete    %al
    cmpq    $0, (%rdx)
    cmove   %r11, %rax
    and     %r11, %rax
    mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_viable_leaf

/*
 * get_filtered_node_tree(store rdi) from (justified, PENDING), with scratch rsi of S(1) for the node
 * count: rax = status, rdx = the flags of each node at the end of scratch (F_VIABLE: its pending node is
 * in the tree, F_VIABLE_E and F_VIABLE_F: its empty and full nodes), rcx = the justified node.
 * rbx store, rbp flags, r12 node count, r13 nodes, r14 i, r15 the leaf check of node i (-1 before it
 * is made); S7 justified node, S8 current epoch.
 */
LOCAL_FUNCTION lantern_filter_tree
    ENTER ((16 + 16) + 64)
    mov     %rdi, %rbx
    mov     (Store_blocks + 8)(%rbx), %r12
    mov     (%rsi), %rax                    # scratch: the flags at its end
    lea     (,%r12,8), %rcx
    lea     LIST_FIXED(%rcx), %rdx
    MOVQ    %r8, LANTERN_SCRATCH_FIXED
    add     %r8, %rdx
    cmp     %rdx, %rax
    jb      9f
    sub     %rcx, %rax
    lea     (%rsi,%rax), %rbp
    mov     Store_blocks(%rbx), %r13
    add     %rbx, %r13
    mov     %rbx, %rdi
    lea     (Store_justified_checkpoint + Checkpoint_root)(%rbx), %rsi
    FIND_STORE_NODE (L + (16 + 16))
    cmp     $-1, %rax
    je      8f
    mov     %rax, S7(%rsp)
    STORE_SLOT %rbx, 10f
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # get_current_store_epoch(store)
    mov     %rax, S8(%rsp)
    mov     %rbp, %rdi
    lea     (,%r12,8), %rsi
    ZERO_SPAN %rdi, %rsi, (L + 16)
    mov     S7(%rsp), %rax                  # the nodes below (justified, PENDING): parents come first
    imul    $BlockNode__mem, %rax, %rcx
    add     %r13, %rcx
    FULL_OK %rdx, %rcx
    or      $F_SUBTREE, %rdx
    mov     %rdx, (%rbp,%rax,8)
    lea     1(%rax), %r14
1:  cmp     %r12, %r14
    jae     2f
    imul    $BlockNode__mem, %r14, %rcx
    add     %r13, %rcx
    mov     BlockNode_parent(%rcx), %rdx
    cmp     $-1, %rdx
    je      15f
    mov     (%rbp,%rdx,8), %rax             # the parent's flags
    test    $F_SUBTREE, %al
    jz      15f
    cmpq    $PAYLOAD_STATUS_FULL, BlockNode_parent_payload(%rcx)    # get_node_children of the parent's empty or full node
    jne     11f
    test    $F_FULLOK, %eax
    jz      15f                             # no full node: verified, and not removed (optimistic sync)
    or      $F_HAS_F, %rax
    jmp     12f
11: or      $F_CHILD, %rax
12: mov     %rax, (%rbp,%rdx,8)
    FULL_OK %rax, %rcx
    or      $F_SUBTREE, %rax
    mov     %rax, (%rbp,%r14,8)
15: inc     %r14
    jmp     1b
2:  lea     -1(%r12), %r14                  # filter_node_tree: children come before their parent
3:  cmp     S7(%rsp), %r14
    jl      6f
    mov     (%rbp,%r14,8), %rax
    test    $F_SUBTREE, %al
    jz      5f
    mov     $-1, %r15
    test    $F_CHILD, %al                   # the empty node: viable when a child is, or a viable leaf
    jz      31f
    test    $F_CHILD_VIABLE, %al
    jz      33f
    jmp     32f
31: mov     %rbx, %rdi
    mov     %r14, L(%rsp)
    lea     L(%rsp), %rsi
    lea     S8(%rsp), %rdx
    lea     (L + 8)(%rsp), %rcx
    call    lantern_viable_leaf
    test    %rax, %rax
    jnz     7f
    mov     (L + 8)(%rsp), %r15
    mov     (%rbp,%r14,8), %rax
    test    %r15, %r15
    jz      33f
32: or      $F_VIABLE_E, %rax
33: test    $F_FULLOK, %eax                 # the full node, when it exists: the same
    jz      36f
    test    $F_HAS_F, %al
    jz      34f
    test    $F_FCHILD_VIABLE, %al
    jz      36f
    jmp     35f
34: cmp     $-1, %r15
    jne     341f
    mov     %rax, (%rbp,%r14,8)
    mov     %rbx, %rdi
    mov     %r14, L(%rsp)
    lea     L(%rsp), %rsi
    lea     S8(%rsp), %rdx
    lea     (L + 8)(%rsp), %rcx
    call    lantern_viable_leaf
    test    %rax, %rax
    jnz     7f
    mov     (L + 8)(%rsp), %r15
    mov     (%rbp,%r14,8), %rax
341: test   %r15, %r15
    jz      36f
35: or      $F_VIABLE_F, %rax
36: test    $(F_VIABLE_E | F_VIABLE_F), %eax    # the pending node: viable when one of its two is; so is the parent's
    jz      4f
    or      $F_VIABLE, %rax
    cmp     S7(%rsp), %r14
    je      4f
    imul    $BlockNode__mem, %r14, %rcx
    add     %r13, %rcx
    mov     BlockNode_parent(%rcx), %rdx
    mov     $F_CHILD_VIABLE, %esi
    mov     $F_FCHILD_VIABLE, %edi
    cmpq    $PAYLOAD_STATUS_FULL, BlockNode_parent_payload(%rcx)
    cmove   %rdi, %rsi
    or      %rsi, (%rbp,%rdx,8)
4:  mov     %rax, (%rbp,%r14,8)
5:  dec     %r14
    jmp     3b
6:  mov     %rbp, %rdx
    mov     S7(%rsp), %rcx
    xor     %eax, %eax
7:  LEAVE ((16 + 16) + 64)
8:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    LEAVE ((16 + 16) + 64)
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE ((16 + 16) + 64)
10: mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE ((16 + 16) + 64)
END_FUNCTION lantern_filter_tree

/*
 * The weights of all nodes at once (fork-choice.md, lantern_get_head): store rdi, weights rsi (24 bytes a
 * node: the get_weight of its pending, empty and full nodes, before is_previous_slot_payload_decision)
 * and flags rdx: rax = the status of the proposer boost. A sum past 2^64 - 1 sets F_OVERFLOW, F_OVERFLOW_E
 * or F_OVERFLOW_F in the node's flags. rbx store, rbp flags, r12 node count, r13 nodes, r14 i,
 * r15 the weights; S7 the boosted node. Locals: L the status of the boost.
 */
LOCAL_FUNCTION lantern_weights
    ENTER ((16 + 16) + 64)
    mov     %rdi, %rbx
    mov     %rsi, %r15
    mov     %rdx, %rbp
    mov     (Store_blocks + 8)(%rbx), %r12
    mov     Store_blocks(%rbx), %r13
    add     %rbx, %r13
    mov     %r15, %rdi
    imul    $24, %r12, %rsi
    ZERO_SPAN %rdi, %rsi, (L + 16)
    PART    %rcx, %r8, %rbx, Store_validators   # each counted latest message, on its supported node
1:  test    %r8, %r8
    jz      3f
    dec     %r8
    mov     StoreValidator_flags(%rcx), %r9
    mov     %r9d, %eax
    and     $(STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING), %eax
    cmp     $STORE_ACTIVE_UNSLASHED, %eax   # unslashed and active, not equivocating
    jne     2f
    mov     StoreValidator_latest_node(%rcx), %rax
    cmp     $-1, %rax
    je      2f
    imul    $BlockNode__mem, %rax, %rdx
    add     %r13, %rdx
    mov     $PAYLOAD_STATUS_PENDING, %esi   # get_supported_node
    mov     StoreValidator_latest_epoch(%rcx), %r10
    cmp     %r10, BlockNode_slot(%rdx)
    jae     11f
    mov     %r9d, %esi
    shr     $3, %esi
    and     $1, %esi
11: mov     BlockNode_payload_parent(%rdx), %r10    # not below a removed full node (optimistic sync)
    cmp     $-1, %r10
    je      12f
    imul    $BlockNode__mem, %r10, %r10
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%r13,%r10)
    je      2f
12: cmp     $PAYLOAD_STATUS_FULL, %esi      # nor the full node of an INVALIDATED payload
    jne     13f
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%rdx)
    je      2f
13: mov     StoreValidator_effective_balance(%rcx), %r9
    imul    $24, %rax, %r10
    add     %r15, %r10
    add     %r9, (%r10)                     # the pending node
    jnc     14f
    orq     $F_OVERFLOW, (%rbp,%rax,8)
14: cmp     $PAYLOAD_STATUS_PENDING, %esi   # and the empty or full node
    je      2f
    add     %r9, 8(%r10,%rsi,8)
    jnc     2f
    lea     1(%rsi), %r9
    shl     $10, %r9                        # F_OVERFLOW_E or F_OVERFLOW_F
    or      %r9, (%rbp,%rax,8)
2:  add     $StoreValidator__mem, %rcx
    jmp     1b
3:  lea     -1(%r12), %r14                  # from the last node to the first: onto the parent's nodes
31: test    %r14, %r14
    jz      4f
    imul    $BlockNode__mem, %r14, %rcx
    add     %r13, %rcx
    mov     BlockNode_parent(%rcx), %rdx
    cmp     $-1, %rdx
    je      35f
    imul    $24, %r14, %rsi
    mov     (%r15,%rsi), %rsi               # the subtree's sum
    mov     (%rbp,%r14,8), %r9
    and     $F_OVERFLOW, %r9d
    imul    $24, %rdx, %r10
    add     %r15, %r10
    or      %r9, (%rbp,%rdx,8)
    add     %rsi, (%r10)
    jnc     32f
    orq     $F_OVERFLOW, (%rbp,%rdx,8)
32: mov     BlockNode_parent_payload(%rcx), %rax    # the parent's empty or full node
    add     %rsi, 8(%r10,%rax,8)
    jc      33f
    test    %r9, %r9
    jz      35f
33: lea     1(%rax), %r9
    shl     $10, %r9                        # F_OVERFLOW_E or F_OVERFLOW_F
    or      %r9, (%rbp,%rdx,8)
35: dec     %r14
    jmp     31b
4:  movq    $0, L(%rsp)                     # the proposer boost: should_apply_proposer_boost
    lea     Store_proposer_boost_root(%rbx), %rsi
    mov     (%rsi), %rax
    or      8(%rsi), %rax
    or      16(%rsi), %rax
    or      24(%rsi), %rax
    jz      60f
    mov     %rbx, %rdi
    FIND_STORE_NODE (L + (16 + 16))
    cmp     $-1, %rax
    je      59f
    mov     %rax, S7(%rsp)
    NODE    %rcx, %rbx, %rax                # no boost from a removed node (optimistic sync)
    mov     BlockNode_payload_parent(%rcx), %rdx
    cmp     $-1, %rdx
    je      41f
    NODE    %rsi, %rbx, %rdx
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%rsi)
    je      60f
41: mov     BlockNode_parent(%rcx), %rdx
    cmp     $-1, %rdx
    je      59f
    NODE    %rsi, %rbx, %rdx
    mov     BlockNode_slot(%rsi), %rax
    inc     %rax
    cmp     BlockNode_slot(%rcx), %rax
    jb      45f                             # parent.slot + 1 < slot: apply
    testq   $F_OVERFLOW, (%rbp,%rdx,8)      # else is_head_weak, with the parent's pending score
    jz      43f
    movq    $LANTERN_INVALID_OVERFLOW, L(%rsp)
    jmp     60f
43: mov     %rsi, (L + 24)(%rsp)
    imul    $24, %rdx, %rdx
    mov     (%r15,%rdx), %rdx
    mov     %rdx, (L + 16)(%rsp)
    lea     Store_balances_total(%rbx), %rdi
    lea     (Store_config + CONFIG_REORG_HEAD_WEIGHT_THRESHOLD)(%rbx), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_committee_fraction
    test    %rax, %rax
    jz      471f
    mov     %rax, L(%rsp)
    jmp     60f
471: lea     (L + 8)(%rsp), %rdx
    mov     (L + 24)(%rsp), %rsi
    lea     (L + 32)(%rsp), %rcx
    mov     %rbx, %rdi
    call    lantern_boost_applies
    test    %rax, %rax
    jz      44f
    mov     %rax, L(%rsp)
    jmp     60f
44: mov     (L + 32)(%rsp), %rdx
    test    %rdx, %rdx
    jz      60f
45: lea     Store_balances_total(%rbx), %rdi
    lea     (Store_config + CONFIG_PROPOSER_SCORE_BOOST)(%rbx), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_committee_fraction
    test    %rax, %rax
    jz      46f
    mov     %rax, L(%rsp)
    jmp     60f
46: mov     (L + 8)(%rsp), %rdx
    mov     S7(%rsp), %r14                  # the boosted pending node, and each node it descends from
    imul    $24, %r14, %rax
    add     %rdx, (%r15,%rax)
    jnc     48f
    orq     $F_OVERFLOW, (%rbp,%r14,8)
48: imul    $BlockNode__mem, %r14, %rcx
    add     %r13, %rcx
    mov     BlockNode_parent(%rcx), %rsi
    cmp     $-1, %rsi
    je      60f
    mov     BlockNode_parent_payload(%rcx), %r9
    imul    $24, %rsi, %r10
    add     %r15, %r10
    add     %rdx, (%r10)
    jnc     481f
    orq     $F_OVERFLOW, (%rbp,%rsi,8)
481: add    %rdx, 8(%r10,%r9,8)
    jnc     482f
    lea     1(%r9), %rax
    shl     $10, %rax                       # F_OVERFLOW_E or F_OVERFLOW_F
    or      %rax, (%rbp,%rsi,8)
482: mov    %rsi, %r14
    jmp     48b
59: movq    $LANTERN_INVALID_UNKNOWN_BLOCK, L(%rsp)
60: mov     L(%rsp), %rax
    LEAVE ((16 + 16) + 64)
END_FUNCTION lantern_weights

/*
 * For node (r15, status s) of lantern_head: rdx = get_weight, rcx = get_payload_status_tiebreaker; a
 * failure goes to 7f with rax set, an overflow to 8f.
 */
.macro EF_KEY s
    imul    $BlockNode__mem, %r15, %rax
    mov     BlockNode_slot(%r13,%rax), %rax
    inc     %rax
    jz      10f
    cmp     ((L + 256) + 8)(%rsp), %rax
    jne     91f
    xor     %edx, %edx                      # is_previous_slot_payload_decision: weight 0
    .if \s == PAYLOAD_STATUS_EMPTY
    mov     $1, %ecx
    .else
    /* L+0 vote or lookup, L+192 decision, L+232 result, L+240 node. */
    NODE    %rdi, %rbx, %r15
    mov     %rdi, 272(%rsp)
    mov     BlockNode_payload_verified(%rdi), %rax
    mov     %rax, 224(%rsp)
    xor     %ecx, %ecx
    mov     %rcx, 232(%rsp)
    mov     %rcx, 240(%rsp)
    mov     %rcx, 248(%rsp)
    mov     %rcx, 256(%rsp)
    test    %rax, %rax
    jz      89f
    mov     272(%rsp), %rdi
    CHECK_PTC L, BlockNode_timeliness_set, 1
    mov     %rax, 232(%rsp)
    mov     272(%rsp), %rdi
    CHECK_PTC L, BlockNode_availability_set, 1
    mov     %rax, 240(%rsp)
    test    232(%rsp), %rax
    jnz     89f
    lea     Store_proposer_boost_root(%rbx), %rsi
    mov     (%rsi), %rax
    or      8(%rsi), %rax
    or      16(%rsi), %rax
    or      24(%rsi), %rax
    jz      89f
    mov     %rbx, %rdi
    FIND_STORE_NODE L
    cmp     $-1, %rax
    jne     88f
    mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    jmp     7f
88: NODE    %rcx, %rbx, %rax
    lea     BlockNode_parent_root(%rcx), %rsi
    mov     272(%rsp), %rdi
    NE32    %rsi, %rdi, 89f
    movq    $1, 248(%rsp)
    cmpq    $PAYLOAD_STATUS_FULL, BlockNode_parent_payload(%rcx)
    sete    256(%rsp)
89: lea     224(%rsp), %rdi
    lea     264(%rsp), %rsi
    call    lantern_should_extend_payload
    test    %rax, %rax
    jnz     7f
    mov     264(%rsp), %rdx
    lea     (%rdx,%rdx), %rcx
    xor     %edx, %edx
    .endif
    jmp     92f
91: mov     (L + 256)(%rsp), %rax                   # a failure of the boost
    test    %rax, %rax
    jnz     7f
    testq   $(F_OVERFLOW_E << \s), (%rbp,%r15,8)
    jnz     8f
    imul    $24, %r15, %rax
    add     S8(%rsp), %rax
    mov     (8 + 8 * \s)(%rax), %rdx
    mov     $\s, %ecx
92:
.endm

/*
 * get_head(store rdi) with scratch rsi of S(4) for the node count: rax = status, rdx = the head node, rcx its
 * payload status, with the weights of lantern_weights. rbx store, rbp flags, r12 node count, r13 nodes,
 * r14 i, r15 head; S7 justified node, S8 the weights, S9 the best child, S10 the head's payload status.
 * Locals: (L + 256) the status of the boost, (L + 256)+8 current slot, (L + 256)+16 the best key (weight, tiebreaker).
 */
LOCAL_FUNCTION lantern_head
    ENTER 288
    mov     %rdi, %rbx
    mov     (Store_blocks + 8)(%rbx), %r12
    mov     (%rsi), %rax                    # the weights: 24 bytes a node, before lantern_filter_tree's flags
    mov     %r12, %rcx
    shl     $5, %rcx
    lea     (LIST_FIXED + LANTERN_SCRATCH_FIXED)(%rcx), %rdx
    cmp     %rdx, %rax
    jb      9f
    sub     %rcx, %rax
    add     %rsi, %rax
    mov     %rax, S8(%rsp)
    mov     %rbx, %rdi
    call    lantern_filter_tree             # nodes = get_filtered_node_tree(store)
    test    %rax, %rax
    jnz     7f
    mov     %rdx, %rbp
    mov     %rcx, S7(%rsp)
    mov     Store_blocks(%rbx), %r13
    add     %rbx, %r13
    testq   $F_VIABLE, (%rbp,%rcx,8)
    jnz     1f
    mov     %rcx, %rdx                      # no viable node: the justified node's empty node
    mov     $PAYLOAD_STATUS_EMPTY, %ecx
    xor     %eax, %eax
    LEAVE 288
1:  STORE_SLOT %rbx, 10f
    mov     %rax, ((L + 256) + 8)(%rsp)
    mov     %rbx, %rdi                      # the weights of all nodes at once
    mov     S8(%rsp), %rsi
    mov     %rbp, %rdx
    call    lantern_weights
    mov     %rax, (L + 256)(%rsp)
    mov     S7(%rsp), %r15                  # head = (justified, PENDING)
    movq    $PAYLOAD_STATUS_PENDING, S10(%rsp)
60: cmpq    $PAYLOAD_STATUS_PENDING, S10(%rsp)
    jne     70f
    movq    $-1, S9(%rsp)                   # a pending head: its empty, then its full node, in nodes
    testq   $F_VIABLE_E, (%rbp,%r15,8)
    jz      61f
    EF_KEY  PAYLOAD_STATUS_EMPTY
    movq    $PAYLOAD_STATUS_EMPTY, S9(%rsp)
    mov     %rdx, ((L + 256) + 16)(%rsp)
    mov     %rcx, ((L + 256) + 24)(%rsp)
61: testq   $F_VIABLE_F, (%rbp,%r15,8)
    jz      63f
    EF_KEY  PAYLOAD_STATUS_FULL
    cmpq    $-1, S9(%rsp)
    je      62f
    cmp     ((L + 256) + 16)(%rsp), %rdx            # max by (weight, root, tiebreaker): the first of equal keys
    ja      62f
    jb      63f
    cmp     ((L + 256) + 24)(%rsp), %rcx
    jbe     63f
62: movq    $PAYLOAD_STATUS_FULL, S9(%rsp)
63: mov     S9(%rsp), %rax
    cmp     $-1, %rax
    je      66f
    mov     %rax, S10(%rsp)
    jmp     60b
70: movq    $-1, S9(%rsp)                   # an empty or full head: the pending children on it, in nodes
    lea     1(%r15), %r14
71: cmp     %r12, %r14
    jae     75f
    imul    $BlockNode__mem, %r14, %rcx
    add     %r13, %rcx
    cmp     %r15, BlockNode_parent(%rcx)
    jne     74f
    mov     S10(%rsp), %rax
    cmp     %rax, BlockNode_parent_payload(%rcx)
    jne     74f
    mov     (%rbp,%r14,8), %r8
    test    $F_VIABLE, %r8b
    jz      74f
    mov     (L + 256)(%rsp), %rax                   # its weight: a failure of the boost, or a sum past 2^64 - 1
    test    %rax, %rax
    jnz     7f
    test    $F_OVERFLOW, %r8b
    jnz     8f
    imul    $24, %r14, %rdx
    add     S8(%rsp), %rdx
    mov     (%rdx), %rdx
    cmpq    $-1, S9(%rsp)
    je      73f
    cmp     ((L + 256) + 16)(%rsp), %rdx            # max by (weight, root)
    ja      73f
    jb      74f
    mov     S9(%rsp), %rsi
    imul    $BlockNode__mem, %rsi, %rsi
    add     %r13, %rsi
    ROOT_GT %rcx, %rsi, 73f, 74f
73: mov     %r14, S9(%rsp)
    mov     %rdx, ((L + 256) + 16)(%rsp)
74: inc     %r14
    jmp     71b
75: mov     S9(%rsp), %rax
    cmp     $-1, %rax
    je      66f
    mov     %rax, %r15
    movq    $PAYLOAD_STATUS_PENDING, S10(%rsp)
    jmp     60b
66: mov     %r15, %rdx
    mov     S10(%rsp), %rcx
    xor     %eax, %eax
7:  LEAVE 288
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 288
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 288
10: mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 288
END_FUNCTION lantern_head
.else
/*
 * get_filtered_node_tree(store rdi), with scratch rsi of S(1) for the node count: rax = status,
 * rdx = the flags of each node at the end of scratch (F_VIABLE: in the tree), rcx = the justified node.
 * rbx store, rbp flags, r12 node count, r13 nodes, r14 i; S7 justified node, S8 current epoch,
 * S9 correct_justified.
 */
LOCAL_FUNCTION lantern_filter_tree
    ENTER ((16 + 16) + 64)
    mov     %rdi, %rbx
    mov     (Store_blocks + 8)(%rbx), %r12
    mov     (%rsi), %rax                    # scratch: the flags at its end
    lea     (,%r12,8), %rcx
    lea     LIST_FIXED(%rcx), %rdx
    MOVQ    %r8, LANTERN_SCRATCH_FIXED
    add     %r8, %rdx
    cmp     %rdx, %rax
    jb      9f
    sub     %rcx, %rax
    lea     (%rsi,%rax), %rbp
    mov     Store_blocks(%rbx), %r13
    add     %rbx, %r13
    mov     %rbx, %rdi
    lea     (Store_justified_checkpoint + Checkpoint_root)(%rbx), %rsi
    FIND_STORE_NODE (L + (16 + 16))
    cmp     $-1, %rax
    je      8f
    mov     %rax, S7(%rsp)
    STORE_SLOT %rbx, 10f
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # get_current_store_epoch(store)
    mov     %rax, S8(%rsp)
    mov     %rbp, %rdi
    lea     (,%r12,8), %rsi
    ZERO_SPAN %rdi, %rsi, (L + 16)
    mov     S7(%rsp), %rax                  # the subtree of the justified node: parents come first
    movq    $F_SUBTREE, (%rbp,%rax,8)
    lea     1(%rax), %r14
1:  cmp     %r12, %r14
    jae     2f
    imul    $BlockNode__mem, %r14, %rcx
    mov     BlockNode_parent(%r13,%rcx), %rdx
    cmp     $-1, %rdx
    je      15f
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%r13,%rcx)
    je      15f                             # removed from fork choice (optimistic sync)
    testq   $F_SUBTREE, (%rbp,%rdx,8)
    jz      15f
    orq     $F_CHILD, (%rbp,%rdx,8)
    movq    $F_SUBTREE, (%rbp,%r14,8)
15: inc     %r14
    jmp     1b
2:  lea     -1(%r12), %r14                  # filter_node_tree: children come before their parent
3:  cmp     S7(%rsp), %r14
    jl      6f
    mov     (%rbp,%r14,8), %rax
    test    $F_SUBTREE, %al
    jz      5f
    test    $F_CHILD, %al
    jz      31f
    test    $F_CHILD_VIABLE, %al            # with children: viable when a child is
    jz      5f
    jmp     4f
31: imul    $BlockNode__mem, %r14, %rcx     # a leaf
    add     %r13, %rcx
    mov     BlockNode_slot(%rcx), %rdx      # voting_source = get_voting_source(store, node.root)
    shr     $LOG2_SLOTS_PER_EPOCH, %rdx
    lea     BlockNode_justified_checkpoint(%rcx), %rsi
    lea     BlockNode_unrealized_justified_checkpoint(%rcx), %rdi
    cmp     %rdx, S8(%rsp)                  # current_epoch > block_epoch: the pulled up source
    cmova   %rdi, %rsi
    mov     Checkpoint_epoch(%rsi), %rsi
    movq    $1, S9(%rsp)                    # correct_justified
    mov     (Store_justified_checkpoint + Checkpoint_epoch)(%rbx), %rdx
    test    %rdx, %rdx                      # store.justified_checkpoint.epoch == GENESIS_EPOCH
    jz      34f
    cmp     %rdx, %rsi
    je      34f
    add     $2, %rsi                        # voting_source.epoch + 2 >= current_epoch
    jc      10f
    cmp     S8(%rsp), %rsi
    jae     34f
    movq    $0, S9(%rsp)
34: mov     %rbx, %rdi                      # finalized_checkpoint_block
    mov     %r14, %rsi
    mov     (Store_finalized_checkpoint + Checkpoint_epoch)(%rbx), %rdx
    CHECKPOINT_AT (L + 32), 7f
    cmpq    $0, (Store_finalized_checkpoint + Checkpoint_epoch)(%rbx)
    je      35f                             # correct_finalized
    NODE    %rcx, %rbx, %rdx
    lea     (Store_finalized_checkpoint + Checkpoint_root)(%rbx), %rsi
    NE32    %rcx, %rsi, 5f
35: cmpq    $0, S9(%rsp)
    je      5f
4:  orq     $F_VIABLE, (%rbp,%r14,8)        # viable: so is its parent
    cmp     S7(%rsp), %r14
    je      5f
    imul    $BlockNode__mem, %r14, %rcx
    mov     BlockNode_parent(%r13,%rcx), %rdx
    orq     $F_CHILD_VIABLE, (%rbp,%rdx,8)
5:  dec     %r14
    jmp     3b
6:  mov     %rbp, %rdx
    mov     S7(%rsp), %rcx
    xor     %eax, %eax
7:  LEAVE ((16 + 16) + 64)
8:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    LEAVE ((16 + 16) + 64)
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE ((16 + 16) + 64)
10: mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE ((16 + 16) + 64)
END_FUNCTION lantern_filter_tree

/*
 * The weights of all nodes at once (fork-choice.md, lantern_get_head): store rdi, weights rsi
 * and flags rdx, 8 bytes a node: rax = the status of the proposer boost, LANTERN_OK or a failure
 * of its node or get_proposer_score. Each weight is get_weight of its node; a sum past 2^64 - 1
 * sets F_OVERFLOW in the flags of the node and of each node above it. rbx store, rbp flags, r12
 * node count, r13 nodes, r14 i, S8 the weights. Locals: L the status of the boost.
 */
LOCAL_FUNCTION lantern_weights
    ENTER ((16 + 16) + 64)
    mov     %rdi, %rbx
    mov     %rsi, S8(%rsp)
    mov     %rdx, %rbp
    mov     (Store_blocks + 8)(%rbx), %r12
    mov     Store_blocks(%rbx), %r13
    add     %rbx, %r13
    mov     %rsi, %rdi
    mov     %r12, %rsi
    shl     $3, %rsi
    ZERO_SPAN %rdi, %rsi, (L + 16)
    PART    %rcx, %r10, %rbx, Store_validators  # each counted latest message, on its node
    mov     S8(%rsp), %r11
1:  test    %r10, %r10
    jz      3f
    dec     %r10
    mov     StoreValidator_flags(%rcx), %rax
    and     $(STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING), %eax
    cmp     $STORE_ACTIVE_UNSLASHED, %eax   # unslashed and active, not equivocating
    jne     2f
    mov     StoreValidator_latest_node(%rcx), %rax
    cmp     $-1, %rax
    je      2f
    imul    $BlockNode__mem, %rax, %rdx     # not a vote for an INVALIDATED block (optimistic sync)
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%r13,%rdx)
    je      2f
    mov     StoreValidator_effective_balance(%rcx), %rdx
    add     %rdx, (%r11,%rax,8)
    jnc     2f
    orq     $F_OVERFLOW, (%rbp,%rax,8)
2:  add     $StoreValidator__mem, %rcx
    jmp     1b
3:  movq    $0, L(%rsp)                     # the proposer boost, on its node
    lea     Store_proposer_boost_root(%rbx), %rsi
    mov     (%rsi), %rax
    or      8(%rsi), %rax
    or      16(%rsi), %rax
    or      24(%rsi), %rax
    jz      4f
    mov     %rbx, %rdi
    FIND_STORE_NODE (L + (16 + 16))
    cmp     $-1, %rax
    jne     31f
    movq    $LANTERN_INVALID_UNKNOWN_BLOCK, L(%rsp)
    jmp     4f
31: mov     %rax, %r14
    imul    $BlockNode__mem, %r14, %rcx     # no boost from an INVALIDATED block (optimistic sync)
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%r13,%rcx)
    je      4f
    lea     Store_balances_total(%rbx), %rdi
    lea     (Store_config + CONFIG_PROPOSER_SCORE_BOOST)(%rbx), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_committee_fraction
    test    %rax, %rax
    jz      32f
    mov     %rax, L(%rsp)
    jmp     4f
32: mov     (L + 8)(%rsp), %rdx
    mov     S8(%rsp), %rax
    add     %rdx, (%rax,%r14,8)
    jnc     4f
    orq     $F_OVERFLOW, (%rbp,%r14,8)
4:  lea     -1(%r12), %r14                  # from the last node to the first: onto the parent
    mov     S8(%rsp), %r11
41: test    %r14, %r14
    jz      60f
    imul    $BlockNode__mem, %r14, %rcx
    mov     BlockNode_parent(%r13,%rcx), %rcx
    cmp     $-1, %rcx
    je      44f
    mov     (%rbp,%r14,8), %rax
    and     $F_OVERFLOW, %eax
    or      %rax, (%rbp,%rcx,8)
    mov     (%r11,%r14,8), %rax
    add     %rax, (%r11,%rcx,8)
    jnc     44f
    orq     $F_OVERFLOW, (%rbp,%rcx,8)
44: dec     %r14
    jmp     41b
60: mov     L(%rsp), %rax
    LEAVE ((16 + 16) + 64)
END_FUNCTION lantern_weights

/*
 * rax = status, rdx = get_head(store rdi), with scratch rsi of S(2) for the node count. The
 * weights of all nodes at once (fork-choice.md, lantern_get_head): each latest message's balance on
 * its node, the boost on the boost node, then each node's weight onto its parent's.
 * rbx store, rbp flags, r12 node count, r13 nodes, r14 i, r15 head; S7 justified node, S8 the
 * weights, S9 best child, S10 best weight. Locals: L the status of the boost.
 */
LOCAL_FUNCTION lantern_head
    ENTER 16
    mov     %rdi, %rbx
    mov     (Store_blocks + 8)(%rbx), %r12
    mov     (%rsi), %rax                    # the weights: 8 bytes a node, before lantern_filter_tree's flags
    mov     %r12, %rcx
    shl     $4, %rcx
    lea     (LIST_FIXED + LANTERN_SCRATCH_FIXED)(%rcx), %rdx
    cmp     %rdx, %rax
    jb      9f
    mov     %r12, %rcx
    shl     $4, %rcx
    sub     %rcx, %rax
    add     %rsi, %rax
    mov     %rax, S8(%rsp)
    mov     %rbx, %rdi
    call    lantern_filter_tree                     # nodes = get_filtered_node_tree(store)
    test    %rax, %rax
    jnz     7f
    mov     %rdx, %rbp
    mov     %rcx, S7(%rsp)
    mov     Store_blocks(%rbx), %r13
    add     %rbx, %r13
    mov     %rbx, %rdi                      # the weights of all nodes at once
    mov     S8(%rsp), %rsi
    mov     %rbp, %rdx
    call    lantern_weights
    mov     %rax, L(%rsp)
60: mov     S7(%rsp), %r15                  # head = the justified node
61: movq    $-1, S9(%rsp)                   # the best child so far
    movq    $0, S10(%rsp)
    lea     1(%r15), %r14
62: cmp     %r12, %r14
    jae     65f
    imul    $BlockNode__mem, %r14, %rcx
    cmp     %r15, BlockNode_parent(%r13,%rcx)
    jne     64f
    testq   $F_VIABLE, (%rbp,%r14,8)        # a child in nodes
    jz      64f
    mov     L(%rsp), %rax                   # its weight: a failure of the boost, or a sum past 2^64 - 1
    test    %rax, %rax
    jnz     7f
    testq   $F_OVERFLOW, (%rbp,%r14,8)
    jnz     8f
    mov     S8(%rsp), %rdx
    mov     (%rdx,%r14,8), %rdx
    cmpq    $-1, S9(%rsp)
    je      63f
    cmp     S10(%rsp), %rdx                 # max by (weight, root)
    ja      63f
    jb      64f
    imul    $BlockNode__mem, %r14, %rcx
    add     %r13, %rcx
    mov     S9(%rsp), %rsi
    imul    $BlockNode__mem, %rsi, %rsi
    add     %r13, %rsi
    ROOT_GT %rcx, %rsi, 63f, 64f
63: mov     %r14, S9(%rsp)
    mov     %rdx, S10(%rsp)
64: inc     %r14
    jmp     62b
65: mov     S9(%rsp), %rax
    cmp     $-1, %rax
    je      66f
    mov     %rax, %r15
    jmp     61b
66: mov     %r15, %rdx
    xor     %eax, %eax
7:  LEAVE 16
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
END_FUNCTION lantern_head
.endif

/* rbx store, rbp out. */
SPEC_FUNCTION get_filtered_node_tree
    ENTER 0
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    call    lantern_filter_tree
    test    %rax, %rax
    jnz     7f
    mov     (Store_blocks + 8)(%rbx), %rcx
    xor     %r8d, %r8d                      # the nodes in the tree
    xor     %r9d, %r9d
1:  cmp     %rcx, %r9
    jae     2f
    mov     (%rdx,%r9,8), %rax
.if FORK >= FORK_GLOAS
    mov     %rax, %rsi                      # its pending, empty and full nodes
    shr     $2, %rsi
    and     $1, %esi
    add     %rsi, %r8
    mov     %rax, %rsi
    shr     $7, %rsi
    and     $1, %esi
    add     %rsi, %r8
    shr     $8, %rax
    and     $1, %eax
    add     %rax, %r8
.else
    and     $F_VIABLE, %eax
    shr     $2, %eax
    add     %rax, %r8
.endif
    inc     %r9
    jmp     1b
.if FORK >= FORK_GLOAS
2:  mov     %r8, %rax                       # 16 bytes a ForkChoiceNode
    shl     $4, %rax
    add     $LIST_FIXED, %rax
.else
2:  lea     LIST_FIXED(,%r8,8), %rax
.endif
    cmp     %rax, (%rbp)
    jb      9f
    movq    $LIST_FIXED, LIST_OFFSET(%rbp)
    mov     %r8, LIST_COUNT(%rbp)
    lea     LIST_FIXED(%rbp), %rsi
    xor     %r9d, %r9d
3:  cmp     %rcx, %r9
    jae     4f
.if FORK >= FORK_GLOAS
    mov     (%rdx,%r9,8), %rax
    test    $F_VIABLE_E, %eax               # by (node, payload status): empty, full, pending
    jz      32f
    mov     %r9, (%rsi)
    movq    $PAYLOAD_STATUS_EMPTY, 8(%rsi)
    add     $16, %rsi
32: test    $F_VIABLE_F, %eax
    jz      33f
    mov     %r9, (%rsi)
    movq    $PAYLOAD_STATUS_FULL, 8(%rsi)
    add     $16, %rsi
33: test    $F_VIABLE, %eax
    jz      31f
    mov     %r9, (%rsi)
    movq    $PAYLOAD_STATUS_PENDING, 8(%rsi)
    add     $16, %rsi
.else
    testq   $F_VIABLE, (%rdx,%r9,8)
    jz      31f
    mov     %r9, (%rsi)
    add     $8, %rsi
.endif
31: inc     %r9
    jmp     3b
4:  xor     %eax, %eax
7:  LEAVE 0
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 0
SPEC_END get_filtered_node_tree

SPEC_FUNCTION get_head
    FRAME 16
    mov     %rdx, (%rsp)
    NEED_BALANCES %rdi, 8f
    call    lantern_head
    test    %rax, %rax
    jnz     7f
.if FORK >= FORK_GLOAS
    mov     (%rsp), %rsi
    mov     %rdx, (%rsi)                    # the node and its payload status
    mov     %rcx, 8(%rsi)
.else
    mov     (%rsp), %rcx
    mov     %rdx, (%rcx)
.endif
7:  UNFRAME 16
8:  mov     $LANTERN_NEED_JUSTIFIED_STATE, %eax
    UNFRAME 16
SPEC_END get_head

/* ---------------------------------------------------------------- Checkpoints and time */

/* lantern_update_checkpoints(store rdi, justified rsi, finalized rdx). A leaf; uses rax, r10, r11, xmm0, xmm1. */
LOCAL_FUNCTION lantern_update_checkpoints
    UNWIND_END_PROLOGUE
    lea     Store_justified_checkpoint(%rdi), %rax
    RAISE   %rax, %rsi
    lea     Store_finalized_checkpoint(%rdi), %rax
    RAISE   %rax, %rdx
    ret
END_FUNCTION lantern_update_checkpoints

/* lantern_update_unrealized_checkpoints(store rdi, justified rsi, finalized rdx). A leaf; uses rax, r10, r11, xmm0, xmm1. */
LOCAL_FUNCTION lantern_update_unrealized_checkpoints
    UNWIND_END_PROLOGUE
    lea     Store_unrealized_justified_checkpoint(%rdi), %rax
    RAISE   %rax, %rsi
    lea     Store_unrealized_finalized_checkpoint(%rdi), %rax
    RAISE   %rax, %rdx
    ret
END_FUNCTION lantern_update_unrealized_checkpoints

/* lantern_on_tick_per_slot(store rdi, time_ms rsi), with time_ms not before genesis_time_ms. A leaf. */
LOCAL_FUNCTION lantern_on_tick_per_slot
    UNWIND_END_PROLOGUE
    STORE_SLOT %rdi, 9f                     # previous_slot
    mov     %rax, %rcx
    mov     %rsi, Store_time_ms(%rdi)
    STORE_SLOT %rdi, 9f                     # current_slot
    cmp     %rcx, %rax
    jbe     9f
    pxor    %xmm0, %xmm0                    # a new slot: proposer_boost_root = Root()
    movdqu  %xmm0, Store_proposer_boost_root(%rdi)
    movdqu  %xmm0, (Store_proposer_boost_root + 16)(%rdi)
    test    $(SLOTS_PER_EPOCH - 1), %rax    # a new epoch: pull up the unrealized checkpoints
    jnz     9f
    lea     Store_unrealized_justified_checkpoint(%rdi), %rsi
    lea     Store_unrealized_finalized_checkpoint(%rdi), %rdx
    jmp     lantern_update_checkpoints
9:  ret
END_FUNCTION lantern_on_tick_per_slot

/* Catch-up ticks only reset the boost and raise checkpoints. Repeating
 * either effect is idempotent. Compare slot and epoch numbers directly. */
SPEC_FUNCTION on_tick
    UNWIND_END_PROLOGUE
    mov     (%rsi), %r8
    mov     Store_genesis_time_ms(%rdi), %rcx
    mov     Store_time_ms(%rdi), %rax
    mov     (Store_config + CONFIG_SLOT_DURATION_MS)(%rdi), %r10
    cmp     %rcx, %r8
    jb      8f
    cmp     %rcx, %rax
    jb      8f
    movq    $0, (%rdx)
    mov     %r8, Store_time_ms(%rdi)
    sub     %rcx, %rax
    xor     %edx, %edx
    div     %r10
    mov     %rax, %r9
    mov     %r8, %rax
    sub     %rcx, %rax
    xor     %edx, %edx
    div     %r10
    cmp     %rax, %r9
    jae     9f
    movq    $0, Store_proposer_boost_root(%rdi)
    movq    $0, (Store_proposer_boost_root + 8)(%rdi)
    movq    $0, (Store_proposer_boost_root + 16)(%rdi)
    movq    $0, (Store_proposer_boost_root + 24)(%rdi)
    shr     $LOG2_SLOTS_PER_EPOCH, %r9
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    cmp     %rax, %r9
    jae     9f
    mov     Store_justified_checkpoint(%rdi), %rcx
    mov     Store_unrealized_justified_checkpoint(%rdi), %rax
    cmp     %rax, %rcx
    jae     1f
    mov     %rax, Store_justified_checkpoint(%rdi)
    mov     (Store_unrealized_justified_checkpoint + 8)(%rdi), %rax
    mov     %rax, (Store_justified_checkpoint + 8)(%rdi)
    mov     (Store_unrealized_justified_checkpoint + 16)(%rdi), %rax
    mov     %rax, (Store_justified_checkpoint + 16)(%rdi)
    mov     (Store_unrealized_justified_checkpoint + 24)(%rdi), %rax
    mov     %rax, (Store_justified_checkpoint + 24)(%rdi)
    mov     (Store_unrealized_justified_checkpoint + 32)(%rdi), %rax
    mov     %rax, (Store_justified_checkpoint + 32)(%rdi)
1:  mov     Store_finalized_checkpoint(%rdi), %rcx
    mov     Store_unrealized_finalized_checkpoint(%rdi), %rax
    cmp     %rax, %rcx
    jae     9f
    mov     %rax, Store_finalized_checkpoint(%rdi)
    mov     (Store_unrealized_finalized_checkpoint + 8)(%rdi), %rax
    mov     %rax, (Store_finalized_checkpoint + 8)(%rdi)
    mov     (Store_unrealized_finalized_checkpoint + 16)(%rdi), %rax
    mov     %rax, (Store_finalized_checkpoint + 16)(%rdi)
    mov     (Store_unrealized_finalized_checkpoint + 24)(%rdi), %rax
    mov     %rax, (Store_finalized_checkpoint + 24)(%rdi)
    mov     (Store_unrealized_finalized_checkpoint + 32)(%rdi), %rax
    mov     %rax, (Store_finalized_checkpoint + 32)(%rdi)
9:  xor     %eax, %eax
    ret
8:  movq    $LANTERN_INVALID_OVERFLOW, (%rdx)
    xor     %eax, %eax
    ret
SPEC_END on_tick

/* ---------------------------------------------------------------- The store */

/*
 * rdi store, rsi state; r12 entries, r13 entry count, r14 validators, r15 validator count,
 * rcx epoch, rax total, rdx i, r8 cursor.
 */
SPEC_FUNCTION store_justified_checkpoint_state
    ENTER 0
    PART    %r12, %r13, %rdi, Store_validators
    PART    %r14, %r15, %rsi, BeaconState_validators
    cmp     %r13, %r15
    ja      9f
    mov     BeaconState_slot(%rsi), %rcx
    shr     $LOG2_SLOTS_PER_EPOCH, %rcx     # get_current_epoch(state)
    xor     %eax, %eax
    xor     %edx, %edx
    mov     %r14, %r8
1:  cmp     %r15, %rdx                      # get_total_balance of the active unslashed, before any change
    jae     2f
    ACTIVE_UNSLASHED %r9, %r8, %rcx
    test    %r9, %r9
    jz      11f
    add     Validator_effective_balance(%r8), %rax
    jc      8f
11: add     $Validator__mem, %r8
    inc     %rdx
    jmp     1b
2:  MOVQ    %r9, EFFECTIVE_BALANCE_INCREMENT
    cmp     %r9, %rax
    cmovb   %r9, %rax
    mov     %rax, Store_balances_total(%rdi)
    xor     %edx, %edx
3:  cmp     %r13, %rdx
    jae     5f
    mov     StoreValidator_flags(%r12), %rsi
    and     $(STORE_EQUIVOCATING | STORE_PAYLOAD_PRESENT | STORE_BOOST_COMMITTEE), %esi   # the flags of the store
    xor     %eax, %eax
    cmp     %r15, %rdx
    jae     4f
    ACTIVE_UNSLASHED %r9, %r14, %rcx
    or      $STORE_IN_REGISTRY, %rsi
    or      %r9, %rsi
    mov     Validator_effective_balance(%r14), %rax
    add     $Validator__mem, %r14
4:  mov     %rax, StoreValidator_effective_balance(%r12)
    mov     %rsi, StoreValidator_flags(%r12)
    add     $StoreValidator__mem, %r12
    inc     %rdx
    jmp     3b
5:  lea     Store_balances_checkpoint(%rdi), %rax
    lea     Store_justified_checkpoint(%rdi), %rcx
    COPY40  %rax, %rcx
    xor     %eax, %eax
    LEAVE 0
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 0
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 0
SPEC_END store_justified_checkpoint_state

/*
 * rbx anchor state, rbp anchor block, r12 config, r13 room, r14 scratch, r15 store;
 * S9 anchor epoch. Locals: L state root (32), L+32 anchor root (32), L+64 size.
 */
SPEC_FUNCTION get_forkchoice_store
    ENTER (80 + 16)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    cmpq    $0, (%r13)
    je      9f
    mov     8(%r13), %rax
    cmp     (BeaconState_validators + 8)(%rbx), %rax
    jb      9f
    mov     %r13, %rdi
    lea     (L + 64)(%rsp), %rsi
    CALL_GLOBAL lantern_store_size
    test    %rax, %rax
    jnz     9f
    mov     (L + 64)(%rsp), %rax
    cmp     %rax, (%r15)
    jb      9f
    MOVQ    %rax, LANTERN_SCRATCH_FIXED
    cmp     %rax, (%r14)
    jb      9f
    ADDRESS %rdi, lantern_type_BeaconState  # assert anchor_block.state_root == hash_tree_root(anchor_state)
    mov     %rbx, %rsi
    mov     %r14, %rdx
    lea     L(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
    lea     BeaconBlock_state_root(%rbp), %rax
    lea     L(%rsp), %rcx
    NE32    %rax, %rcx, 6f
    ADDRESS %rdi, lantern_type_BeaconBlock  # anchor_root = hash_tree_root(anchor_block)
    mov     %rbp, %rsi
    mov     %r14, %rdx
    lea     (L + 32)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
    mov     BeaconState_genesis_time(%rbx), %rax    # genesis_time_ms = seconds_to_milliseconds(genesis_time)
    mov     $1000, %ecx
    mul     %rcx
    jnc     1f
    mov     $-1, %rax                       # UINT64_MAX when it does not fit
1:  mov     %rax, %r8
    mov     BeaconState_slot(%rbx), %rax    # time_ms = compute_time_at_slot_ms(genesis_time_ms, anchor_state.slot)
    mov     %rax, %r9
    mulq    CONFIG_SLOT_DURATION_MS(%r12)
    jc      5f
    add     %r8, %rax
    jc      5f
    mov     %rax, Store_time_ms(%r15)
    mov     %r8, Store_genesis_time_ms(%r15)
    shr     $LOG2_SLOTS_PER_EPOCH, %r9      # anchor_epoch = get_current_epoch(anchor_state)
    mov     %r9, S9(%rsp)
    lea     (L + 32)(%rsp), %rcx            # the four checkpoints: (anchor_epoch, anchor_root)
    mov     %r9, Store_justified_checkpoint(%r15)
    lea     (Store_justified_checkpoint + Checkpoint_root)(%r15), %rax
    COPY32  %rax, %rcx
    mov     %r9, Store_finalized_checkpoint(%r15)
    lea     (Store_finalized_checkpoint + Checkpoint_root)(%r15), %rax
    COPY32  %rax, %rcx
    mov     %r9, Store_unrealized_justified_checkpoint(%r15)
    lea     (Store_unrealized_justified_checkpoint + Checkpoint_root)(%r15), %rax
    COPY32  %rax, %rcx
    mov     %r9, Store_unrealized_finalized_checkpoint(%r15)
    lea     (Store_unrealized_finalized_checkpoint + Checkpoint_root)(%r15), %rax
    COPY32  %rax, %rcx
    pxor    %xmm0, %xmm0
    movdqu  %xmm0, Store_proposer_boost_root(%r15)
    movdqu  %xmm0, (Store_proposer_boost_root + 16)(%r15)
    movq    $STORE_FIXED, Store_blocks(%r15)        # the parts: the anchor node, then the validators
    movq    $1, (Store_blocks + 8)(%r15)
    imul    $BlockNode__mem, (%r13), %rax
    add     $STORE_FIXED, %rax
    mov     %rax, Store_validators(%r15)
    mov     8(%r13), %rax
    mov     %rax, (Store_validators + 8)(%r15)
    lea     Store_config(%r15), %rdi
    mov     %r12, %rsi
    mov     $CONFIG_SIZE, %edx
    call    lantern_copy
    lea     STORE_FIXED(%r15), %rax         # blocks = {anchor_root: anchor_block}
    lea     (L + 32)(%rsp), %rcx
    COPY32  %rax, %rcx
    lea     BlockNode_parent_root(%rax), %rdx
    lea     BeaconBlock_parent_root(%rbp), %rcx
    COPY32  %rdx, %rcx
    mov     BeaconBlock_slot(%rbp), %rcx
    mov     %rcx, BlockNode_slot(%rax)
    mov     BeaconBlock_proposer_index(%rbp), %rcx
    mov     %rcx, BlockNode_proposer_index(%rax)
    movq    $-1, BlockNode_parent(%rax)
    lea     BlockNode_justified_checkpoint(%rax), %rdx      # block_states[anchor_root].current_justified_checkpoint
    lea     BeaconState_current_justified_checkpoint(%rbx), %rcx
    COPY40  %rdx, %rcx
    mov     (BeaconState_finalized_checkpoint + Checkpoint_epoch)(%rbx), %rcx   # and its finalized_checkpoint
    mov     %rcx, BlockNode_finalized_epoch(%rax)
    lea     BlockNode_finalized_root(%rax), %rdx
    lea     (BeaconState_finalized_checkpoint + Checkpoint_root)(%rbx), %rcx
    COPY32  %rdx, %rcx
    mov     S9(%rsp), %rcx                  # unrealized_justifications
    mov     %rcx, BlockNode_unrealized_justified_checkpoint(%rax)
    lea     (BlockNode_unrealized_justified_checkpoint + Checkpoint_root)(%rax), %rdx
    lea     (L + 32)(%rsp), %rcx
    COPY32  %rdx, %rcx
    lea     (STORE_FIXED + BlockNode_gas_limit)(%r15), %rdi    # gas_limit 0, payload_timeliness_vote and payload_data_availability_vote: [None] * PTC_SIZE
    mov     $(8 + PTC_SIZE / 2), %esi
    ZERO_SPAN %rdi, %rsi, (L + 80)
    lea     STORE_FIXED(%r15), %rax
.if FORK >= FORK_GLOAS
    movq    $((1 << ATTESTATION_TIMELINESS_INDEX) | (1 << PTC_TIMELINESS_INDEX)), BlockNode_timely(%rax)  # block_timeliness: [True, True]
    PART    %rdx, %rcx, %rbp, BeaconBlock_body      # the hashes of the anchor block's bid
    PART    %rdi, %rcx, %rdx, BeaconBlockBody_signed_execution_payload_bid
    PART    %rdx, %rcx, %rdi, SignedExecutionPayloadBid_message
    lea     ExecutionPayloadBid_block_hash(%rdx), %rsi
    lea     BlockNode_block_hash(%rax), %rcx
    COPY32  %rcx, %rsi
    lea     ExecutionPayloadBid_parent_block_hash(%rdx), %rsi
    lea     BlockNode_parent_block_hash(%rax), %rcx
    COPY32  %rcx, %rsi
    mov     ExecutionPayloadBid_gas_limit(%rdx), %rcx
    mov     %rcx, BlockNode_gas_limit(%rax)
    movq    $0, BlockNode_payload_verified(%rax)    # payloads = {}
.else
    movq    $0, BlockNode_timely(%rax)
.if FORK >= FORK_BELLATRIX
    mov     BeaconState_latest_execution_payload_header(%rbx), %rsi    # the anchor state's payload hash, VALID
    lea     ExecutionPayloadHeader_block_hash(%rbx,%rsi), %rsi
    lea     BlockNode_block_hash(%rax), %rdx
    COPY32  %rdx, %rsi
    PART    %rdx, %rcx, %rbp, BeaconBlock_body      # and the parent hash of the anchor block's payload
    PART    %rdi, %rcx, %rdx, BeaconBlockBody_execution_payload
    lea     ExecutionPayload_parent_hash(%rdi), %rsi
    lea     BlockNode_parent_block_hash(%rax), %rdx
    COPY32  %rdx, %rsi
.else
    .irp k, 0, 8, 16, 24
    movq    $0, (BlockNode_block_hash + \k)(%rax)  # no payload before bellatrix: zero hashes
    movq    $0, (BlockNode_parent_block_hash + \k)(%rax)
    .endr
.endif
    movq    $1, BlockNode_payload_verified(%rax)
.endif
    movq    $PAYLOAD_STATUS_VALID, BlockNode_payload_status(%rax)
    movq    $PAYLOAD_STATUS_FULL, BlockNode_parent_payload(%rax)
    movq    $-1, BlockNode_payload_parent(%rax)
    PART    %rax, %rcx, %r15, Store_validators      # latest_messages = {}
2:  test    %rcx, %rcx
    jz      3f
    movq    $0, StoreValidator_latest_epoch(%rax)
    movq    $-1, StoreValidator_latest_node(%rax)
    movq    $0, StoreValidator_effective_balance(%rax)
    movq    $0, StoreValidator_flags(%rax)
    add     $StoreValidator__mem, %rax
    dec     %rcx
    jmp     2b
3:  mov     %r15, %rdi                      # checkpoint_states = {justified_checkpoint: anchor_state}
    mov     %rbx, %rsi
    call    lantern_store_justified_checkpoint_state
7:  LEAVE (80 + 16)
5:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE (80 + 16)
6:  mov     $LANTERN_INVALID_ANCHOR, %eax
    LEAVE (80 + 16)
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE (80 + 16)
SPEC_END get_forkchoice_store

/* ---------------------------------------------------------------- Attestations */

/*
 * rax = validate_on_attestation(store rdi, data rsi, is_from_block rdx as a value), as a
 * status; rdx = the node of the head vote. rbx store, rbp data, r12 target node, r13 head node.
 */
LOCAL_FUNCTION lantern_validate_attestation
    ENTER (0 + 64)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     (AttestationData_target + Checkpoint_epoch)(%rbp), %rcx
    test    %rdx, %rdx
    jnz     1f
    STORE_SLOT %rbx, 10f                    # validate_target_epoch_against_current_time
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # current_epoch
    cmp     %rax, %rcx
    je      1f
    test    %rax, %rax                      # previous_epoch = saturating_sub(current_epoch, 1)
    jz      6f
    dec     %rax
    cmp     %rax, %rcx
    jne     6f
1:  mov     AttestationData_slot(%rbp), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # target.epoch == compute_epoch_at_slot(slot)
    cmp     %rax, %rcx
    jne     6f
    mov     %rbx, %rdi                      # target.root in store.blocks
    lea     (AttestationData_target + Checkpoint_root)(%rbp), %rsi
    FIND_STORE_NODE (L + 0)
    cmp     $-1, %rax
    je      8f
    mov     %rax, %r12
    mov     %rbx, %rdi                      # beacon_block_root in store.blocks
    lea     AttestationData_beacon_block_root(%rbp), %rsi
    FIND_STORE_NODE (L + 0)
    cmp     $-1, %rax
    je      8f
    mov     %rax, %r13
    NODE    %rax, %rbx, %r13
    mov     BlockNode_slot(%rax), %rax
    cmp     AttestationData_slot(%rbp), %rax
    ja      5f
.if FORK >= FORK_GLOAS
    mov     AttestationData_index(%rbp), %rcx
    cmp     $1, %rcx
    ja      3f                              # data.index in [0, 1]
    jne     2f
    cmp     AttestationData_slot(%rbp), %rax
    je      3f                              # block_slot == data.slot: index 0
    NODE    %rcx, %rbx, %r13                # index 1: is_payload_verified(beacon_block_root)
    cmpq    $0, BlockNode_payload_verified(%rcx)
    je      3f
2:
.endif
    mov     %rbx, %rdi                      # target.root == get_checkpoint_block(beacon_block_root, target.epoch)
    mov     %r13, %rsi
    mov     (AttestationData_target + Checkpoint_epoch)(%rbp), %rdx
    CHECKPOINT_AT L, 7f
    cmp     %r12, %rdx
    jne     6f
    mov     AttestationData_slot(%rbp), %rcx        # get_current_slot(store) >= slot + 1
    add     $1, %rcx
    jc      10f
    STORE_SLOT %rbx, 10f
    cmp     %rcx, %rax
    jb      4f
    mov     %r13, %rdx
    xor     %eax, %eax
7:  LEAVE (0 + 64)
4:  mov     $LANTERN_INVALID_FUTURE_SLOT, %eax
    LEAVE (0 + 64)
5:  mov     $LANTERN_INVALID_ATTESTATION_SLOT, %eax
    LEAVE (0 + 64)
6:  mov     $LANTERN_INVALID_ATTESTATION_TARGET, %eax
    LEAVE (0 + 64)
8:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    LEAVE (0 + 64)
10: mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE (0 + 64)
.if FORK >= FORK_GLOAS
3:  mov     $LANTERN_INVALID_ATTESTATION, %eax
    LEAVE (0 + 64)
.endif
END_FUNCTION lantern_validate_attestation

SPEC_FUNCTION validate_on_attestation
    FRAME 0
    add     $Attestation_data, %rsi
    mov     (%rdx), %rdx
    call    lantern_validate_attestation
    UNFRAME 0
SPEC_END validate_on_attestation

/* Local: rsp+0 the start slot. */
SPEC_FUNCTION store_target_checkpoint_state
    FRAME 16
    mov     Checkpoint_epoch(%rsi), %rax
    mov     %rax, %r9
    shr     $(64 - LOG2_SLOTS_PER_EPOCH), %r9
    jnz     6f
    shl     $LOG2_SLOTS_PER_EPOCH, %rax     # compute_start_slot_at_epoch(target.epoch)
    mov     %rax, (%rsp)
    cmp     %rax, BeaconState_slot(%rdi)
    jae     5f
    mov     %rsp, %rsi                      # process_slots(base_state, start slot)
    call    lantern_process_slots
    UNFRAME 16
5:  movq    $0, (%r8)
    xor     %eax, %eax
    UNFRAME 16
6:  movq    $LANTERN_INVALID_OVERFLOW, (%r8)
    xor     %eax, %eax
    UNFRAME 16
SPEC_END store_target_checkpoint_state

/*
 * rbx store, rbp attestation, r12 is_from_block, r13 target state, r14 scratch, r15 result;
 * S7 scratch size for callees, S8 indexed attestation, S9 head vote node. Locals: L valid.
 */
SPEC_FUNCTION on_attestation
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    movq    $0, (%r15)
    NEED_SCRATCH_B %r14, %r13, 8, FC_ATTEST_EXTRA, 9f
    mov     (%r14), %rax                    # own scratch at the end: the indexed attestation
    mov     (BeaconState_validators + 8)(%r13), %rcx
    lea     (IndexedAttestation__fixed + 8)(,%rcx,8), %rcx
    sub     %rcx, %rax
    mov     %rax, S7(%rsp)
    lea     (%r14,%rax), %rdx
    mov     %rdx, S8(%rsp)
    mov     %rcx, (%rdx)
    mov     %rbx, %rdi                      # validate_on_attestation(store, attestation, is_from_block)
    lea     Attestation_data(%rbp), %rsi
    mov     (%r12), %rdx
    call    lantern_validate_attestation
    test    %rax, %rax
    jnz     6f
    mov     %rdx, S9(%rsp)
    mov     S7(%rsp), %rax                  # get_indexed_attestation(target_state, attestation)
    mov     %rax, (%r14)
    mov     %r13, %rdi
    mov     %rbp, %rsi
    mov     %r14, %rcx
    mov     S8(%rsp), %r8
    mov     (Store_config + CONFIG_COMMITTEE_CACHE)(%rbx), %rdx
    call    lantern_get_indexed_attestation
    CHECK_STATUS %r15, 7f, 8f
    mov     S7(%rsp), %rax                  # assert is_valid_indexed_attestation(target_state, indexed_attestation)
    mov     %rax, (%r14)
    mov     %r13, %rdi
    mov     S8(%rsp), %rsi
    mov     %r14, %rcx
    lea     L(%rsp), %r8
    mov     (Store_config + CONFIG_PUBKEY_CACHE)(%rbx), %rdx
    mov     %rbp, %r9                       # with the attestation and its CommitteeCache: key sums
    mov     (Store_config + CONFIG_COMMITTEE_CACHE)(%rbx), %r10
    call    lantern_indexed_attestation_valid
    CHECK_STATUS %r15, 7f, 8f
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    cmpq    $0, L(%rsp)
    je      6f
    mov     S8(%rsp), %rax                  # update_latest_messages
    PART    %rsi, %rcx, %rax, IndexedAttestation_attesting_indices
    PART    %rdi, %rdx, %rbx, Store_validators
    test    %rcx, %rcx
    jz      8f
    mov     -8(%rsi,%rcx,8), %rax           # the indices ascend: the last needs an entry
    cmp     %rdx, %rax
    jae     9f
.if FORK >= FORK_GLOAS
    mov     (Attestation_data + AttestationData_slot)(%rbp), %r8
    xor     %r10d, %r10d
    cmpq    $1, (Attestation_data + AttestationData_index)(%rbp)
    sete    %r10b                           # payload_present = attestation.data.index == 1
    shl     $3, %r10                        # as STORE_PAYLOAD_PRESENT
.else
    mov     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %r8
.endif
    mov     S9(%rsp), %r9
1:  test    %rcx, %rcx
    jz      8f
    mov     (%rsi), %rax
    add     $8, %rsi
    shl     $5, %rax
    add     %rdi, %rax
    testq   $STORE_EQUIVOCATING, StoreValidator_flags(%rax)     # in store.equivocating_indices
    jnz     2f
    cmpq    $-1, StoreValidator_latest_node(%rax)
    je      3f
    cmp     StoreValidator_latest_epoch(%rax), %r8  # target.epoch > latest_messages[i].epoch; gloas: slot > its slot
    jbe     2f
3:  mov     %r8, StoreValidator_latest_epoch(%rax)
    mov     %r9, StoreValidator_latest_node(%rax)
.if FORK >= FORK_GLOAS
    mov     StoreValidator_flags(%rax), %r11
    and     $~STORE_PAYLOAD_PRESENT, %r11
    or      %r10, %r11
    mov     %r11, StoreValidator_flags(%rax)
.endif
2:  dec     %rcx
    jmp     1b
8:  xor     %eax, %eax
7:  LEAVE 16
6:  mov     %rax, (%r15)
    xor     %eax, %eax
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END on_attestation

/*
 * rbx store, rbp attester slashing, r12 state, r13 scratch, r14 result, r15 attestation_1;
 * S7 attestation_2, S8 scratch size. Locals: L out.
 */
SPEC_FUNCTION on_attester_slashing
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    movq    $0, (%r14)
    NEED_SCRATCH %r13, %r12, 7, 9f
    mov     (%r13), %rax
    mov     %rax, S8(%rsp)
    PART    %r15, %rax, %rbp, AttesterSlashing_attestation_1
    PART    %rcx, %rax, %rbp, AttesterSlashing_attestation_2
    mov     %rcx, S7(%rsp)
    lea     IndexedAttestation_data(%r15), %rdi     # assert is_slashable_attestation_data(...)
    lea     IndexedAttestation_data(%rcx), %rsi
    lea     L(%rsp), %rdx
    call    lantern_is_slashable_attestation_data
    cmpq    $0, L(%rsp)
    je      6f
    mov     %r12, %rdi                      # assert is_valid_indexed_attestation(state, attestation_1)
    mov     %r15, %rsi
    mov     %r13, %rcx
    lea     L(%rsp), %r8
    mov     (Store_config + CONFIG_PUBKEY_CACHE)(%rbx), %rdx
    call    lantern_is_valid_indexed_attestation
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      7f
    test    %rax, %rax
    jnz     6f
    cmpq    $0, L(%rsp)
    je      6f
    mov     S8(%rsp), %rax                  # and attestation_2
    mov     %rax, (%r13)
    mov     %r12, %rdi
    mov     S7(%rsp), %rsi
    mov     %r13, %rcx
    lea     L(%rsp), %r8
    mov     (Store_config + CONFIG_PUBKEY_CACHE)(%rbx), %rdx
    call    lantern_is_valid_indexed_attestation
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      7f
    test    %rax, %rax
    jnz     6f
    cmpq    $0, L(%rsp)
    je      6f
    PART    %r8, %r9, %rbx, Store_validators        # the common indices: both lists ascend
    PART    %rsi, %rcx, %r15, IndexedAttestation_attesting_indices
    mov     S7(%rsp), %rax
    PART    %rdi, %rdx, %rax, IndexedAttestation_attesting_indices
1:  test    %rcx, %rcx                      # first, every common index needs an entry
    jz      3f
    test    %rdx, %rdx
    jz      3f
    mov     (%rsi), %r10
    mov     (%rdi), %r11
    cmp     %r11, %r10
    jb      11f
    ja      12f
    cmp     %r9, %r10
    jae     9f
    add     $8, %rsi
    dec     %rcx
12: add     $8, %rdi
    dec     %rdx
    jmp     1b
11: add     $8, %rsi
    dec     %rcx
    jmp     1b
3:  PART    %rsi, %rcx, %r15, IndexedAttestation_attesting_indices      # then equivocating_indices.add(index)
    mov     S7(%rsp), %rax
    PART    %rdi, %rdx, %rax, IndexedAttestation_attesting_indices
4:  test    %rcx, %rcx
    jz      8f
    test    %rdx, %rdx
    jz      8f
    mov     (%rsi), %r10
    mov     (%rdi), %r11
    cmp     %r11, %r10
    jb      41f
    ja      42f
    shl     $5, %r10
    orq     $STORE_EQUIVOCATING, StoreValidator_flags(%r8,%r10)
    add     $8, %rsi
    dec     %rcx
42: add     $8, %rdi
    dec     %rdx
    jmp     4b
41: add     $8, %rsi
    dec     %rcx
    jmp     4b
8:  xor     %eax, %eax
7:  LEAVE 16
6:  movq    $LANTERN_INVALID_ATTESTER_SLASHING, (%r14)
    xor     %eax, %eax
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END on_attester_slashing

/* ---------------------------------------------------------------- get_proposer_head */

/*
 * rax = is_proposer_equivocation(store rdi, node rsi): 1 when more than one node has the proposer index
 * and the slot of node rsi, else 0. A leaf; uses rcx, rdx, rsi, r8, r9, r11.
 */
LOCAL_FUNCTION lantern_is_proposer_equivocation
    UNWIND_END_PROLOGUE
    NODE    %rax, %rdi, %rsi
    mov     BlockNode_proposer_index(%rax), %rcx
    mov     BlockNode_slot(%rax), %rdx
    PART    %rsi, %r9, %rdi, Store_blocks
    xor     %r8d, %r8d
1:  test    %r9, %r9
    jz      2f
    cmp     BlockNode_proposer_index(%rsi), %rcx
    jne     11f
    cmp     BlockNode_slot(%rsi), %rdx
    jne     11f
    inc     %r8
11: add     $BlockNode__mem, %rsi
    dec     %r9
    jmp     1b
2:  xor     %eax, %eax
    cmp     $1, %r8
    seta    %al
    ret
END_FUNCTION lantern_is_proposer_equivocation

/*
 * rbx store, rbp head node, r12 slot, r13 head state, r14 scratch, r15 out; S7 parent node,
 * S8 the conditions, S9 scratch size, S10 head weight.
 * Locals: L committee count, L+8 index, L+16 epoch, L+24 committee, L+32 reorg threshold, L+40 gloas:
 * the head node's payload status.
 * Condition bits: 1 head_late, 2 ffg_competitive, 4 finalization_ok, 8 proposing_on_time,
 * 16 single_slot_reorg, 32 head_weak, 64 parent_strong, 128 current_time_ok, 256 proposer_equivocation.
 */
SPEC_FUNCTION get_proposer_head
    ENTER 48
    mov     %rdi, %rbx
.if FORK >= FORK_GLOAS
    mov     8(%rsi), %rax
    mov     %rax, (L + 40)(%rsp)
.endif
    mov     (%rsi), %rbp
    mov     (%rdx), %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    NEED_BALANCES %rbx, 4f
    NEED_SCRATCH %r14, %r13, 3, 9f
    mov     (%r14), %rax
    mov     %rax, S9(%rsp)
    NODE    %rsi, %rbx, %rbp                # head_block
    mov     BlockNode_parent(%rsi), %rax    # parent_block = store.blocks[parent_root]
    cmp     $-1, %rax
    je      8f
    mov     %rax, S7(%rsp)
    NODE    %rdi, %rbx, %rax
    xor     %ecx, %ecx
    testq   $(1 << ATTESTATION_TIMELINESS_INDEX), BlockNode_timely(%rsi)   # head_late = is_head_late(store, head_node.root)
    sete    %cl
    lea     BlockNode_unrealized_justified_checkpoint(%rsi), %r8   # ffg_competitive
    lea     BlockNode_unrealized_justified_checkpoint(%rdi), %r9
    NE40    %r8, %r9, 1f
    or      $2, %rcx
1:  mov     %r12, %rax                      # finalization_ok = is_finalization_ok(store, slot)
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    sub     (Store_finalized_checkpoint + Checkpoint_epoch)(%rbx), %rax
    jb      10f
    cmp     (Store_config + CONFIG_REORG_MAX_EPOCHS_SINCE_FINALIZATION)(%rbx), %rax
    ja      2f
    or      $4, %rcx
2:  mov     %rcx, %r8                       # proposing_on_time: get_time_into_slot_ms(store) <= cutoff
    STORE_SLOT %rbx, 10f
    mulq    (Store_config + CONFIG_SLOT_DURATION_MS)(%rbx)
    add     Store_genesis_time_ms(%rbx), %rax
    mov     Store_time_ms(%rbx), %r9
    sub     %rax, %r9
    mov     (Store_config + CONFIG_PROPOSER_REORG_CUTOFF_BPS)(%rbx), %rax
    mulq    (Store_config + CONFIG_SLOT_DURATION_MS)(%rbx)
    jc      10f
    add     $(BASIS_POINTS / 2), %rax
    jc      10f
    mov     $BASIS_POINTS, %ecx
    div     %rcx                            # get_proposer_reorg_cutoff_ms(), rounded to the nearest ms
    mov     %r8, %rcx
    cmp     %rax, %r9
    ja      3f
    or      $8, %rcx
3:  mov     BlockNode_slot(%rdi), %rax      # parent_slot_ok = parent_block.slot + 1 == head_block.slot
    add     $1, %rax
    jc      10f
    mov     BlockNode_slot(%rsi), %rdx
    xor     %r8d, %r8d
    cmp     %rdx, %rax
    sete    %r8b
    add     $1, %rdx                        # current_time_ok = head_block.slot + 1 == slot
    jc      10f
    xor     %r9d, %r9d
    cmp     %r12, %rdx
    sete    %r9b
    mov     %r9, %rax
    shl     $7, %rax
    or      %rax, %rcx
    and     %r9, %r8
    shl     $4, %r8
    or      %r8, %rcx                       # single_slot_reorg
    mov     %rcx, S8(%rsp)
    lea     Store_proposer_boost_root(%rbx), %rax   # assert store.proposer_boost_root != head_node.root
    NE32    %rax, %rsi, 31f
    mov     $LANTERN_INVALID_PROPOSER_BOOST, %eax
    jmp     7f
31: lea     Store_balances_total(%rbx), %rdi
    lea     (Store_config + CONFIG_REORG_HEAD_WEIGHT_THRESHOLD)(%rbx), %rsi
    lea     L(%rsp), %rdx
    call    lantern_committee_fraction
    test    %rax, %rax
    jnz     7f
    mov     L(%rsp), %rdx
    mov     %rdx, (L + 32)(%rsp)
    mov     %rbx, %rdi                      # head_weight = get_attestation_score(store, head_node, justified_state)
    mov     %rbp, %rsi
.if FORK >= FORK_GLOAS
    mov     $PAYLOAD_STATUS_PENDING, %edx   # gloas: the head's pending node
.endif
    call    lantern_attestation_score
    test    %rax, %rax
    jnz     7f
    mov     %rdx, S10(%rsp)
    NODE    %rax, %rbx, %rbp
    mov     BlockNode_slot(%rax), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (L + 16)(%rsp)
    mov     %r13, %rdi                      # get_committee_count_per_slot(head_state, epoch)
    lea     (L + 16)(%rsp), %rsi
    mov     %r14, %rcx
    lea     L(%rsp), %r8
    mov     (Store_config + CONFIG_COMMITTEE_CACHE)(%rbx), %rdx
    call    lantern_get_committee_count_per_slot
    test    %rax, %rax
    jnz     7f
    movq    $0, (L + 8)(%rsp)
5:  mov     (L + 8)(%rsp), %rax
    cmp     L(%rsp), %rax
    jae     6f
    mov     (BeaconState_validators + 8)(%r13), %rcx
    mov     S9(%rsp), %rdx
    SCRATCH_LIST %rax, %r14, %rdx, 0, %rcx  # the committee, at the end of scratch
    mov     %rax, (L + 24)(%rsp)
    SCRATCH_GIVE %r14, %rdx, 1, %rcx
    mov     %r13, %rdi                      # get_beacon_committee(head_state, head_block.slot, index)
    NODE    %rsi, %rbx, %rbp
    add     $BlockNode_slot, %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     %r14, %r8
    mov     (L + 24)(%rsp), %r9
    mov     (Store_config + CONFIG_COMMITTEE_CACHE)(%rbx), %rcx
    call    lantern_get_beacon_committee
    test    %rax, %rax
    jnz     7f
    mov     (L + 24)(%rsp), %rax
    mov     LIST_COUNT(%rax), %rcx
    lea     LIST_FIXED(%rax), %rsi
    PART    %rdi, %rdx, %rbx, Store_validators
    mov     S10(%rsp), %r9
51: test    %rcx, %rcx                      # the equivocating members' effective balances
    jz      52f
    mov     (%rsi), %rax
    add     $8, %rsi
    dec     %rcx
    cmp     %rdx, %rax
    jae     51b
    shl     $5, %rax
    add     %rdi, %rax
    mov     StoreValidator_flags(%rax), %r8
    test    $STORE_EQUIVOCATING, %r8
    jz      51b
    test    $STORE_IN_REGISTRY, %r8         # justified_state.validators[index] exists
    jz      11f
    add     StoreValidator_effective_balance(%rax), %r9
    jc      10f
    jmp     51b
52: mov     %r9, S10(%rsp)
    incq    (L + 8)(%rsp)
    jmp     5b
6:  mov     S10(%rsp), %rax                 # head_weak = head_weight < reorg_threshold
    cmp     (L + 32)(%rsp), %rax
    jae     61f
    orq     $32, S8(%rsp)
61: lea     Store_balances_total(%rbx), %rdi
    lea     (Store_config + CONFIG_REORG_PARENT_WEIGHT_THRESHOLD)(%rbx), %rsi
    lea     L(%rsp), %rdx
    call    lantern_committee_fraction
    test    %rax, %rax
    jnz     7f
    mov     L(%rsp), %rdx
    mov     %rdx, S10(%rsp)
    mov     %rbx, %rdi
    mov     S7(%rsp), %rsi
.if FORK >= FORK_GLOAS
    mov     $PAYLOAD_STATUS_PENDING, %edx   # gloas: the parent's pending node
.endif
    call    lantern_attestation_score
    test    %rax, %rax
    jnz     7f
    cmp     S10(%rsp), %rdx
    jbe     62f
    orq     $64, S8(%rsp)
62: mov     %rbx, %rdi                      # is_proposer_equivocation
    mov     %rbp, %rsi
    call    lantern_is_proposer_equivocation
    test    %rax, %rax
    jz      65f
    orq     $256, S8(%rsp)
65:
.if FORK >= FORK_FULU
    orq     $512, S8(%rsp)                  # fulu drops the shuffling_stable condition
.else
    test    $(SLOTS_PER_EPOCH - 1), %r12    # shuffling_stable = is_shuffling_stable(slot): slot % SLOTS_PER_EPOCH != 0
    jz      651f
    orq     $512, S8(%rsp)
651:
.endif
    mov     S8(%rsp), %rax
    mov     %rax, %rcx
    and     $(1 | 2 | 4 | 8 | 16 | 32 | 64 | 512), %rcx
    cmp     $(1 | 2 | 4 | 8 | 16 | 32 | 64 | 512), %rcx
    je      66f
    and     $(32 | 128 | 256), %rax         # head_weak, current_time_ok and proposer_equivocation
    cmp     $(32 | 128 | 256), %rax
    je      66f
.if FORK >= FORK_GLOAS
    mov     (L + 40)(%rsp), %rax            # the head node
    mov     %rbp, (%r15)
    mov     %rax, 8(%r15)
    jmp     67f
66: NODE    %rax, %rbx, %rbp                # the parent node: (parent_root, get_parent_payload_status)
    mov     BlockNode_parent_payload(%rax), %rax
    mov     S7(%rsp), %rcx
    mov     %rcx, (%r15)
    mov     %rax, 8(%r15)
.else
    mov     %rbp, (%r15)
    jmp     67f
66: mov     S7(%rsp), %rax                  # the parent node
    mov     %rax, (%r15)
.endif
67: xor     %eax, %eax
7:  LEAVE 48
4:  mov     $LANTERN_NEED_JUSTIFIED_STATE, %eax
    LEAVE 48
8:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    LEAVE 48
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 48
10: mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 48
11: mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    LEAVE 48
SPEC_END get_proposer_head

/* ---------------------------------------------------------------- The merge block */

.if FORK == FORK_BELLATRIX
/* rax = 1 when the Uint256 at rdi is below the one at rsi, else 0. A leaf. */
LOCAL_FUNCTION lantern_u256_lo
    UNWIND_END_PROLOGUE
    mov     $24, %ecx                       # from the most significant u64 down
1:  mov     (%rdi,%rcx), %rax
    cmp     (%rsi,%rcx), %rax
    jb      2f
    ja      3f
    sub     $8, %rcx
    jnc     1b
3:  xor     %eax, %eax
    ret
2:  mov     $1, %eax
    ret
END_FUNCTION lantern_u256_lo

/* (block, parent, config, out). Locals: rsp+0 block, parent, config, out; rsp+32 the first condition. */
SPEC_FUNCTION is_valid_terminal_pow_block
    FRAME 48
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rcx, 24(%rsp)
    add     $PowBlock_total_difficulty, %rdi        # is_total_difficulty_reached = block.total_difficulty >= TERMINAL_TOTAL_DIFFICULTY
    lea     CONFIG_TERMINAL_TOTAL_DIFFICULTY(%rdx), %rsi
    call    lantern_u256_lo
    xor     $1, %eax
    mov     %rax, 32(%rsp)
    mov     8(%rsp), %rdi                   # is_parent_total_difficulty_valid = parent.total_difficulty < TERMINAL_TOTAL_DIFFICULTY
    add     $PowBlock_total_difficulty, %rdi
    mov     16(%rsp), %rsi
    add     $CONFIG_TERMINAL_TOTAL_DIFFICULTY, %rsi
    call    lantern_u256_lo
    and     32(%rsp), %rax
    mov     24(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
    UNFRAME 48
SPEC_END is_valid_terminal_pow_block

/* Read the payload reference once. Validate the override or the two PoW links
 * and the high-to-low unsigned difficulty comparisons without a stack frame. */
SPEC_FUNCTION validate_merge_block
    UNWIND_END_PROLOGUE
    mov     BeaconBlock_body(%rdi), %r8
    add     %rdi, %r8
    mov     BeaconBlockBody_execution_payload(%r8), %r9
    add     %r9, %r8
    /* A nonzero override selects the activation check. */
    mov     CONFIG_TERMINAL_BLOCK_HASH(%rcx), %r9
    test    %r9, %r9
    jnz     73f
    mov     (CONFIG_TERMINAL_BLOCK_HASH + 8)(%rcx), %r9
    test    %r9, %r9
    jnz     73f
    mov     (CONFIG_TERMINAL_BLOCK_HASH + 16)(%rcx), %r9
    test    %r9, %r9
    jnz     73f
    mov     (CONFIG_TERMINAL_BLOCK_HASH + 24)(%rcx), %r9
    test    %r9, %r9
    jnz     73f
    /* Both PoW lookups are required. */
    test    %rsi, %rsi
    jz      72f
    test    %rdx, %rdx
    jz      72f
    /* Check the requested block hash. */
    mov     ExecutionPayload_parent_hash(%r8), %r9
    mov     PowBlock_block_hash(%rsi), %r10
    cmp     %r10, %r9
    jne     72f
    mov     (ExecutionPayload_parent_hash + 8)(%r8), %r9
    mov     (PowBlock_block_hash + 8)(%rsi), %r10
    cmp     %r10, %r9
    jne     72f
    mov     (ExecutionPayload_parent_hash + 16)(%r8), %r9
    mov     (PowBlock_block_hash + 16)(%rsi), %r10
    cmp     %r10, %r9
    jne     72f
    mov     (ExecutionPayload_parent_hash + 24)(%r8), %r9
    mov     (PowBlock_block_hash + 24)(%rsi), %r10
    cmp     %r10, %r9
    jne     72f
    /* Check its parent link. */
    mov     PowBlock_parent_hash(%rsi), %r9
    mov     PowBlock_block_hash(%rdx), %r10
    cmp     %r10, %r9
    jne     72f
    mov     (PowBlock_parent_hash + 8)(%rsi), %r9
    mov     (PowBlock_block_hash + 8)(%rdx), %r10
    cmp     %r10, %r9
    jne     72f
    mov     (PowBlock_parent_hash + 16)(%rsi), %r9
    mov     (PowBlock_block_hash + 16)(%rdx), %r10
    cmp     %r10, %r9
    jne     72f
    mov     (PowBlock_parent_hash + 24)(%rsi), %r9
    mov     (PowBlock_block_hash + 24)(%rdx), %r10
    cmp     %r10, %r9
    jne     72f
    /* The terminal block must reach the threshold. */
    mov     (PowBlock_total_difficulty + 24)(%rsi), %r9
    mov     (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 24)(%rcx), %r10
    cmp     %r10, %r9
    jb      72f
    jne     71f
    mov     (PowBlock_total_difficulty + 16)(%rsi), %r9
    mov     (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 16)(%rcx), %r10
    cmp     %r10, %r9
    jb      72f
    jne     71f
    mov     (PowBlock_total_difficulty + 8)(%rsi), %r9
    mov     (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 8)(%rcx), %r10
    cmp     %r10, %r9
    jb      72f
    jne     71f
    mov     PowBlock_total_difficulty(%rsi), %r9
    mov     CONFIG_TERMINAL_TOTAL_DIFFICULTY(%rcx), %r10
    cmp     %r10, %r9
    jb      72f
    /* Its parent must be strictly below the threshold. */
71:
    mov     (PowBlock_total_difficulty + 24)(%rdx), %r9
    mov     (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 24)(%rcx), %r10
    cmp     %r10, %r9
    jb      74f
    jne     72f
    mov     (PowBlock_total_difficulty + 16)(%rdx), %r9
    mov     (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 16)(%rcx), %r10
    cmp     %r10, %r9
    jb      74f
    jne     72f
    mov     (PowBlock_total_difficulty + 8)(%rdx), %r9
    mov     (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 8)(%rcx), %r10
    cmp     %r10, %r9
    jb      74f
    jne     72f
    mov     PowBlock_total_difficulty(%rdx), %r9
    mov     CONFIG_TERMINAL_TOTAL_DIFFICULTY(%rcx), %r10
    cmp     %r10, %r9
    jb      74f
72:
    mov     $LANTERN_INVALID_MERGE_BLOCK, %eax
    ret
    /* The override must be active at the block epoch. */
73:
    mov     BeaconBlock_slot(%rdi), %r9
    shr     $LOG2_SLOTS_PER_EPOCH, %r9
    mov     CONFIG_TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH(%rcx), %r10
    cmp     %r10, %r9
    jb      72b
    /* The payload must build on the configured hash. */
    mov     ExecutionPayload_parent_hash(%r8), %r9
    mov     CONFIG_TERMINAL_BLOCK_HASH(%rcx), %r10
    cmp     %r10, %r9
    jne     72b
    mov     (ExecutionPayload_parent_hash + 8)(%r8), %r9
    mov     (CONFIG_TERMINAL_BLOCK_HASH + 8)(%rcx), %r10
    cmp     %r10, %r9
    jne     72b
    mov     (ExecutionPayload_parent_hash + 16)(%r8), %r9
    mov     (CONFIG_TERMINAL_BLOCK_HASH + 16)(%rcx), %r10
    cmp     %r10, %r9
    jne     72b
    mov     (ExecutionPayload_parent_hash + 24)(%r8), %r9
    mov     (CONFIG_TERMINAL_BLOCK_HASH + 24)(%rcx), %r10
    cmp     %r10, %r9
    jne     72b
74:
    RETURN_OK
SPEC_END validate_merge_block
.endif

/* ---------------------------------------------------------------- on_block */

/*
 * rbx store, rbp signed block, r12 state, r13 options, r14 scratch, r15 result; S7 block,
 * S8 scratch size for callees, S9 parent node, S10 dependent slot, then the new node.
 * Locals: L block root (32), L+32 transition options (24, then L+48 the head), L+56 current slot,
 * L+64 pulled up justified (40), L+104 pulled up finalized (40), L+144 saved justification bits,
 * L+152 saved previous justified (40), L+192 saved current justified (40), L+232 saved finalized (40),
 * L+272 its result, L+280 timely (gloas: both bits), L+288 head dependent node, then the boost,
 * L+296 bellatrix: is_merge_transition_block. Gloas: L+304 get_parent_payload_status, L+312 the full
 * scratch size, L+320 the members of the boost committees, or 0.
 */
.if FORK >= FORK_GLOAS
.set ON_BLOCK_LOCALS, 336
.else
.set ON_BLOCK_LOCALS, 304
.endif
SPEC_FUNCTION on_block
    ENTER ((ON_BLOCK_LOCALS + 16) + 64)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    movq    $0, (%r15)
    PART    %rax, %rcx, %rbp, SignedBeaconBlock_message
    mov     %rax, S7(%rsp)
    mov     (%r14), %rax
    mov     %rax, S8(%rsp)
    ADDRESS %rdi, lantern_type_BeaconBlock  # block_root = hash_tree_root(block)
    mov     S7(%rsp), %rsi
    mov     %r14, %rdx
    lea     L(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
    mov     %rbx, %rdi                      # return early if the block is already known
    lea     L(%rsp), %rsi
    FIND_STORE_NODE (L + (ON_BLOCK_LOCALS + 16))
    cmp     $-1, %rax
    jne     8f
    mov     %rbx, %rdi                      # assert block.parent_root in store.block_states
    mov     S7(%rsp), %rsi
    add     $BeaconBlock_parent_root, %rsi
    FIND_STORE_NODE (L + (ON_BLOCK_LOCALS + 16))
    mov     %rax, S9(%rsp)
    cmp     $-1, %rax
    mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    je      6f
.if FORK >= FORK_GLOAS
    mov     S7(%rsp), %rax                  # get_parent_payload_status(store, block)
    PART    %rdx, %rcx, %rax, BeaconBlock_body
    PART    %rdi, %rcx, %rdx, BeaconBlockBody_signed_execution_payload_bid
    PART    %rdx, %rcx, %rdi, SignedExecutionPayloadBid_message
    lea     ExecutionPayloadBid_parent_block_hash(%rdx), %rdx
    mov     S9(%rsp), %rcx
    NODE    %rcx, %rbx, %rcx
    lea     BlockNode_block_hash(%rcx), %rsi
    mov     $PAYLOAD_STATUS_EMPTY, %eax
    NE32    %rdx, %rsi, 1f
    mov     $PAYLOAD_STATUS_FULL, %eax
1:  mov     %rax, (L + 304)(%rsp)
    cmp     $PAYLOAD_STATUS_FULL, %rax      # is_parent_node_full: assert is_payload_verified(store, block.parent_root)
    jne     2f
    cmpq    $0, BlockNode_payload_verified(%rcx)
    mov     $LANTERN_INVALID_PARENT_PAYLOAD, %eax
    je      6f
2:
.else
    mov     S9(%rsp), %rcx                  # the parent's payload is not INVALIDATED (optimistic sync)
    NODE    %rcx, %rbx, %rcx
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%rcx)
    mov     $LANTERN_INVALID_PARENT_PAYLOAD, %eax
    je      6f
.endif
    STORE_SLOT %rbx, 5f                     # assert get_current_slot(store) >= block.slot
    mov     %rax, (L + 56)(%rsp)
    mov     S7(%rsp), %rcx
    mov     BeaconBlock_slot(%rcx), %rcx
    cmp     %rcx, %rax
    mov     $LANTERN_INVALID_FUTURE_SLOT, %eax
    jb      6f
    mov     (Store_finalized_checkpoint + Checkpoint_epoch)(%rbx), %rdx
    mov     %rdx, %rax
    shr     $(64 - LOG2_SLOTS_PER_EPOCH), %rax
    jnz     5f
    mov     %rdx, %rax
    shl     $LOG2_SLOTS_PER_EPOCH, %rax     # assert block.slot > finalized_slot
    cmp     %rax, %rcx
    mov     $LANTERN_INVALID_NOT_FINALIZED, %eax
    jbe     6f
    mov     %rbx, %rdi                      # finalized_checkpoint_block of the parent
    mov     S9(%rsp), %rsi
    CHECKPOINT_AT (L + ON_BLOCK_LOCALS + 16), 6f
    NODE    %rcx, %rbx, %rdx
    lea     (Store_finalized_checkpoint + Checkpoint_root)(%rbx), %rsi
    mov     $LANTERN_INVALID_NOT_FINALIZED, %eax
    NE32    %rcx, %rsi, 6f
.if FORK >= FORK_DENEB && FORK <= FORK_FULU
    mov     $LANTERN_INVALID_DATA_UNAVAILABLE, %eax     # assert is_data_available(block_root)
    cmpq    $0, BlockOptions_data_available(%r13)
    je      6f
.endif
    mov     Store_validators(%rbx), %rax    # before the state changes: room for the node
    sub     Store_blocks(%rbx), %rax
    xor     %edx, %edx
    mov     $BlockNode__mem, %ecx
    div     %rcx
    cmp     %rax, (Store_blocks + 8)(%rbx)
    jae     9f
.if FORK >= FORK_GLOAS
    mov     (BeaconState_validators + 8)(%r12), %rcx    # an entry for each validator of the pre-state, for the marks
    cmp     %rcx, (Store_validators + 8)(%rbx)
    jb      9f
    lea     LIST_FIXED(,%rcx,8), %rcx       # scratch: S(4) for them, for lantern_boost_committee
    lea     (,%rcx,4), %rax
    MOVQ    %rdx, LANTERN_SCRATCH_FIXED
    add     %rdx, %rax
    cmp     %rax, S8(%rsp)
    jb      9f
    mov     S8(%rsp), %rax
    mov     %rax, (L + 312)(%rsp)
    sub     %rcx, S8(%rsp)                  # callees get scratch without its last list, the members
.endif
    NEED_BALANCES %rbx, 4f                  # the justified checkpoint state, for get_head
    mov     (Store_blocks + 8)(%rbx), %rax  # scratch for get_head: S(2) for the nodes; gloas S(4)
    lea     LIST_FIXED(,%rax,8), %rax
.if FORK >= FORK_GLOAS
    shl     $2, %rax
.else
    shl     $1, %rax
.endif
    MOVQ    %rcx, LANTERN_SCRATCH_FIXED
    add     %rcx, %rax
    cmp     %rax, S8(%rsp)
    jb      9f
.if FORK >= FORK_GLOAS
    movq    $0, (L + 320)(%rsp)             # the members of the parent slot's committees, when it is the previous slot
    mov     S9(%rsp), %rax
    NODE    %rax, %rbx, %rax
    mov     BlockNode_slot(%rax), %rdx
    lea     1(%rdx), %rax
    mov     S7(%rsp), %rcx
    cmp     BeaconBlock_slot(%rcx), %rax
    jne     3f
    mov     (L + 312)(%rsp), %rax
    mov     %rax, (%r14)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    mov     %r14, %rcx
    call    lantern_boost_committee
    CHECK_STATUS %r15, 7f, 8f
    mov     %rdx, (L + 320)(%rsp)
3:
.endif
.if FORK == FORK_BELLATRIX
    mov     %r12, %rdi                      # is_merge_transition_block(pre_state, block.body), before the state changes
    mov     S7(%rsp), %rax
    PART    %rsi, %rcx, %rax, BeaconBlock_body
    lea     (L + 296)(%rsp), %rdx
    call    lantern_is_merge_transition_block
.endif
    movq    $1, (L + 32)(%rsp)              # state_transition(state, signed_block, validate_result=True)
    xor     %eax, %eax                      # execution_valid: VALID or NOT_VALIDATED
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockOptions_payload_status(%r13)
    setne   %al
    mov     %rax, (L + 40)(%rsp)
    mov     BlockOptions_slots_done(%r13), %rax
    mov     %rax, (L + 48)(%rsp)
    mov     S8(%rsp), %rax
    mov     %rax, (%r14)
    mov     %r12, %rdi
    mov     %rbp, %rsi
    lea     (L + 32)(%rsp), %rdx
    lea     Store_config(%rbx), %rcx
    mov     %r14, %r8
    mov     %r15, %r9
    call    lantern_state_transition
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r15)
    jne     8f
.if FORK == FORK_BELLATRIX
    cmpq    $0, (L + 296)(%rsp)             # if is_merge_transition_block(pre_state, block.body): validate_merge_block(block)
    je      1f
    mov     S7(%rsp), %rdi
    xor     %eax, %eax                      # the PowBlocks of options, 0 for None
    lea     BlockOptions_pow_block(%r13), %rsi
    cmpq    $0, BlockOptions_has_pow_block(%r13)
    cmove   %rax, %rsi
    lea     BlockOptions_pow_parent(%r13), %rdx
    cmpq    $0, BlockOptions_has_pow_parent(%r13)
    cmove   %rax, %rdx
    lea     Store_config(%rbx), %rcx
    call    lantern_validate_merge_block
    test    %rax, %rax
    jnz     6f
1:
.endif
    mov     S8(%rsp), %rax                  # head = get_head(store), before the block is added
    mov     %rax, (%r14)
    mov     %rbx, %rdi
    mov     %r14, %rsi
    call    lantern_head
    test    %rax, %rax
    jnz     6f
    mov     %rdx, (L + 48)(%rsp)
    movzbl  BeaconState_justification_bits(%r12), %eax  # compute_pulled_up_tip: on a copy of the fields it changes
    mov     %rax, (L + 144)(%rsp)
    lea     BeaconState_previous_justified_checkpoint(%r12), %rcx
    lea     (L + 152)(%rsp), %rdx
    COPY40  %rdx, %rcx
    lea     BeaconState_current_justified_checkpoint(%r12), %rcx
    lea     (L + 192)(%rsp), %rdx
    COPY40  %rdx, %rcx
    lea     BeaconState_finalized_checkpoint(%r12), %rcx
    lea     (L + 232)(%rsp), %rdx
    COPY40  %rdx, %rcx
    mov     S8(%rsp), %rax
    mov     %rax, (%r14)
    mov     %r12, %rdi                      # process_justification_and_finalization(state)
    lea     Store_config(%rbx), %rsi
    mov     %r14, %rdx
    lea     (L + 272)(%rsp), %rcx
    call    lantern_process_justification_and_finalization
    mov     %rax, S10(%rsp)
    lea     BeaconState_current_justified_checkpoint(%r12), %rcx
    lea     (L + 64)(%rsp), %rdx
    COPY40  %rdx, %rcx
    lea     BeaconState_finalized_checkpoint(%r12), %rcx
    lea     (L + 104)(%rsp), %rdx
    COPY40  %rdx, %rcx
    mov     (L + 144)(%rsp), %rax           # the post-state again
    mov     %al, BeaconState_justification_bits(%r12)
    lea     BeaconState_previous_justified_checkpoint(%r12), %rdx
    lea     (L + 152)(%rsp), %rcx
    COPY40  %rdx, %rcx
    lea     BeaconState_current_justified_checkpoint(%r12), %rdx
    lea     (L + 192)(%rsp), %rcx
    COPY40  %rdx, %rcx
    lea     BeaconState_finalized_checkpoint(%r12), %rdx
    lea     (L + 232)(%rsp), %rcx
    COPY40  %rdx, %rcx
    mov     S10(%rsp), %rax
    test    %rax, %rax
    jnz     7f
    mov     (L + 272)(%rsp), %rax
    test    %rax, %rax
    jnz     6f
.if FORK >= FORK_GLOAS
    mov     %rbx, %rdi                      # the checks of notify_ptc_messages(store, state, block.body.payload_attestations)
    mov     %r12, %rsi
    mov     S7(%rsp), %rax
    PART    %rdx, %rcx, %rax, BeaconBlock_body
    xor     %ecx, %ecx
    call    lantern_notify_ptc_messages
    test    %rax, %rax
    jnz     6f
.endif
    mov     (L + 56)(%rsp), %rax            # record_block_timeliness
    mulq    (Store_config + CONFIG_SLOT_DURATION_MS)(%rbx)
    add     Store_genesis_time_ms(%rbx), %rax
    mov     Store_time_ms(%rbx), %rcx
    sub     %rax, %rcx                      # time_into_slot_ms
.if FORK >= FORK_GLOAS
    mov     (Store_config + CONFIG_PAYLOAD_ATTESTATION_DUE_BPS)(%rbx), %rax    # gloas: get_payload_attestation_due_ms()
    mulq    (Store_config + CONFIG_SLOT_DURATION_MS)(%rbx)
    jc      5f
    add     $(BASIS_POINTS / 2), %rax
    jc      5f
    mov     $BASIS_POINTS, %esi
    div     %rsi
    xor     %r8d, %r8d
    cmp     %rax, %rcx
    setb    %r8b
    shl     $PTC_TIMELINESS_INDEX, %r8
    mov     (Store_config + CONFIG_ATTESTATION_DUE_BPS_GLOAS)(%rbx), %rax
.else
    xor     %r8d, %r8d
    mov     (Store_config + CONFIG_ATTESTATION_DUE_BPS)(%rbx), %rax
.endif
    mulq    (Store_config + CONFIG_SLOT_DURATION_MS)(%rbx)
    jc      5f
    add     $(BASIS_POINTS / 2), %rax
    jc      5f
    mov     $BASIS_POINTS, %esi
    div     %rsi                            # get_attestation_due_ms(), rounded to the nearest ms
    xor     %edx, %edx
    cmp     %rax, %rcx
    setb    %dl                             # is_before_attesting_interval
    shl     $ATTESTATION_TIMELINESS_INDEX, %rdx
    or      %r8, %rdx
    mov     (L + 56)(%rsp), %rax
    mov     S7(%rsp), %rsi
    cmp     BeaconBlock_slot(%rsi), %rax
    je      40f                             # gloas: is_current_slot
    xor     %edx, %edx                      # is_timely; gloas: both bits
40: mov     %rdx, (L + 280)(%rsp)
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # update_proposer_boost_root: the dependent slot of the current epoch
    xor     %ecx, %ecx
    sub     $MIN_SEED_LOOKAHEAD, %rax
    cmovb   %rcx, %rax
    shl     $LOG2_SLOTS_PER_EPOCH, %rax
    sub     $1, %rax
    cmovb   %rcx, %rax
    mov     %rax, S10(%rsp)
    mov     %rbx, %rdi                      # head_dependent_root
    mov     (L + 48)(%rsp), %rsi
    mov     %rax, %rdx
    ANCESTOR_AT (L + ON_BLOCK_LOCALS + 16)
    test    %rax, %rax
    jnz     6f
    mov     %rdx, (L + 288)(%rsp)
    mov     (Store_blocks + 8)(%rbx), %rcx  # block_dependent_root: the new node, or an ancestor of its parent
    mov     S7(%rsp), %rax
    mov     BeaconBlock_slot(%rax), %rax
    cmp     S10(%rsp), %rax
    jbe     41f
    mov     %rbx, %rdi
    mov     S9(%rsp), %rsi
    mov     S10(%rsp), %rdx
    ANCESTOR_AT (L + ON_BLOCK_LOCALS + 16)
    test    %rax, %rax
    jnz     6f
    mov     %rdx, %rcx
41: xor     %eax, %eax
    cmp     (L + 288)(%rsp), %rcx
    sete    %al                             # is_same_dependent_root
    mov     (L + 280)(%rsp), %rdx           # block_timeliness[root][ATTESTATION_TIMELINESS_INDEX]
    shr     $ATTESTATION_TIMELINESS_INDEX, %rdx
    and     %rdx, %rax
    mov     Store_proposer_boost_root(%rbx), %rcx   # is_first_block
    or      (Store_proposer_boost_root + 8)(%rbx), %rcx
    or      (Store_proposer_boost_root + 16)(%rbx), %rcx
    or      (Store_proposer_boost_root + 24)(%rbx), %rcx
    jz      43f
    xor     %eax, %eax
43: mov     %rax, (L + 288)(%rsp)
    mov     (Store_blocks + 8)(%rbx), %rax  # every check holds: the writes, in spec order
    lea     1(%rax), %rcx
    mov     %rcx, (Store_blocks + 8)(%rbx)
    NODE    %rax, %rbx, %rax                # store.blocks[block_root] = block
    lea     L(%rsp), %rcx
    COPY32  %rax, %rcx
    mov     S7(%rsp), %rsi
    lea     BlockNode_parent_root(%rax), %rdx
    lea     BeaconBlock_parent_root(%rsi), %rcx
    COPY32  %rdx, %rcx
    mov     BeaconBlock_slot(%rsi), %rcx
    mov     %rcx, BlockNode_slot(%rax)
    mov     BeaconBlock_proposer_index(%rsi), %rcx
    mov     %rcx, BlockNode_proposer_index(%rax)
    mov     S9(%rsp), %rcx
    mov     %rcx, BlockNode_parent(%rax)
    lea     BlockNode_justified_checkpoint(%rax), %rdx  # block_states[block_root].current_justified_checkpoint
    lea     BeaconState_current_justified_checkpoint(%r12), %rcx
    COPY40  %rdx, %rcx
    mov     (BeaconState_finalized_checkpoint + Checkpoint_epoch)(%r12), %rcx   # and its finalized_checkpoint
    mov     %rcx, BlockNode_finalized_epoch(%rax)
    lea     BlockNode_finalized_root(%rax), %rdx
    lea     (BeaconState_finalized_checkpoint + Checkpoint_root)(%r12), %rcx
    COPY32  %rdx, %rcx
    lea     BlockNode_unrealized_justified_checkpoint(%rax), %rdx      # unrealized_justifications[block_root]
    lea     (L + 64)(%rsp), %rcx
    COPY40  %rdx, %rcx
    mov     (L + 280)(%rsp), %rcx           # block_timeliness[block_root]
    mov     %rcx, BlockNode_timely(%rax)
    mov     %rax, S10(%rsp)
    lea     BlockNode_gas_limit(%rax), %rdi # gas_limit 0, payload_timeliness_vote, payload_data_availability_vote: [None] * PTC_SIZE
    mov     $(8 + PTC_SIZE / 2), %esi
    ZERO_SPAN %rdi, %rsi, (L + ON_BLOCK_LOCALS)
    mov     S10(%rsp), %rax
    mov     S7(%rsp), %rsi
.if FORK >= FORK_GLOAS
    PART    %rdx, %rcx, %rsi, BeaconBlock_body      # the hashes of its bid: of the payload it commits to, and its parent's
    PART    %rdi, %rcx, %rdx, BeaconBlockBody_signed_execution_payload_bid
    PART    %rdx, %rcx, %rdi, SignedExecutionPayloadBid_message
    lea     ExecutionPayloadBid_block_hash(%rdx), %rdi
    lea     BlockNode_block_hash(%rax), %rcx
    COPY32  %rcx, %rdi
    lea     ExecutionPayloadBid_parent_block_hash(%rdx), %rdi
    lea     BlockNode_parent_block_hash(%rax), %rcx
    COPY32  %rcx, %rdi
    mov     ExecutionPayloadBid_gas_limit(%rdx), %rcx
    mov     %rcx, BlockNode_gas_limit(%rax)
    mov     (L + 304)(%rsp), %rcx           # get_parent_payload_status
    mov     %rcx, BlockNode_parent_payload(%rax)
    mov     S9(%rsp), %rdx                  # the node whose payload its payload builds on
    cmp     $PAYLOAD_STATUS_FULL, %rcx
    je      45f
    NODE    %rdx, %rbx, %rdx
    mov     BlockNode_payload_parent(%rdx), %rdx
45: mov     %rdx, BlockNode_payload_parent(%rax)
    movq    $0, BlockNode_payload_verified(%rax)    # not in store.payloads: its envelope comes apart
    mov     $PAYLOAD_STATUS_NOT_VALIDATED, %ecx
.else
.if FORK >= FORK_BELLATRIX
    PART    %rdx, %rcx, %rsi, BeaconBlock_body      # the payload's hash and parent hash
    PART    %rdi, %rcx, %rdx, BeaconBlockBody_execution_payload
    lea     ExecutionPayload_block_hash(%rdi), %rdx
    lea     BlockNode_block_hash(%rax), %rcx
    COPY32  %rcx, %rdx
    lea     ExecutionPayload_parent_hash(%rdi), %rdx
    lea     BlockNode_parent_block_hash(%rax), %rcx
    COPY32  %rcx, %rdx
.else
    .irp k, 0, 8, 16, 24
    movq    $0, (BlockNode_block_hash + \k)(%rax)  # no payload before bellatrix: zero hashes
    movq    $0, (BlockNode_parent_block_hash + \k)(%rax)
    .endr
.endif
    movq    $PAYLOAD_STATUS_FULL, BlockNode_parent_payload(%rax)
    mov     S9(%rsp), %rcx
    mov     %rcx, BlockNode_payload_parent(%rax)
    movq    $1, BlockNode_payload_verified(%rax)
    mov     BlockOptions_payload_status(%r13), %rcx     # the payload's status
.endif
    mov     %rcx, BlockNode_payload_status(%rax)
    test    %rcx, %rcx
    jnz     92f                             # VALID: so are its NOT_VALIDATED ancestors
    mov     S9(%rsp), %rcx
91: cmp     $-1, %rcx
    je      92f
    NODE    %rdx, %rbx, %rcx
    cmpq    $PAYLOAD_STATUS_NOT_VALIDATED, BlockNode_payload_status(%rdx)
    jne     92f
    movq    $PAYLOAD_STATUS_VALID, BlockNode_payload_status(%rdx)
    mov     BlockNode_parent(%rdx), %rcx
    jmp     91b
92:
.if FORK >= FORK_GLOAS
    mov     %rbx, %rdi                      # notify_ptc_messages(store, state, block.body.payload_attestations)
    mov     %r12, %rsi
    mov     S7(%rsp), %rax
    PART    %rdx, %rcx, %rax, BeaconBlock_body
    mov     $1, %ecx
    call    lantern_notify_ptc_messages
.endif
    cmpq    $0, (L + 288)(%rsp)             # proposer_boost_root = block_root
    je      42f
    lea     Store_proposer_boost_root(%rbx), %rdx
    lea     L(%rsp), %rcx
    COPY32  %rdx, %rcx
.if FORK >= FORK_GLOAS
    PART    %rax, %rcx, %rbx, Store_validators      # STORE_BOOST_COMMITTEE: the members of the committees of its parent's slot
46: test    %rcx, %rcx
    jz      47f
    andq    $~STORE_BOOST_COMMITTEE, StoreValidator_flags(%rax)
    add     $StoreValidator__mem, %rax
    dec     %rcx
    jmp     46b
47: mov     (L + 320)(%rsp), %rsi
    test    %rsi, %rsi
    jz      42f
    PART    %rdi, %rax, %rbx, Store_validators
    mov     LIST_COUNT(%rsi), %rcx
    add     $LIST_FIXED, %rsi
48: test    %rcx, %rcx
    jz      42f
    mov     (%rsi), %rdx
    add     $8, %rsi
    shl     $5, %rdx
    orq     $STORE_BOOST_COMMITTEE, StoreValidator_flags(%rdi,%rdx)
    dec     %rcx
    jmp     48b
.endif
42: mov     %rbx, %rdi                      # lantern_update_checkpoints(store, state.current_justified, state.finalized)
    lea     BeaconState_current_justified_checkpoint(%r12), %rsi
    lea     BeaconState_finalized_checkpoint(%r12), %rdx
    call    lantern_update_checkpoints
    mov     %rbx, %rdi                      # compute_pulled_up_tip
    lea     (L + 64)(%rsp), %rsi
    lea     (L + 104)(%rsp), %rdx
    call    lantern_update_unrealized_checkpoints
    mov     S7(%rsp), %rax
    mov     BeaconBlock_slot(%rax), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     (L + 56)(%rsp), %rcx
    shr     $LOG2_SLOTS_PER_EPOCH, %rcx
    cmp     %rcx, %rax                      # a block from a prior epoch: the realized values
    jae     8f
    mov     %rbx, %rdi
    lea     (L + 64)(%rsp), %rsi
    lea     (L + 104)(%rsp), %rdx
    call    lantern_update_checkpoints
8:  xor     %eax, %eax
7:  LEAVE ((ON_BLOCK_LOCALS + 16) + 64)
6:  mov     %rax, (%r15)
    xor     %eax, %eax
    LEAVE ((ON_BLOCK_LOCALS + 16) + 64)
5:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    jmp     6b
4:  mov     $LANTERN_NEED_JUSTIFIED_STATE, %eax
    LEAVE ((ON_BLOCK_LOCALS + 16) + 64)
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE ((ON_BLOCK_LOCALS + 16) + 64)
SPEC_END on_block

.if FORK >= FORK_GLOAS
/* ---------------------------------------------------------------- Gloas: payloads and the PTC */

/*
 * The members of the committees of slot rdx in state rsi, for is_head_weak of should_apply_proposer_boost
 * (STORE_BOOST_COMMITTEE): rax = status, rdx = an IndexList of them, the last list of scratch rcx, which is
 * S(4) for the state's validators; store rdi gives the CommitteeCache. rbx store, rbp state, r12 scratch,
 * r13 scratch size, r14 the members, r15 a committee. Locals: L slot, L+8 epoch, L+16 count, L+24 index.
 */
LOCAL_FUNCTION lantern_boost_committee
    ENTER 32
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, L(%rsp)
    shr     $LOG2_SLOTS_PER_EPOCH, %rdx     # epoch = compute_epoch_at_slot(head_block.slot)
    mov     %rdx, (L + 8)(%rsp)
    mov     %rcx, %r12
    mov     (%r12), %r13
    mov     (BeaconState_validators + 8)(%rbp), %rax
    SCRATCH_LIST %r14, %r12, %r13, 0, %rax  # the members: committees of one slot are disjoint, so at most n
    movq    $LIST_FIXED, LIST_OFFSET(%r14)
    movq    $0, LIST_COUNT(%r14)
    SCRATCH_LIST %r15, %r12, %r13, 1, %rax
    SCRATCH_GIVE %r12, %r13, 2, %rax
    mov     %rbp, %rdi                      # get_committee_count_per_slot(head_state, epoch)
    lea     (L + 8)(%rsp), %rsi
    mov     (Store_config + CONFIG_COMMITTEE_CACHE)(%rbx), %rdx
    mov     %r12, %rcx
    lea     (L + 16)(%rsp), %r8
    call    lantern_get_committee_count_per_slot
    test    %rax, %rax
    jnz     7f
    movq    $0, (L + 24)(%rsp)
1:  mov     (L + 24)(%rsp), %rax
    cmp     (L + 16)(%rsp), %rax
    jae     3f
    mov     (BeaconState_validators + 8)(%rbp), %rax
    SCRATCH_GIVE %r12, %r13, 2, %rax
    lea     LIST_FIXED(,%rax,8), %rax
    mov     %rax, (%r15)
    mov     %rbp, %rdi                      # get_beacon_committee(head_state, head_block.slot, index)
    lea     L(%rsp), %rsi
    lea     (L + 24)(%rsp), %rdx
    mov     (Store_config + CONFIG_COMMITTEE_CACHE)(%rbx), %rcx
    mov     %r12, %r8
    mov     %r15, %r9
    call    lantern_get_beacon_committee
    test    %rax, %rax
    jnz     7f
    mov     LIST_COUNT(%r15), %rcx
    lea     LIST_FIXED(%r15), %rsi
    mov     LIST_COUNT(%r14), %rax
    lea     LIST_FIXED(%r14,%rax,8), %rdi
    add     %rcx, %rax
    mov     %rax, LIST_COUNT(%r14)
2:  test    %rcx, %rcx
    jz      21f
    mov     (%rsi), %rax
    add     $8, %rsi
    mov     %rax, (%rdi)
    add     $8, %rdi
    dec     %rcx
    jmp     2b
21: incq    (L + 24)(%rsp)
    jmp     1b
3:  mov     %r14, %rdx
    xor     %eax, %eax
7:  LEAVE 32
END_FUNCTION lantern_boost_committee

/*
 * notify_ptc_messages(store rdi, state rsi, body rdx): with rcx 0, the checks of its on_payload_attestation_message
 * calls, as a status (LANTERN_OK, or the spec failure of the first that fails); with rcx 1, their votes.
 * rbx store, rbp state, r12 payload attestation, r13 left, r14 write, r15 PTC; S7 the node, S8 k.
 */
LOCAL_FUNCTION lantern_notify_ptc_messages
    ENTER 128
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rcx, %r14
    PART    %r12, %r13, %rdx, BeaconBlockBody_payload_attestations
    cmpq    $0, BeaconState_slot(%rbp)      # state.slot == 0: return
    je      6f
1:  test    %r13, %r13
    jz      6f
    mov     %rbp, %rdi                      # get_indexed_payload_attestation: ptc = get_ptc(state, data.slot)
    mov     (PayloadAttestation_data + PayloadAttestationData_slot)(%r12), %rsi
    lea     Store_config(%rbx), %rdx
    PTC_ADDRESS 96
    test    %rax, %rax
    jnz     7f
    mov     %rsi, %r15
    xor     %eax, %eax                      # an attesting index: on_payload_attestation_message
    xor     %ecx, %ecx
11: movzbl  PayloadAttestation_aggregation_bits(%r12,%rcx), %edx
    or      %edx, %eax
    inc     %rcx
    cmp     $(PTC_SIZE / 8), %rcx
    jb      11b
    test    %eax, %eax
    jz      5f
    mov     %rbx, %rdi                      # assert data.beacon_block_root in store.block_states
    lea     (PayloadAttestation_data + PayloadAttestationData_beacon_block_root)(%r12), %rsi
    FIND_STORE_NODE (L + 0)
    cmp     $-1, %rax
    je      8f
    NODE    %rax, %rbx, %rax
    mov     %rax, S7(%rsp)
    mov     BlockNode_slot(%rax), %rax      # data.slot != state.slot: return early
    cmp     (PayloadAttestation_data + PayloadAttestationData_slot)(%r12), %rax
    jne     5f
    test    %r14, %r14                      # each index is in the PTC: it has a position
    jz      5f
    movq    $0, S8(%rsp)
2:  mov     S8(%rsp), %rax
    bt      %rax, PayloadAttestation_aggregation_bits(%r12)
    jnc     3f
    mov     S7(%rsp), %rdi                  # each position of validator ptc[k] takes the vote
    mov     %r15, %rsi
    mov     (%r15,%rax,8), %rdx
    movzbl  (PayloadAttestation_data + PayloadAttestationData_payload_present)(%r12), %ecx
    movzbl  (PayloadAttestation_data + PayloadAttestationData_blob_data_available)(%r12), %r8d
    mov     $1, %r9d
    mov     %rdx, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
    mov     %r8, (L + 32)(%rsp)
    mov     %r9, (L + 40)(%rsp)
    lea     (L + 16)(%rsp), %rdx
    lea     (L + 48)(%rsp), %rcx
    call    lantern_ptc_vote
3:  incq    S8(%rsp)
    cmpq    $PTC_SIZE, S8(%rsp)
    jb      2b
5:  add     $PayloadAttestation__mem, %r12
    dec     %r13
    jmp     1b
6:  xor     %eax, %eax
7:  LEAVE 128
8:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    LEAVE 128
END_FUNCTION lantern_notify_ptc_messages

/* The bytes of the IndexedPayloadAttestation of one index that on_payload_attestation_message keeps in scratch. */
.set PAM_OWN, (IndexedPayloadAttestation__fixed + 8 + 7) / 8 * 8
/* Its scratch: that and is_valid_indexed_payload_attestation's for one index. */
.set PAM_SCRATCH, LANTERN_SCRATCH_FIXED + PAM_OWN + (24 + 48 + 7) / 8 * 8

/*
 * rbx store, rbp message, r12 is_from_block, r13 state, r14 scratch, r15 result; S7 the node, S8 PTC,
 * S9 the IndexedPayloadAttestation, S10 scratch size. Locals: L valid.
 */
SPEC_FUNCTION on_payload_attestation_message
    ENTER 144
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     (%rdx), %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    movq    $0, (%r15)
    mov     (%r14), %rax
    mov     %rax, S10(%rsp)
    MOVQ    %rcx, PAM_SCRATCH
    cmp     %rcx, %rax
    jb      9f
    mov     %rbx, %rdi                      # assert data.beacon_block_root in store.block_states
    lea     (PayloadAttestationMessage_data + PayloadAttestationData_beacon_block_root)(%rbp), %rsi
    FIND_STORE_NODE (L + 16)
    cmp     $-1, %rax
    mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %ecx
    je      6f
    NODE    %rax, %rbx, %rax
    mov     %rax, S7(%rsp)
    mov     (PayloadAttestationMessage_data + PayloadAttestationData_slot)(%rbp), %rsi
    cmp     %rsi, BlockNode_slot(%rax)      # data.slot != state.slot: return early
    jne     8f
    mov     %r13, %rdi                      # ptc = get_ptc(state, data.slot)
    lea     Store_config(%rbx), %rdx
    PTC_ADDRESS 112
    mov     %rax, %rcx
    test    %rax, %rax
    jnz     6f
    mov     %rsi, S8(%rsp)
    mov     S7(%rsp), %rdi                  # assert len(ptc_indices) > 0
    mov     PayloadAttestationMessage_validator_index(%rbp), %rdx
    xor     %ecx, %ecx
    xor     %r8d, %r8d
    xor     %r9d, %r9d
    mov     %rdx, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
    mov     %r8, (L + 32)(%rsp)
    mov     %r9, (L + 40)(%rsp)
    lea     (L + 16)(%rsp), %rdx
    lea     (L + 48)(%rsp), %rcx
    call    lantern_ptc_vote
    mov     $LANTERN_INVALID_PAYLOAD_ATTESTATION, %ecx
    cmpq    $0, (L + 48)(%rsp)
    je      6f
    test    %r12, %r12
    jnz     5f
    STORE_SLOT %rbx, 10f                    # not from a block: assert data.slot == get_current_slot(store)
    mov     $LANTERN_INVALID_PAYLOAD_ATTESTATION, %ecx
    cmp     (PayloadAttestationMessage_data + PayloadAttestationData_slot)(%rbp), %rax
    jne     6f
    mov     S10(%rsp), %rax                 # the IndexedPayloadAttestation of the one index, at the end of scratch
    sub     $PAM_OWN, %rax
    add     %r14, %rax
    mov     %rax, S9(%rsp)
    movq    $PAM_OWN, (%rax)
    movq    $IndexedPayloadAttestation__fixed, IndexedPayloadAttestation_attesting_indices(%rax)
    movq    $1, (IndexedPayloadAttestation_attesting_indices + 8)(%rax)
    mov     PayloadAttestationMessage_validator_index(%rbp), %rcx
    mov     %rcx, IndexedPayloadAttestation__fixed(%rax)
    lea     IndexedPayloadAttestation_data(%rax), %rdi
    lea     PayloadAttestationMessage_data(%rbp), %rsi
    mov     $PayloadAttestationData__mem, %edx
    call    lantern_copy
    mov     S9(%rsp), %rax
    lea     IndexedPayloadAttestation_signature(%rax), %rdi
    lea     PayloadAttestationMessage_signature(%rbp), %rsi
    mov     $96, %edx
    call    lantern_copy
    mov     S10(%rsp), %rax                 # assert is_valid_indexed_payload_attestation(state, ...)
    sub     $PAM_OWN, %rax
    mov     %rax, (%r14)
    mov     %r13, %rdi
    mov     S9(%rsp), %rsi
    mov     (Store_config + CONFIG_PUBKEY_CACHE)(%rbx), %rdx
    mov     %r14, %rcx
    lea     L(%rsp), %r8
    call    lantern_is_valid_indexed_payload_attestation
    CHECK_STATUS %r15, 7f, 8f
    mov     $LANTERN_INVALID_PAYLOAD_ATTESTATION, %ecx
    cmpq    $0, L(%rsp)
    je      6f
5:  mov     S7(%rsp), %rdi                  # each position takes payload_present and blob_data_available
    mov     S8(%rsp), %rsi
    mov     PayloadAttestationMessage_validator_index(%rbp), %rdx
    movzbl  (PayloadAttestationMessage_data + PayloadAttestationData_payload_present)(%rbp), %ecx
    movzbl  (PayloadAttestationMessage_data + PayloadAttestationData_blob_data_available)(%rbp), %r8d
    mov     $1, %r9d
    mov     %rdx, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
    mov     %r8, (L + 32)(%rsp)
    mov     %r9, (L + 40)(%rsp)
    lea     (L + 16)(%rsp), %rdx
    lea     (L + 48)(%rsp), %rcx
    call    lantern_ptc_vote
8:  xor     %eax, %eax
7:  LEAVE 144
6:  mov     %rcx, (%r15)
    xor     %eax, %eax
    LEAVE 144
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 144
10: mov     $LANTERN_INVALID_OVERFLOW, %ecx
    jmp     6b
SPEC_END on_payload_attestation_message

/* dst = the larger of the Withdrawal counts of payload p and state st. Uses r11. */
.macro ENV_WCOUNT dst, p, st
    mov     (ExecutionPayload_withdrawals + 8)(\p), \dst
    mov     (BeaconState_payload_expected_withdrawals + 8)(\st), %r11
    cmp     %r11, \dst
    cmovb   %r11, \dst
.endm

/*
 * Local out = hash_tree_root of the Withdrawals of part ref of value; at the end of scratch r14 of size S10,
 * as a standalone value, its address at local L+160. A failure goes to 7f.
 */
.macro ENV_WROOT value, ref, out
    PART    %rsi, %rcx, \value, \ref
    imul    $Withdrawal__mem, %rcx, %rdx
    lea     LIST_FIXED(%rdx), %r8
    mov     S10(%rsp), %rax
    sub     %r8, %rax
    mov     %rax, (%r14)
    lea     (%r14,%rax), %rdi
    mov     %rdi, (L + 160)(%rsp)
    mov     %r8, LIST_SIZE(%rdi)
    movq    $LIST_FIXED, LIST_OFFSET(%rdi)
    mov     %rcx, LIST_COUNT(%rdi)
    add     $LIST_FIXED, %rdi
    call    lantern_copy
    ADDRESS %rdi, lantern_type_Withdrawals
    mov     (L + 160)(%rsp), %rsi
    mov     %r14, %rdx
    lea     (\out)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
.endm

/*
 * rbx state, rbp signed envelope, r12 options, r13 config, r14 scratch, r15 result; S7 envelope,
 * S8 payload, S9 the bid, S10 scratch size. Locals: L valid, L+8 header (BeaconBlockHeader__mem), L+120 a root,
 * L+152 time, L+160 a withdrawal list.
 */
SPEC_FUNCTION verify_execution_payload_envelope
    ENTER 176
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    movq    $0, (%r15)
    mov     (%r14), %rax
    mov     %rax, S10(%rsp)
    PART    %rax, %rcx, %rbp, SignedExecutionPayloadEnvelope_message
    mov     %rax, S7(%rsp)
    PART    %rdx, %rcx, %rax, ExecutionPayloadEnvelope_payload
    mov     %rdx, S8(%rsp)
    PART    %rax, %rcx, %rbx, BeaconState_latest_execution_payload_bid
    mov     %rax, S9(%rsp)
    ENV_WCOUNT %rax, %rdx, %rbx             # scratch: the larger withdrawal list at its end, before any check
    mov     $Withdrawal__mem, %ecx
    mul     %rcx
    jc      9f
    MOVQ    %rcx, LANTERN_SCRATCH_FIXED + LIST_FIXED
    add     %rcx, %rax
    jc      9f
    cmp     %rax, S10(%rsp)
    jb      9f
    mov     %rbx, %rdi                      # assert verify_execution_payload_envelope_signature(state, signed_envelope)
    mov     %rbp, %rsi
    mov     %r13, %rdx
    mov     %r14, %rcx
    lea     L(%rsp), %r8
    call    lantern_verify_execution_payload_envelope_signature
    CHECK_STATUS %r15, 7f, 8f
    cmpq    $0, L(%rsp)
    je      5f
    lea     (L + 8)(%rsp), %rdi             # header = state.latest_block_header.copy()
    lea     BeaconState_latest_block_header(%rbx), %rsi
    mov     $BeaconBlockHeader__mem, %edx
    call    lantern_copy
    mov     S10(%rsp), %rax                 # header.state_root = hash_tree_root(state)
    mov     %rax, (%r14)
    mov     %rbx, %rdi
    mov     CONFIG_STATE_CACHE(%r13), %rsi
    mov     %r14, %rdx
    lea     (L + 8 + BeaconBlockHeader_state_root)(%rsp), %rcx
    call    lantern_state_root
    test    %rax, %rax
    jnz     7f
    mov     S10(%rsp), %rax                 # assert envelope.beacon_block_root == hash_tree_root(header)
    mov     %rax, (%r14)
    ADDRESS %rdi, lantern_type_BeaconBlockHeader
    lea     (L + 8)(%rsp), %rsi
    mov     %r14, %rdx
    lea     (L + 120)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
    mov     S7(%rsp), %r8
    mov     S8(%rsp), %r9
    mov     S9(%rsp), %r10
    lea     ExecutionPayloadEnvelope_beacon_block_root(%r8), %rsi
    lea     (L + 120)(%rsp), %rdi
    NE32    %rsi, %rdi, 5f
    lea     ExecutionPayloadEnvelope_parent_beacon_block_root(%r8), %rsi   # == latest_block_header.parent_root
    lea     (L + 8 + BeaconBlockHeader_parent_root)(%rsp), %rdi
    NE32    %rsi, %rdi, 5f
    mov     ExecutionPayloadEnvelope_builder_index(%r8), %rax  # consistency with the committed bid
    cmp     ExecutionPayloadBid_builder_index(%r10), %rax
    jne     5f
    lea     ExecutionPayload_prev_randao(%r9), %rsi
    lea     ExecutionPayloadBid_prev_randao(%r10), %rdi
    NE32    %rsi, %rdi, 5f
    mov     ExecutionPayload_gas_limit(%r9), %rax
    cmp     ExecutionPayloadBid_gas_limit(%r10), %rax
    jne     5f
    lea     ExecutionPayload_block_hash(%r9), %rsi
    lea     ExecutionPayloadBid_block_hash(%r10), %rdi
    NE32    %rsi, %rdi, 5f
    mov     S10(%rsp), %rax                 # hash_tree_root(envelope.execution_requests) == bid.execution_requests_root
    mov     %rax, (%r14)
    ADDRESS %rdi, lantern_type_ExecutionRequests
    PART    %rsi, %rcx, %r8, ExecutionPayloadEnvelope_execution_requests
    mov     %r14, %rdx
    lea     (L + 120)(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     7f
    mov     S9(%rsp), %rsi
    lea     ExecutionPayloadBid_execution_requests_root(%rsi), %rsi
    lea     (L + 120)(%rsp), %rdi
    NE32    %rsi, %rdi, 5f
    mov     S8(%rsp), %r9
    mov     ExecutionPayload_slot_number(%r9), %rax     # payload.slot_number == state.slot
    cmp     BeaconState_slot(%rbx), %rax
    jne     5f
    lea     ExecutionPayload_parent_hash(%r9), %rsi     # payload.parent_hash == state.latest_block_hash
    lea     BeaconState_latest_block_hash(%rbx), %rdi
    NE32    %rsi, %rdi, 5f
    lea     BeaconState_genesis_time(%rbx), %rdi        # payload.timestamp == compute_time_at_slot(state.genesis_time, state.slot)
    lea     BeaconState_slot(%rbx), %rsi
    mov     %r13, %rdx
    lea     (L + 152)(%rsp), %rcx
    call    lantern_compute_time_at_slot
    test    %rax, %rax
    jnz     6f
    mov     S8(%rsp), %r9
    mov     ExecutionPayload_timestamp(%r9), %rax
    cmp     (L + 152)(%rsp), %rax
    jne     5f
    ENV_WROOT %r9, ExecutionPayload_withdrawals, L + 120    # hash_tree_root(payload.withdrawals)
    ENV_WROOT %rbx, BeaconState_payload_expected_withdrawals, L + 8     # == hash_tree_root(state.payload_expected_withdrawals)
    lea     (L + 8)(%rsp), %rsi
    lea     (L + 120)(%rsp), %rdi
    NE32    %rsi, %rdi, 5f
    mov     $LANTERN_INVALID_PAYLOAD, %eax  # assert execution_engine.verify_and_notify_new_payload(...)
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockOptions_payload_status(%r12)
    je      6f
8:  xor     %eax, %eax
7:  LEAVE 176
5:  mov     $LANTERN_INVALID_ENVELOPE, %eax
6:  mov     %rax, (%r15)
    xor     %eax, %eax
    LEAVE 176
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 176
SPEC_END verify_execution_payload_envelope

/* rbx store, rbp signed envelope, r12 state, r13 options, r14 scratch, r15 result; S7 the node. */
SPEC_FUNCTION on_execution_payload_envelope
    ENTER (0 + 64)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, %r15
    movq    $0, (%r15)
    PART    %rsi, %rcx, %rbp, SignedExecutionPayloadEnvelope_message
    mov     %rbx, %rdi                      # assert envelope.beacon_block_root in store.block_states
    add     $ExecutionPayloadEnvelope_beacon_block_root, %rsi
    FIND_STORE_NODE (L + 0)
    cmp     $-1, %rax
    mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %ecx
    je      6f
    NODE    %rax, %rbx, %rax
    mov     %rax, S7(%rsp)
    mov     BlockNode_payload_parent(%rax), %rdx    # the payload it builds on is not INVALIDATED (optimistic sync)
    cmp     $-1, %rdx
    je      1f
    NODE    %rdx, %rbx, %rdx
    mov     $LANTERN_INVALID_PARENT_PAYLOAD, %ecx
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%rdx)
    je      6f
1:  mov     $LANTERN_INVALID_DATA_UNAVAILABLE, %ecx     # assert is_data_available(envelope.beacon_block_root)
    cmpq    $0, BlockOptions_data_available(%r13)
    je      6f
    mov     %r12, %rdi                      # verify_execution_payload_envelope(state, signed_envelope, EXECUTION_ENGINE)
    mov     %rbp, %rsi
    mov     %r13, %rdx
    lea     Store_config(%rbx), %rcx
    mov     %r14, %r8
    mov     %r15, %r9
    call    lantern_verify_execution_payload_envelope
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r15)
    jne     8f
    mov     S7(%rsp), %rax
    movq    $1, BlockNode_payload_verified(%rax)    # store.payloads[envelope.beacon_block_root] = envelope
    cmpq    $PAYLOAD_STATUS_NOT_VALIDATED, BlockNode_payload_status(%rax)
    jne     8f
    mov     BlockOptions_payload_status(%r13), %rcx     # the execution engine's answer
    mov     %rcx, BlockNode_payload_status(%rax)
    test    %rcx, %rcx
    jnz     8f                              # VALID: so are the NOT_VALIDATED payloads it builds on
    mov     BlockNode_payload_parent(%rax), %rcx
2:  cmp     $-1, %rcx
    je      8f
    NODE    %rdx, %rbx, %rcx
    cmpq    $PAYLOAD_STATUS_NOT_VALIDATED, BlockNode_payload_status(%rdx)
    jne     8f
    movq    $PAYLOAD_STATUS_VALID, BlockNode_payload_status(%rdx)
    mov     BlockNode_payload_parent(%rdx), %rcx
    jmp     2b
8:  xor     %eax, %eax
7:  LEAVE (0 + 64)
6:  mov     %rcx, (%r15)
    xor     %eax, %eax
    LEAVE (0 + 64)
SPEC_END on_execution_payload_envelope
.endif

/* ---------------------------------------------------------------- Data availability */

.if FORK == FORK_DENEB || FORK == FORK_ELECTRA
/*
 * (blob_kzg_commitments, blobs, proofs, settings, scratch, out): verify_blob_kzg_proof_batch of the blobs
 * and proofs that retrieve_blobs_and_proofs gave. Locals: rsp+0 out.
 */
SPEC_FUNCTION is_data_available
    FRAME 16
    mov     %r9, 0(%rsp)
    mov     %rdi, %rax                      # asm-crypto: settings, blobs, commitments, proofs, scratch, valid
    mov     %rcx, %rdi
    mov     %rdx, %rcx
    mov     %rax, %rdx
    CALL_GLOBAL crypto_kzg_verify_blob_kzg_proof_batch
    cmp     $CRYPTO_BUFFER_TOO_SMALL, %rax
    je      9f
    test    %rax, %rax
    jz      8f
    mov     0(%rsp), %rcx                   # a KZG input that fails its checks: the spec's exception, not available
    movq    $0, (%rcx)
8:  xor     %eax, %eax
    UNFRAME 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    UNFRAME 16
SPEC_END is_data_available
.endif

.if FORK >= FORK_GLOAS
/* Gloas (sidecar rdi, bid rsi, out rdx): the bid's blob_kzg_commitments are the commitments. */
SPEC_LEAF verify_data_column_sidecar
    movq    $0, (%rdx)
    cmpq    $NUMBER_OF_COLUMNS, DataColumnSidecar_index(%rdi)   # sidecar.index < NUMBER_OF_COLUMNS
    jae     8f
    mov     (DataColumnSidecar_column + 8)(%rdi), %rax
    test    %rax, %rax                      # a sidecar for zero blobs is invalid
    jz      8f
    cmp     (ExecutionPayloadBid_blob_kzg_commitments + 8)(%rsi), %rax  # as many cells as commitments
    jne     8f
    cmp     (DataColumnSidecar_kzg_proofs + 8)(%rdi), %rax  # as many cells as proofs
    jne     8f
    movq    $1, (%rdx)
8:  RETURN_OK
SPEC_END verify_data_column_sidecar
.endif

.if FORK >= FORK_FULU
.if FORK == FORK_FULU

/* Locals: rsp+0 epoch, rsp+8 blob parameters (16), rsp+24 sidecar, rsp+32 out. */
SPEC_FUNCTION verify_data_column_sidecar
    FRAME 48
    mov     %rdi, 24(%rsp)
    mov     %rdx, 32(%rsp)
    movq    $0, (%rdx)
    cmpq    $NUMBER_OF_COLUMNS, DataColumnSidecar_index(%rdi)   # sidecar.index < NUMBER_OF_COLUMNS
    jae     8f
    cmpq    $0, (DataColumnSidecar_kzg_commitments + 8)(%rdi)   # a sidecar for zero blobs is invalid
    je      8f
    mov     (DataColumnSidecar_signed_block_header + SignedBeaconBlockHeader_message + BeaconBlockHeader_slot)(%rdi), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (%rsp)
    mov     %rsp, %rdi                      # get_blob_parameters(epoch).max_blobs_per_block
    lea     8(%rsp), %rdx
    call    lantern_get_blob_parameters
    mov     24(%rsp), %rdi
    mov     (DataColumnSidecar_kzg_commitments + 8)(%rdi), %rax
    cmp     16(%rsp), %rax
    ja      8f
    cmp     (DataColumnSidecar_column + 8)(%rdi), %rax
    jne     8f
    cmp     (DataColumnSidecar_kzg_proofs + 8)(%rdi), %rax
    jne     8f
    mov     32(%rsp), %rdx
    movq    $1, (%rdx)
8:  xor     %eax, %eax
    UNFRAME 48
SPEC_END verify_data_column_sidecar
.endif

/* A list of r14 entries of stride bytes at the end of scratch r12, below r15: its address to slot. Uses rax, rcx. */
.macro DA_LIST slot, stride
    imul    $(\stride), %r14, %rax
    add     $LIST_FIXED, %rax
    sub     %rax, %r15
    lea     (%r12,%r15), %rcx
    mov     %rax, LIST_SIZE(%rcx)
    movq    $LIST_FIXED, LIST_OFFSET(%rcx)
    mov     %r14, LIST_COUNT(%rcx)
    mov     %rcx, \slot(%rsp)
.endm

/*
 * rbx sidecar, rbp settings, r12 scratch, r13 out, r14 n, r15 scratch size left;
 * S7 the seventh argument of the KZG call, S8 commitments, S9 cell indices, S10 cells,
 * L proofs, L+8 valid; gloas: the bid at L+8 until its commitments are copied.
 * Fulu (sidecar, settings, scratch, out); gloas (sidecar, bid, settings, scratch, out).
 */
SPEC_FUNCTION verify_data_column_sidecar_kzg_proofs
    ENTER 16
    mov     %rdi, %rbx
.if FORK >= FORK_GLOAS
    mov     %rsi, (L + 8)(%rsp)
    mov     %rdx, %rbp
    mov     %rcx, %r12
    mov     %r8, %r13
    movq    $0, (%r13)
    mov     (ExecutionPayloadBid_blob_kzg_commitments + 8)(%rsi), %r14
.else
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    movq    $0, (%r13)
    mov     (DataColumnSidecar_kzg_commitments + 8)(%rbx), %r14
.endif
    mov     %r14, %rax
    MOVQ    %rcx, DA_SCRATCH_PER_BLOB
    mul     %rcx
    jc      9f
    MOVQ    %rcx, DA_SCRATCH_FIXED
    add     %rcx, %rax
    jc      9f
    mov     (%r12), %r15
    cmp     %rax, %r15
    jb      9f
    DA_LIST S8, 48                          # commitments_bytes = sidecar.kzg_commitments; gloas: the bid's
    DA_LIST S9, 8                           # cell_indices = [sidecar.index] * len(sidecar.column)
    DA_LIST S10, CRYPTO_KZG_CELL_SIZE       # cells = sidecar.column
    DA_LIST L, 48                           # proofs_bytes = sidecar.kzg_proofs
    mov     S8(%rsp), %rdi
    add     $LIST_FIXED, %rdi
.if FORK >= FORK_GLOAS
    mov     (L + 8)(%rsp), %rax
    PART    %rsi, %rdx, %rax, ExecutionPayloadBid_blob_kzg_commitments
.else
    PART    %rsi, %rdx, %rbx, DataColumnSidecar_kzg_commitments
.endif
    imul    $48, %rdx, %rdx
    call    lantern_copy
    mov     DataColumnSidecar_index(%rbx), %rax
    mov     S9(%rsp), %rdi
    add     $LIST_FIXED, %rdi
    mov     %r14, %rcx
    rep stosq
    mov     S10(%rsp), %rdi
    add     $LIST_FIXED, %rdi
    PART    %rsi, %rdx, %rbx, DataColumnSidecar_column
    shl     $11, %rdx
    call    lantern_copy
    mov     L(%rsp), %rdi
    add     $LIST_FIXED, %rdi
    PART    %rsi, %rdx, %rbx, DataColumnSidecar_kzg_proofs
    imul    $48, %rdx, %rdx
    call    lantern_copy
    mov     %r15, (%r12)                    # asm-crypto's scratch: the front
    mov     %rbp, %rdi
    mov     S8(%rsp), %rsi
    mov     S9(%rsp), %rdx
    mov     S10(%rsp), %rcx
    mov     L(%rsp), %r8
    mov     %r12, %r9
    lea     (L + 8)(%rsp), %rax             # valid, the seventh argument, on the stack
    mov     %rax, S7(%rsp)
    CALL_GLOBAL crypto_kzg_verify_cell_kzg_proof_batch
    cmp     $CRYPTO_BUFFER_TOO_SMALL, %rax
    je      9f
    test    %rax, %rax
    jnz     8f                              # an input that does not decode: the spec raises
    mov     (L + 8)(%rsp), %rax
    mov     %rax, (%r13)
8:  xor     %eax, %eax
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END verify_data_column_sidecar_kzg_proofs
.endif

.if FORK == FORK_FULU

/*
 * rbx sidecar, rbp settings, r12 config, r13 scratch, r14 out, r15 sidecars left; S7 scratch size,
 * S8 beacon_block_root. Locals: L the header's root (32).
 */
SPEC_FUNCTION is_data_available
    ENTER 32
    mov     %rdi, S8(%rsp)
    PART    %rbx, %r15, %rsi, 8             # a standalone list: its PartRef at 8
    mov     %rdx, %rbp
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    mov     (%r13), %rax
    mov     %rax, S7(%rsp)
    movq    $1, (%r14)                      # all([]) is True
1:  test    %r15, %r15
    jz      8f
    mov     S7(%rsp), %rax                  # hash_tree_root(column_sidecar.signed_block_header.message) == beacon_block_root
    mov     %rax, (%r13)
    ADDRESS %rdi, lantern_type_BeaconBlockHeader
    lea     (DataColumnSidecar_signed_block_header + SignedBeaconBlockHeader_message)(%rbx), %rsi
    mov     %r13, %rdx
    lea     L(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     9f
    lea     L(%rsp), %rax
    mov     S8(%rsp), %rcx
    NE32    %rax, %rcx, 6f
    mov     %rbx, %rdi                      # and verify_data_column_sidecar(column_sidecar)
    mov     %r12, %rsi
    mov     %r14, %rdx
    call    lantern_verify_data_column_sidecar
    cmpq    $0, (%r14)
    je      8f
    mov     S7(%rsp), %rax                  # and verify_data_column_sidecar_inclusion_proof(column_sidecar)
    mov     %rax, (%r13)
    mov     %rbx, %rdi
    mov     %r13, %rsi
    mov     %r14, %rdx
    call    lantern_verify_data_column_sidecar_inclusion_proof
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r14)
    je      8f
    mov     S7(%rsp), %rax                  # and verify_data_column_sidecar_kzg_proofs(column_sidecar)
    mov     %rax, (%r13)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r13, %rdx
    mov     %r14, %rcx
    call    lantern_verify_data_column_sidecar_kzg_proofs
    test    %rax, %rax
    jnz     7f
    cmpq    $0, (%r14)
    je      8f
    add     (%rbx), %rbx
    dec     %r15
    jmp     1b
6:  movq    $0, (%r14)
8:  xor     %eax, %eax
7:  mov     S7(%rsp), %rcx
    mov     %rcx, (%r13)
    LEAVE 32
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     7b
SPEC_END is_data_available
.endif
