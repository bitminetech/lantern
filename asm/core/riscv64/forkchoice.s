/*
 * Fork choice, RISC-V. Requirements: docs/reference/fork-choice.md.
 * A ForkChoiceNode is the index of its BlockNode in the store; in gloas, the index and a payload status.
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

/* dst = the address of node idx of store st. Uses a6, a7. */
.macro NODE dst, st, idx
    ld      a6, Store_blocks(\st)
    add     a6, \st, a6
    li      a7, BlockNode__mem
    mul     a7, \idx, a7
    add     \dst, a6, a7
.endm

/* dst = get_current_slot(store st); branch to fail when time_ms is before genesis_time_ms. Uses a6. */
.macro STORE_SLOT dst, st, fail
    ld      \dst, Store_time_ms(\st)
    ld      a6, Store_genesis_time_ms(\st)
    bltu    \dst, a6, \fail
    sub     \dst, \dst, a6
    ld      a6, (Store_config + CONFIG_SLOT_DURATION_MS)(\st)
    divu    \dst, \dst, a6
.endm

/* The 40-byte Checkpoint at dst = the one at src. Uses a6, a7. */
.macro COPY40 dst, src
    COPY32  \dst, \src
    ld      a6, 32(\src)
    sd      a6, 32(\dst)
.endm

/* Branch to label when the Checkpoints at a and at b differ. Uses a6, a7. */
.macro NE40 a, b, label
    NE32    \a, \b, \label
    ld      a6, 32(\a)
    ld      a7, 32(\b)
    bne     a6, a7, \label
.endm

/* Branch to fail when the balances of store st are not those of its justified checkpoint. Uses t5, t6, a6, a7. */
.macro NEED_BALANCES st, fail
    addi    t5, \st, Store_balances_checkpoint
    addi    t6, \st, Store_justified_checkpoint
    NE40    t5, t6, \fail
.endm

/* The Checkpoint at dst = the one at src when src's epoch is greater (lantern_update_checkpoints). Uses a6, a7. */
.macro RAISE dst, src
    ld      a6, Checkpoint_epoch(\src)
    ld      a7, Checkpoint_epoch(\dst)
    bgeu    a7, a6, 98f
    COPY40  \dst, \src
98:
.endm

/* Branch to gt when the root at a is greater than the root at b as a byte string, else to le. Uses i, a6, a7. */
.macro ROOT_GT a, b, gt, le, i
    li      \i, 0
97: add     a6, \a, \i
    lbu     a6, 0(a6)
    add     a7, \b, \i
    lbu     a7, 0(a7)
    bltu    a7, a6, \gt
    bltu    a6, a7, \le
    addi    \i, \i, 1
    li      a6, 32
    bltu    \i, a6, 97b
    j       \le
.endm

/* dst = 1 when validator v is active at epoch and not slashed, else 0. Uses a6. */
.macro ACTIVE_UNSLASHED dst, v, epoch
    li      \dst, 0
    ld      a6, Validator_activation_epoch(\v)
    bltu    \epoch, a6, 96f                 # activation_epoch <= epoch
    ld      a6, Validator_exit_epoch(\v)
    bgeu    \epoch, a6, 96f                 # epoch < exit_epoch
    lbu     a6, Validator_slashed(\v)
    bnez    a6, 96f
    li      \dst, 1
96:
.endm

/* ---------------------------------------------------------------- Nodes */

/* Convert a newest-first distance back to the store's zero-based index. */
.macro FIND_STORE_NODE base
    addi    a2, sp, (\base)
    COPY32  a2, a1
    mv      a1, a2
    addi    a2, a1, 56
    ld      t0, Store_blocks(a0)
    ld      t1, (Store_blocks + 8)(a0)
    add     a0, a0, t0
    li      t2, BlockNode__mem
    neg     t0, t2
    sd      t1, 32(a1)
    sd      t0, 40(a1)
    snez    t0, t1
    sub     t1, t1, t0
    mul     t1, t1, t2
    sd      t1, 48(a1)
    call    lantern_find_node
    ld      a0, (\base + 56)(sp)
    ld      t0, (\base + 32)(sp)
    li      t1, -1
    beq     a0, t1, 98f
    addi    t0, t0, -1
    sub     a0, t0, a0
98:
.endm

/* BlockNode table, root and reverse traversal layout, distance or NODE_NONE. */
LOCAL_FUNCTION lantern_find_node
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t1, 48(a1)
    add     a0, a0, t1
    .option pop
    ROOT_LOOKUP
END_FUNCTION lantern_find_node

/* An index and payload status occupy two words, including PENDING before Gloas. */
LOCAL_FUNCTION lantern_ancestor
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a6, Store_blocks(a0)
    add     a6, a0, a6
    ld      t2, 8(a1)
    ld      a1, 0(a1)
    ld      a2, 0(a2)
    li      a4, BlockNode__mem
    li      t0, -1
1:  mul     a5, a1, a4
    add     a5, a6, a5
    ld      t1, BlockNode_slot(a5)
    bgeu    a2, t1, 2f
.if FORK >= FORK_GLOAS
    ld      t2, BlockNode_parent_payload(a5)
.else
    li      t2, PAYLOAD_STATUS_PENDING
.endif
    ld      a1, BlockNode_parent(a5)
    bne     a1, t0, 1b
    li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    ret
2:  sd      a1, 0(a3)
    sd      t2, 8(a3)
    .option pop
    li      a0, LANTERN_OK
    ret
END_FUNCTION lantern_ancestor

/* Use 40 bytes of caller locals for two node values and a slot. */

.macro ANCESTOR_AT base
    sd      a1, (\base)(sp)
    li      t2, PAYLOAD_STATUS_PENDING
    sd      t2, (\base + 8)(sp)
    sd      a2, (\base + 16)(sp)
    addi    a1, sp, (\base)
    addi    a2, sp, (\base + 16)
    addi    a3, sp, (\base + 24)
    call    lantern_ancestor
    bnez    a0, 91f
    ld      a1, (\base + 24)(sp)
    ld      t2, (\base + 32)(sp)
91:
.endm

/* Caller locals at base hold the pending node, epoch and two-word checkpoint. */
.macro CHECKPOINT_AT base, fail
    sd      a1, (\base)(sp)
    li      t2, PAYLOAD_STATUS_PENDING
    sd      t2, (\base + 8)(sp)
    sd      a2, (\base + 16)(sp)
    addi    a1, sp, (\base)
    addi    a2, sp, (\base + 16)
    addi    a3, sp, (\base + 24)
    call    lantern_checkpoint_block
    bnez    a0, \fail
    ld      a1, (\base + 24)(sp)
.endm

/* Compute the epoch's first slot in a local word. The walk writes the result directly. */
LOCAL_FUNCTION lantern_checkpoint_block
    FRAME 16
    ld      a2, 0(a2)
    srli    a4, a2, (64 - LOG2_SLOTS_PER_EPOCH)
    bnez    a4, 9f
    slli    a2, a2, LOG2_SLOTS_PER_EPOCH
    sd      a2, 0(sp)
    mv      a2, sp
    call    lantern_ancestor
    UNFRAME 16
9:  li      a0, LANTERN_INVALID_OVERFLOW
    UNFRAME 16
END_FUNCTION lantern_checkpoint_block

SPEC_LEAF get_current_slot
    STORE_SLOT a2, a0, 9f
    sd      a2, 0(a1)
    RETURN_OK
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_current_slot

SPEC_LEAF get_current_store_epoch
    STORE_SLOT a2, a0, 9f
    srli    a2, a2, LOG2_SLOTS_PER_EPOCH
    sd      a2, 0(a1)
    RETURN_OK
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_current_store_epoch

SPEC_FUNCTION get_ancestor
.if FORK >= FORK_GLOAS
    FRAME 0
    call    lantern_ancestor
    UNFRAME 0
.else
    FRAME 48
    sd      a3, 40(sp)
    ld      a1, 0(a1)
    ld      a2, 0(a2)
    ANCESTOR_AT 0
    bnez    a0, 1f
    ld      a3, 40(sp)
    sd      a1, 0(a3)
1:  UNFRAME 48
.endif
SPEC_END get_ancestor

/* ETHLIB checks the epoch before looking up the root. Search newest first,
 * follow parent indices, then publish all four root words on success. */
SPEC_FUNCTION get_checkpoint_block
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t3, 0(a2)
    slli    t4, t3, LOG2_SLOTS_PER_EPOCH
    srli    t3, t3, (64 - LOG2_SLOTS_PER_EPOCH)
    bnez    t3, 4f
    ld      a6, Store_blocks(a0)
    add     a6, a0, a6
    li      a4, BlockNode__mem
    li      t0, -1
    ld      a7, (Store_blocks + 8)(a0)
5:  beqz    a7, 3f
    addi    a7, a7, -1
    mul     a5, a7, a4
    add     a5, a6, a5
    ld      t3, 0(a5)
    ld      t1, 0(a1)
    xor     t3, t3, t1
    ld      t2, 8(a5)
    ld      t1, 8(a1)
    xor     t2, t2, t1
    or      t3, t3, t2
    ld      t2, 16(a5)
    ld      t1, 16(a1)
    xor     t2, t2, t1
    or      t3, t3, t2
    ld      t2, 24(a5)
    ld      t1, 24(a1)
    xor     t2, t2, t1
    or      t3, t3, t2
    bnez    t3, 5b
    mv      a1, a7
1:  mul     a5, a1, a4
    add     a5, a6, a5
    ld      t1, BlockNode_slot(a5)
    bgeu    t4, t1, 2f
    ld      a1, BlockNode_parent(a5)
    bne     a1, t0, 1b
3:  li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    ret
4:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
2:  ld      a4, 0(a5)
    ld      t1, 8(a5)
    ld      t2, 16(a5)
    ld      t3, 24(a5)
    sd      a4, 0(a3)
    sd      t1, 8(a3)
    sd      t2, 16(a3)
    sd      t3, 24(a3)
    .option pop
    li      a0, LANTERN_OK
    ret
SPEC_END get_checkpoint_block

/* ---------------------------------------------------------------- Weights */

.if FORK >= FORK_GLOAS
/*
 * a0 = status, a1 = get_attestation_score(store a0, node (a1, payload status a2)) with the store's
 * balances. A leaf; uses a0, a2-a7, t0-t6. An overflow is reported after the sum, as the spec's Gwei does.
 * a3 nodes, a5 the node's slot, t0 entry, t1 entries left, t2 sum, t3 carries, t5 m, t6 its node,
 * a6 the status of the supported node on the way.
 */
LOCAL_FUNCTION lantern_attestation_score
    UNWIND_END_PROLOGUE
    ld      a3, Store_blocks(a0)
    add     a3, a0, a3                      # the nodes
    li      a4, BlockNode__mem
    mul     a5, a1, a4
    add     a5, a3, a5
    ld      a5, BlockNode_slot(a5)          # store.blocks[node.root].slot
    PART    t0, t1, a0, Store_validators
    li      t2, 0                           # the sum
    li      t3, 0                           # carries
1:  beqz    t1, 5f
    addi    t1, t1, -1
    ld      t4, StoreValidator_flags(t0)
    andi    a0, t4, (STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING)
    li      a7, STORE_ACTIVE_UNSLASHED      # unslashed and active, not equivocating
    bne     a0, a7, 4f
    ld      t5, StoreValidator_latest_node(t0)
    li      a7, -1                          # index in store.latest_messages
    beq     t5, a7, 4f
    mul     t6, t5, a4
    add     t6, a3, t6
    ld      a0, BlockNode_slot(t6)          # get_supported_node: FULL or EMPTY when the block is before the message's slot
    ld      a7, StoreValidator_latest_epoch(t0)
    li      a6, PAYLOAD_STATUS_PENDING
    bgeu    a0, a7, 11f
    srli    a6, t4, 3                       # STORE_PAYLOAD_PRESENT: FULL, else EMPTY
    andi    a6, a6, 1
11: ld      a0, BlockNode_payload_parent(t6)    # optimistic sync: not below a removed full node
    li      a7, -1
    beq     a0, a7, 12f
    mul     a0, a0, a4
    add     a0, a3, a0
    ld      a0, BlockNode_payload_status(a0)
    li      a7, PAYLOAD_STATUS_INVALIDATED
    beq     a0, a7, 4f
12: li      a7, PAYLOAD_STATUS_FULL         # nor the full node of an INVALIDATED payload
    bne     a6, a7, 2f
    ld      a0, BlockNode_payload_status(t6)
    li      a7, PAYLOAD_STATUS_INVALIDATED
    beq     a0, a7, 4f
2:  ld      a0, BlockNode_slot(t6)          # is_ancestor(supported node, node): get_ancestor to the node's slot
    bgeu    a5, a0, 3f
    ld      a6, BlockNode_parent_payload(t6)
    ld      t5, BlockNode_parent(t6)
    li      a7, -1
    beq     t5, a7, 9f
    mul     t6, t5, a4
    add     t6, a3, t6
    j       2b
3:  bne     t5, a1, 4f                      # the same root, and the same status or a pending node
    li      a7, PAYLOAD_STATUS_PENDING
    beq     a2, a7, 31f
    bne     a6, a2, 4f
31: ld      a0, StoreValidator_effective_balance(t0)
    add     a0, t2, a0
    sltu    a7, a0, t2
    or      t3, t3, a7
    mv      t2, a0
4:  addi    t0, t0, StoreValidator__mem
    j       1b
5:  bnez    t3, 8f
    mv      a1, t2
    li      a0, LANTERN_OK
    ret
8:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
9:  li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    ret
END_FUNCTION lantern_attestation_score
.else
/*
 * a0 = status, a1 = get_attestation_score(store a0, node a1) with the store's balances.
 * A leaf; uses a2-a5, t0-t6. An overflow is reported after the sum, as the spec's Gwei does.
 */
LOCAL_FUNCTION lantern_attestation_score
    UNWIND_END_PROLOGUE
    ld      a2, Store_blocks(a0)
    add     a2, a0, a2                      # the nodes
    li      a3, BlockNode__mem
    mul     a4, a1, a3
    add     a4, a2, a4
    ld      a4, BlockNode_slot(a4)          # store.blocks[node.root].slot
    PART    a5, t0, a0, Store_validators
    li      t1, 0                           # the sum
    li      t2, 0                           # carries
1:  beqz    t0, 5f
    addi    t0, t0, -1
    ld      t3, StoreValidator_flags(a5)
    andi    t3, t3, (STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING)
    li      t4, STORE_ACTIVE_UNSLASHED      # unslashed and active, not equivocating
    bne     t3, t4, 4f
    ld      t3, StoreValidator_latest_node(a5)
    li      t4, -1                          # index in store.latest_messages
    beq     t3, t4, 4f
    mul     t5, t3, a3                      # not a vote for an INVALIDATED block (optimistic sync)
    add     t5, a2, t5
    ld      t6, BlockNode_payload_status(t5)
    li      t5, PAYLOAD_STATUS_INVALIDATED
    beq     t6, t5, 4f
2:  mul     t5, t3, a3                      # is_ancestor(latest message node, node)
    add     t5, a2, t5
    ld      t6, BlockNode_slot(t5)
    bgeu    a4, t6, 3f
    ld      t3, BlockNode_parent(t5)
    bne     t3, t4, 2b
    li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    ret
3:  bne     t3, a1, 4f
    ld      t5, StoreValidator_effective_balance(a5)
    add     t6, t1, t5
    sltu    t5, t6, t1
    or      t2, t2, t5
    mv      t1, t6
4:  addi    a5, a5, StoreValidator__mem
    j       1b
5:  bnez    t2, 9f
    mv      a1, t1
    li      a0, LANTERN_OK
    ret
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_attestation_score
.endif

/* calculate_committee_fraction. Pointers to total balance, percent and output. */
LOCAL_FUNCTION lantern_committee_fraction
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a3, 0(a0)
    srli    a3, a3, LOG2_SLOTS_PER_EPOCH
    ld      a4, 0(a1)
    mulhu   a5, a3, a4
    bnez    a5, 9f
    mul     a3, a3, a4
    li      a4, 100
    divu    a3, a3, a4
    sd      a3, 0(a2)
    li      a0, LANTERN_OK
    .option pop
    ret
    .option push
    .option norvc
9:  li      a0, LANTERN_INVALID_OVERFLOW
    .option pop
    ret
END_FUNCTION lantern_committee_fraction

.if FORK >= FORK_GLOAS
.macro PTC_WORD pair
    ld      t3, (\pair + 8)(a0)
    ld      t4, 32(a0)
    xor     t3, t3, t4
    ld      t4, \pair(a0)
    and     t3, t3, t4
    mv      t4, t3
    srli    t4, t4, 1
    ld      t6, 0(a0)
    and     t4, t4, t6
    and     t3, t3, t6
    add     t3, t3, t4
    mv      t4, t3
    srli    t4, t4, 2
    ld      t6, 8(a0)
    and     t4, t4, t6
    and     t3, t3, t6
    add     t3, t3, t4
    mv      t4, t3
    srli    t4, t4, 4
    ld      t6, 16(a0)
    and     t4, t4, t6
    and     t3, t3, t6
    add     t3, t3, t4
    mv      t4, t3
    srli    t4, t4, 8
    ld      t6, 24(a0)
    and     t4, t4, t6
    and     t3, t3, t6
    add     t3, t3, t4
.endm
/*
 * Count votes in parallel lanes. Two adjacent fields merge at each shift,
 * then eight partial counts accumulate without a carry out of any lane.
 */
LOCAL_FUNCTION lantern_payload_vote
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    PTC_WORD 56
    mv      t1, t3
    PTC_WORD 72
    add     t1, t1, t3
    PTC_WORD 88
    add     t1, t1, t3
    PTC_WORD 104
    add     t1, t1, t3
    PTC_WORD 120
    add     t1, t1, t3
    PTC_WORD 136
    add     t1, t1, t3
    PTC_WORD 152
    add     t1, t1, t3
    PTC_WORD 168
    add     t1, t1, t3
    /* Sum the four 16-bit lanes. */
    mv      t3, t1
    srli    t3, t3, 32
    add     t1, t1, t3
    mv      t3, t1
    srli    t3, t3, 16
    add     t1, t1, t3
    slli    t1, t1, 48
    srli    t1, t1, 48
    /* Strict majority if verified, the negative side otherwise. */
    ld      t3, 48(a0)
    sub     t3, t3, t1
    srli    t3, t3, 63
    ld      t4, 32(a0)
    srli    t4, t4, 63
    xor     t3, t3, t4
    ld      t6, 40(a0)
    and     t3, t3, t6
    xor     t3, t3, t4
    mv      t1, t3
    sd      t1, 0(a1)
    li      a0, 0
    ret
    .option pop
END_FUNCTION lantern_payload_vote

.macro CHECK_PTC base, votes, side
    li      t0, 0x5555555555555555
    sd      t0, (\base + 0)(sp)
    li      t0, 0x3333333333333333
    sd      t0, (\base + 8)(sp)
    li      t0, 0x0f0f0f0f0f0f0f0f
    sd      t0, (\base + 16)(sp)
    li      t0, 0x00ff00ff00ff00ff
    sd      t0, (\base + 24)(sp)
    li      t0, (\side - 1)
    sd      t0, (\base + 32)(sp)
    ld      t0, BlockNode_payload_verified(a0)
    sd      t0, (\base + 40)(sp)
    li      t0, (PTC_SIZE / 2)
    sd      t0, (\base + 48)(sp)
.if PTC_SIZE == 512
    ld      t0, (\votes + 0)(a0)
    sd      t0, (\base + 56)(sp)
    ld      t0, (\votes + 64)(a0)
    sd      t0, (\base + 64)(sp)
    ld      t0, (\votes + 8)(a0)
    sd      t0, (\base + 72)(sp)
    ld      t0, (\votes + 72)(a0)
    sd      t0, (\base + 80)(sp)
    ld      t0, (\votes + 16)(a0)
    sd      t0, (\base + 88)(sp)
    ld      t0, (\votes + 80)(a0)
    sd      t0, (\base + 96)(sp)
    ld      t0, (\votes + 24)(a0)
    sd      t0, (\base + 104)(sp)
    ld      t0, (\votes + 88)(a0)
    sd      t0, (\base + 112)(sp)
    ld      t0, (\votes + 32)(a0)
    sd      t0, (\base + 120)(sp)
    ld      t0, (\votes + 96)(a0)
    sd      t0, (\base + 128)(sp)
    ld      t0, (\votes + 40)(a0)
    sd      t0, (\base + 136)(sp)
    ld      t0, (\votes + 104)(a0)
    sd      t0, (\base + 144)(sp)
    ld      t0, (\votes + 48)(a0)
    sd      t0, (\base + 152)(sp)
    ld      t0, (\votes + 112)(a0)
    sd      t0, (\base + 160)(sp)
    ld      t0, (\votes + 56)(a0)
    sd      t0, (\base + 168)(sp)
    ld      t0, (\votes + 120)(a0)
    sd      t0, (\base + 176)(sp)
.elseif PTC_SIZE == 16
    lhu     t0, (\votes + 0)(a0)
    sd      t0, (\base + 56)(sp)
    lhu     t0, (\votes + 2)(a0)
    sd      t0, (\base + 64)(sp)
    li      t0, 0
    sd      t0, (\base + 72)(sp)
    sd      t0, (\base + 80)(sp)
    sd      t0, (\base + 88)(sp)
    sd      t0, (\base + 96)(sp)
    sd      t0, (\base + 104)(sp)
    sd      t0, (\base + 112)(sp)
    sd      t0, (\base + 120)(sp)
    sd      t0, (\base + 128)(sp)
    sd      t0, (\base + 136)(sp)
    sd      t0, (\base + 144)(sp)
    sd      t0, (\base + 152)(sp)
    sd      t0, (\base + 160)(sp)
    sd      t0, (\base + 168)(sp)
    sd      t0, (\base + 176)(sp)
.else
.error "unsupported PTC size"
.endif
    addi    a0, sp, (\base + 0)
    addi    a1, sp, (\base + 184)
    call    lantern_payload_vote
    ld      a0, (\base + 184)(sp)
.endm

/* Extend a verified previous-slot payload given affirmative votes and boost facts. */
LOCAL_FUNCTION lantern_should_extend_payload
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, 0(a0)
    ld      t1, 8(a0)
    ld      t2, 16(a0)
    ld      t3, 24(a0)
    ld      t4, 32(a0)
    and     t1, t1, t2
    xori    t3, t3, 1
    or      t3, t3, t4
    or      t1, t1, t3
    and     t2, t1, t0
    sd      t2, 0(a1)
    RETURN_OK
    .option pop
END_FUNCTION lantern_should_extend_payload

/* Resolved Gloas head, requested slot and the two negative PTC results. */
LOCAL_FUNCTION lantern_should_build_on_full
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, 0(a0)
    addi    t0, t0, 1
    beqz    t0, 9f
    ld      t1, 8(a0)
    ld      t2, 16(a0)
    bne     t0, t1, 1f
    ld      t3, 24(a0)
    ld      t4, 32(a0)
    or      t3, t3, t4
    xori    t3, t3, 1
    and     t2, t2, t3
1:  sd      t2, 0(a1)
    RETURN_OK
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
    .option pop
END_FUNCTION lantern_should_build_on_full

/* L+0 vote query, L+184 vote result, L+192 decision, L+232 answer, L+240 block pointer.
 * The callers already resolved the block. Skip both votes outside the previous full slot.
 */
.macro BUILD_ON_FULL fail
    sd      t2, 240(sp)
    ld      t3, BlockNode_slot(t2)
    sd      t3, 192(sp)
    sd      a2, 200(sp)
    sd      t1, 208(sp)
    sd      zero, 216(sp)
    sd      zero, 224(sp)
    addi    t3, t3, 1
    beqz    t3, 81f
    bne     t3, a2, 81f
    beqz    t1, 81f
    ld      a0, 240(sp)
    CHECK_PTC 0, BlockNode_timeliness_set, 0
    sd      a0, 216(sp)
    bnez    a0, 81f
    ld      a0, 240(sp)
    CHECK_PTC 0, BlockNode_availability_set, 0
    sd      a0, 224(sp)
81: addi    a0, sp, 192
    addi    a1, sp, 232
    call    lantern_should_build_on_full
    bnez    a0, \fail
    ld      a0, 232(sp)
.endm

.endif

.if FORK >= FORK_FULU                           /* from fulu for the proposer_preferences of the epoch before the gloas fork */
/*
 * a0 = is_valid_dependent_root(store a0, node a1, dependent_slot a2) with a3 the node of get_head(store):
 * 1 when node a1 is the head, or a node whose parent is a1 has a slot above dependent_slot. A leaf;
 * uses a4-a6, a7.
 */
LOCAL_FUNCTION lantern_is_valid_dependent_root
    UNWIND_END_PROLOGUE
    beq     a1, a3, 9f
    PART    a4, a5, a0, Store_blocks
1:  beqz    a5, 8f
    ld      a6, BlockNode_parent(a4)
    bne     a6, a1, 2f
    ld      a6, BlockNode_slot(a4)
    bltu    a2, a6, 9f
2:  addi    a4, a4, BlockNode__mem
    addi    a5, a5, -1
    j       1b
8:  li      a0, 0
    ret
9:  li      a0, 1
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
    .option push
    .option norvc
    ld      a4, 8(a2)
    ld      a5, Store_validators(a0)
    add     a5, a5, a0
    ld      a6, (Store_validators + 8)(a0)
    li      t0, (STORE_BOOST_COMMITTEE | STORE_EQUIVOCATING)
    li      t1, (STORE_BOOST_COMMITTEE | STORE_EQUIVOCATING | STORE_IN_REGISTRY)
1:  beqz    a6, 3f
    ld      a7, StoreValidator_flags(a5)
    andi    a7, a7, (STORE_BOOST_COMMITTEE | STORE_EQUIVOCATING | STORE_IN_REGISTRY)
    beq     a7, t0, 9f
    bne     a7, t1, 2f
    ld      a7, StoreValidator_effective_balance(a5)
    add     a4, a4, a7
    bltu    a4, a7, 8f
2:  addi    a5, a5, StoreValidator__mem
    addi    a6, a6, -1
    j       1b
3:  ld      a7, 0(a2)
    bgeu    a4, a7, 6f
    ld      a2, BlockNode_slot(a1)
    ld      a4, BlockNode_proposer_index(a1)
    ld      a5, Store_blocks(a0)
    add     a5, a5, a0
    ld      a6, (Store_blocks + 8)(a0)
4:  beqz    a6, 6f
    beq     a5, a1, 5f
    ld      a7, BlockNode_timely(a5)
    andi    a7, a7, (1 << PTC_TIMELINESS_INDEX)
    beqz    a7, 5f
    ld      a7, BlockNode_proposer_index(a5)
    bne     a7, a4, 5f
    ld      a7, BlockNode_slot(a5)
    beq     a7, a2, 7f
5:  addi    a5, a5, BlockNode__mem
    addi    a6, a6, -1
    j       4b
6:  li      a7, 1
    sd      a7, 0(a3)
    li      a0, LANTERN_OK
    ret
7:  li      a0, LANTERN_OK
    sd      a0, 0(a3)
    ret
8:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
9:  li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    ret
    .option pop
END_FUNCTION lantern_boost_applies

/*
 * (node, ptc, vote, count). The vote supplies four u64 words in order,
 * validator index, payload present, blob data available, write flag.
 * Count every occurrence, including repeats. Record both votes if requested.
 */
LOCAL_FUNCTION lantern_ptc_vote
    UNWIND_END_PROLOGUE
    mv      a7, a3
    ld      a3, 8(a2)
    ld      a4, 16(a2)
    ld      a5, 24(a2)
    ld      a2, 0(a2)
    li      t0, 0
    li      t1, 0
1:  li      t2, PTC_SIZE
    bgeu    t0, t2, 9f
    slli    t2, t0, 3
    add     t2, a1, t2
    ld      t2, 0(t2)
    bne     t2, a2, 3f
    addi    t1, t1, 1
    beqz    a5, 3f
    srli    t2, t0, 3                       # byte and bit of position t0
    add     t2, a0, t2
    andi    t3, t0, 7
    li      t4, 1
    sll     t4, t4, t3
    not     t6, t4
    lbu     t5, BlockNode_timeliness_set(t2)
    or      t5, t5, t4
    sb      t5, BlockNode_timeliness_set(t2)
    lbu     t5, BlockNode_availability_set(t2)
    or      t5, t5, t4
    sb      t5, BlockNode_availability_set(t2)
    lbu     t5, BlockNode_timeliness_value(t2)
    and     t5, t5, t6
    snez    a6, a3
    sll     a6, a6, t3
    or      t5, t5, a6
    sb      t5, BlockNode_timeliness_value(t2)
    lbu     t5, BlockNode_availability_value(t2)
    and     t5, t5, t6
    snez    a6, a4
    sll     a6, a6, t3
    or      t5, t5, a6
    sb      t5, BlockNode_availability_value(t2)
3:  addi    t0, t0, 1
    j       1b
9:  sd      t1, 0(a7)
    li      a0, LANTERN_OK
    ret
END_FUNCTION lantern_ptc_vote

/*
 * a0 = get_weight(store a0, node (a1, payload status a2)) with the store's balances, as a status; a1 the
 * weight. s1 store, s2 node, s3 status, s4 score, s5 the boosted node.
 */
LOCAL_FUNCTION lantern_weight
    ENTER (0 + 64)
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    li      t0, PAYLOAD_STATUS_PENDING      # is_previous_slot_payload_decision: 0
    beq     s3, t0, 1f
    STORE_SLOT t0, s1, 9f
    NODE    t1, s1, s2
    ld      t1, BlockNode_slot(t1)
    addi    t1, t1, 1
    beqz    t1, 9f
    bne     t1, t0, 1f
    li      a1, 0
    li      a0, LANTERN_OK
    LEAVE (0 + 64)
1:  mv      a0, s1                          # get_attestation_score(store, node, state)
    mv      a1, s2
    mv      a2, s3
    call    lantern_attestation_score
    bnez    a0, 7f
    mv      s4, a1
    addi    a1, s1, Store_proposer_boost_root   # should_apply_proposer_boost: a boost root
    ld      t0, 0(a1)
    ld      t1, 8(a1)
    ld      t2, 16(a1)
    ld      t3, 24(a1)
    or      t0, t0, t1
    or      t2, t2, t3
    or      t0, t0, t2
    beqz    t0, 6f
    mv      a0, s1
    FIND_STORE_NODE (L + 0)
    li      t0, -1
    beq     a0, t0, 8f
    mv      s5, a0
    NODE    t0, s1, s5                      # no boost from a removed node (optimistic sync)
    ld      t1, BlockNode_payload_parent(t0)
    li      t2, -1
    beq     t1, t2, 2f
    NODE    t2, s1, t1
    ld      t2, BlockNode_payload_status(t2)
    li      t3, PAYLOAD_STATUS_INVALIDATED
    beq     t2, t3, 6f
2:  ld      t1, BlockNode_parent(t0)
    li      t2, -1
    beq     t1, t2, 8f
    NODE    t2, s1, t1
    ld      t3, BlockNode_slot(t2)
    addi    t3, t3, 1
    ld      t4, BlockNode_slot(t0)
    bltu    t3, t4, 3f                      # parent.slot + 1 < slot: apply
    sd      t2, (L + 16)(sp)
    mv      a0, s1                          # else is_head_weak of the parent, with its pending score
    mv      a1, t1
    li      a2, PAYLOAD_STATUS_PENDING
    call    lantern_attestation_score
    bnez    a0, 7f
    sd      a1, (L + 8)(sp)
    addi    a0, s1, Store_balances_total
    addi    a1, s1, (Store_config + CONFIG_REORG_HEAD_WEIGHT_THRESHOLD)
    addi    a2, sp, L
    call    lantern_committee_fraction
    bnez    a0, 7f
    addi    a2, sp, (L + 0)
    ld      a1, (L + 16)(sp)
    addi    a3, sp, (L + 24)
    mv      a0, s1
    call    lantern_boost_applies
    bnez    a0, 7f
    ld      a1, (L + 24)(sp)
    beqz    a1, 6f
3:  mv      a0, s1                          # is_ancestor(store, (proposer_boost_root, PENDING), node)
    mv      a1, s5
    NODE    t0, s1, s2
    ld      a2, BlockNode_slot(t0)
    ANCESTOR_AT (L)
    bnez    a0, 7f
    bne     a1, s2, 6f
    li      t0, PAYLOAD_STATUS_PENDING
    beq     s3, t0, 31f
    bne     t2, s3, 6f
31: addi    a0, s1, Store_balances_total
    addi    a1, s1, (Store_config + CONFIG_PROPOSER_SCORE_BOOST)
    addi    a2, sp, L
    call    lantern_committee_fraction
    bnez    a0, 7f
    ld      a1, L(sp)
    add     t0, s4, a1
    bltu    t0, s4, 9f
    mv      s4, t0
6:  mv      a1, s4
    li      a0, LANTERN_OK
7:  LEAVE (0 + 64)
8:  li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE (0 + 64)
9:  li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE (0 + 64)
END_FUNCTION lantern_weight
.else
/* a0 = status, a1 = get_weight(store a0, node a1) with the store's balances. s1 store, s2 node, s3 score. */
LOCAL_FUNCTION lantern_weight
    ENTER (0 + 64)
    mv      s1, a0
    mv      s2, a1
    call    lantern_attestation_score
    bnez    a0, 7f
    mv      s3, a1
    addi    a1, s1, Store_proposer_boost_root
    ld      t0, 0(a1)
    ld      t1, 8(a1)
    ld      t2, 16(a1)
    ld      t3, 24(a1)
    or      t0, t0, t1
    or      t2, t2, t3
    or      t0, t0, t2
    beqz    t0, 6f                          # no proposer_boost_root: the attestation score
    mv      a0, s1
    FIND_STORE_NODE (L + 0)
    li      t0, -1
    beq     a0, t0, 8f
    NODE    t0, s1, a0                      # no boost from an INVALIDATED block (optimistic sync)
    ld      t0, BlockNode_payload_status(t0)
    li      t1, PAYLOAD_STATUS_INVALIDATED
    beq     t0, t1, 6f
    mv      a1, a0                          # is_ancestor(store, proposer_boost_node, node)
    NODE    t0, s1, s2
    ld      a2, BlockNode_slot(t0)
    mv      a0, s1
    ANCESTOR_AT (L)
    bnez    a0, 7f
    bne     a1, s2, 6f
    addi    a0, s1, Store_balances_total
    addi    a1, s1, (Store_config + CONFIG_PROPOSER_SCORE_BOOST)
    addi    a2, sp, L
    call    lantern_committee_fraction
    bnez    a0, 7f
    ld      a1, L(sp)
    add     t0, s3, a1
    bltu    t0, s3, 9f
    mv      s3, t0
6:  mv      a1, s3
    li      a0, LANTERN_OK
7:  LEAVE (0 + 64)
8:  li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE (0 + 64)
9:  li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE (0 + 64)
END_FUNCTION lantern_weight
.endif

SPEC_FUNCTION get_weight
    FRAME 16
    sd      a2, F(sp)
    NEED_BALANCES a0, 8f
.if FORK >= FORK_GLOAS
    ld      a2, 8(a1)                       # the node and its payload status
.endif
    ld      a1, 0(a1)
    call    lantern_weight
    bnez    a0, 7f
    ld      a2, F(sp)
    sd      a1, 0(a2)
7:  UNFRAME 16
8:  li      a0, LANTERN_NEED_JUSTIFIED_STATE
    UNFRAME 16
SPEC_END get_weight

/* ---------------------------------------------------------------- get_head */

.if FORK >= FORK_GLOAS
/* dst = F_FULLOK when the full node of the BlockNode at nd exists: its payload is verified and not INVALIDATED. Uses a6. */
.macro FULL_OK dst, nd
    ld      \dst, BlockNode_payload_verified(\nd)
    ld      a6, BlockNode_payload_status(\nd)
    addi    a6, a6, -PAYLOAD_STATUS_INVALIDATED
    snez    a6, a6
    and     \dst, \dst, a6
    slli    \dst, \dst, 9                   # F_FULLOK
.endm

/*
 * (store, node index, current epoch, answer) -> status. Select the voting source
 * and check its epoch before walking to the finalized checkpoint. Even a failed
 * justification must propagate errors from the checkpoint walk.
 */
LOCAL_FUNCTION lantern_viable_leaf
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t3, 0(a2)
    ld      t0, 0(a1)
    ld      a6, Store_blocks(a0)
    add     a6, a0, a6
    li      a4, BlockNode__mem
    mul     a5, t0, a4
    add     a5, a6, a5
    ld      t1, BlockNode_slot(a5)
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH
    ld      t2, BlockNode_justified_checkpoint(a5)
    bgeu    t1, t3, 5f
    ld      t2, BlockNode_unrealized_justified_checkpoint(a5)
5:  li      a7, 1
    ld      t1, Store_justified_checkpoint(a0)
    beqz    t1, 3f
    beq     t2, t1, 3f
    addi    t1, t2, 2
    bltu    t1, t2, 4f
    bgeu    t1, t3, 3f
    li      a7, 0
3:  addi    a2, a0, Store_finalized_checkpoint
    ld      t3, 0(a2)
    slli    t4, t3, LOG2_SLOTS_PER_EPOCH
    srli    t3, t3, (64 - LOG2_SLOTS_PER_EPOCH)
    bnez    t3, 4f
    ld      a6, Store_blocks(a0)
    add     a6, a0, a6
    ld      a1, 0(a1)
    li      a4, BlockNode__mem
    li      t0, -1
1:  mul     a5, a1, a4
    add     a5, a6, a5
    ld      t1, BlockNode_slot(a5)
    bgeu    t4, t1, 2f
    ld      a1, BlockNode_parent(a5)
    bne     a1, t0, 1b
    li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    ret
4:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
2:  ld      a4, 0(a5)
    ld      t1, 8(a2)
    xor     a4, a4, t1
    ld      t2, 8(a5)
    ld      t1, 16(a2)
    xor     t2, t2, t1
    or      a4, a4, t2
    ld      t2, 16(a5)
    ld      t1, 24(a2)
    xor     t2, t2, t1
    or      a4, a4, t2
    ld      t2, 24(a5)
    ld      t1, 32(a2)
    xor     t2, t2, t1
    or      a4, a4, t2
    sltiu   a4, a4, 1
    ld      t1, 0(a2)
    sltiu   t1, t1, 1
    or      a4, a4, t1
    and     a4, a4, a7
    sd      a4, 0(a3)
    .option pop
    li      a0, LANTERN_OK
    ret
END_FUNCTION lantern_viable_leaf

/*
 * get_filtered_node_tree(store a0) from (justified, PENDING), with scratch a1 of S(1) for the node
 * count: a0 = status, a1 = the flags of each node at the end of scratch (F_VIABLE: its pending node is
 * in the tree, F_VIABLE_E and F_VIABLE_F: its empty and full nodes), a2 = the justified node.
 * s1 store, s2 flags, s3 node count, s4 justified node, s5 current epoch, s6 i, s7 the leaf
 * check of node i (-1 before it is made), s10 nodes.
 */
LOCAL_FUNCTION lantern_filter_tree
    ENTER (16 + 64)
    mv      s1, a0
    LDQ     s3, s1, Store_blocks + 8
    ld      t0, 0(a1)                       # scratch: the flags at its end
    slli    t1, s3, 3
    addi    t2, t1, LIST_FIXED
    li      t3, LANTERN_SCRATCH_FIXED
    add     t2, t2, t3
    bltu    t0, t2, 9f
    sub     t0, t0, t1
    add     s2, a1, t0
    LDQ     s10, s1, Store_blocks
    add     s10, s1, s10
    mv      a0, s1
    addi    a1, s1, (Store_justified_checkpoint + Checkpoint_root)
    FIND_STORE_NODE (L + 16)
    li      t0, -1
    beq     a0, t0, 8f
    mv      s4, a0
    STORE_SLOT s5, s1, 10f
    srli    s5, s5, LOG2_SLOTS_PER_EPOCH    # get_current_store_epoch(store)
    mv      a0, s2
    slli    a1, s3, 3
    ZERO_SPAN a0, a1, (88 + 16)
    li      t0, BlockNode__mem              # the nodes below (justified, PENDING): parents come first
    mul     t1, s4, t0
    add     t1, s10, t1
    FULL_OK t2, t1
    ori     t2, t2, F_SUBTREE
    slli    t3, s4, 3
    add     t3, s2, t3
    sd      t2, 0(t3)
    addi    s6, s4, 1
1:  bgeu    s6, s3, 2f
    li      t0, BlockNode__mem
    mul     t1, s6, t0
    add     t1, s10, t1
    ld      t2, BlockNode_parent(t1)
    li      t3, -1
    beq     t2, t3, 15f
    slli    t3, t2, 3
    add     t3, s2, t3                      # the parent's flags
    ld      t4, 0(t3)
    andi    t5, t4, F_SUBTREE
    beqz    t5, 15f
    ld      t5, BlockNode_parent_payload(t1)    # get_node_children of the parent's empty or full node
    li      t6, PAYLOAD_STATUS_FULL
    bne     t5, t6, 11f
    andi    t5, t4, F_FULLOK
    beqz    t5, 15f                         # no full node: verified, and not removed (optimistic sync)
    ori     t4, t4, F_HAS_F
    j       12f
11: ori     t4, t4, F_CHILD
12: sd      t4, 0(t3)
    FULL_OK t4, t1
    ori     t4, t4, F_SUBTREE
    slli    t3, s6, 3
    add     t3, s2, t3
    sd      t4, 0(t3)
15: addi    s6, s6, 1
    j       1b
2:  addi    s6, s3, -1                      # filter_node_tree: children come before their parent
3:  blt     s6, s4, 6f
    slli    t3, s6, 3
    add     t3, s2, t3
    ld      t4, 0(t3)
    andi    t5, t4, F_SUBTREE
    beqz    t5, 5f
    li      s7, -1
    andi    t5, t4, F_CHILD                 # the empty node: viable when a child is, or a viable leaf
    beqz    t5, 31f
    andi    t5, t4, F_CHILD_VIABLE
    beqz    t5, 33f
    j       32f
31: mv      a0, s1
    sd      s6, 0(sp)
    sd      s5, 8(sp)
    mv      a1, sp
    addi    a2, sp, 8
    addi    a3, sp, 16
    call    lantern_viable_leaf
    bnez    a0, 7f
    ld      s7, 16(sp)
    slli    t3, s6, 3
    add     t3, s2, t3
    ld      t4, 0(t3)
    beqz    s7, 33f
32: ori     t4, t4, F_VIABLE_E
33: andi    t5, t4, F_FULLOK                # the full node, when it exists: the same
    beqz    t5, 36f
    andi    t5, t4, F_HAS_F
    beqz    t5, 34f
    andi    t5, t4, F_FCHILD_VIABLE
    beqz    t5, 36f
    j       35f
34: li      t5, -1
    bne     s7, t5, 341f
    sd      t4, 0(t3)
    mv      a0, s1
    sd      s6, 0(sp)
    sd      s5, 8(sp)
    mv      a1, sp
    addi    a2, sp, 8
    addi    a3, sp, 16
    call    lantern_viable_leaf
    bnez    a0, 7f
    ld      s7, 16(sp)
    slli    t3, s6, 3
    add     t3, s2, t3
    ld      t4, 0(t3)
341: beqz   s7, 36f
35: ori     t4, t4, F_VIABLE_F
36: andi    t5, t4, (F_VIABLE_E | F_VIABLE_F)  # the pending node: viable when one of its two is; so is the parent's
    beqz    t5, 4f
    ori     t4, t4, F_VIABLE
    beq     s6, s4, 4f
    li      t0, BlockNode__mem
    mul     t1, s6, t0
    add     t1, s10, t1
    ld      t2, BlockNode_parent(t1)
    ld      t5, BlockNode_parent_payload(t1)
    li      t6, F_CHILD_VIABLE
    li      t0, PAYLOAD_STATUS_FULL
    bne     t5, t0, 37f
    li      t6, F_FCHILD_VIABLE
37: slli    t2, t2, 3
    add     t2, s2, t2
    ld      t5, 0(t2)
    or      t5, t5, t6
    sd      t5, 0(t2)
4:  sd      t4, 0(t3)
5:  addi    s6, s6, -1
    j       3b
6:  mv      a1, s2
    mv      a2, s4
    li      a0, LANTERN_OK
7:  LEAVE (16 + 64)
8:  li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE (16 + 64)
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE (16 + 64)
10: li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE (16 + 64)
END_FUNCTION lantern_filter_tree

/*
 * The weights of all nodes at once (fork-choice.md, lantern_get_head): store a0, weights a1 (24 bytes a
 * node: the get_weight of its pending, empty and full nodes, before is_previous_slot_payload_decision)
 * and flags a2: a0 = the status of the proposer boost. A sum past 2^64 - 1 sets F_OVERFLOW, F_OVERFLOW_E
 * or F_OVERFLOW_F in the node's flags. s1 store, s2 flags, s3 node count, s5 the weights, s6 i,
 * s7 the boosted node, s8 its parent, s10 nodes. Locals: L the status of the boost.
 */
LOCAL_FUNCTION lantern_weights
    ENTER (16 + 64)
    mv      s1, a0
    mv      s5, a1
    mv      s2, a2
    LDQ     s3, s1, Store_blocks + 8
    LDQ     s10, s1, Store_blocks
    add     s10, s1, s10
    mv      a0, s5
    li      t0, 24
    mul     a1, s3, t0
    ZERO_SPAN a0, a1, (88 + 16)
    PART    a3, a4, s1, Store_validators    # each counted latest message, on its supported node
    li      a5, BlockNode__mem
1:  beqz    a4, 3f
    addi    a4, a4, -1
    ld      t0, StoreValidator_flags(a3)
    andi    t1, t0, (STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING)
    li      t2, STORE_ACTIVE_UNSLASHED      # unslashed and active, not equivocating
    bne     t1, t2, 2f
    ld      t1, StoreValidator_latest_node(a3)
    li      t2, -1
    beq     t1, t2, 2f
    mul     t2, t1, a5
    add     t2, s10, t2
    ld      t3, BlockNode_slot(t2)          # get_supported_node
    ld      t4, StoreValidator_latest_epoch(a3)
    li      t5, PAYLOAD_STATUS_PENDING
    bgeu    t3, t4, 11f
    srli    t5, t0, 3
    andi    t5, t5, 1
11: ld      t3, BlockNode_payload_parent(t2)    # not below a removed full node (optimistic sync)
    li      t4, -1
    beq     t3, t4, 12f
    mul     t3, t3, a5
    add     t3, s10, t3
    ld      t3, BlockNode_payload_status(t3)
    li      t4, PAYLOAD_STATUS_INVALIDATED
    beq     t3, t4, 2f
12: li      t4, PAYLOAD_STATUS_FULL         # nor the full node of an INVALIDATED payload
    bne     t5, t4, 13f
    ld      t3, BlockNode_payload_status(t2)
    li      t4, PAYLOAD_STATUS_INVALIDATED
    beq     t3, t4, 2f
13: ld      t2, StoreValidator_effective_balance(a3)
    li      t3, 24
    mul     t3, t1, t3
    add     t3, s5, t3
    ld      t4, 0(t3)                       # the pending node
    add     t6, t4, t2
    sd      t6, 0(t3)
    bgeu    t6, t4, 14f
    slli    t4, t1, 3
    add     t4, s2, t4
    ld      t6, 0(t4)
    ori     t6, t6, F_OVERFLOW
    sd      t6, 0(t4)
14: li      t4, PAYLOAD_STATUS_PENDING      # and the empty or full node
    beq     t5, t4, 2f
    slli    t4, t5, 3
    add     t3, t3, t4
    ld      t4, 8(t3)
    add     t6, t4, t2
    sd      t6, 8(t3)
    bgeu    t6, t4, 2f
    li      t4, F_OVERFLOW_E
    sll     t4, t4, t5
    slli    t6, t1, 3
    add     t6, s2, t6
    ld      t3, 0(t6)
    or      t3, t3, t4
    sd      t3, 0(t6)
2:  addi    a3, a3, StoreValidator__mem
    j       1b
3:  addi    s6, s3, -1                      # from the last node to the first: onto the parent's nodes
31: beqz    s6, 4f
    mul     t0, s6, a5
    add     t0, s10, t0
    ld      t1, BlockNode_parent(t0)
    li      t2, -1
    beq     t1, t2, 35f
    li      t2, 24
    mul     t3, s6, t2
    add     t3, s5, t3
    mul     t4, t1, t2
    add     t4, s5, t4
    ld      t5, 0(t3)                       # the subtree's sum
    slli    t6, s6, 3
    add     t6, s2, t6
    ld      t6, 0(t6)
    andi    t6, t6, F_OVERFLOW
    slli    a3, t1, 3
    add     a3, s2, a3
    ld      a4, 0(a3)
    ld      t2, 0(t4)
    add     a0, t2, t5
    sd      a0, 0(t4)
    or      a4, a4, t6
    bgeu    a0, t2, 32f
    ori     a4, a4, F_OVERFLOW
32: ld      a1, BlockNode_parent_payload(t0)    # the parent's empty or full node
    slli    t2, a1, 3
    add     t4, t4, t2
    ld      t2, 8(t4)
    add     a0, t2, t5
    sd      a0, 8(t4)
    sltu    a2, a0, t2
    or      a2, a2, t6
    beqz    a2, 33f
    li      t2, F_OVERFLOW_E
    sll     t2, t2, a1
    or      a4, a4, t2
33: sd      a4, 0(a3)
35: addi    s6, s6, -1
    j       31b
4:  sd      zero, L(sp)                     # the proposer boost: should_apply_proposer_boost
    addi    a1, s1, Store_proposer_boost_root
    ld      t0, 0(a1)
    ld      t1, 8(a1)
    ld      t2, 16(a1)
    ld      t3, 24(a1)
    or      t0, t0, t1
    or      t2, t2, t3
    or      t0, t0, t2
    beqz    t0, 60f
    mv      a0, s1
    FIND_STORE_NODE (L + 16)
    li      t0, -1
    beq     a0, t0, 59f
    mv      s7, a0
    NODE    t0, s1, s7                      # no boost from a removed node (optimistic sync)
    ld      t1, BlockNode_payload_parent(t0)
    li      t2, -1
    beq     t1, t2, 41f
    NODE    t2, s1, t1
    ld      t2, BlockNode_payload_status(t2)
    li      t3, PAYLOAD_STATUS_INVALIDATED
    beq     t2, t3, 60f
41: ld      s8, BlockNode_parent(t0)
    li      t1, -1
    beq     s8, t1, 59f
    NODE    t2, s1, s8
    ld      t3, BlockNode_slot(t2)
    addi    t3, t3, 1
    ld      t4, BlockNode_slot(t0)
    bltu    t3, t4, 45f                     # parent.slot + 1 < slot: apply
    slli    t1, s8, 3                       # else is_head_weak, with the parent's pending score
    add     t1, s2, t1
    ld      t1, 0(t1)
    andi    t1, t1, F_OVERFLOW
    beqz    t1, 43f
    li      t1, LANTERN_INVALID_OVERFLOW
    sd      t1, L(sp)
    j       60f
43: sd      t2, (L + 24)(sp)
    li      t1, 24
    mul     t1, s8, t1
    add     t1, s5, t1
    ld      a2, 0(t1)
    sd      a2, (L + 16)(sp)
    addi    a0, s1, Store_balances_total
    addi    a1, s1, (Store_config + CONFIG_REORG_HEAD_WEIGHT_THRESHOLD)
    addi    a2, sp, (L + 8)
    call    lantern_committee_fraction
    beqz    a0, 471f
    sd      a0, L(sp)
    j       60f
471: addi    a2, sp, (L + 8)
    ld      a1, (L + 24)(sp)
    addi    a3, sp, (L + 32)
    mv      a0, s1
    call    lantern_boost_applies
    beqz    a0, 44f
    sd      a0, L(sp)
    j       60f
44: ld      a1, (L + 32)(sp)
    beqz    a1, 60f
45: addi    a0, s1, Store_balances_total
    addi    a1, s1, (Store_config + CONFIG_PROPOSER_SCORE_BOOST)
    addi    a2, sp, (L + 8)
    call    lantern_committee_fraction
    beqz    a0, 46f
    sd      a0, L(sp)
    j       60f
46: ld      a1, (L + 8)(sp)
    li      t0, 24                          # the boosted pending node, and each node it descends from
    mul     t1, s7, t0
    add     t1, s5, t1
    ld      t2, 0(t1)
    add     t3, t2, a1
    sd      t3, 0(t1)
    bgeu    t3, t2, 47f
    slli    t1, s7, 3
    add     t1, s2, t1
    ld      t2, 0(t1)
    ori     t2, t2, F_OVERFLOW
    sd      t2, 0(t1)
47: mv      s6, s7
48: NODE    t1, s1, s6
    ld      t2, BlockNode_parent(t1)
    li      t3, -1
    beq     t2, t3, 60f
    ld      t3, BlockNode_parent_payload(t1)
    li      t0, 24
    mul     t4, t2, t0
    add     t4, s5, t4
    slli    t5, t2, 3
    add     t5, s2, t5
    ld      t6, 0(t5)
    ld      a2, 0(t4)
    add     a3, a2, a1
    sd      a3, 0(t4)
    bgeu    a3, a2, 481f
    ori     t6, t6, F_OVERFLOW
481: slli   a2, t3, 3
    add     t4, t4, a2
    ld      a2, 8(t4)
    add     a3, a2, a1
    sd      a3, 8(t4)
    bgeu    a3, a2, 482f
    li      a2, F_OVERFLOW_E
    sll     a2, a2, t3
    or      t6, t6, a2
482: sd     t6, 0(t5)
    mv      s6, t2
    j       48b
59: li      t0, LANTERN_INVALID_UNKNOWN_BLOCK
    sd      t0, L(sp)
60: ld      a0, L(sp)
    LEAVE (16 + 64)
END_FUNCTION lantern_weights

/*
 * For node (s7, status s) of lantern_head: a1 = get_weight, a2 = get_payload_status_tiebreaker; a
 * failure goes to 7f with a0 set, an overflow to 8f.
 */
.macro EF_KEY s
    NODE    t0, s1, s7
    ld      t1, BlockNode_slot(t0)
    addi    t1, t1, 1
    beqz    t1, 10f
    ld      t2, ((L + 256) + 8)(sp)
    bne     t1, t2, 91f
    li      a1, 0                           # is_previous_slot_payload_decision: weight 0
    .if \s == PAYLOAD_STATUS_EMPTY
    li      a2, 1
    .else
    /* L+0 vote or lookup, L+192 decision, L+232 result, L+240 node. */
    sd      t0, 240(sp)
    ld      t1, BlockNode_payload_verified(t0)
    sd      t1, 192(sp)
    sd      zero, 200(sp)
    sd      zero, 208(sp)
    sd      zero, 216(sp)
    sd      zero, 224(sp)
    beqz    t1, 89f
    ld      a0, 240(sp)
    CHECK_PTC L, BlockNode_timeliness_set, 1
    sd      a0, 200(sp)
    ld      a0, 240(sp)
    CHECK_PTC L, BlockNode_availability_set, 1
    sd      a0, 208(sp)
    ld      t0, 200(sp)
    and     t0, t0, a0
    bnez    t0, 89f
    addi    a1, s1, Store_proposer_boost_root
    ld      t0, 0(a1)
    ld      t1, 8(a1)
    ld      t2, 16(a1)
    ld      t3, 24(a1)
    or      t0, t0, t1
    or      t2, t2, t3
    or      t0, t0, t2
    beqz    t0, 89f
    mv      a0, s1
    FIND_STORE_NODE L
    li      t0, -1
    bne     a0, t0, 88f
    li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    j       7f
88: NODE    t0, s1, a0
    addi    t1, t0, BlockNode_parent_root
    ld      t2, 240(sp)
    NE32    t1, t2, 89f
    li      t1, 1
    sd      t1, 216(sp)
    ld      t1, BlockNode_parent_payload(t0)
    addi    t1, t1, -PAYLOAD_STATUS_FULL
    seqz    t1, t1
    sd      t1, 224(sp)
89: addi    a0, sp, 192
    addi    a1, sp, 232
    call    lantern_should_extend_payload
    bnez    a0, 7f
    ld      a1, 232(sp)
    slli    a2, a1, 1
    li      a1, 0
    .endif
    j       92f
91: ld      a0, (L + 256)(sp)                       # a failure of the boost
    bnez    a0, 7f
    slli    t0, s7, 3
    add     t0, s2, t0
    ld      t0, 0(t0)
    li      t1, (F_OVERFLOW_E << \s)
    and     t0, t0, t1
    bnez    t0, 8f
    li      t0, 24
    mul     t0, s7, t0
    add     t0, s5, t0
    ld      a1, (8 + 8 * \s)(t0)
    li      a2, \s
92:
.endm

/*
 * get_head(store a0) with scratch a1 of S(4) for the node count: a0 = status, a1 = the head node, a2 its
 * payload status, with the weights of lantern_weights. s1 store, s2 flags, s3 node count, s4 justified
 * node, s5 the weights, s6 i, s7 head, s8 its payload status, s9 the best child, s10 nodes.
 * Locals: (L + 256) the status of the boost, (L + 256)+8 current slot, (L + 256)+16 the best key (weight, tiebreaker).
 */
LOCAL_FUNCTION lantern_head
    ENTER 288
    mv      s1, a0
    LDQ     s3, s1, Store_blocks + 8
    ld      t0, 0(a1)                       # the weights: 24 bytes a node, before lantern_filter_tree's flags
    slli    t1, s3, 5
    addi    t2, t1, LIST_FIXED
    li      t3, LANTERN_SCRATCH_FIXED
    add     t2, t2, t3
    bltu    t0, t2, 9f
    sub     t0, t0, t1
    add     s5, a1, t0
    mv      a0, s1
    call    lantern_filter_tree             # nodes = get_filtered_node_tree(store)
    bnez    a0, 7f
    mv      s2, a1
    mv      s4, a2
    LDQ     s10, s1, Store_blocks
    add     s10, s1, s10
    slli    t0, s4, 3
    add     t0, s2, t0
    ld      t0, 0(t0)
    andi    t0, t0, F_VIABLE
    bnez    t0, 1f
    mv      a1, s4                          # no viable node: the justified node's empty node
    li      a2, PAYLOAD_STATUS_EMPTY
    li      a0, LANTERN_OK
    LEAVE 288
1:  STORE_SLOT t0, s1, 10f
    sd      t0, ((L + 256) + 8)(sp)
    mv      a0, s1                          # the weights of all nodes at once
    mv      a1, s5
    mv      a2, s2
    call    lantern_weights
    sd      a0, (L + 256)(sp)
    mv      s7, s4                          # head = (justified, PENDING)
    li      s8, PAYLOAD_STATUS_PENDING
60: li      t0, PAYLOAD_STATUS_PENDING
    bne     s8, t0, 70f
    li      s9, -1                          # a pending head: its empty, then its full node, in nodes
    slli    t0, s7, 3
    add     t0, s2, t0
    ld      t0, 0(t0)
    andi    t0, t0, F_VIABLE_E
    beqz    t0, 61f
    EF_KEY  PAYLOAD_STATUS_EMPTY
    li      s9, PAYLOAD_STATUS_EMPTY
    sd      a1, ((L + 256) + 16)(sp)
    sd      a2, ((L + 256) + 24)(sp)
61: slli    t0, s7, 3
    add     t0, s2, t0
    ld      t0, 0(t0)
    andi    t0, t0, F_VIABLE_F
    beqz    t0, 63f
    EF_KEY  PAYLOAD_STATUS_FULL
    li      t0, -1
    beq     s9, t0, 62f
    ld      t1, ((L + 256) + 16)(sp)                # max by (weight, root, tiebreaker): the first of equal keys
    ld      t2, ((L + 256) + 24)(sp)
    bltu    t1, a1, 62f
    bltu    a1, t1, 63f
    bgeu    t2, a2, 63f
62: li      s9, PAYLOAD_STATUS_FULL
63: li      t0, -1
    beq     s9, t0, 66f
    mv      s8, s9
    j       60b
70: li      s9, -1                          # an empty or full head: the pending children on it, in nodes
    addi    s6, s7, 1
71: bgeu    s6, s3, 75f
    li      t0, BlockNode__mem
    mul     t1, s6, t0
    add     t1, s10, t1
    ld      t2, BlockNode_parent(t1)
    bne     t2, s7, 74f
    ld      t2, BlockNode_parent_payload(t1)
    bne     t2, s8, 74f
    slli    t3, s6, 3
    add     t3, s2, t3
    ld      t3, 0(t3)
    andi    t4, t3, F_VIABLE
    beqz    t4, 74f
    ld      a0, (L + 256)(sp)                       # its weight: a failure of the boost, or a sum past 2^64 - 1
    bnez    a0, 7f
    andi    t4, t3, F_OVERFLOW
    bnez    t4, 8f
    li      t0, 24
    mul     t0, s6, t0
    add     t0, s5, t0
    ld      a1, 0(t0)
    li      t0, -1
    beq     s9, t0, 73f
    ld      t2, ((L + 256) + 16)(sp)
    bltu    t2, a1, 73f                     # max by (weight, root)
    bltu    a1, t2, 74f
    li      t0, BlockNode__mem
    mul     t1, s6, t0
    add     t1, s10, t1
    mul     t2, s9, t0
    add     t2, s10, t2
    ROOT_GT t1, t2, 73f, 74f, t3
73: mv      s9, s6
    sd      a1, ((L + 256) + 16)(sp)
74: addi    s6, s6, 1
    j       71b
75: li      t0, -1
    beq     s9, t0, 66f
    mv      s7, s9
    li      s8, PAYLOAD_STATUS_PENDING
    j       60b
66: mv      a1, s7
    mv      a2, s8
    li      a0, LANTERN_OK
7:  LEAVE 288
8:  li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE 288
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 288
10: li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE 288
END_FUNCTION lantern_head
.else
/*
 * get_filtered_node_tree(store a0), with scratch a1 of S(1) for the node count: a0 = status,
 * a1 = the flags of each node at the end of scratch (F_VIABLE: in the tree), a2 = the justified node.
 * s1 store, s2 flags, s3 node count, s4 justified node, s5 current epoch, s6 i,
 * s8 correct_justified, s10 nodes.
 */
LOCAL_FUNCTION lantern_filter_tree
    ENTER (16 + 64)
    mv      s1, a0
    ld      s3, (Store_blocks + 8)(s1)
    ld      t0, 0(a1)                       # scratch: the flags at its end
    slli    t1, s3, 3
    addi    t2, t1, LIST_FIXED
    li      t3, LANTERN_SCRATCH_FIXED
    add     t2, t2, t3
    bltu    t0, t2, 9f
    sub     t0, t0, t1
    add     s2, a1, t0
    ld      s10, Store_blocks(s1)
    add     s10, s1, s10
    mv      a0, s1
    addi    a1, s1, (Store_justified_checkpoint + Checkpoint_root)
    FIND_STORE_NODE (L + 16)
    li      t0, -1
    beq     a0, t0, 8f
    mv      s4, a0
    STORE_SLOT s5, s1, 10f
    srli    s5, s5, LOG2_SLOTS_PER_EPOCH    # get_current_store_epoch(store)
    mv      a0, s2
    slli    a1, s3, 3
    ZERO_SPAN a0, a1, (88 + 16)
    li      t0, F_SUBTREE                   # the subtree of the justified node: parents come first
    slli    t1, s4, 3
    add     t1, s2, t1
    sd      t0, 0(t1)
    addi    s6, s4, 1
    li      t6, BlockNode__mem
1:  bgeu    s6, s3, 2f
    mul     t1, s6, t6
    add     t1, s10, t1
    ld      t2, BlockNode_parent(t1)
    li      t0, -1
    beq     t2, t0, 15f
    ld      t3, BlockNode_payload_status(t1)
    li      t0, PAYLOAD_STATUS_INVALIDATED  # removed from fork choice (optimistic sync)
    beq     t3, t0, 15f
    slli    t2, t2, 3
    add     t2, s2, t2
    ld      t3, 0(t2)
    andi    t0, t3, F_SUBTREE
    beqz    t0, 15f
    ori     t3, t3, F_CHILD
    sd      t3, 0(t2)
    slli    t1, s6, 3
    add     t1, s2, t1
    li      t0, F_SUBTREE
    sd      t0, 0(t1)
15: addi    s6, s6, 1
    j       1b
2:  addi    s6, s3, -1                      # filter_node_tree: children come before their parent
3:  blt     s6, s4, 6f
    slli    t1, s6, 3
    add     t1, s2, t1
    ld      t3, 0(t1)
    andi    t0, t3, F_SUBTREE
    beqz    t0, 5f
    andi    t0, t3, F_CHILD
    beqz    t0, 31f
    andi    t0, t3, F_CHILD_VIABLE          # with children: viable when a child is
    beqz    t0, 5f
    j       4f
31: li      t0, BlockNode__mem              # a leaf
    mul     t4, s6, t0
    add     t4, s10, t4
    ld      t1, BlockNode_slot(t4)          # voting_source = get_voting_source(store, node.root)
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH
    addi    t5, t4, BlockNode_justified_checkpoint
    bgeu    t1, s5, 32f                     # current_epoch > block_epoch: the pulled up source
    addi    t5, t4, BlockNode_unrealized_justified_checkpoint
32: ld      t5, Checkpoint_epoch(t5)
    li      s8, 1                           # correct_justified
    ld      t6, (Store_justified_checkpoint + Checkpoint_epoch)(s1)
    beqz    t6, 34f                         # store.justified_checkpoint.epoch == GENESIS_EPOCH
    beq     t5, t6, 34f
    addi    t6, t5, 2                       # voting_source.epoch + 2 >= current_epoch
    bltu    t6, t5, 10f
    bgeu    t6, s5, 34f
    li      s8, 0
34: mv      a0, s1                          # finalized_checkpoint_block
    mv      a1, s6
    ld      a2, (Store_finalized_checkpoint + Checkpoint_epoch)(s1)
    CHECKPOINT_AT (L + 16), 7f
    ld      t0, (Store_finalized_checkpoint + Checkpoint_epoch)(s1)
    beqz    t0, 35f                         # correct_finalized
    NODE    t5, s1, a1
    addi    t6, s1, (Store_finalized_checkpoint + Checkpoint_root)
    NE32    t5, t6, 5f
35: beqz    s8, 5f
4:  slli    t1, s6, 3                       # viable: so is its parent
    add     t1, s2, t1
    ld      t3, 0(t1)
    ori     t3, t3, F_VIABLE
    sd      t3, 0(t1)
    beq     s6, s4, 5f
    li      t0, BlockNode__mem
    mul     t4, s6, t0
    add     t4, s10, t4
    ld      t2, BlockNode_parent(t4)
    slli    t2, t2, 3
    add     t2, s2, t2
    ld      t3, 0(t2)
    ori     t3, t3, F_CHILD_VIABLE
    sd      t3, 0(t2)
5:  addi    s6, s6, -1
    j       3b
6:  mv      a1, s2
    mv      a2, s4
    li      a0, LANTERN_OK
7:  LEAVE (16 + 64)
8:  li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE (16 + 64)
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE (16 + 64)
10: li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE (16 + 64)
END_FUNCTION lantern_filter_tree

/*
 * The weights of all nodes at once (fork-choice.md, lantern_get_head): store a0, weights a1
 * and flags a2, 8 bytes a node: a0 = the status of the proposer boost, LANTERN_OK or a failure of
 * its node or get_proposer_score. Each weight is get_weight of its node; a sum past 2^64 - 1 sets
 * F_OVERFLOW in the flags of the node and of each node above it. s1 store, s2 flags, s3 node
 * count, s5 the weights, s6 i, s10 nodes. Locals: L the status of the boost.
 */
LOCAL_FUNCTION lantern_weights
    ENTER (16 + 64)
    mv      s1, a0
    mv      s5, a1
    mv      s2, a2
    ld      s3, (Store_blocks + 8)(s1)
    ld      s10, Store_blocks(s1)
    add     s10, s1, s10
    mv      a0, s5
    slli    a1, s3, 3
    ZERO_SPAN a0, a1, (88 + 16)
    PART    t5, t6, s1, Store_validators    # each counted latest message, on its node
    li      t4, BlockNode__mem
1:  beqz    t6, 3f
    addi    t6, t6, -1
    ld      t0, StoreValidator_flags(t5)
    andi    t0, t0, (STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING)
    li      t1, STORE_ACTIVE_UNSLASHED      # unslashed and active, not equivocating
    bne     t0, t1, 2f
    ld      t0, StoreValidator_latest_node(t5)
    li      t1, -1
    beq     t0, t1, 2f
    mul     t1, t0, t4                      # not a vote for an INVALIDATED block (optimistic sync)
    add     t1, s10, t1
    ld      t2, BlockNode_payload_status(t1)
    li      t3, PAYLOAD_STATUS_INVALIDATED
    beq     t2, t3, 2f
    ld      t1, StoreValidator_effective_balance(t5)
    slli    t2, t0, 3
    add     t3, s5, t2
    ld      a2, 0(t3)
    add     a3, a2, t1
    sd      a3, 0(t3)
    bgeu    a3, a2, 2f
    add     t3, s2, t2
    ld      a2, 0(t3)
    ori     a2, a2, F_OVERFLOW
    sd      a2, 0(t3)
2:  addi    t5, t5, StoreValidator__mem
    j       1b
3:  sd      zero, L(sp)                     # the proposer boost, on its node
    addi    a1, s1, Store_proposer_boost_root
    ld      t0, 0(a1)
    ld      t1, 8(a1)
    ld      t2, 16(a1)
    ld      t3, 24(a1)
    or      t0, t0, t1
    or      t2, t2, t3
    or      t0, t0, t2
    beqz    t0, 4f
    mv      a0, s1
    FIND_STORE_NODE (L + 16)
    li      t0, -1
    bne     a0, t0, 31f
    li      t0, LANTERN_INVALID_UNKNOWN_BLOCK
    sd      t0, L(sp)
    j       4f
31: mv      s6, a0
    li      t0, BlockNode__mem              # no boost from an INVALIDATED block (optimistic sync)
    mul     t0, s6, t0
    add     t0, s10, t0
    ld      t0, BlockNode_payload_status(t0)
    li      t1, PAYLOAD_STATUS_INVALIDATED
    beq     t0, t1, 4f
    addi    a0, s1, Store_balances_total
    addi    a1, s1, (Store_config + CONFIG_PROPOSER_SCORE_BOOST)
    addi    a2, sp, (L + 8)
    call    lantern_committee_fraction
    beqz    a0, 32f
    sd      a0, L(sp)
    j       4f
32: ld      a1, (L + 8)(sp)
    slli    t2, s6, 3
    add     t3, s5, t2
    ld      a2, 0(t3)
    add     a3, a2, a1
    sd      a3, 0(t3)
    bgeu    a3, a2, 4f
    add     t3, s2, t2
    ld      a2, 0(t3)
    ori     a2, a2, F_OVERFLOW
    sd      a2, 0(t3)
4:  addi    s6, s3, -1                      # from the last node to the first: onto the parent
    li      t4, BlockNode__mem
41: beqz    s6, 60f
    mul     t0, s6, t4
    add     t0, s10, t0
    ld      t1, BlockNode_parent(t0)
    li      t0, -1
    beq     t1, t0, 44f
    slli    t2, s6, 3                       # the child's weight and flags
    slli    t3, t1, 3                       # the parent's
    add     a2, s2, t2
    ld      a2, 0(a2)
    andi    a2, a2, F_OVERFLOW
    add     a4, s2, t3
    ld      a3, 0(a4)
    or      a3, a3, a2
    add     a2, s5, t2
    ld      a2, 0(a2)
    add     a5, s5, t3
    ld      t5, 0(a5)
    add     t6, t5, a2
    sd      t6, 0(a5)
    bgeu    t6, t5, 43f
    ori     a3, a3, F_OVERFLOW
43: sd      a3, 0(a4)
44: addi    s6, s6, -1
    j       41b
60: ld      a0, L(sp)
    LEAVE (16 + 64)
END_FUNCTION lantern_weights

/*
 * a0 = status, a1 = get_head(store a0), with scratch a1 of S(2) for the node count. The
 * weights of all nodes at once (fork-choice.md, lantern_get_head): each latest message's balance on
 * its node, the boost on the boost node, then each node's weight onto its parent's.
 * s1 store, s2 flags, s3 node count, s4 justified node, s5 the weights, s6 i, s7 head, s8 best
 * child, s9 best weight, s10 nodes. Locals: L the status of the boost.
 */
LOCAL_FUNCTION lantern_head
    ENTER 16
    mv      s1, a0
    ld      s3, (Store_blocks + 8)(s1)
    ld      t0, 0(a1)                       # the weights: 8 bytes a node, before lantern_filter_tree's flags
    slli    t1, s3, 4
    li      t2, LIST_FIXED + LANTERN_SCRATCH_FIXED
    add     t2, t1, t2
    bltu    t0, t2, 9f
    sub     t0, t0, t1
    add     s5, a1, t0
    mv      a0, s1
    call    lantern_filter_tree                     # nodes = get_filtered_node_tree(store)
    bnez    a0, 7f
    mv      s2, a1
    mv      s4, a2
    ld      s10, Store_blocks(s1)
    add     s10, s1, s10
    mv      a0, s1                          # the weights of all nodes at once
    mv      a1, s5
    mv      a2, s2
    call    lantern_weights
    sd      a0, L(sp)
60: mv      s7, s4                          # head = the justified node
61: li      s8, -1                          # the best child so far
    li      s9, 0
    addi    s6, s7, 1
62: bgeu    s6, s3, 65f
    li      t0, BlockNode__mem
    mul     t4, s6, t0
    add     t4, s10, t4
    ld      t2, BlockNode_parent(t4)
    bne     t2, s7, 64f
    slli    t1, s6, 3
    add     t1, s2, t1
    ld      t3, 0(t1)
    andi    t0, t3, F_VIABLE                # a child in nodes
    beqz    t0, 64f
    ld      a0, L(sp)                       # its weight: a failure of the boost, or a sum past 2^64 - 1
    bnez    a0, 7f
    andi    t0, t3, F_OVERFLOW
    bnez    t0, 8f
    slli    t1, s6, 3
    add     t1, s5, t1
    ld      a1, 0(t1)
    li      t0, -1
    beq     s8, t0, 63f
    bltu    s9, a1, 63f                     # max by (weight, root)
    bltu    a1, s9, 64f
    li      t0, BlockNode__mem
    mul     t4, s6, t0
    add     t4, s10, t4
    mul     t5, s8, t0
    add     t5, s10, t5
    ROOT_GT t4, t5, 63f, 64f, a2
63: mv      s8, s6
    mv      s9, a1
64: addi    s6, s6, 1
    j       62b
65: li      t0, -1
    beq     s8, t0, 66f
    mv      s7, s8
    j       61b
66: mv      a1, s7
    li      a0, LANTERN_OK
7:  LEAVE 16
8:  li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
END_FUNCTION lantern_head
.endif

/* s1 store, s2 out. */
SPEC_FUNCTION get_filtered_node_tree
    ENTER 0
    mv      s1, a0
    mv      s2, a2
    call    lantern_filter_tree
    bnez    a0, 7f
    ld      t0, (Store_blocks + 8)(s1)
    li      t1, 0                           # the nodes in the tree
    li      t2, 0
1:  bgeu    t2, t0, 2f
    slli    t3, t2, 3
    add     t3, a1, t3
    ld      t3, 0(t3)
.if FORK >= FORK_GLOAS
    srli    t4, t3, 2                       # its pending, empty and full nodes
    andi    t4, t4, 1
    add     t1, t1, t4
    srli    t4, t3, 7
    andi    t4, t4, 1
    add     t1, t1, t4
    srli    t4, t3, 8
    andi    t4, t4, 1
    add     t1, t1, t4
.else
    andi    t3, t3, F_VIABLE
    snez    t3, t3
    add     t1, t1, t3
.endif
    addi    t2, t2, 1
    j       1b
.if FORK >= FORK_GLOAS
2:  slli    t3, t1, 4                       # 16 bytes a ForkChoiceNode
.else
2:  slli    t3, t1, 3
.endif
    addi    t3, t3, LIST_FIXED
    ld      t4, 0(s2)
    bltu    t4, t3, 9f
    li      t3, LIST_FIXED
    sd      t3, LIST_OFFSET(s2)
    sd      t1, LIST_COUNT(s2)
    addi    t4, s2, LIST_FIXED
    li      t2, 0
3:  bgeu    t2, t0, 4f
    slli    t3, t2, 3
    add     t3, a1, t3
    ld      t3, 0(t3)
.if FORK >= FORK_GLOAS
    andi    t5, t3, F_VIABLE_E              # by (node, payload status): empty, full, pending
    beqz    t5, 32f
    li      t5, PAYLOAD_STATUS_EMPTY
    sd      t2, 0(t4)
    sd      t5, 8(t4)
    addi    t4, t4, 16
32: andi    t5, t3, F_VIABLE_F
    beqz    t5, 33f
    li      t5, PAYLOAD_STATUS_FULL
    sd      t2, 0(t4)
    sd      t5, 8(t4)
    addi    t4, t4, 16
33: andi    t5, t3, F_VIABLE
    beqz    t5, 31f
    li      t5, PAYLOAD_STATUS_PENDING
    sd      t2, 0(t4)
    sd      t5, 8(t4)
    addi    t4, t4, 16
.else
    andi    t3, t3, F_VIABLE
    beqz    t3, 31f
    sd      t2, 0(t4)
    addi    t4, t4, 8
.endif
31: addi    t2, t2, 1
    j       3b
4:  li      a0, LANTERN_OK
7:  LEAVE 0
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 0
SPEC_END get_filtered_node_tree

SPEC_FUNCTION get_head
    FRAME 16
    sd      a2, F(sp)
    NEED_BALANCES a0, 8f
    call    lantern_head
    bnez    a0, 7f
.if FORK >= FORK_GLOAS
    ld      a3, F(sp)
    sd      a1, 0(a3)                       # the node and its payload status
    sd      a2, 8(a3)
.else
    ld      a2, F(sp)
    sd      a1, 0(a2)
.endif
7:  UNFRAME 16
8:  li      a0, LANTERN_NEED_JUSTIFIED_STATE
    UNFRAME 16
SPEC_END get_head

/* ---------------------------------------------------------------- Checkpoints and time */

/* lantern_update_checkpoints(store a0, justified a1, finalized a2). A leaf; uses a3, a6, a7. */
LOCAL_FUNCTION lantern_update_checkpoints
    UNWIND_END_PROLOGUE
    addi    a3, a0, Store_justified_checkpoint
    RAISE   a3, a1
    addi    a3, a0, Store_finalized_checkpoint
    RAISE   a3, a2
    ret
END_FUNCTION lantern_update_checkpoints

/* lantern_update_unrealized_checkpoints(store a0, justified a1, finalized a2). A leaf; uses a3, a6, a7. */
LOCAL_FUNCTION lantern_update_unrealized_checkpoints
    UNWIND_END_PROLOGUE
    addi    a3, a0, Store_unrealized_justified_checkpoint
    RAISE   a3, a1
    addi    a3, a0, Store_unrealized_finalized_checkpoint
    RAISE   a3, a2
    ret
END_FUNCTION lantern_update_unrealized_checkpoints

/* lantern_on_tick_per_slot(store a0, time_ms a1), with time_ms not before genesis_time_ms. A leaf. */
LOCAL_FUNCTION lantern_on_tick_per_slot
    UNWIND_END_PROLOGUE
    STORE_SLOT a2, a0, 9f                   # previous_slot
    sd      a1, Store_time_ms(a0)
    STORE_SLOT a3, a0, 9f                   # current_slot
    bgeu    a2, a3, 9f
    sd      zero, Store_proposer_boost_root(a0)     # a new slot: proposer_boost_root = Root()
    sd      zero, (Store_proposer_boost_root + 8)(a0)
    sd      zero, (Store_proposer_boost_root + 16)(a0)
    sd      zero, (Store_proposer_boost_root + 24)(a0)
    andi    a3, a3, (SLOTS_PER_EPOCH - 1)   # a new epoch: pull up the unrealized checkpoints
    bnez    a3, 9f
    addi    a1, a0, Store_unrealized_justified_checkpoint
    addi    a2, a0, Store_unrealized_finalized_checkpoint
    j       lantern_update_checkpoints
9:  ret
END_FUNCTION lantern_on_tick_per_slot

/* Catch-up ticks only reset the boost and raise checkpoints. Repeating
 * either effect is idempotent. Compare slot and epoch numbers directly. */
SPEC_FUNCTION on_tick
    .option push
    .option norvc
    ld      a3, 0(a1)
    ld      a4, Store_genesis_time_ms(a0)
    ld      a5, Store_time_ms(a0)
    ld      a6, (Store_config + CONFIG_SLOT_DURATION_MS)(a0)
    bltu    a3, a4, 8f
    bltu    a5, a4, 8f
    sub     a7, a3, a4
    sub     a5, a5, a4
    divu    a7, a7, a6
    divu    a5, a5, a6
    sd      zero, 0(a2)
    sd      a3, Store_time_ms(a0)
    bgeu    a5, a7, 9f
    sd      zero, Store_proposer_boost_root(a0)
    sd      zero, (Store_proposer_boost_root + 8)(a0)
    sd      zero, (Store_proposer_boost_root + 16)(a0)
    sd      zero, (Store_proposer_boost_root + 24)(a0)
    srli    a5, a5, LOG2_SLOTS_PER_EPOCH
    srli    a7, a7, LOG2_SLOTS_PER_EPOCH
    bgeu    a5, a7, 9f
    ld      a3, Store_justified_checkpoint(a0)
    ld      a4, Store_unrealized_justified_checkpoint(a0)
    bgeu    a3, a4, 1f
    sd      a4, Store_justified_checkpoint(a0)
    ld      a4, (Store_unrealized_justified_checkpoint + 8)(a0)
    sd      a4, (Store_justified_checkpoint + 8)(a0)
    ld      a4, (Store_unrealized_justified_checkpoint + 16)(a0)
    sd      a4, (Store_justified_checkpoint + 16)(a0)
    ld      a4, (Store_unrealized_justified_checkpoint + 24)(a0)
    sd      a4, (Store_justified_checkpoint + 24)(a0)
    ld      a4, (Store_unrealized_justified_checkpoint + 32)(a0)
    sd      a4, (Store_justified_checkpoint + 32)(a0)
1:  ld      a3, Store_finalized_checkpoint(a0)
    ld      a4, Store_unrealized_finalized_checkpoint(a0)
    bgeu    a3, a4, 9f
    sd      a4, Store_finalized_checkpoint(a0)
    ld      a4, (Store_unrealized_finalized_checkpoint + 8)(a0)
    sd      a4, (Store_finalized_checkpoint + 8)(a0)
    ld      a4, (Store_unrealized_finalized_checkpoint + 16)(a0)
    sd      a4, (Store_finalized_checkpoint + 16)(a0)
    ld      a4, (Store_unrealized_finalized_checkpoint + 24)(a0)
    sd      a4, (Store_finalized_checkpoint + 24)(a0)
    ld      a4, (Store_unrealized_finalized_checkpoint + 32)(a0)
    sd      a4, (Store_finalized_checkpoint + 32)(a0)
9:  li      a0, 0
    ret
8:  li      a3, LANTERN_INVALID_OVERFLOW
    sd      a3, 0(a2)
    li      a0, 0
    ret
    .option pop
SPEC_END on_tick

/* ---------------------------------------------------------------- The store */

/*
 * a0 store, a1 state; a2 entries, a3 entry count, a4 validators, a5 validator count,
 * t0 epoch, t1 total, t2 i, t3 cursor.
 */
SPEC_LEAF store_justified_checkpoint_state
    PART    a2, a3, a0, Store_validators
    PART    a4, a5, a1, BeaconState_validators
    bltu    a3, a5, 9f
    LDQ     t0, a1, BeaconState_slot
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH    # get_current_epoch(state)
    li      t1, 0
    li      t2, 0
    mv      t3, a4
1:  bgeu    t2, a5, 2f                      # get_total_balance of the active unslashed, before any change
    ACTIVE_UNSLASHED t4, t3, t0
    beqz    t4, 11f
    ld      t5, Validator_effective_balance(t3)
    add     t5, t1, t5
    bltu    t5, t1, 8f
    mv      t1, t5
11: addi    t3, t3, Validator__mem
    addi    t2, t2, 1
    j       1b
2:  li      t3, EFFECTIVE_BALANCE_INCREMENT
    bgeu    t1, t3, 21f
    mv      t1, t3
21: sd      t1, Store_balances_total(a0)
    li      t2, 0
3:  bgeu    t2, a3, 5f
    ld      t6, StoreValidator_flags(a2)
    andi    t6, t6, (STORE_EQUIVOCATING | STORE_PAYLOAD_PRESENT | STORE_BOOST_COMMITTEE)   # the flags of the store
    li      t5, 0
    bgeu    t2, a5, 4f
    ACTIVE_UNSLASHED t4, a4, t0
    ori     t6, t6, STORE_IN_REGISTRY
    or      t6, t6, t4
    ld      t5, Validator_effective_balance(a4)
    addi    a4, a4, Validator__mem
4:  sd      t5, StoreValidator_effective_balance(a2)
    sd      t6, StoreValidator_flags(a2)
    addi    a2, a2, StoreValidator__mem
    addi    t2, t2, 1
    j       3b
5:  addi    t3, a0, Store_balances_checkpoint
    addi    t4, a0, Store_justified_checkpoint
    COPY40  t3, t4
    RETURN_OK
8:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
SPEC_END store_justified_checkpoint_state

/*
 * s1 anchor state, s2 anchor block, s3 config, s4 room, s5 scratch, s6 store,
 * s7 node capacity, s8 validator capacity, s9 anchor epoch, s10 the anchor node.
 * Locals: L state root (32), L+32 anchor root (32), L+64 size.
 */
SPEC_FUNCTION get_forkchoice_store
    ENTER 80
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    ld      s7, 0(s4)
    ld      s8, 8(s4)
    beqz    s7, 9f
    LDQ     t0, s1, BeaconState_validators + 8
    bltu    s8, t0, 9f
    mv      a0, s4
    addi    a1, sp, (L + 64)
    CALL_GLOBAL lantern_store_size
    bnez    a0, 9f
    ld      t0, (L + 64)(sp)
    ld      t1, 0(s6)
    bltu    t1, t0, 9f
    ld      t0, 0(s5)
    li      t1, LANTERN_SCRATCH_FIXED
    bltu    t0, t1, 9f
    ADDRESS a0, lantern_type_BeaconState    # assert anchor_block.state_root == hash_tree_root(anchor_state)
    mv      a1, s1
    mv      a2, s5
    addi    a3, sp, L
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
    addi    t5, s2, BeaconBlock_state_root
    addi    t6, sp, L
    NE32    t5, t6, 6f
    ADDRESS a0, lantern_type_BeaconBlock    # anchor_root = hash_tree_root(anchor_block)
    mv      a1, s2
    mv      a2, s5
    addi    a3, sp, (L + 32)
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
    LDQ     t0, s1, BeaconState_genesis_time    # genesis_time_ms = seconds_to_milliseconds(genesis_time)
    li      t1, 1000
    mulhu   t2, t0, t1
    mul     t0, t0, t1
    beqz    t2, 1f
    li      t0, -1                          # UINT64_MAX when it does not fit
1:  LDQ     t1, s1, BeaconState_slot        # time_ms = compute_time_at_slot_ms(genesis_time_ms, anchor_state.slot)
    ld      t2, CONFIG_SLOT_DURATION_MS(s3)
    mulhu   t3, t1, t2
    bnez    t3, 5f
    mul     t3, t1, t2
    add     t3, t3, t0
    bltu    t3, t0, 5f
    sd      t3, Store_time_ms(s6)
    sd      t0, Store_genesis_time_ms(s6)
    srli    s9, t1, LOG2_SLOTS_PER_EPOCH    # anchor_epoch = get_current_epoch(anchor_state)
    addi    t1, sp, (L + 32)                # the four checkpoints: (anchor_epoch, anchor_root)
    sd      s9, Store_justified_checkpoint(s6)
    addi    t0, s6, (Store_justified_checkpoint + Checkpoint_root)
    COPY32  t0, t1
    sd      s9, Store_finalized_checkpoint(s6)
    addi    t0, s6, (Store_finalized_checkpoint + Checkpoint_root)
    COPY32  t0, t1
    sd      s9, Store_unrealized_justified_checkpoint(s6)
    addi    t0, s6, (Store_unrealized_justified_checkpoint + Checkpoint_root)
    COPY32  t0, t1
    sd      s9, Store_unrealized_finalized_checkpoint(s6)
    addi    t0, s6, (Store_unrealized_finalized_checkpoint + Checkpoint_root)
    COPY32  t0, t1
    sd      zero, Store_proposer_boost_root(s6)
    sd      zero, (Store_proposer_boost_root + 8)(s6)
    sd      zero, (Store_proposer_boost_root + 16)(s6)
    sd      zero, (Store_proposer_boost_root + 24)(s6)
    li      t0, STORE_FIXED                 # the parts: the anchor node, then the validators
    sd      t0, Store_blocks(s6)
    li      t1, 1
    sd      t1, (Store_blocks + 8)(s6)
    li      t1, BlockNode__mem
    mul     t1, s7, t1
    add     t1, t1, t0
    sd      t1, Store_validators(s6)
    sd      s8, (Store_validators + 8)(s6)
    addi    a0, s6, Store_config
    mv      a1, s3
    li      a2, CONFIG_SIZE
    call    lantern_copy
    li      t0, STORE_FIXED                 # blocks = {anchor_root: anchor_block}
    add     s10, s6, t0
    addi    t0, sp, (L + 32)
    COPY32  s10, t0
    addi    t0, s10, BlockNode_parent_root
    addi    t1, s2, BeaconBlock_parent_root
    COPY32  t0, t1
    ld      t0, BeaconBlock_slot(s2)
    sd      t0, BlockNode_slot(s10)
    ld      t0, BeaconBlock_proposer_index(s2)
    sd      t0, BlockNode_proposer_index(s10)
    li      t0, -1
    sd      t0, BlockNode_parent(s10)
    addi    t0, s10, BlockNode_justified_checkpoint     # block_states[anchor_root].current_justified_checkpoint
    ADDQ    t1, s1, BeaconState_current_justified_checkpoint
    COPY40  t0, t1
    LDQ     t0, s1, BeaconState_finalized_checkpoint + Checkpoint_epoch    # and its finalized_checkpoint
    sd      t0, BlockNode_finalized_epoch(s10)
    addi    t0, s10, BlockNode_finalized_root
    ADDQ    t1, s1, BeaconState_finalized_checkpoint + Checkpoint_root
    COPY32  t0, t1
    sd      s9, BlockNode_unrealized_justified_checkpoint(s10)     # unrealized_justifications
    addi    t0, s10, (BlockNode_unrealized_justified_checkpoint + Checkpoint_root)
    addi    t1, sp, (L + 32)
    COPY32  t0, t1
    addi    a0, s10, BlockNode_gas_limit    # gas_limit 0, payload_timeliness_vote and payload_data_availability_vote: [None] * PTC_SIZE
    li      a1, (8 + PTC_SIZE / 2)
    ZERO_SPAN a0, a1, (88 + 80)
.if FORK >= FORK_GLOAS
    li      t0, ((1 << ATTESTATION_TIMELINESS_INDEX) | (1 << PTC_TIMELINESS_INDEX))   # block_timeliness: [True, True]
    sd      t0, BlockNode_timely(s10)
    PART    t0, t1, s2, BeaconBlock_body    # the hashes of the anchor block's bid
    PART    t2, t1, t0, BeaconBlockBody_signed_execution_payload_bid
    PART    t0, t1, t2, SignedExecutionPayloadBid_message
    ADDQ    t1, t0, ExecutionPayloadBid_block_hash
    addi    t2, s10, BlockNode_block_hash
    COPY32  t2, t1
    ADDQ    t1, t0, ExecutionPayloadBid_parent_block_hash
    addi    t2, s10, BlockNode_parent_block_hash
    COPY32  t2, t1
    LDQ     t1, t0, ExecutionPayloadBid_gas_limit
    sd      t1, BlockNode_gas_limit(s10)
    sd      zero, BlockNode_payload_verified(s10)   # payloads = {}
.else
    sd      zero, BlockNode_timely(s10)
.if FORK >= FORK_BELLATRIX
    LDQ     t0, s1, BeaconState_latest_execution_payload_header   # the anchor state's payload hash, VALID
    add     t0, s1, t0
    ADDQ    t0, t0, ExecutionPayloadHeader_block_hash
    addi    t1, s10, BlockNode_block_hash
    COPY32  t1, t0
    PART    t0, t1, s2, BeaconBlock_body    # and the parent hash of the anchor block's payload
    PART    t2, t1, t0, BeaconBlockBody_execution_payload
    ADDQ    t0, t2, ExecutionPayload_parent_hash
    addi    t1, s10, BlockNode_parent_block_hash
    COPY32  t1, t0
.else
    .irp k, 0, 8, 16, 24
    sd      zero, (BlockNode_block_hash + \k)(s10)    # no payload before bellatrix: zero hashes
    sd      zero, (BlockNode_parent_block_hash + \k)(s10)
    .endr
.endif
    li      t0, 1
    sd      t0, BlockNode_payload_verified(s10)
.endif
    sd      zero, BlockNode_payload_status(s10)     # PAYLOAD_STATUS_VALID
    li      t0, PAYLOAD_STATUS_FULL
    sd      t0, BlockNode_parent_payload(s10)
    li      t0, -1
    sd      t0, BlockNode_payload_parent(s10)
    PART    t0, t1, s6, Store_validators    # latest_messages = {}
    li      t2, -1
2:  beqz    t1, 3f
    sd      zero, StoreValidator_latest_epoch(t0)
    sd      t2, StoreValidator_latest_node(t0)
    sd      zero, StoreValidator_effective_balance(t0)
    sd      zero, StoreValidator_flags(t0)
    addi    t0, t0, StoreValidator__mem
    addi    t1, t1, -1
    j       2b
3:  mv      a0, s6                          # checkpoint_states = {justified_checkpoint: anchor_state}
    mv      a1, s1
    call    lantern_store_justified_checkpoint_state
7:  LEAVE 80
5:  li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE 80
6:  li      a0, LANTERN_INVALID_ANCHOR
    LEAVE 80
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 80
SPEC_END get_forkchoice_store

/* ---------------------------------------------------------------- Attestations */

/*
 * a0 = validate_on_attestation(store a0, data a1, is_from_block a2 as a value), as a status;
 * a1 = the node of the head vote. s1 store, s2 data, s3 target node, s4 head node.
 */
LOCAL_FUNCTION lantern_validate_attestation
    ENTER (0 + 64)
    mv      s1, a0
    mv      s2, a1
    ld      t0, (AttestationData_target + Checkpoint_epoch)(s2)
    bnez    a2, 1f
    STORE_SLOT t1, s1, 10f                  # validate_target_epoch_against_current_time
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH    # current_epoch
    beq     t0, t1, 1f
    beqz    t1, 6f                          # previous_epoch = saturating_sub(current_epoch, 1)
    addi    t1, t1, -1
    bne     t0, t1, 6f
1:  ld      t1, AttestationData_slot(s2)
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH    # target.epoch == compute_epoch_at_slot(slot)
    bne     t0, t1, 6f
    mv      a0, s1                          # target.root in store.blocks
    addi    a1, s2, (AttestationData_target + Checkpoint_root)
    FIND_STORE_NODE (L + 0)
    li      t0, -1
    beq     a0, t0, 8f
    mv      s3, a0
    mv      a0, s1                          # beacon_block_root in store.blocks
    addi    a1, s2, AttestationData_beacon_block_root
    FIND_STORE_NODE (L + 0)
    li      t0, -1
    beq     a0, t0, 8f
    mv      s4, a0
    NODE    t0, s1, s4
    ld      t0, BlockNode_slot(t0)
    ld      t1, AttestationData_slot(s2)
    bltu    t1, t0, 5f
.if FORK >= FORK_GLOAS
    ld      t2, AttestationData_index(s2)
    li      t3, 1
    bltu    t3, t2, 3f                      # data.index in [0, 1]
    bne     t2, t3, 2f
    beq     t0, t1, 3f                      # block_slot == data.slot: index 0
    NODE    t2, s1, s4                      # index 1: is_payload_verified(beacon_block_root)
    ld      t2, BlockNode_payload_verified(t2)
    beqz    t2, 3f
2:
.endif
    mv      a0, s1                          # target.root == get_checkpoint_block(beacon_block_root, target.epoch)
    mv      a1, s4
    ld      a2, (AttestationData_target + Checkpoint_epoch)(s2)
    CHECKPOINT_AT L, 7f
    bne     a1, s3, 6f
    ld      t1, AttestationData_slot(s2)    # get_current_slot(store) >= slot + 1
    addi    t1, t1, 1
    beqz    t1, 10f
    STORE_SLOT t0, s1, 10f
    bltu    t0, t1, 4f
    mv      a1, s4
    li      a0, LANTERN_OK
7:  LEAVE (0 + 64)
4:  li      a0, LANTERN_INVALID_FUTURE_SLOT
    LEAVE (0 + 64)
5:  li      a0, LANTERN_INVALID_ATTESTATION_SLOT
    LEAVE (0 + 64)
6:  li      a0, LANTERN_INVALID_ATTESTATION_TARGET
    LEAVE (0 + 64)
8:  li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE (0 + 64)
10: li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE (0 + 64)
.if FORK >= FORK_GLOAS
3:  li      a0, LANTERN_INVALID_ATTESTATION
    LEAVE (0 + 64)
.endif
END_FUNCTION lantern_validate_attestation

SPEC_FUNCTION validate_on_attestation
    FRAME 0
    addi    a1, a1, Attestation_data
    ld      a2, 0(a2)
    call    lantern_validate_attestation
    UNFRAME 0
SPEC_END validate_on_attestation

/* Local: F the start slot. */
SPEC_FUNCTION store_target_checkpoint_state
    FRAME 16
    ld      t0, Checkpoint_epoch(a1)
    srli    t1, t0, (64 - LOG2_SLOTS_PER_EPOCH)
    bnez    t1, 6f
    slli    t0, t0, LOG2_SLOTS_PER_EPOCH    # compute_start_slot_at_epoch(target.epoch)
    sd      t0, F(sp)
    LDQ     t1, a0, BeaconState_slot
    bgeu    t1, t0, 5f
    addi    a1, sp, F                       # process_slots(base_state, start slot)
    call    lantern_process_slots
    UNFRAME 16
5:  sd      zero, 0(a4)
    li      a0, LANTERN_OK
    UNFRAME 16
6:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(a4)
    li      a0, LANTERN_OK
    UNFRAME 16
SPEC_END store_target_checkpoint_state

/*
 * s1 store, s2 attestation, s3 is_from_block, s4 target state, s5 scratch, s6 result,
 * s7 scratch size for callees, s8 indexed attestation, s9 head vote node. Locals: L valid.
 */
SPEC_FUNCTION on_attestation
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    sd      zero, 0(s6)
    NEED_SCRATCH_B s5, s4, 8, FC_ATTEST_EXTRA, 9f
    ld      t0, 0(s5)                       # own scratch at the end: the indexed attestation
    LDQ     t1, s4, BeaconState_validators + 8
    slli    t1, t1, 3
    li      t2, IndexedAttestation__fixed + 8
    add     t1, t1, t2
    sub     s7, t0, t1
    add     s8, s5, s7
    sd      t1, 0(s8)
    mv      a0, s1                          # validate_on_attestation(store, attestation, is_from_block)
    addi    a1, s2, Attestation_data
    ld      a2, 0(s3)
    call    lantern_validate_attestation
    bnez    a0, 6f
    mv      s9, a1
    sd      s7, 0(s5)                       # get_indexed_attestation(target_state, attestation)
    mv      a0, s4
    mv      a1, s2
    mv      a3, s5
    mv      a4, s8
    ld      a2, (Store_config + CONFIG_COMMITTEE_CACHE)(s1)
    call    lantern_get_indexed_attestation
    CHECK_STATUS s6, 7f, 8f
    sd      s7, 0(s5)                       # assert is_valid_indexed_attestation(target_state, indexed_attestation)
    mv      a0, s4
    mv      a1, s8
    mv      a3, s5
    addi    a4, sp, L
    ld      a2, (Store_config + CONFIG_PUBKEY_CACHE)(s1)
    mv      a5, s2                          # with the attestation and its CommitteeCache: key sums
    ld      a6, (Store_config + CONFIG_COMMITTEE_CACHE)(s1)
    call    lantern_indexed_attestation_valid
    CHECK_STATUS s6, 7f, 8f
    ld      t0, L(sp)
    li      a0, LANTERN_INVALID_ATTESTATION
    beqz    t0, 6f
    PART    t0, t1, s8, IndexedAttestation_attesting_indices    # update_latest_messages
    PART    t2, t3, s1, Store_validators
    beqz    t1, 8f
    addi    t4, t1, -1                      # the indices ascend: the last needs an entry
    slli    t4, t4, 3
    add     t4, t0, t4
    ld      t4, 0(t4)
    bgeu    t4, t3, 9f
.if FORK >= FORK_GLOAS
    ld      t5, (Attestation_data + AttestationData_slot)(s2)
    ld      a3, (Attestation_data + AttestationData_index)(s2)
    addi    a3, a3, -1
    seqz    a3, a3                          # payload_present = attestation.data.index == 1
    slli    a3, a3, 3                       # as STORE_PAYLOAD_PRESENT
.else
    ld      t5, (Attestation_data + AttestationData_target + Checkpoint_epoch)(s2)
.endif
    li      a2, -1
1:  beqz    t1, 8f
    ld      t4, 0(t0)
    addi    t0, t0, 8
    slli    t4, t4, 5
    add     t4, t2, t4
    ld      t6, StoreValidator_flags(t4)
    andi    t6, t6, STORE_EQUIVOCATING      # in store.equivocating_indices
    bnez    t6, 2f
    ld      t6, StoreValidator_latest_node(t4)
    beq     t6, a2, 3f
    ld      t6, StoreValidator_latest_epoch(t4)
    bgeu    t6, t5, 2f                      # target.epoch > latest_messages[i].epoch; gloas: slot > its slot
3:  sd      t5, StoreValidator_latest_epoch(t4)
    sd      s9, StoreValidator_latest_node(t4)
.if FORK >= FORK_GLOAS
    ld      t6, StoreValidator_flags(t4)
    andi    t6, t6, ~STORE_PAYLOAD_PRESENT
    or      t6, t6, a3
    sd      t6, StoreValidator_flags(t4)
.endif
2:  addi    t1, t1, -1
    j       1b
8:  li      a0, LANTERN_OK
7:  LEAVE 16
6:  sd      a0, 0(s6)
    li      a0, LANTERN_OK
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END on_attestation

/*
 * s1 store, s2 attester slashing, s3 state, s4 scratch, s5 result, s6 attestation_1,
 * s7 attestation_2, s8 scratch size. Locals: L out.
 */
SPEC_FUNCTION on_attester_slashing
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    sd      zero, 0(s5)
    NEED_SCRATCH s4, s3, 7, 9f
    ld      s8, 0(s4)
    PART    s6, t0, s2, AttesterSlashing_attestation_1
    PART    s7, t0, s2, AttesterSlashing_attestation_2
    addi    a0, s6, IndexedAttestation_data # assert is_slashable_attestation_data(...)
    addi    a1, s7, IndexedAttestation_data
    addi    a2, sp, L
    call    lantern_is_slashable_attestation_data
    ld      t0, L(sp)
    beqz    t0, 6f
    mv      a0, s3                          # assert is_valid_indexed_attestation(state, attestation_1)
    mv      a1, s6
    mv      a3, s4
    addi    a4, sp, L
    ld      a2, (Store_config + CONFIG_PUBKEY_CACHE)(s1)
    call    lantern_is_valid_indexed_attestation
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 7f
    bnez    a0, 6f
    ld      t0, L(sp)
    beqz    t0, 6f
    sd      s8, 0(s4)                       # and attestation_2
    mv      a0, s3
    mv      a1, s7
    mv      a3, s4
    addi    a4, sp, L
    ld      a2, (Store_config + CONFIG_PUBKEY_CACHE)(s1)
    call    lantern_is_valid_indexed_attestation
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 7f
    bnez    a0, 6f
    ld      t0, L(sp)
    beqz    t0, 6f
    PART    t4, t5, s1, Store_validators    # the common indices: both lists ascend
    PART    t0, t1, s6, IndexedAttestation_attesting_indices
    PART    t2, t3, s7, IndexedAttestation_attesting_indices
1:  beqz    t1, 3f                          # first, every common index needs an entry
    beqz    t3, 3f
    ld      a2, 0(t0)
    ld      a3, 0(t2)
    bltu    a2, a3, 11f
    bltu    a3, a2, 12f
    bgeu    a2, t5, 9f
    addi    t0, t0, 8
    addi    t1, t1, -1
12: addi    t2, t2, 8
    addi    t3, t3, -1
    j       1b
11: addi    t0, t0, 8
    addi    t1, t1, -1
    j       1b
3:  PART    t0, t1, s6, IndexedAttestation_attesting_indices    # then equivocating_indices.add(index)
    PART    t2, t3, s7, IndexedAttestation_attesting_indices
4:  beqz    t1, 8f
    beqz    t3, 8f
    ld      a2, 0(t0)
    ld      a3, 0(t2)
    bltu    a2, a3, 41f
    bltu    a3, a2, 42f
    slli    a4, a2, 5
    add     a4, t4, a4
    ld      a5, StoreValidator_flags(a4)
    ori     a5, a5, STORE_EQUIVOCATING
    sd      a5, StoreValidator_flags(a4)
    addi    t0, t0, 8
    addi    t1, t1, -1
42: addi    t2, t2, 8
    addi    t3, t3, -1
    j       4b
41: addi    t0, t0, 8
    addi    t1, t1, -1
    j       4b
8:  li      a0, LANTERN_OK
7:  LEAVE 16
6:  li      t0, LANTERN_INVALID_ATTESTER_SLASHING
    sd      t0, 0(s5)
    li      a0, LANTERN_OK
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END on_attester_slashing

/* ---------------------------------------------------------------- get_proposer_head */

/*
 * a0 = is_proposer_equivocation(store a0, node a1): 1 when more than one node has the proposer index
 * and the slot of node a1, else 0. A leaf; uses a1-a7, t0-t2.
 */
LOCAL_FUNCTION lantern_is_proposer_equivocation
    UNWIND_END_PROLOGUE
    NODE    t0, a0, a1
    ld      t1, BlockNode_proposer_index(t0)
    ld      t2, BlockNode_slot(t0)
    PART    a2, a3, a0, Store_blocks
    li      a4, 0
1:  beqz    a3, 2f
    ld      a5, BlockNode_proposer_index(a2)
    bne     a5, t1, 11f
    ld      a5, BlockNode_slot(a2)
    bne     a5, t2, 11f
    addi    a4, a4, 1
11: addi    a2, a2, BlockNode__mem
    addi    a3, a3, -1
    j       1b
2:  li      a5, 1
    sltu    a0, a5, a4
    ret
END_FUNCTION lantern_is_proposer_equivocation

/*
 * s1 store, s2 head node, s3 slot, s4 head state, s5 scratch, s6 out, s7 parent node,
 * s8 the conditions, s9 scratch size, s10 head weight.
 * Locals: L committee count, L+8 index, L+16 epoch, L+24 committee, L+32 reorg threshold, L+40 gloas:
 * the head node's payload status.
 * Condition bits: 1 head_late, 2 ffg_competitive, 4 finalization_ok, 8 proposing_on_time,
 * 16 single_slot_reorg, 32 head_weak, 64 parent_strong, 128 current_time_ok, 256 proposer_equivocation.
 */
SPEC_FUNCTION get_proposer_head
    ENTER 48
    mv      s1, a0
.if FORK >= FORK_GLOAS
    ld      t0, 8(a1)
    sd      t0, (L + 40)(sp)
.endif
    ld      s2, 0(a1)
    ld      s3, 0(a2)
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    NEED_BALANCES s1, 4f
    NEED_SCRATCH s5, s4, 3, 9f
    ld      s9, 0(s5)
    NODE    t0, s1, s2                      # head_block
    ld      s7, BlockNode_parent(t0)        # parent_block = store.blocks[parent_root]
    li      t1, -1
    beq     s7, t1, 8f
    NODE    t2, s1, s7
    ld      t1, BlockNode_timely(t0)        # head_late = is_head_late(store, head_node.root)
    andi    t1, t1, (1 << ATTESTATION_TIMELINESS_INDEX)
    seqz    s8, t1
    addi    t5, t0, BlockNode_unrealized_justified_checkpoint      # ffg_competitive
    addi    t6, t2, BlockNode_unrealized_justified_checkpoint
    NE40    t5, t6, 1f
    ori     s8, s8, 2
1:  srli    t1, s3, LOG2_SLOTS_PER_EPOCH    # finalization_ok = is_finalization_ok(store, slot)
    ld      t3, (Store_finalized_checkpoint + Checkpoint_epoch)(s1)
    bltu    t1, t3, 10f
    sub     t1, t1, t3
    ld      t3, (Store_config + CONFIG_REORG_MAX_EPOCHS_SINCE_FINALIZATION)(s1)
    bltu    t3, t1, 2f
    ori     s8, s8, 4
2:  STORE_SLOT t1, s1, 10f                  # proposing_on_time: get_time_into_slot_ms(store) <= cutoff
    ld      t3, (Store_config + CONFIG_SLOT_DURATION_MS)(s1)
    mul     t1, t1, t3
    ld      t4, Store_genesis_time_ms(s1)
    add     t1, t1, t4
    ld      t4, Store_time_ms(s1)
    sub     t1, t4, t1
    ld      t4, (Store_config + CONFIG_PROPOSER_REORG_CUTOFF_BPS)(s1)
    mulhu   t5, t4, t3
    bnez    t5, 10f
    mul     t4, t4, t3
    li      t5, BASIS_POINTS / 2
    add     t4, t4, t5
    bltu    t4, t5, 10f
    li      t5, BASIS_POINTS
    divu    t4, t4, t5                      # get_proposer_reorg_cutoff_ms(), rounded to the nearest ms
    bltu    t4, t1, 3f
    ori     s8, s8, 8
3:  ld      t1, BlockNode_slot(t2)          # parent_slot_ok = parent_block.slot + 1 == head_block.slot
    addi    t1, t1, 1
    beqz    t1, 10f
    ld      t3, BlockNode_slot(t0)
    xor     t1, t1, t3
    seqz    t1, t1
    addi    t4, t3, 1                       # current_time_ok = head_block.slot + 1 == slot
    beqz    t4, 10f
    xor     t4, t4, s3
    seqz    t4, t4
    slli    t5, t4, 7
    or      s8, s8, t5
    and     t1, t1, t4
    slli    t1, t1, 4
    or      s8, s8, t1                      # single_slot_reorg
    addi    t5, s1, Store_proposer_boost_root       # assert store.proposer_boost_root != head_node.root
    NE32    t5, t0, 31f
    li      a0, LANTERN_INVALID_PROPOSER_BOOST
    j       7f
31: addi    a0, s1, Store_balances_total
    addi    a1, s1, (Store_config + CONFIG_REORG_HEAD_WEIGHT_THRESHOLD)
    addi    a2, sp, L
    call    lantern_committee_fraction
    bnez    a0, 7f
    ld      a1, L(sp)
    sd      a1, (L + 32)(sp)
    mv      a0, s1                          # head_weight = get_attestation_score(store, head_node, justified_state)
    mv      a1, s2
.if FORK >= FORK_GLOAS
    li      a2, PAYLOAD_STATUS_PENDING      # gloas: the head's pending node
.endif
    call    lantern_attestation_score
    bnez    a0, 7f
    mv      s10, a1
    NODE    t0, s1, s2
    ld      t0, BlockNode_slot(t0)
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    sd      t0, (L + 16)(sp)
    mv      a0, s4                          # get_committee_count_per_slot(head_state, epoch)
    addi    a1, sp, (L + 16)
    mv      a3, s5
    addi    a4, sp, L
    ld      a2, (Store_config + CONFIG_COMMITTEE_CACHE)(s1)
    call    lantern_get_committee_count_per_slot
    bnez    a0, 7f
    sd      zero, (L + 8)(sp)
5:  ld      t0, (L + 8)(sp)
    ld      t1, L(sp)
    bgeu    t0, t1, 6f
    LDQ     t0, s4, BeaconState_validators + 8
    SCRATCH_LIST t1, s5, s9, 0, t0          # the committee, at the end of scratch
    sd      t1, (L + 24)(sp)
    SCRATCH_GIVE s5, s9, 1, t0
    mv      a0, s4                          # get_beacon_committee(head_state, head_block.slot, index)
    NODE    a1, s1, s2
    addi    a1, a1, BlockNode_slot
    addi    a2, sp, (L + 8)
    mv      a4, s5
    ld      a5, (L + 24)(sp)
    ld      a3, (Store_config + CONFIG_COMMITTEE_CACHE)(s1)
    call    lantern_get_beacon_committee
    bnez    a0, 7f
    ld      t0, (L + 24)(sp)
    ld      t1, LIST_COUNT(t0)
    addi    t2, t0, LIST_FIXED
    PART    t3, t4, s1, Store_validators
51: beqz    t1, 52f                         # the equivocating members' effective balances
    ld      t5, 0(t2)
    addi    t2, t2, 8
    addi    t1, t1, -1
    bgeu    t5, t4, 51b
    slli    t5, t5, 5
    add     t5, t3, t5
    ld      t6, StoreValidator_flags(t5)
    andi    a2, t6, STORE_EQUIVOCATING
    beqz    a2, 51b
    andi    a2, t6, STORE_IN_REGISTRY       # justified_state.validators[index] exists
    beqz    a2, 11f
    ld      t6, StoreValidator_effective_balance(t5)
    add     t6, s10, t6
    bltu    t6, s10, 10f
    mv      s10, t6
    j       51b
52: ld      t0, (L + 8)(sp)
    addi    t0, t0, 1
    sd      t0, (L + 8)(sp)
    j       5b
6:  ld      t0, (L + 32)(sp)                # head_weak = head_weight < reorg_threshold
    bgeu    s10, t0, 61f
    ori     s8, s8, 32
61: addi    a0, s1, Store_balances_total
    addi    a1, s1, (Store_config + CONFIG_REORG_PARENT_WEIGHT_THRESHOLD)
    addi    a2, sp, L
    call    lantern_committee_fraction
    bnez    a0, 7f
    ld      a1, L(sp)
    mv      s10, a1
    mv      a0, s1
    mv      a1, s7
.if FORK >= FORK_GLOAS
    li      a2, PAYLOAD_STATUS_PENDING      # gloas: the parent's pending node
.endif
    call    lantern_attestation_score
    bnez    a0, 7f
    bgeu    s10, a1, 62f
    ori     s8, s8, 64
62: mv      a0, s1                          # is_proposer_equivocation
    mv      a1, s2
    call    lantern_is_proposer_equivocation
    beqz    a0, 65f
    ori     s8, s8, 256
65:
.if FORK >= FORK_FULU
    ori     s8, s8, 512                     # fulu drops the shuffling_stable condition
.else
    andi    t0, s3, (SLOTS_PER_EPOCH - 1)   # shuffling_stable = is_shuffling_stable(slot): slot % SLOTS_PER_EPOCH != 0
    beqz    t0, 651f
    ori     s8, s8, 512
651:
.endif
    li      t0, (1 | 2 | 4 | 8 | 16 | 32 | 64 | 512)
    and     t1, s8, t0
    beq     t1, t0, 66f
    li      t0, (32 | 128 | 256)            # head_weak, current_time_ok and proposer_equivocation
    and     t1, s8, t0
    beq     t1, t0, 66f
.if FORK >= FORK_GLOAS
    ld      t0, (L + 40)(sp)                # the head node
    sd      s2, 0(s6)
    sd      t0, 8(s6)
    j       67f
66: NODE    t0, s1, s2                      # the parent node: (parent_root, get_parent_payload_status)
    ld      t0, BlockNode_parent_payload(t0)
    sd      s7, 0(s6)
    sd      t0, 8(s6)
.else
    sd      s2, 0(s6)
    j       67f
66: sd      s7, 0(s6)                       # the parent node
.endif
67: li      a0, LANTERN_OK
7:  LEAVE 48
4:  li      a0, LANTERN_NEED_JUSTIFIED_STATE
    LEAVE 48
8:  li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE 48
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 48
10: li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE 48
11: li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    LEAVE 48
SPEC_END get_proposer_head

/* ---------------------------------------------------------------- The merge block */

.if FORK == FORK_BELLATRIX
/* a0 = 1 when the Uint256 at a0 is below the one at a1, else 0. A leaf. */
LOCAL_FUNCTION lantern_u256_lo
    UNWIND_END_PROLOGUE
    li      a4, 24                          # from the most significant u64 down
1:  add     t0, a0, a4
    ld      t0, 0(t0)
    add     t1, a1, a4
    ld      t1, 0(t1)
    bltu    t0, t1, 2f
    bltu    t1, t0, 3f
    addi    a4, a4, -8
    bgez    a4, 1b
3:  li      a0, 0
    ret
2:  li      a0, 1
    ret
END_FUNCTION lantern_u256_lo

/* (block, parent, config, out). Locals: sp+0 block, parent, config, out; sp+32 the first condition. */
SPEC_FUNCTION is_valid_terminal_pow_block
    FRAME 48
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    sd      a3, 24(sp)
    addi    a0, a0, PowBlock_total_difficulty   # is_total_difficulty_reached = block.total_difficulty >= TERMINAL_TOTAL_DIFFICULTY
    ADDQ    a1, a2, CONFIG_TERMINAL_TOTAL_DIFFICULTY
    call    lantern_u256_lo
    xori    a0, a0, 1
    sd      a0, 32(sp)
    ld      a0, 8(sp)                       # is_parent_total_difficulty_valid = parent.total_difficulty < TERMINAL_TOTAL_DIFFICULTY
    addi    a0, a0, PowBlock_total_difficulty
    ld      a1, 16(sp)
    ADDQ    a1, a1, CONFIG_TERMINAL_TOTAL_DIFFICULTY
    call    lantern_u256_lo
    ld      t0, 32(sp)
    and     a0, a0, t0
    ld      t1, 24(sp)
    sd      a0, 0(t1)
    li      a0, LANTERN_OK
    UNFRAME 48
SPEC_END is_valid_terminal_pow_block

/* Read the payload reference once. Validate the override or the two PoW links
 * and the high-to-low unsigned difficulty comparisons without a stack frame. */
SPEC_FUNCTION validate_merge_block
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, BeaconBlock_body(a0)
    add     t0, t0, a0
    ld      t1, BeaconBlockBody_execution_payload(t0)
    add     t0, t0, t1
    /* A nonzero override selects the activation check. */
    ld      t1, CONFIG_TERMINAL_BLOCK_HASH(a3)
    bnez    t1, .Lmerge_activation
    ld      t1, (CONFIG_TERMINAL_BLOCK_HASH + 8)(a3)
    bnez    t1, .Lmerge_activation
    ld      t1, (CONFIG_TERMINAL_BLOCK_HASH + 16)(a3)
    bnez    t1, .Lmerge_activation
    ld      t1, (CONFIG_TERMINAL_BLOCK_HASH + 24)(a3)
    bnez    t1, .Lmerge_activation
    /* Both PoW lookups are required. */
    beqz    a1, .Lmerge_bad
    beqz    a2, .Lmerge_bad
    /* Check the requested block hash. */
    ld      t1, ExecutionPayload_parent_hash(t0)
    ld      t2, PowBlock_block_hash(a1)
    bne     t1, t2, .Lmerge_bad
    ld      t1, (ExecutionPayload_parent_hash + 8)(t0)
    ld      t2, (PowBlock_block_hash + 8)(a1)
    bne     t1, t2, .Lmerge_bad
    ld      t1, (ExecutionPayload_parent_hash + 16)(t0)
    ld      t2, (PowBlock_block_hash + 16)(a1)
    bne     t1, t2, .Lmerge_bad
    ld      t1, (ExecutionPayload_parent_hash + 24)(t0)
    ld      t2, (PowBlock_block_hash + 24)(a1)
    bne     t1, t2, .Lmerge_bad
    /* Check its parent link. */
    ld      t1, PowBlock_parent_hash(a1)
    ld      t2, PowBlock_block_hash(a2)
    bne     t1, t2, .Lmerge_bad
    ld      t1, (PowBlock_parent_hash + 8)(a1)
    ld      t2, (PowBlock_block_hash + 8)(a2)
    bne     t1, t2, .Lmerge_bad
    ld      t1, (PowBlock_parent_hash + 16)(a1)
    ld      t2, (PowBlock_block_hash + 16)(a2)
    bne     t1, t2, .Lmerge_bad
    ld      t1, (PowBlock_parent_hash + 24)(a1)
    ld      t2, (PowBlock_block_hash + 24)(a2)
    bne     t1, t2, .Lmerge_bad
    /* The terminal block must reach the threshold. */
    ld      t1, (PowBlock_total_difficulty + 24)(a1)
    ld      t2, (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 24)(a3)
    bltu    t1, t2, .Lmerge_bad
    bne     t1, t2, .Lmerge_prior3
    ld      t1, (PowBlock_total_difficulty + 16)(a1)
    ld      t2, (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 16)(a3)
    bltu    t1, t2, .Lmerge_bad
    bne     t1, t2, .Lmerge_prior3
    ld      t1, (PowBlock_total_difficulty + 8)(a1)
    ld      t2, (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 8)(a3)
    bltu    t1, t2, .Lmerge_bad
    bne     t1, t2, .Lmerge_prior3
    ld      t1, PowBlock_total_difficulty(a1)
    ld      t2, CONFIG_TERMINAL_TOTAL_DIFFICULTY(a3)
    bltu    t1, t2, .Lmerge_bad
    /* Its parent must be strictly below the threshold. */
.Lmerge_prior3:
    ld      t1, (PowBlock_total_difficulty + 24)(a2)
    ld      t2, (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 24)(a3)
    bltu    t1, t2, .Lmerge_ok
    bne     t1, t2, .Lmerge_bad
    ld      t1, (PowBlock_total_difficulty + 16)(a2)
    ld      t2, (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 16)(a3)
    bltu    t1, t2, .Lmerge_ok
    bne     t1, t2, .Lmerge_bad
    ld      t1, (PowBlock_total_difficulty + 8)(a2)
    ld      t2, (CONFIG_TERMINAL_TOTAL_DIFFICULTY + 8)(a3)
    bltu    t1, t2, .Lmerge_ok
    bne     t1, t2, .Lmerge_bad
    ld      t1, PowBlock_total_difficulty(a2)
    ld      t2, CONFIG_TERMINAL_TOTAL_DIFFICULTY(a3)
    bltu    t1, t2, .Lmerge_ok
.Lmerge_bad:
    li      a0, LANTERN_INVALID_MERGE_BLOCK
    ret
    /* The override must be active at the block epoch. */
.Lmerge_activation:
    ld      t1, BeaconBlock_slot(a0)
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH
    ld      t2, CONFIG_TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH(a3)
    bltu    t1, t2, .Lmerge_bad
    /* The payload must build on the configured hash. */
    ld      t1, ExecutionPayload_parent_hash(t0)
    ld      t2, CONFIG_TERMINAL_BLOCK_HASH(a3)
    bne     t1, t2, .Lmerge_bad
    ld      t1, (ExecutionPayload_parent_hash + 8)(t0)
    ld      t2, (CONFIG_TERMINAL_BLOCK_HASH + 8)(a3)
    bne     t1, t2, .Lmerge_bad
    ld      t1, (ExecutionPayload_parent_hash + 16)(t0)
    ld      t2, (CONFIG_TERMINAL_BLOCK_HASH + 16)(a3)
    bne     t1, t2, .Lmerge_bad
    ld      t1, (ExecutionPayload_parent_hash + 24)(t0)
    ld      t2, (CONFIG_TERMINAL_BLOCK_HASH + 24)(a3)
    bne     t1, t2, .Lmerge_bad
.Lmerge_ok:
    RETURN_OK
    .option pop
SPEC_END validate_merge_block
.endif

/* ---------------------------------------------------------------- on_block */

/*
 * s1 store, s2 signed block, s3 state, s4 options, s5 scratch, s6 result, s7 block,
 * s8 scratch size for callees, s9 parent node, s10 dependent slot, then the new node.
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
    ENTER (ON_BLOCK_LOCALS + 64)
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    sd      zero, 0(s6)
    PART    s7, t0, s2, SignedBeaconBlock_message
    ld      s8, 0(s5)
    ADDRESS a0, lantern_type_BeaconBlock    # block_root = hash_tree_root(block)
    mv      a1, s7
    mv      a2, s5
    addi    a3, sp, L
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
    mv      a0, s1                          # return early if the block is already known
    addi    a1, sp, L
    FIND_STORE_NODE (L + ON_BLOCK_LOCALS)
    li      t0, -1
    bne     a0, t0, 8f
    mv      a0, s1                          # assert block.parent_root in store.block_states
    addi    a1, s7, BeaconBlock_parent_root
    FIND_STORE_NODE (L + ON_BLOCK_LOCALS)
    mv      s9, a0
    li      t0, -1
    li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    beq     s9, t0, 6f
.if FORK >= FORK_GLOAS
    PART    t0, t1, s7, BeaconBlock_body    # get_parent_payload_status(store, block)
    PART    t2, t1, t0, BeaconBlockBody_signed_execution_payload_bid
    PART    t0, t1, t2, SignedExecutionPayloadBid_message
    ADDQ    t5, t0, ExecutionPayloadBid_parent_block_hash
    NODE    t6, s1, s9
    addi    t6, t6, BlockNode_block_hash
    li      t0, PAYLOAD_STATUS_EMPTY
    NE32    t5, t6, 1f
    li      t0, PAYLOAD_STATUS_FULL
1:  sd      t0, (L + 304)(sp)
    li      t1, PAYLOAD_STATUS_FULL         # is_parent_node_full: assert is_payload_verified(store, block.parent_root)
    bne     t0, t1, 2f
    NODE    t1, s1, s9
    ld      t1, BlockNode_payload_verified(t1)
    li      a0, LANTERN_INVALID_PARENT_PAYLOAD
    beqz    t1, 6f
2:
.else
    NODE    t0, s1, s9                      # the parent's payload is not INVALIDATED (optimistic sync)
    ld      t0, BlockNode_payload_status(t0)
    li      t1, PAYLOAD_STATUS_INVALIDATED
    li      a0, LANTERN_INVALID_PARENT_PAYLOAD
    beq     t0, t1, 6f
.endif
    STORE_SLOT t0, s1, 5f                   # assert get_current_slot(store) >= block.slot
    sd      t0, (L + 56)(sp)
    ld      t1, BeaconBlock_slot(s7)
    li      a0, LANTERN_INVALID_FUTURE_SLOT
    bltu    t0, t1, 6f
    ld      t0, (Store_finalized_checkpoint + Checkpoint_epoch)(s1)
    srli    t2, t0, (64 - LOG2_SLOTS_PER_EPOCH)
    bnez    t2, 5f
    slli    t2, t0, LOG2_SLOTS_PER_EPOCH    # assert block.slot > finalized_slot
    li      a0, LANTERN_INVALID_NOT_FINALIZED
    bgeu    t2, t1, 6f
    mv      a0, s1                          # finalized_checkpoint_block of the parent
    mv      a1, s9
    mv      a2, t0
    CHECKPOINT_AT (L + ON_BLOCK_LOCALS), 6f
    NODE    t5, s1, a1
    addi    t6, s1, (Store_finalized_checkpoint + Checkpoint_root)
    li      a0, LANTERN_INVALID_NOT_FINALIZED
    NE32    t5, t6, 6f
.if FORK >= FORK_DENEB && FORK <= FORK_FULU
    ld      t0, BlockOptions_data_available(s4)     # assert is_data_available(block_root)
    li      a0, LANTERN_INVALID_DATA_UNAVAILABLE
    beqz    t0, 6f
.endif
    ld      t0, (Store_blocks + 8)(s1)      # before the state changes: room for the node
    ld      t1, Store_blocks(s1)
    ld      t2, Store_validators(s1)
    sub     t2, t2, t1
    li      t3, BlockNode__mem
    divu    t2, t2, t3
    bgeu    t0, t2, 9f
.if FORK >= FORK_GLOAS
    LDQ     t1, s3, BeaconState_validators + 8  # an entry for each validator of the pre-state, for the marks
    ld      t2, (Store_validators + 8)(s1)
    bltu    t2, t1, 9f
    slli    t2, t1, 3                       # scratch: S(4) for them, for lantern_boost_committee
    addi    t2, t2, LIST_FIXED
    slli    t3, t2, 2
    li      t4, LANTERN_SCRATCH_FIXED
    add     t3, t3, t4
    bltu    s8, t3, 9f
    sd      s8, (L + 312)(sp)
    sub     s8, s8, t2                      # callees get scratch without its last list, the members
.endif
    NEED_BALANCES s1, 4f                    # the justified checkpoint state, for get_head
    slli    t0, t0, 3                       # scratch for get_head: S(2) for the nodes; gloas S(4)
    addi    t0, t0, LIST_FIXED
.if FORK >= FORK_GLOAS
    slli    t0, t0, 2
.else
    slli    t0, t0, 1
.endif
    li      t1, LANTERN_SCRATCH_FIXED
    add     t0, t0, t1
    bltu    s8, t0, 9f
.if FORK >= FORK_GLOAS
    sd      zero, (L + 320)(sp)             # the members of the parent slot's committees, when it is the previous slot
    NODE    t0, s1, s9
    ld      a2, BlockNode_slot(t0)
    addi    t1, a2, 1
    ld      t2, BeaconBlock_slot(s7)
    bne     t1, t2, 3f
    ld      t0, (L + 312)(sp)
    sd      t0, 0(s5)
    mv      a0, s1
    mv      a1, s3
    mv      a3, s5
    call    lantern_boost_committee
    CHECK_STATUS s6, 7f, 8f
    sd      a1, (L + 320)(sp)
3:
.endif
.if FORK == FORK_BELLATRIX
    mv      a0, s3                          # is_merge_transition_block(pre_state, block.body), before the state changes
    PART    a1, t0, s7, BeaconBlock_body
    addi    a2, sp, (L + 296)
    call    lantern_is_merge_transition_block
.endif
    li      t0, 1                           # state_transition(state, signed_block, validate_result=True)
    sd      t0, (L + 32)(sp)
    ld      t1, BlockOptions_payload_status(s4)
    addi    t1, t1, -PAYLOAD_STATUS_INVALIDATED
    snez    t1, t1                          # execution_valid: VALID or NOT_VALIDATED
    sd      t1, (L + 40)(sp)
    ld      t1, BlockOptions_slots_done(s4)
    sd      t1, (L + 48)(sp)
    sd      s8, 0(s5)
    mv      a0, s3
    mv      a1, s2
    addi    a2, sp, (L + 32)
    addi    a3, s1, Store_config
    mv      a4, s5
    mv      a5, s6
    call    lantern_state_transition
    bnez    a0, 7f
    ld      t0, 0(s6)
    bnez    t0, 8f
.if FORK == FORK_BELLATRIX
    ld      t0, (L + 296)(sp)               # if is_merge_transition_block(pre_state, block.body): validate_merge_block(block)
    beqz    t0, 1f
    mv      a0, s7
    ld      t0, BlockOptions_has_pow_block(s4)  # the PowBlocks of options, 0 for None
    snez    t0, t0
    neg     t0, t0
    addi    a1, s4, BlockOptions_pow_block
    and     a1, a1, t0
    ld      t0, BlockOptions_has_pow_parent(s4)
    snez    t0, t0
    neg     t0, t0
    addi    a2, s4, BlockOptions_pow_parent
    and     a2, a2, t0
    addi    a3, s1, Store_config
    call    lantern_validate_merge_block
    bnez    a0, 6f
1:
.endif
    sd      s8, 0(s5)                       # head = get_head(store), before the block is added
    mv      a0, s1
    mv      a1, s5
    call    lantern_head
    bnez    a0, 6f
    sd      a1, (L + 48)(sp)
    ADDQ    t5, s3, BeaconState_justification_bits  # compute_pulled_up_tip: on a copy of the fields it changes
    lbu     t0, 0(t5)
    sd      t0, (L + 144)(sp)
    ADDQ    t5, s3, BeaconState_previous_justified_checkpoint
    addi    t6, sp, (L + 152)
    COPY40  t6, t5
    ADDQ    t5, s3, BeaconState_current_justified_checkpoint
    addi    t6, sp, (L + 192)
    COPY40  t6, t5
    ADDQ    t5, s3, BeaconState_finalized_checkpoint
    addi    t6, sp, (L + 232)
    COPY40  t6, t5
    sd      s8, 0(s5)
    mv      a0, s3                          # process_justification_and_finalization(state)
    addi    a1, s1, Store_config
    mv      a2, s5
    addi    a3, sp, (L + 272)
    call    lantern_process_justification_and_finalization
    mv      s10, a0
    ADDQ    t5, s3, BeaconState_current_justified_checkpoint
    addi    t6, sp, (L + 64)
    COPY40  t6, t5
    ADDQ    t5, s3, BeaconState_finalized_checkpoint
    addi    t6, sp, (L + 104)
    COPY40  t6, t5
    ld      t0, (L + 144)(sp)               # the post-state again
    ADDQ    t5, s3, BeaconState_justification_bits
    sb      t0, 0(t5)
    ADDQ    t5, s3, BeaconState_previous_justified_checkpoint
    addi    t6, sp, (L + 152)
    COPY40  t5, t6
    ADDQ    t5, s3, BeaconState_current_justified_checkpoint
    addi    t6, sp, (L + 192)
    COPY40  t5, t6
    ADDQ    t5, s3, BeaconState_finalized_checkpoint
    addi    t6, sp, (L + 232)
    COPY40  t5, t6
    mv      a0, s10
    bnez    a0, 7f
    ld      a0, (L + 272)(sp)
    bnez    a0, 6f
.if FORK >= FORK_GLOAS
    mv      a0, s1                          # the checks of notify_ptc_messages(store, state, block.body.payload_attestations)
    mv      a1, s3
    PART    a2, t0, s7, BeaconBlock_body
    li      a3, 0
    call    lantern_notify_ptc_messages
    bnez    a0, 6f
.endif
    ld      t0, (L + 56)(sp)                # record_block_timeliness
    ld      t1, (Store_config + CONFIG_SLOT_DURATION_MS)(s1)
    mul     t3, t0, t1
    ld      t2, Store_genesis_time_ms(s1)
    add     t3, t3, t2
    ld      t2, Store_time_ms(s1)
    sub     t3, t2, t3                      # time_into_slot_ms
.if FORK >= FORK_GLOAS
    LDQ     t4, s1, Store_config + CONFIG_PAYLOAD_ATTESTATION_DUE_BPS  # gloas: get_payload_attestation_due_ms()
    mulhu   t5, t4, t1
    bnez    t5, 5f
    mul     t4, t4, t1
    li      t5, BASIS_POINTS / 2
    add     t4, t4, t5
    bltu    t4, t5, 5f
    li      t5, BASIS_POINTS
    divu    t4, t4, t5
    sltu    a3, t3, t4
    slli    a3, a3, PTC_TIMELINESS_INDEX
    LDQ     t4, s1, Store_config + CONFIG_ATTESTATION_DUE_BPS_GLOAS
.else
    li      a3, 0
    ld      t4, (Store_config + CONFIG_ATTESTATION_DUE_BPS)(s1)
.endif
    mulhu   t5, t4, t1
    bnez    t5, 5f
    mul     t4, t4, t1
    li      t5, BASIS_POINTS / 2
    add     t4, t4, t5
    bltu    t4, t5, 5f
    li      t5, BASIS_POINTS
    divu    t4, t4, t5                      # get_attestation_due_ms(), rounded to the nearest ms
    sltu    t5, t3, t4                      # is_before_attesting_interval
    slli    t5, t5, ATTESTATION_TIMELINESS_INDEX
    or      t5, t5, a3
    ld      t6, BeaconBlock_slot(s7)
    beq     t0, t6, 40f                     # gloas: is_current_slot
    li      t5, 0                           # is_timely; gloas: both bits
40: sd      t5, (L + 280)(sp)
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH    # update_proposer_boost_root: the dependent slot of the current epoch
    li      t1, MIN_SEED_LOOKAHEAD
    sub     t1, t0, t1
    bgeu    t0, t1, 401f                    # saturating_sub(epoch, MIN_SEED_LOOKAHEAD)
    li      t1, 0
401: slli   t0, t1, LOG2_SLOTS_PER_EPOCH
    beqz    t0, 402f
    addi    t0, t0, -1
402: mv     s10, t0
    mv      a0, s1                          # head_dependent_root
    ld      a1, (L + 48)(sp)
    mv      a2, s10
    ANCESTOR_AT (L + ON_BLOCK_LOCALS)
    bnez    a0, 6f
    sd      a1, (L + 288)(sp)
    ld      t1, (Store_blocks + 8)(s1)      # block_dependent_root: the new node, or an ancestor of its parent
    ld      t0, BeaconBlock_slot(s7)
    bgeu    s10, t0, 41f
    mv      a0, s1
    mv      a1, s9
    mv      a2, s10
    ANCESTOR_AT (L + ON_BLOCK_LOCALS)
    bnez    a0, 6f
    mv      t1, a1
41: ld      t0, (L + 288)(sp)
    xor     t0, t0, t1
    seqz    t0, t0                          # is_same_dependent_root
    ld      t1, (L + 280)(sp)               # block_timeliness[root][ATTESTATION_TIMELINESS_INDEX]
    srli    t1, t1, ATTESTATION_TIMELINESS_INDEX
    and     t0, t0, t1
    ld      t1, Store_proposer_boost_root(s1)       # is_first_block
    ld      t2, (Store_proposer_boost_root + 8)(s1)
    ld      t3, (Store_proposer_boost_root + 16)(s1)
    ld      t4, (Store_proposer_boost_root + 24)(s1)
    or      t1, t1, t2
    or      t3, t3, t4
    or      t1, t1, t3
    beqz    t1, 43f
    li      t0, 0
43: sd      t0, (L + 288)(sp)
    ld      t0, (Store_blocks + 8)(s1)      # every check holds: the writes, in spec order
    addi    t1, t0, 1
    sd      t1, (Store_blocks + 8)(s1)
    NODE    s10, s1, t0                     # store.blocks[block_root] = block
    addi    t0, sp, L
    COPY32  s10, t0
    addi    t0, s10, BlockNode_parent_root
    addi    t1, s7, BeaconBlock_parent_root
    COPY32  t0, t1
    ld      t0, BeaconBlock_slot(s7)
    sd      t0, BlockNode_slot(s10)
    ld      t0, BeaconBlock_proposer_index(s7)
    sd      t0, BlockNode_proposer_index(s10)
    sd      s9, BlockNode_parent(s10)
    addi    t0, s10, BlockNode_justified_checkpoint    # block_states[block_root].current_justified_checkpoint
    ADDQ    t1, s3, BeaconState_current_justified_checkpoint
    COPY40  t0, t1
    LDQ     t0, s3, BeaconState_finalized_checkpoint + Checkpoint_epoch    # and its finalized_checkpoint
    sd      t0, BlockNode_finalized_epoch(s10)
    addi    t0, s10, BlockNode_finalized_root
    ADDQ    t1, s3, BeaconState_finalized_checkpoint + Checkpoint_root
    COPY32  t0, t1
    addi    t0, s10, BlockNode_unrealized_justified_checkpoint     # unrealized_justifications[block_root]
    addi    t1, sp, (L + 64)
    COPY40  t0, t1
    ld      t0, (L + 280)(sp)               # block_timeliness[block_root]
    sd      t0, BlockNode_timely(s10)
    addi    a0, s10, BlockNode_gas_limit    # gas_limit 0, payload_timeliness_vote, payload_data_availability_vote: [None] * PTC_SIZE
    li      a1, (8 + PTC_SIZE / 2)
    ZERO_SPAN a0, a1, (88 + ON_BLOCK_LOCALS)
.if FORK >= FORK_GLOAS
    PART    t0, t1, s7, BeaconBlock_body    # the hashes of its bid: of the payload it commits to, and its parent's
    PART    t2, t1, t0, BeaconBlockBody_signed_execution_payload_bid
    PART    t0, t1, t2, SignedExecutionPayloadBid_message
    ADDQ    t1, t0, ExecutionPayloadBid_block_hash
    addi    t2, s10, BlockNode_block_hash
    COPY32  t2, t1
    ADDQ    t1, t0, ExecutionPayloadBid_parent_block_hash
    addi    t2, s10, BlockNode_parent_block_hash
    COPY32  t2, t1
    LDQ     t1, t0, ExecutionPayloadBid_gas_limit
    sd      t1, BlockNode_gas_limit(s10)
    ld      t0, (L + 304)(sp)               # get_parent_payload_status
    sd      t0, BlockNode_parent_payload(s10)
    mv      t1, s9                          # the node whose payload its payload builds on
    li      t2, PAYLOAD_STATUS_FULL
    beq     t0, t2, 45f
    NODE    t1, s1, s9
    ld      t1, BlockNode_payload_parent(t1)
45: sd      t1, BlockNode_payload_parent(s10)
    sd      zero, BlockNode_payload_verified(s10)   # not in store.payloads: its envelope comes apart
    li      t0, PAYLOAD_STATUS_NOT_VALIDATED
.else
.if FORK >= FORK_BELLATRIX
    PART    t0, t1, s7, BeaconBlock_body    # the payload's hash and parent hash
    PART    t2, t1, t0, BeaconBlockBody_execution_payload
    addi    t0, t2, ExecutionPayload_block_hash
    addi    t1, s10, BlockNode_block_hash
    COPY32  t1, t0
    addi    t0, t2, ExecutionPayload_parent_hash
    addi    t1, s10, BlockNode_parent_block_hash
    COPY32  t1, t0
.else
    .irp k, 0, 8, 16, 24
    sd      zero, (BlockNode_block_hash + \k)(s10)    # no payload before bellatrix: zero hashes
    sd      zero, (BlockNode_parent_block_hash + \k)(s10)
    .endr
.endif
    li      t0, PAYLOAD_STATUS_FULL
    sd      t0, BlockNode_parent_payload(s10)
    sd      s9, BlockNode_payload_parent(s10)
    li      t0, 1
    sd      t0, BlockNode_payload_verified(s10)
    ld      t0, BlockOptions_payload_status(s4)     # the payload's status
.endif
    sd      t0, BlockNode_payload_status(s10)
    bnez    t0, 44f                         # VALID: so are its NOT_VALIDATED ancestors
    mv      t1, s9
    li      t3, PAYLOAD_STATUS_NOT_VALIDATED
43: li      t0, -1
    beq     t1, t0, 44f
    NODE    t2, s1, t1
    ld      t0, BlockNode_payload_status(t2)
    bne     t0, t3, 44f
    sd      zero, BlockNode_payload_status(t2)
    ld      t1, BlockNode_parent(t2)
    j       43b
44:
.if FORK >= FORK_GLOAS
    mv      a0, s1                          # notify_ptc_messages(store, state, block.body.payload_attestations)
    mv      a1, s3
    PART    a2, t0, s7, BeaconBlock_body
    li      a3, 1
    call    lantern_notify_ptc_messages
.endif
    ld      t0, (L + 288)(sp)               # proposer_boost_root = block_root
    beqz    t0, 42f
    addi    t0, s1, Store_proposer_boost_root
    addi    t1, sp, L
    COPY32  t0, t1
.if FORK >= FORK_GLOAS
    PART    t0, t1, s1, Store_validators    # STORE_BOOST_COMMITTEE: the members of the committees of its parent's slot
46: beqz    t1, 47f
    ld      t2, StoreValidator_flags(t0)
    andi    t2, t2, ~STORE_BOOST_COMMITTEE
    sd      t2, StoreValidator_flags(t0)
    addi    t0, t0, StoreValidator__mem
    addi    t1, t1, -1
    j       46b
47: ld      t3, (L + 320)(sp)
    beqz    t3, 42f
    PART    t4, t0, s1, Store_validators
    ld      t1, LIST_COUNT(t3)
    addi    t3, t3, LIST_FIXED
48: beqz    t1, 42f
    ld      t2, 0(t3)
    addi    t3, t3, 8
    slli    t2, t2, 5
    add     t2, t4, t2
    ld      t5, StoreValidator_flags(t2)
    ori     t5, t5, STORE_BOOST_COMMITTEE
    sd      t5, StoreValidator_flags(t2)
    addi    t1, t1, -1
    j       48b
.endif
42: mv      a0, s1                          # lantern_update_checkpoints(store, state.current_justified, state.finalized)
    ADDQ    a1, s3, BeaconState_current_justified_checkpoint
    ADDQ    a2, s3, BeaconState_finalized_checkpoint
    call    lantern_update_checkpoints
    mv      a0, s1                          # compute_pulled_up_tip
    addi    a1, sp, (L + 64)
    addi    a2, sp, (L + 104)
    call    lantern_update_unrealized_checkpoints
    ld      t0, BeaconBlock_slot(s7)
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    ld      t1, (L + 56)(sp)
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH
    bgeu    t0, t1, 8f                      # a block from a prior epoch: the realized values
    mv      a0, s1
    addi    a1, sp, (L + 64)
    addi    a2, sp, (L + 104)
    call    lantern_update_checkpoints
8:  li      a0, LANTERN_OK
7:  LEAVE (ON_BLOCK_LOCALS + 64)
6:  sd      a0, 0(s6)
    li      a0, LANTERN_OK
    LEAVE (ON_BLOCK_LOCALS + 64)
5:  li      a0, LANTERN_INVALID_OVERFLOW
    j       6b
4:  li      a0, LANTERN_NEED_JUSTIFIED_STATE
    LEAVE (ON_BLOCK_LOCALS + 64)
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE (ON_BLOCK_LOCALS + 64)
SPEC_END on_block

.if FORK >= FORK_GLOAS
/* ---------------------------------------------------------------- Gloas: payloads and the PTC */

/*
 * The members of the committees of slot a2 in state a1, for is_head_weak of should_apply_proposer_boost
 * (STORE_BOOST_COMMITTEE): a0 = status, a1 = an IndexList of them, the last list of scratch a3, which is
 * S(4) for the state's validators; store a0 gives the CommitteeCache. s1 store, s2 state, s3 scratch,
 * s4 scratch size, s5 the members, s6 a committee. Locals: L slot, L+8 epoch, L+16 count, L+24 index.
 */
LOCAL_FUNCTION lantern_boost_committee
    ENTER 32
    mv      s1, a0
    mv      s2, a1
    sd      a2, L(sp)
    srli    t0, a2, LOG2_SLOTS_PER_EPOCH    # epoch = compute_epoch_at_slot(head_block.slot)
    sd      t0, (L + 8)(sp)
    mv      s3, a3
    ld      s4, 0(s3)
    LDQ     t0, s2, BeaconState_validators + 8
    SCRATCH_LIST s5, s3, s4, 0, t0          # the members: committees of one slot are disjoint, so at most n
    li      t1, LIST_FIXED
    sd      t1, LIST_OFFSET(s5)
    sd      zero, LIST_COUNT(s5)
    SCRATCH_LIST s6, s3, s4, 1, t0
    SCRATCH_GIVE s3, s4, 2, t0
    mv      a0, s2                          # get_committee_count_per_slot(head_state, epoch)
    addi    a1, sp, (L + 8)
    ld      a2, (Store_config + CONFIG_COMMITTEE_CACHE)(s1)
    mv      a3, s3
    addi    a4, sp, (L + 16)
    call    lantern_get_committee_count_per_slot
    bnez    a0, 7f
    sd      zero, (L + 24)(sp)
1:  ld      t0, (L + 24)(sp)
    ld      t1, (L + 16)(sp)
    bgeu    t0, t1, 3f
    LDQ     t0, s2, BeaconState_validators + 8
    SCRATCH_GIVE s3, s4, 2, t0
    slli    t1, t0, 3
    addi    t1, t1, LIST_FIXED
    sd      t1, 0(s6)
    mv      a0, s2                          # get_beacon_committee(head_state, head_block.slot, index)
    addi    a1, sp, L
    addi    a2, sp, (L + 24)
    ld      a3, (Store_config + CONFIG_COMMITTEE_CACHE)(s1)
    mv      a4, s3
    mv      a5, s6
    call    lantern_get_beacon_committee
    bnez    a0, 7f
    ld      t1, LIST_COUNT(s6)
    addi    t0, s6, LIST_FIXED
    ld      t2, LIST_COUNT(s5)
    addi    t3, s5, LIST_FIXED
    slli    t4, t2, 3
    add     t3, t3, t4
    add     t2, t2, t1
    sd      t2, LIST_COUNT(s5)
2:  beqz    t1, 21f
    ld      t4, 0(t0)
    addi    t0, t0, 8
    sd      t4, 0(t3)
    addi    t3, t3, 8
    addi    t1, t1, -1
    j       2b
21: ld      t0, (L + 24)(sp)
    addi    t0, t0, 1
    sd      t0, (L + 24)(sp)
    j       1b
3:  mv      a1, s5
    li      a0, LANTERN_OK
7:  LEAVE 32
END_FUNCTION lantern_boost_committee

/*
 * notify_ptc_messages(store a0, state a1, body a2): with a3 0, the checks of its on_payload_attestation_message
 * calls, as a status (LANTERN_OK, or the spec failure of the first that fails); with a3 1, their votes.
 * s1 store, s2 state, s3 payload attestation, s4 left, s5 write, s6 PTC, s7 the node, s8 k.
 */
LOCAL_FUNCTION lantern_notify_ptc_messages
    ENTER 128
    mv      s1, a0
    mv      s2, a1
    mv      s5, a3
    PART    s3, s4, a2, BeaconBlockBody_payload_attestations
    LDQ     t0, s2, BeaconState_slot        # state.slot == 0: return
    beqz    t0, 6f
1:  beqz    s4, 6f
    mv      a0, s2                          # get_indexed_payload_attestation: ptc = get_ptc(state, data.slot)
    ld      a1, (PayloadAttestation_data + PayloadAttestationData_slot)(s3)
    addi    a2, s1, Store_config
    PTC_ADDRESS 64
    bnez    a0, 7f
    mv      s6, a1
    addi    t0, s3, PayloadAttestation_aggregation_bits     # an attesting index: on_payload_attestation_message
    li      t1, 0
    li      t2, 0
    li      t4, (PTC_SIZE / 8)
11: add     t3, t0, t1
    lbu     t3, 0(t3)
    or      t2, t2, t3
    addi    t1, t1, 1
    bltu    t1, t4, 11b
    beqz    t2, 5f
    mv      a0, s1                          # assert data.beacon_block_root in store.block_states
    addi    a1, s3, (PayloadAttestation_data + PayloadAttestationData_beacon_block_root)
    FIND_STORE_NODE (L + 0)
    li      t0, -1
    beq     a0, t0, 8f
    NODE    s7, s1, a0
    ld      t0, BlockNode_slot(s7)          # data.slot != state.slot: return early
    ld      t1, (PayloadAttestation_data + PayloadAttestationData_slot)(s3)
    bne     t0, t1, 5f
    beqz    s5, 5f                          # each index is in the PTC: it has a position
    li      s8, 0
2:  srli    t0, s8, 3
    add     t0, s3, t0
    lbu     t0, PayloadAttestation_aggregation_bits(t0)
    andi    t1, s8, 7
    srl     t0, t0, t1
    andi    t0, t0, 1
    beqz    t0, 3f
    mv      a0, s7                          # each position of validator ptc[k] takes the vote
    mv      a1, s6
    slli    t0, s8, 3
    add     t0, s6, t0
    ld      a2, 0(t0)
    lbu     a3, (PayloadAttestation_data + PayloadAttestationData_payload_present)(s3)
    lbu     a4, (PayloadAttestation_data + PayloadAttestationData_blob_data_available)(s3)
    li      a5, 1
    sd      a2, (L + 16)(sp)
    sd      a3, (L + 24)(sp)
    sd      a4, (L + 32)(sp)
    sd      a5, (L + 40)(sp)
    addi    a2, sp, (L + 16)
    addi    a3, sp, (L + 48)
    call    lantern_ptc_vote
3:  addi    s8, s8, 1
    li      t0, PTC_SIZE
    bltu    s8, t0, 2b
5:  li      t0, PayloadAttestation__mem
    add     s3, s3, t0
    addi    s4, s4, -1
    j       1b
6:  li      a0, LANTERN_OK
7:  LEAVE 128
8:  li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE 128
END_FUNCTION lantern_notify_ptc_messages

/* The bytes of the IndexedPayloadAttestation of one index that on_payload_attestation_message keeps in scratch. */
.set PAM_OWN, (IndexedPayloadAttestation__fixed + 8 + 7) / 8 * 8
/* Its scratch: that and is_valid_indexed_payload_attestation's for one index. */
.set PAM_SCRATCH, LANTERN_SCRATCH_FIXED + PAM_OWN + (24 + 48 + 7) / 8 * 8

/*
 * s1 store, s2 message, s3 is_from_block, s4 state, s5 scratch, s6 result, s7 the node, s8 PTC,
 * s9 the IndexedPayloadAttestation, s10 scratch size. Locals: L valid.
 */
SPEC_FUNCTION on_payload_attestation_message
    ENTER 144
    mv      s1, a0
    mv      s2, a1
    ld      s3, 0(a2)
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    sd      zero, 0(s6)
    ld      s10, 0(s5)
    li      t0, PAM_SCRATCH
    bltu    s10, t0, 9f
    mv      a0, s1                          # assert data.beacon_block_root in store.block_states
    addi    a1, s2, (PayloadAttestationMessage_data + PayloadAttestationData_beacon_block_root)
    FIND_STORE_NODE (L + 16)
    li      t0, -1
    li      t1, LANTERN_INVALID_UNKNOWN_BLOCK
    beq     a0, t0, 6f
    NODE    s7, s1, a0
    ld      t0, BlockNode_slot(s7)          # data.slot != state.slot: return early
    ld      a1, (PayloadAttestationMessage_data + PayloadAttestationData_slot)(s2)
    bne     t0, a1, 8f
    mv      a0, s4                          # ptc = get_ptc(state, data.slot)
    addi    a2, s1, Store_config
    PTC_ADDRESS 80
    mv      t1, a0
    bnez    a0, 6f
    mv      s8, a1
    mv      a0, s7                          # assert len(ptc_indices) > 0
    mv      a1, s8
    ld      a2, PayloadAttestationMessage_validator_index(s2)
    li      a3, 0
    li      a4, 0
    li      a5, 0
    sd      a2, (L + 16)(sp)
    sd      a3, (L + 24)(sp)
    sd      a4, (L + 32)(sp)
    sd      a5, (L + 40)(sp)
    addi    a2, sp, (L + 16)
    addi    a3, sp, (L + 48)
    call    lantern_ptc_vote
    li      t1, LANTERN_INVALID_PAYLOAD_ATTESTATION
    ld      t0, (L + 48)(sp)
    beqz    t0, 6f
    bnez    s3, 5f
    STORE_SLOT t0, s1, 10f                  # not from a block: assert data.slot == get_current_slot(store)
    ld      t2, (PayloadAttestationMessage_data + PayloadAttestationData_slot)(s2)
    bne     t0, t2, 6f
    li      t0, PAM_OWN                     # the IndexedPayloadAttestation of the one index, at the end of scratch
    sub     t2, s10, t0
    add     s9, s5, t2
    sd      t0, 0(s9)
    li      t3, IndexedPayloadAttestation__fixed
    sd      t3, IndexedPayloadAttestation_attesting_indices(s9)
    li      t4, 1
    sd      t4, (IndexedPayloadAttestation_attesting_indices + 8)(s9)
    ld      t4, PayloadAttestationMessage_validator_index(s2)
    add     t3, s9, t3
    sd      t4, 0(t3)
    addi    a0, s9, IndexedPayloadAttestation_data
    addi    a1, s2, PayloadAttestationMessage_data
    li      a2, PayloadAttestationData__mem
    call    lantern_copy
    addi    a0, s9, IndexedPayloadAttestation_signature
    addi    a1, s2, PayloadAttestationMessage_signature
    li      a2, 96
    call    lantern_copy
    li      t0, PAM_OWN                     # assert is_valid_indexed_payload_attestation(state, ...)
    sub     t0, s10, t0
    sd      t0, 0(s5)
    mv      a0, s4
    mv      a1, s9
    ld      a2, (Store_config + CONFIG_PUBKEY_CACHE)(s1)
    mv      a3, s5
    addi    a4, sp, L
    call    lantern_is_valid_indexed_payload_attestation
    CHECK_STATUS s6, 7f, 8f
    ld      t0, L(sp)
    li      t1, LANTERN_INVALID_PAYLOAD_ATTESTATION
    beqz    t0, 6f
5:  mv      a0, s7                          # each position takes payload_present and blob_data_available
    mv      a1, s8
    ld      a2, PayloadAttestationMessage_validator_index(s2)
    lbu     a3, (PayloadAttestationMessage_data + PayloadAttestationData_payload_present)(s2)
    lbu     a4, (PayloadAttestationMessage_data + PayloadAttestationData_blob_data_available)(s2)
    li      a5, 1
    sd      a2, (L + 16)(sp)
    sd      a3, (L + 24)(sp)
    sd      a4, (L + 32)(sp)
    sd      a5, (L + 40)(sp)
    addi    a2, sp, (L + 16)
    addi    a3, sp, (L + 48)
    call    lantern_ptc_vote
8:  li      a0, LANTERN_OK
7:  LEAVE 144
6:  sd      t1, 0(s6)
    li      a0, LANTERN_OK
    LEAVE 144
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 144
10: li      t1, LANTERN_INVALID_OVERFLOW
    j       6b
SPEC_END on_payload_attestation_message

/* dst = the larger of the Withdrawal counts of payload p and state st. Uses a6, a7. */
.macro ENV_WCOUNT dst, p, st
    LDQ     \dst, \p, ExecutionPayload_withdrawals + 8
    LDQ     a6, \st, BeaconState_payload_expected_withdrawals + 8
    bgeu    \dst, a6, 98f
    mv      \dst, a6
98:
.endm

/*
 * Local out = hash_tree_root of the Withdrawals of part ref of value; at the end of scratch s5 of size s10,
 * as a standalone value, its address at local L+160. A failure goes to 7f.
 */
.macro ENV_WROOT value, ref, out
    PART    a1, t1, \value, \ref
    li      t0, Withdrawal__mem
    mul     a2, t1, t0
    addi    t2, a2, LIST_FIXED
    sub     t3, s10, t2
    sd      t3, 0(s5)
    add     a0, s5, t3
    sd      a0, (L + 160)(sp)
    sd      t2, LIST_SIZE(a0)
    li      t0, LIST_FIXED
    sd      t0, LIST_OFFSET(a0)
    sd      t1, LIST_COUNT(a0)
    addi    a0, a0, LIST_FIXED
    call    lantern_copy
    ADDRESS a0, lantern_type_Withdrawals
    ld      a1, (L + 160)(sp)
    mv      a2, s5
    addi    a3, sp, (\out)
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
.endm

/*
 * s1 state, s2 signed envelope, s3 options, s4 config, s5 scratch, s6 result, s7 envelope,
 * s8 payload, s9 the bid, s10 scratch size. Locals: L valid, L+8 header (BeaconBlockHeader__mem), L+120 a root,
 * L+152 time, L+160 a withdrawal list.
 */
SPEC_FUNCTION verify_execution_payload_envelope
    ENTER 176
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    sd      zero, 0(s6)
    ld      s10, 0(s5)
    PART    s7, t0, s2, SignedExecutionPayloadEnvelope_message
    PART    s8, t0, s7, ExecutionPayloadEnvelope_payload
    PART    s9, t0, s1, BeaconState_latest_execution_payload_bid
    ENV_WCOUNT t0, s8, s1                   # scratch: the larger withdrawal list at its end, before any check
    li      t1, Withdrawal__mem
    mulhu   t2, t0, t1
    bnez    t2, 9f
    mul     t0, t0, t1
    li      t1, LANTERN_SCRATCH_FIXED + LIST_FIXED
    add     t2, t0, t1
    bltu    t2, t0, 9f
    bltu    s10, t2, 9f
    mv      a0, s1                          # assert verify_execution_payload_envelope_signature(state, signed_envelope)
    mv      a1, s2
    mv      a2, s4
    mv      a3, s5
    addi    a4, sp, L
    call    lantern_verify_execution_payload_envelope_signature
    CHECK_STATUS s6, 7f, 8f
    ld      t0, L(sp)
    beqz    t0, 5f
    addi    a0, sp, (L + 8)                 # header = state.latest_block_header.copy()
    ADDQ    a1, s1, BeaconState_latest_block_header
    li      a2, BeaconBlockHeader__mem
    call    lantern_copy
    sd      s10, 0(s5)                      # header.state_root = hash_tree_root(state)
    mv      a0, s1
    LDQ     a1, s4, CONFIG_STATE_CACHE
    mv      a2, s5
    addi    a3, sp, (L + 8 + BeaconBlockHeader_state_root)
    call    lantern_state_root
    bnez    a0, 7f
    sd      s10, 0(s5)                      # assert envelope.beacon_block_root == hash_tree_root(header)
    ADDRESS a0, lantern_type_BeaconBlockHeader
    addi    a1, sp, (L + 8)
    mv      a2, s5
    addi    a3, sp, (L + 120)
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
    addi    t5, s7, ExecutionPayloadEnvelope_beacon_block_root
    addi    t6, sp, (L + 120)
    NE32    t5, t6, 5f
    addi    t5, s7, ExecutionPayloadEnvelope_parent_beacon_block_root  # == latest_block_header.parent_root
    addi    t6, sp, (L + 8 + BeaconBlockHeader_parent_root)
    NE32    t5, t6, 5f
    ld      t0, ExecutionPayloadEnvelope_builder_index(s7)     # consistency with the committed bid
    ld      t1, ExecutionPayloadBid_builder_index(s9)
    bne     t0, t1, 5f
    ADDQ    t5, s8, ExecutionPayload_prev_randao
    ADDQ    t6, s9, ExecutionPayloadBid_prev_randao
    NE32    t5, t6, 5f
    LDQ     t0, s8, ExecutionPayload_gas_limit
    LDQ     t1, s9, ExecutionPayloadBid_gas_limit
    bne     t0, t1, 5f
    ADDQ    t5, s8, ExecutionPayload_block_hash
    ADDQ    t6, s9, ExecutionPayloadBid_block_hash
    NE32    t5, t6, 5f
    sd      s10, 0(s5)                      # hash_tree_root(envelope.execution_requests) == bid.execution_requests_root
    ADDRESS a0, lantern_type_ExecutionRequests
    PART    a1, t0, s7, ExecutionPayloadEnvelope_execution_requests
    mv      a2, s5
    addi    a3, sp, (L + 120)
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
    ADDQ    t5, s9, ExecutionPayloadBid_execution_requests_root
    addi    t6, sp, (L + 120)
    NE32    t5, t6, 5f
    LDQ     t0, s8, ExecutionPayload_slot_number   # payload.slot_number == state.slot
    LDQ     t1, s1, BeaconState_slot
    bne     t0, t1, 5f
    ADDQ    t5, s8, ExecutionPayload_parent_hash   # payload.parent_hash == state.latest_block_hash
    ADDQ    t6, s1, BeaconState_latest_block_hash
    NE32    t5, t6, 5f
    ADDQ    a0, s1, BeaconState_genesis_time    # payload.timestamp == compute_time_at_slot(state.genesis_time, state.slot)
    ADDQ    a1, s1, BeaconState_slot
    mv      a2, s4
    addi    a3, sp, (L + 152)
    call    lantern_compute_time_at_slot
    bnez    a0, 6f
    LDQ     t0, s8, ExecutionPayload_timestamp
    ld      t1, (L + 152)(sp)
    bne     t0, t1, 5f
    ENV_WROOT s8, ExecutionPayload_withdrawals, L + 120     # hash_tree_root(payload.withdrawals)
    ENV_WROOT s1, BeaconState_payload_expected_withdrawals, L + 8   # == hash_tree_root(state.payload_expected_withdrawals)
    addi    t5, sp, (L + 8)
    addi    t6, sp, (L + 120)
    NE32    t5, t6, 5f
    ld      t0, BlockOptions_payload_status(s3)     # assert execution_engine.verify_and_notify_new_payload(...)
    li      t1, PAYLOAD_STATUS_INVALIDATED
    li      a0, LANTERN_INVALID_PAYLOAD
    beq     t0, t1, 6f
8:  li      a0, LANTERN_OK
7:  LEAVE 176
5:  li      a0, LANTERN_INVALID_ENVELOPE
6:  sd      a0, 0(s6)
    li      a0, LANTERN_OK
    LEAVE 176
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 176
SPEC_END verify_execution_payload_envelope

/* s1 store, s2 signed envelope, s3 state, s4 options, s5 scratch, s6 result, s7 the node. */
SPEC_FUNCTION on_execution_payload_envelope
    ENTER (0 + 64)
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    sd      zero, 0(s6)
    PART    t0, t1, s2, SignedExecutionPayloadEnvelope_message
    mv      a0, s1                          # assert envelope.beacon_block_root in store.block_states
    addi    a1, t0, ExecutionPayloadEnvelope_beacon_block_root
    FIND_STORE_NODE (L + 0)
    li      t0, -1
    li      t1, LANTERN_INVALID_UNKNOWN_BLOCK
    beq     a0, t0, 6f
    NODE    s7, s1, a0
    ld      t2, BlockNode_payload_parent(s7)    # the payload it builds on is not INVALIDATED (optimistic sync)
    beq     t2, t0, 1f
    NODE    t3, s1, t2
    ld      t3, BlockNode_payload_status(t3)
    li      t4, PAYLOAD_STATUS_INVALIDATED
    li      t1, LANTERN_INVALID_PARENT_PAYLOAD
    beq     t3, t4, 6f
1:  ld      t2, BlockOptions_data_available(s4)     # assert is_data_available(envelope.beacon_block_root)
    li      t1, LANTERN_INVALID_DATA_UNAVAILABLE
    beqz    t2, 6f
    mv      a0, s3                          # verify_execution_payload_envelope(state, signed_envelope, EXECUTION_ENGINE)
    mv      a1, s2
    mv      a2, s4
    addi    a3, s1, Store_config
    mv      a4, s5
    mv      a5, s6
    call    lantern_verify_execution_payload_envelope
    bnez    a0, 7f
    ld      t0, 0(s6)
    bnez    t0, 8f
    li      t0, 1                           # store.payloads[envelope.beacon_block_root] = envelope
    sd      t0, BlockNode_payload_verified(s7)
    ld      t0, BlockNode_payload_status(s7)
    li      t1, PAYLOAD_STATUS_NOT_VALIDATED
    bne     t0, t1, 8f
    ld      t0, BlockOptions_payload_status(s4)     # the execution engine's answer
    sd      t0, BlockNode_payload_status(s7)
    bnez    t0, 8f                          # VALID: so are the NOT_VALIDATED payloads it builds on
    ld      t2, BlockNode_payload_parent(s7)
2:  li      t0, -1
    beq     t2, t0, 8f
    NODE    t3, s1, t2
    ld      t4, BlockNode_payload_status(t3)
    bne     t4, t1, 8f
    sd      zero, BlockNode_payload_status(t3)
    ld      t2, BlockNode_payload_parent(t3)
    j       2b
8:  li      a0, LANTERN_OK
7:  LEAVE (0 + 64)
6:  sd      t1, 0(s6)
    li      a0, LANTERN_OK
    LEAVE (0 + 64)
SPEC_END on_execution_payload_envelope
.endif

/* ---------------------------------------------------------------- Data availability */

.if FORK == FORK_DENEB || FORK == FORK_ELECTRA
/*
 * (blob_kzg_commitments, blobs, proofs, settings, scratch, out): verify_blob_kzg_proof_batch of the blobs
 * and proofs that retrieve_blobs_and_proofs gave. Locals: sp+0 out.
 */
SPEC_FUNCTION is_data_available
    FRAME 16
    sd      a5, 0(sp)
    mv      t0, a0                          # asm-crypto: settings, blobs, commitments, proofs, scratch, valid
    mv      a0, a3
    mv      t1, a2
    mv      a2, t0
    mv      a3, t1
    CALL_GLOBAL crypto_kzg_verify_blob_kzg_proof_batch
    li      t0, CRYPTO_BUFFER_TOO_SMALL
    beq     a0, t0, 9f
    beqz    a0, 8f
    ld      t1, 0(sp)                       # a KZG input that fails its checks: the spec's exception, not available
    sd      zero, 0(t1)
8:  li      a0, LANTERN_OK
    UNFRAME 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    UNFRAME 16
SPEC_END is_data_available
.endif

.if FORK >= FORK_GLOAS
/* Gloas (sidecar a0, bid a1, out a2): the bid's blob_kzg_commitments are the commitments. */
SPEC_LEAF verify_data_column_sidecar
    sd      zero, 0(a2)
    ld      t0, DataColumnSidecar_index(a0) # sidecar.index < NUMBER_OF_COLUMNS
    li      t1, NUMBER_OF_COLUMNS
    bgeu    t0, t1, 8f
    LDQ     t0, a0, DataColumnSidecar_column + 8
    beqz    t0, 8f                          # a sidecar for zero blobs is invalid
    LDQ     t1, a1, ExecutionPayloadBid_blob_kzg_commitments + 8
    bne     t0, t1, 8f                      # as many cells as commitments
    LDQ     t1, a0, DataColumnSidecar_kzg_proofs + 8
    bne     t0, t1, 8f                      # as many cells as proofs
    li      t0, 1
    sd      t0, 0(a2)
8:  li      a0, LANTERN_OK
    ret
SPEC_END verify_data_column_sidecar
.endif

.if FORK >= FORK_FULU
.if FORK == FORK_FULU

/* s1 sidecar, s2 config, s3 out. Locals: L epoch, L+8 blob parameters (16). */
SPEC_FUNCTION verify_data_column_sidecar
    ENTER 32
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    sd      zero, 0(s3)
    ld      t0, DataColumnSidecar_index(s1) # sidecar.index < NUMBER_OF_COLUMNS
    li      t1, NUMBER_OF_COLUMNS
    bgeu    t0, t1, 8f
    LDQ     t0, s1, DataColumnSidecar_kzg_commitments + 8
    beqz    t0, 8f                          # a sidecar for zero blobs is invalid
    LDQ     t1, s1, DataColumnSidecar_signed_block_header + SignedBeaconBlockHeader_message + BeaconBlockHeader_slot
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH
    sd      t1, L(sp)
    addi    a0, sp, L                       # get_blob_parameters(epoch).max_blobs_per_block
    mv      a1, s2
    addi    a2, sp, (L + 8)
    call    lantern_get_blob_parameters
    LDQ     t0, s1, DataColumnSidecar_kzg_commitments + 8
    ld      t1, (L + 16)(sp)
    bltu    t1, t0, 8f
    LDQ     t1, s1, DataColumnSidecar_column + 8
    bne     t1, t0, 8f
    LDQ     t1, s1, DataColumnSidecar_kzg_proofs + 8
    bne     t1, t0, 8f
    li      t0, 1
    sd      t0, 0(s3)
8:  li      a0, LANTERN_OK
    LEAVE 32
SPEC_END verify_data_column_sidecar
.endif

/* A list of s5 entries of stride bytes at the end of scratch s3, below s10: reg = its address. Uses t0, t1. */
.macro DA_LIST reg, stride
    li      t0, \stride
    mul     t0, s5, t0
    addi    t0, t0, LIST_FIXED
    sub     s10, s10, t0
    add     \reg, s3, s10
    sd      t0, LIST_SIZE(\reg)
    li      t1, LIST_FIXED
    sd      t1, LIST_OFFSET(\reg)
    sd      s5, LIST_COUNT(\reg)
.endm

/*
 * s1 sidecar, s2 settings, s3 scratch, s4 out, s5 n, s6 commitments, s7 cell indices,
 * s8 cells, s9 proofs, s10 scratch size left. Locals: L valid, L+8 gloas: the bid.
 * Fulu (sidecar, settings, scratch, out); gloas (sidecar, bid, settings, scratch, out).
 */
SPEC_FUNCTION verify_data_column_sidecar_kzg_proofs
    ENTER 16
    mv      s1, a0
.if FORK >= FORK_GLOAS
    sd      a1, (L + 8)(sp)
    mv      s2, a2
    mv      s3, a3
    mv      s4, a4
    sd      zero, 0(s4)
    LDQ     s5, a1, ExecutionPayloadBid_blob_kzg_commitments + 8
.else
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    sd      zero, 0(s4)
    LDQ     s5, s1, DataColumnSidecar_kzg_commitments + 8
.endif
    li      t0, DA_SCRATCH_PER_BLOB
    mulhu   t1, s5, t0
    bnez    t1, 9f
    mul     t0, s5, t0
    li      t1, DA_SCRATCH_FIXED
    add     t1, t0, t1
    bltu    t1, t0, 9f
    ld      s10, 0(s3)
    bltu    s10, t1, 9f
    DA_LIST s6, 48                          # commitments_bytes = sidecar.kzg_commitments; gloas: the bid's
    DA_LIST s7, 8                           # cell_indices = [sidecar.index] * len(sidecar.column)
    DA_LIST s8, CRYPTO_KZG_CELL_SIZE        # cells = sidecar.column
    DA_LIST s9, 48                          # proofs_bytes = sidecar.kzg_proofs
    addi    a0, s6, LIST_FIXED
.if FORK >= FORK_GLOAS
    ld      t2, (L + 8)(sp)
    PART    a1, a2, t2, ExecutionPayloadBid_blob_kzg_commitments
.else
    PART    a1, a2, s1, DataColumnSidecar_kzg_commitments
.endif
    li      t0, 48
    mul     a2, a2, t0
    call    lantern_copy
    ld      t0, DataColumnSidecar_index(s1)
    addi    t1, s7, LIST_FIXED
    mv      t2, s5
1:  beqz    t2, 2f
    sd      t0, 0(t1)
    addi    t1, t1, 8
    addi    t2, t2, -1
    j       1b
2:  addi    a0, s8, LIST_FIXED
    PART    a1, a2, s1, DataColumnSidecar_column
    slli    a2, a2, 11
    call    lantern_copy
    addi    a0, s9, LIST_FIXED
    PART    a1, a2, s1, DataColumnSidecar_kzg_proofs
    li      t0, 48
    mul     a2, a2, t0
    call    lantern_copy
    sd      s10, 0(s3)                      # asm-crypto's scratch: the front
    mv      a0, s2
    mv      a1, s6
    mv      a2, s7
    mv      a3, s8
    mv      a4, s9
    mv      a5, s3
    addi    a6, sp, L
    CALL_GLOBAL crypto_kzg_verify_cell_kzg_proof_batch
    li      t0, CRYPTO_BUFFER_TOO_SMALL
    beq     a0, t0, 9f
    bnez    a0, 8f                          # an input that does not decode: the spec raises
    ld      t0, L(sp)
    sd      t0, 0(s4)
8:  li      a0, LANTERN_OK
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END verify_data_column_sidecar_kzg_proofs
.endif

.if FORK == FORK_FULU

/*
 * s1 sidecar, s2 settings, s3 config, s4 scratch, s5 out, s6 sidecars left, s7 scratch size,
 * s8 beacon_block_root. Locals: L the header's root (32).
 */
SPEC_FUNCTION is_data_available
    ENTER 32
    mv      s8, a0
    PART    s1, s6, a1, 8                   # a standalone list: its PartRef at 8
    mv      s2, a2
    mv      s3, a3
    mv      s4, a4
    mv      s5, a5
    ld      s7, 0(s4)
    li      t0, 1                           # all([]) is True
    sd      t0, 0(s5)
1:  beqz    s6, 8f
    sd      s7, 0(s4)                       # hash_tree_root(column_sidecar.signed_block_header.message) == beacon_block_root
    ADDRESS a0, lantern_type_BeaconBlockHeader
    ADDQ    a1, s1, DataColumnSidecar_signed_block_header + SignedBeaconBlockHeader_message
    mv      a2, s4
    addi    a3, sp, L
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 9f
    addi    t0, sp, L
    NE32    t0, s8, 6f
    mv      a0, s1                          # and verify_data_column_sidecar(column_sidecar)
    mv      a1, s3
    mv      a2, s5
    call    lantern_verify_data_column_sidecar
    ld      t0, 0(s5)
    beqz    t0, 8f
    sd      s7, 0(s4)                       # and verify_data_column_sidecar_inclusion_proof(column_sidecar)
    mv      a0, s1
    mv      a1, s4
    mv      a2, s5
    call    lantern_verify_data_column_sidecar_inclusion_proof
    bnez    a0, 7f
    ld      t0, 0(s5)
    beqz    t0, 8f
    sd      s7, 0(s4)                       # and verify_data_column_sidecar_kzg_proofs(column_sidecar)
    mv      a0, s1
    mv      a1, s2
    mv      a2, s4
    mv      a3, s5
    call    lantern_verify_data_column_sidecar_kzg_proofs
    bnez    a0, 7f
    ld      t0, 0(s5)
    beqz    t0, 8f
    ld      t0, 0(s1)
    add     s1, s1, t0
    addi    s6, s6, -1
    j       1b
6:  sd      zero, 0(s5)
8:  li      a0, LANTERN_OK
7:  sd      s7, 0(s4)
    LEAVE 32
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    j       7b
SPEC_END is_data_available
.endif
