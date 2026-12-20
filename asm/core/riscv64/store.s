/*
 * The fork choice Store's own functions, RISC-V: they read no fork's layouts.
 * Requirements: docs/reference/fork-choice.md.
 */

LEAF lantern_store_size
    ld      t0, StoreRoom_validators(a0)
    srli    t1, t0, 59
    bnez    t1, 9f
    slli    t2, t0, 5
    ld      t0, StoreRoom_nodes(a0)
    li      t1, BlockNode__mem
    mulhu   t3, t0, t1
    bnez    t3, 9f
    mul     t0, t0, t1
    add     t3, t2, t0
    bltu    t3, t2, 9f
    # Two full-width immediates keep the last fetch inside this leaf.
    addi    t1, zero, (STORE_FIXED / 2)
    addi    t1, t1, (STORE_FIXED - STORE_FIXED / 2)
    add     t2, t3, t1
    bltu    t2, t3, 9f
    sd      t2, 0(a1)
    RETURN_OK
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_store_size

/* Check the new validator offset before subtracting it from the output
 * size. Dividing the remainder by the validator stride avoids overflow.
 * Preserve the caller's size word and skip unused block capacity. */
.if StoreValidator__mem != 32 || (BlockNode__mem % 8) != 0 || (STORE_FIXED % 8) != 0
.error "unexpected Store layout"
.endif
LEAF lantern_store_copy
    .option push
    .option norvc
    ld      a4, StoreRoom_nodes(a1)
    ld      a5, StoreRoom_validators(a1)
    ld      a7, (Store_blocks + 8)(a0)
    bltu    a4, a7, 9f
    ld      a7, (Store_validators + 8)(a0)
    bltu    a5, a7, 9f
    li      t0, BlockNode__mem
    mulhu   a7, a4, t0
    bnez    a7, 9f
    mul     a4, a4, t0
    addi    a6, a4, (STORE_FIXED / 2)
    addi    a6, a6, (STORE_FIXED - STORE_FIXED / 2)
    bltu    a6, a4, 9f
    ld      a3, 0(a2)
    bltu    a3, a6, 9f
    sub     a3, a3, a6
    srli    a3, a3, 5
    bltu    a3, a5, 9f

    addi    a1, a0, 8
    addi    a7, a2, 8
    addi    a3, zero, (STORE_FIXED / 2)
    addi    a3, a3, (STORE_FIXED - STORE_FIXED / 2 - 8)
    li      t5, 32
    bltu    a3, t5, 3f
2:  ld      t1, 0(a1)
    ld      t2, 8(a1)
    ld      t3, 16(a1)
    ld      t4, 24(a1)
    sd      t1, 0(a7)
    sd      t2, 8(a7)
    sd      t3, 16(a7)
    sd      t4, 24(a7)
    addi    a1, a1, 32
    addi    a7, a7, 32
    addi    a3, a3, -32
    bgeu    a3, t5, 2b
3:  beqz    a3, 5f
4:  ld      t1, 0(a1)
    sd      t1, 0(a7)
    addi    a1, a1, 8
    addi    a7, a7, 8
    addi    a3, a3, -8
    bnez    a3, 4b
5:
    addi    a4, zero, (STORE_FIXED / 2)
    addi    a4, a4, (STORE_FIXED - STORE_FIXED / 2)
    sd      a4, Store_blocks(a2)
    sd      a6, Store_validators(a2)
    sd      a5, (Store_validators + 8)(a2)

    ld      a1, Store_blocks(a0)
    add     a1, a0, a1
    ld      a4, (Store_blocks + 8)(a0)
    mul     a3, a4, t0
    bltu    a3, t5, 3f
2:  ld      t1, 0(a1)
    ld      t2, 8(a1)
    ld      t3, 16(a1)
    ld      t4, 24(a1)
    sd      t1, 0(a7)
    sd      t2, 8(a7)
    sd      t3, 16(a7)
    sd      t4, 24(a7)
    addi    a1, a1, 32
    addi    a7, a7, 32
    addi    a3, a3, -32
    bgeu    a3, t5, 2b
3:  beqz    a3, 5f
4:  ld      t1, 0(a1)
    sd      t1, 0(a7)
    addi    a1, a1, 8
    addi    a7, a7, 8
    addi    a3, a3, -8
    bnez    a3, 4b
5:
    ld      a1, Store_validators(a0)
    add     a1, a0, a1
    add     a7, a2, a6
    ld      a4, (Store_validators + 8)(a0)
    sub     a5, a5, a4
    slli    a3, a4, 5
    bltu    a3, t5, 3f
2:  ld      t1, 0(a1)
    ld      t2, 8(a1)
    ld      t3, 16(a1)
    ld      t4, 24(a1)
    sd      t1, 0(a7)
    sd      t2, 8(a7)
    sd      t3, 16(a7)
    sd      t4, 24(a7)
    addi    a1, a1, 32
    addi    a7, a7, 32
    addi    a3, a3, -32
    bgeu    a3, t5, 2b
3:
    beqz    a5, 8f
    li      a4, -1
1:  sd      zero, 0(a7)
    sd      a4, 8(a7)
    sd      zero, 16(a7)
    sd      zero, 24(a7)
    addi    a7, a7, StoreValidator__mem
    addi    a5, a5, -1
    bnez    a5, 1b
8:  RETURN_OK
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
END_FUNCTION lantern_store_copy

/*
 * Optimistic sync: a0 store, a1 node, a2 payload_status, a3 result. a4 node index, a5 payload_status,
 * t0 node count, t1 nodes, t2 BlockNode__mem, t3 the node.
 */
LEAF lantern_store_payload_status
    .option push
    .option norvc
    ld      a4, 0(a1)
    ld      a5, 0(a2)
    ld      t0, (Store_blocks + 8)(a0)
    bgeu    a4, t0, 8f
    ld      t1, Store_blocks(a0)
    add     t1, a0, t1
    li      t2, BlockNode__mem
    mul     t3, a4, t2
    add     t3, t1, t3
    ld      t4, BlockNode_payload_status(t3)
    li      t6, PAYLOAD_STATUS_NOT_VALIDATED    # only NOT_VALIDATED blocks change
    bne     t4, t6, 6f
    beqz    a5, 3f
    li      t5, PAYLOAD_STATUS_INVALIDATED
    bne     a5, t5, 6f
    sd      t5, BlockNode_payload_status(t3)    # the payload and those that build on it: children come after parents
    addi    a4, a4, 1
1:  bgeu    a4, t0, 6f
    mul     t3, a4, t2
    add     t3, t1, t3
    ld      t4, BlockNode_payload_parent(t3)
    li      a6, -1
    beq     t4, a6, 2f
    mul     t4, t4, t2
    add     t4, t1, t4
    ld      t4, BlockNode_payload_status(t4)
    bne     t4, t5, 2f
    ld      t4, BlockNode_payload_status(t3)
    bne     t4, t6, 2f
    sd      t5, BlockNode_payload_status(t3)
2:  addi    a4, a4, 1
    beq     zero, zero, 1b
3:  sd      zero, BlockNode_payload_status(t3)  # VALID: the payload and the NOT_VALIDATED payloads it builds on
    ld      a4, BlockNode_payload_parent(t3)
    li      a6, -1
    beq     a4, a6, 6f
    mul     t3, a4, t2
    add     t3, t1, t3
    ld      t4, BlockNode_payload_status(t3)
    beq     t4, t6, 3b
6:  sd      zero, 0(a3)
    li      a0, LANTERN_OK
    ret
8:  li      t0, LANTERN_INVALID_UNKNOWN_BLOCK
    sd      t0, 0(a3)
    .option pop
    li      a0, LANTERN_OK
    ret
END_FUNCTION lantern_store_payload_status

/*
 * (store, scratch): s1 store, s2 the new index of each node (a u64 each at the end of scratch,
 * NODE_NONE when dropped), s3 the node count, s4 the finalized node, s5 the nodes, s6 i, s7 the
 * nodes kept, t6 BlockNode__mem.
 */
FUNCTION lantern_store_prune
    ENTER 0
    mv      s1, a0
    LDQ     s3, s1, Store_blocks + 8
    ld      t0, 0(a1)                       # scratch: S(1), the map at its end
    slli    t1, s3, 3
    li      t2, LIST_FIXED + LANTERN_SCRATCH_FIXED
    add     t2, t2, t1
    bltu    t0, t2, 9f
    andi    t0, t0, -8                      # stop at the last complete scratch word
    sub     t0, t0, t1
    add     s2, a1, t0
    LDQ     s5, s1, Store_blocks
    add     s5, s1, s5
    ADDQ    t3, s1, Store_finalized_checkpoint + 8  # the finalized node, newest first
    ld      a2, 0(t3)
    ld      a3, 8(t3)
    ld      a4, 16(t3)
    ld      a5, 24(t3)
    li      t6, BlockNode__mem
    mv      s4, s3
1:  beqz    s4, 8f
    addi    s4, s4, -1
    mul     t0, s4, t6
    add     t0, s5, t0
    ld      t1, 0(t0)
    bne     t1, a2, 1b
    ld      t1, 8(t0)
    bne     t1, a3, 1b
    ld      t1, 16(t0)
    bne     t1, a4, 1b
    ld      t1, 24(t0)
    bne     t1, a5, 1b
    li      s6, 0                           # the map: parents come first
    li      s7, 0
2:  bgeu    s6, s3, 5f
    li      t0, -1
    bltu    s6, s4, 4f
    beq     s6, s4, 3f
    mul     t1, s6, t6
    add     t1, s5, t1
    ld      t2, BlockNode_parent(t1)
    li      t3, -1
    beq     t2, t3, 4f
    bltu    t2, s4, 4f
    slli    t3, t2, 3
    add     t3, s2, t3
    ld      t3, 0(t3)
    li      t4, -1
    beq     t3, t4, 4f
3:  mv      t0, s7
    addi    s7, s7, 1
4:  slli    t1, s6, 3
    add     t1, s2, t1
    sd      t0, 0(t1)
    addi    s6, s6, 1
    j       2b
5:  mv      s6, s4                          # the kept nodes move down, with their new parents
6:  bgeu    s6, s3, 7f
    slli    t0, s6, 3
    add     t0, s2, t0
    ld      t0, 0(t0)
    li      t1, -1
    beq     t0, t1, 65f
    mul     t1, s6, t6
    add     t1, s5, t1
    mul     t2, t0, t6
    add     t2, s5, t2
    li      t3, -1
    beq     s6, s4, 61f
    ld      t4, BlockNode_parent(t1)
    slli    t4, t4, 3
    add     t4, s2, t4
    ld      t3, 0(t4)
61: ld      a2, BlockNode_payload_parent(t1)    # and payload parents, NODE_NONE when dropped
    li      t4, -1
    beq     a2, t4, 611f
    slli    a2, a2, 3
    add     a2, s2, a2
    ld      a2, 0(a2)
611: beq    t1, t2, 64f
    li      t4, BlockNode__mem / 8
    mv      t5, t1
    mv      a6, t2
62: ld      a7, 0(t5)
    sd      a7, 0(a6)
    addi    t5, t5, 8
    addi    a6, a6, 8
    addi    t4, t4, -1
    bnez    t4, 62b
64: sd      t3, BlockNode_parent(t2)
    sd      a2, BlockNode_payload_parent(t2)
65: addi    s6, s6, 1
    j       6b
7:  PART    t0, t1, s1, Store_validators    # each latest_node to its new index
71: beqz    t1, 73f
    ld      t2, StoreValidator_latest_node(t0)
    bgeu    t2, s3, 72f
    slli    t2, t2, 3
    add     t2, s2, t2
    ld      t2, 0(t2)
    sd      t2, StoreValidator_latest_node(t0)
72: addi    t0, t0, StoreValidator__mem
    addi    t1, t1, -1
    j       71b
73: STQ     s7, s1, Store_blocks + 8
    li      a0, LANTERN_OK
    LEAVE 0
8:  li      a0, LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE 0
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 0
END_FUNCTION lantern_store_prune
