/*
 * Fork choice, ARM64. Requirements: docs/reference/fork-choice.md.
 * A ForkChoiceNode is the index of its BlockNode in the store; in gloas, the index and a payload status.
 */

.set FC_ATTEST_EXTRA, IndexedAttestation__fixed + 8 + CIDX_BYTES

/* get_head: the flags of each node, a u64 each at the end of scratch. */
.set F_SUBTREE, 1          /* in the subtree of the justified node */
.set F_CHILD, 2            /* has a child */
.set F_VIABLE, 4           /* in get_filtered_node_tree */
.set F_CHILD_VIABLE, 8     /* has a child in get_filtered_node_tree */
.set F_OVERFLOW, 16        /* its weight passed 2^64 - 1 */
/* Gloas: F_CHILD is a child on the empty node, F_CHILD_VIABLE such a child in the tree, F_VIABLE the pending node in the tree. */
.set F_HAS_F, 32           /* gloas: a child on the full node */
.set F_FCHILD_VIABLE, 64   /* gloas: such a child in the tree */
.set F_VIABLE_E, 128       /* gloas: the empty node in the tree */
.set F_VIABLE_F, 256       /* gloas: the full node in the tree */
.set F_FULLOK, 512         /* gloas: the full node exists: payload verified and not INVALIDATED */
.set F_OVERFLOW_E, 1024    /* gloas: the weight of the empty node passed 2^64 - 1 */
.set F_OVERFLOW_F, 2048    /* gloas: the weight of the full node passed 2^64 - 1 */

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
.if CRYPTO_KZG_CELL_SIZE != BYTES_PER_FIELD_ELEMENT * FIELD_ELEMENTS_PER_CELL
.error "a Cell of the spec is not a cell of asm-crypto"
.endif

/* ---------------------------------------------------------------- Macros */

/* dst = the address of node idx of store st. Uses x16, x17. */
.macro NODE dst, st, idx
    LDQ     x16, \st, Store_blocks
    add     x16, \st, x16
    mov     x17, #BlockNode__mem
    madd    \dst, \idx, x17, x16
.endm

/* dst = get_current_slot(store st); branch to fail when time_ms is before genesis_time_ms. Uses x16. */
.macro STORE_SLOT dst, st, fail
    ldr     \dst, [\st, #Store_time_ms]
    ldr     x16, [\st, #Store_genesis_time_ms]
    subs    \dst, \dst, x16
    b.lo    \fail
    LDQ     x16, \st, Store_config + CONFIG_SLOT_DURATION_MS
    udiv    \dst, \dst, x16
.endm

/* The 40-byte Checkpoint at dst = the one at src. Uses x16, x17. */
.macro COPY40 dst, src
    ldp     x16, x17, [\src]
    stp     x16, x17, [\dst]
    ldp     x16, x17, [\src, #16]
    stp     x16, x17, [\dst, #16]
    ldr     x16, [\src, #32]
    str     x16, [\dst, #32]
.endm

/* Branch to label when the Checkpoints at a and at b differ. Uses x10-x13. */
.macro NE40 a, b, label
    NE32    \a, \b, \label
    ldr     x10, [\a, #32]
    ldr     x11, [\b, #32]
    cmp     x10, x11
    b.ne    \label
.endm

/* Branch to fail when the balances of store st are not those of its justified checkpoint. Uses x10-x15. */
.macro NEED_BALANCES st, fail
    add     x14, \st, #Store_balances_checkpoint
    add     x15, \st, #Store_justified_checkpoint
    NE40    x14, x15, \fail
.endm

/* The Checkpoint at dst = the one at src when src's epoch is greater (lantern_update_checkpoints). Uses x16, x17. */
.macro RAISE dst, src
    ldr     x16, [\src, #Checkpoint_epoch]
    ldr     x17, [\dst, #Checkpoint_epoch]
    cmp     x16, x17
    b.ls    98f
    COPY40  \dst, \src
98:
.endm

/* One u64 of a root comparison: the bytes at a + k and b + k as a big endian number. Uses x15, x16. */
.macro ROOT_STEP a, b, k, gt, le
    ldr     x15, [\a, #\k]
    ldr     x16, [\b, #\k]
    rev     x15, x15
    rev     x16, x16
    cmp     x15, x16
    b.hi    \gt
    b.lo    \le
.endm

/* Branch to gt when the root at a is greater than the root at b as a byte string, else to le. */
.macro ROOT_GT a, b, gt, le
    ROOT_STEP \a, \b, 0, \gt, \le
    ROOT_STEP \a, \b, 8, \gt, \le
    ROOT_STEP \a, \b, 16, \gt, \le
    ROOT_STEP \a, \b, 24, \gt, \le
    b       \le
.endm

/* dst = 1 when validator v is active at epoch and not slashed, else 0. Uses x13-x15. */
.macro ACTIVE_UNSLASHED dst, v, epoch
    ldr     x13, [\v, #Validator_activation_epoch]
    ldr     x14, [\v, #Validator_exit_epoch]
    ldrb    w15, [\v, #Validator_slashed]
    cmp     x13, \epoch                     /* activation_epoch <= epoch */
    ccmp    \epoch, x14, #2, ls             /* and epoch < exit_epoch; else C set, so lo fails */
    cset    \dst, lo
    cmp     w15, #0
    csel    \dst, \dst, xzr, eq
.endm

/* ---------------------------------------------------------------- Nodes */

/* Convert a newest-first distance back to the store's zero-based index. */
.macro FIND_STORE_NODE base
    add     x2, sp, #(\base)
    COPY32  x2, x1
    mov     x1, x2
    add     x2, x1, #56
    ldp     x9, x10, [x0, #Store_blocks]
    add     x0, x0, x9
    mov     x11, #BlockNode__mem
    neg     x9, x11
    stp     x10, x9, [x1, #32]
    subs    x10, x10, #1
    csel    x10, x10, xzr, hs
    mul     x10, x10, x11
    str     x10, [x1, #48]
    bl      lantern_find_node
    ldr     x0, [sp, #(\base + 56)]
    ldr     x9, [sp, #(\base + 32)]
    sub     x9, x9, #1
    cmn     x0, #1
    sub     x9, x9, x0
    csel    x0, x0, x9, eq
.endm

/* BlockNode table, root and reverse traversal layout, distance or NODE_NONE. */
LOCAL_FUNCTION lantern_find_node
    UNWIND_END_PROLOGUE
    ldr     x10, [x1, #48]
    add     x0, x0, x10
    ROOT_LOOKUP
END_FUNCTION lantern_find_node

/* An index and payload status occupy two words, including PENDING before Gloas. */
LOCAL_FUNCTION lantern_ancestor
    UNWIND_END_PROLOGUE
    ldr     x4, [x0, #Store_blocks]
    add     x4, x0, x4
    ldr     x7, [x1, #8]
    ldr     x1, [x1]
    ldr     x2, [x2]
    mov     x8, #BlockNode__mem
1:  madd    x5, x1, x8, x4
    ldr     x6, [x5, #BlockNode_slot]
    cmp     x6, x2
    b.ls    2f
.if FORK >= FORK_GLOAS
    ldr     x7, [x5, #BlockNode_parent_payload]
.else
    mov     x7, #PAYLOAD_STATUS_PENDING
.endif
    ldr     x1, [x5, #BlockNode_parent]
    cmn     x1, #1
    b.ne    1b
    mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    ret
2:  str     x1, [x3]
    str     x7, [x3, #8]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_ancestor

/* Use 40 bytes of caller locals for two node values and a slot. */

.macro ANCESTOR_AT base
    str     x1, [sp, #(\base)]
    mov     x7, #PAYLOAD_STATUS_PENDING
    str     x7, [sp, #(\base + 8)]
    str     x2, [sp, #(\base + 16)]
    add     x1, sp, #(\base)
    add     x2, sp, #(\base + 16)
    add     x3, sp, #(\base + 24)
    bl      lantern_ancestor
    cbnz    x0, 91f
    ldr     x1, [sp, #(\base + 24)]
    ldr     x7, [sp, #(\base + 32)]
91:
.endm

/* Caller locals at base hold the pending node, epoch and two-word checkpoint. */
.macro CHECKPOINT_AT base, fail
    mov     x7, #PAYLOAD_STATUS_PENDING
    str     x1, [sp, #(\base)]
    str     x7, [sp, #(\base + 8)]
    str     x2, [sp, #(\base + 16)]
    add     x1, sp, #(\base)
    add     x2, sp, #(\base + 16)
    add     x3, sp, #(\base + 24)
    bl      lantern_checkpoint_block
    cbnz    x0, \fail
    ldr     x1, [sp, #(\base + 24)]
.endm

/* Compute the epoch's first slot in a local word. The walk writes the result directly. */
LOCAL_FUNCTION lantern_checkpoint_block
    FRAME 16
    ldr     x2, [x2]
    lsr     x4, x2, #(64 - LOG2_SLOTS_PER_EPOCH)
    cbnz    x4, 9f
    lsl     x2, x2, #LOG2_SLOTS_PER_EPOCH
    str     x2, [sp, #16]
    add     x2, sp, #16
    bl      lantern_ancestor
    UNFRAME 16
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    UNFRAME 16
END_FUNCTION lantern_checkpoint_block

SPEC_LEAF get_current_slot
    STORE_SLOT x2, x0, 9f
    str     x2, [x1]
    RETURN_OK
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_current_slot

SPEC_LEAF get_current_store_epoch
    STORE_SLOT x2, x0, 9f
    lsr     x2, x2, #LOG2_SLOTS_PER_EPOCH
    str     x2, [x1]
    RETURN_OK
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_current_store_epoch

SPEC_FUNCTION get_ancestor
.if FORK >= FORK_GLOAS
    FRAME 0
    bl      lantern_ancestor
    UNFRAME 0
.else
    FRAME 48
    str     x3, [sp, #56]
    ldr     x1, [x1]
    ldr     x2, [x2]
    ANCESTOR_AT 16
    cbnz    x0, 1f
    ldr     x3, [sp, #56]
    str     x1, [x3]
1:  UNFRAME 48
.endif
SPEC_END get_ancestor

/* ETHLIB checks the epoch before looking up the root. Search newest first,
 * follow parent indices, then publish all four root words on success. */
SPEC_FUNCTION get_checkpoint_block
    UNWIND_END_PROLOGUE
    ldr     x9, [x2]
    lsl     x10, x9, #LOG2_SLOTS_PER_EPOCH
    lsr     x9, x9, #(64 - LOG2_SLOTS_PER_EPOCH)
    cbnz    x9, 4f
    ldr     x4, [x0, #Store_blocks]
    add     x4, x0, x4
    mov     x8, #BlockNode__mem
    ldr     x11, [x0, #(Store_blocks + 8)]
5:  cbz     x11, 3f
    sub     x11, x11, #1
    madd    x5, x11, x8, x4
    ldr     x9, [x5]
    ldr     x6, [x1]
    eor     x9, x9, x6
    ldr     x7, [x5, #8]
    ldr     x6, [x1, #8]
    eor     x7, x7, x6
    orr     x9, x9, x7
    ldr     x7, [x5, #16]
    ldr     x6, [x1, #16]
    eor     x7, x7, x6
    orr     x9, x9, x7
    ldr     x7, [x5, #24]
    ldr     x6, [x1, #24]
    eor     x7, x7, x6
    orr     x9, x9, x7
    cbnz    x9, 5b
    mov     x1, x11
1:  madd    x5, x1, x8, x4
    ldr     x6, [x5, #BlockNode_slot]
    cmp     x6, x10
    b.ls    2f
    ldr     x1, [x5, #BlockNode_parent]
    cmn     x1, #1
    b.ne    1b
3:  mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    ret
4:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
2:  ldr     x4, [x5]
    ldr     x6, [x5, #8]
    ldr     x7, [x5, #16]
    ldr     x8, [x5, #24]
    str     x4, [x3]
    str     x6, [x3, #8]
    str     x7, [x3, #16]
    str     x8, [x3, #24]
    mov     x0, #LANTERN_OK
    ret
SPEC_END get_checkpoint_block

/* ---------------------------------------------------------------- Weights */

.if FORK >= FORK_GLOAS
/*
 * x0 = status, x1 = get_attestation_score(store x0, node (x1, payload status x2)) with the store's
 * balances. A leaf; uses x2-x17. An overflow is reported after the sum, as the spec's Gwei does.
 * x3 nodes, x5 the node's slot, x6 entry, x7 entries left, x8 sum, x9 carries, x11 m, x12 its node,
 * x15 the status of the supported node on the way.
 */
LOCAL_FUNCTION lantern_attestation_score
    UNWIND_END_PROLOGUE
    LDQ     x3, x0, Store_blocks
    add     x3, x0, x3                      /* the nodes */
    mov     x4, #BlockNode__mem
    madd    x5, x1, x4, x3
    ldr     x5, [x5, #BlockNode_slot]       /* store.blocks[node.root].slot */
    PART    x6, x7, x0, Store_validators
    mov     x8, #0                          /* the sum */
    mov     x9, #0                          /* carries */
1:  cbz     x7, 5f
    sub     x7, x7, #1
    ldr     x10, [x6, #StoreValidator_flags]
    and     x11, x10, #(STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING)
    cmp     x11, #STORE_ACTIVE_UNSLASHED    /* unslashed and active, not equivocating */
    b.ne    4f
    ldr     x11, [x6, #StoreValidator_latest_node]
    cmn     x11, #1                         /* index in store.latest_messages */
    b.eq    4f
    madd    x12, x11, x4, x3
    ldr     x13, [x12, #BlockNode_slot]     /* get_supported_node: FULL or EMPTY when the block is before the message's slot */
    ldr     x14, [x6, #StoreValidator_latest_epoch]
    mov     x15, #PAYLOAD_STATUS_PENDING
    cmp     x13, x14
    b.hs    11f
    ubfx    x15, x10, #3, #1                /* STORE_PAYLOAD_PRESENT: FULL, else EMPTY */
11: ldr     x16, [x12, #BlockNode_payload_parent]   /* optimistic sync: not below a removed full node */
    cmn     x16, #1
    b.eq    12f
    madd    x17, x16, x4, x3
    ldr     x17, [x17, #BlockNode_payload_status]
    cmp     x17, #PAYLOAD_STATUS_INVALIDATED
    b.eq    4f
12: cmp     x15, #PAYLOAD_STATUS_FULL       /* nor the full node of an INVALIDATED payload */
    b.ne    2f
    ldr     x17, [x12, #BlockNode_payload_status]
    cmp     x17, #PAYLOAD_STATUS_INVALIDATED
    b.eq    4f
2:  ldr     x13, [x12, #BlockNode_slot]     /* is_ancestor(supported node, node): get_ancestor to the node's slot */
    cmp     x13, x5
    b.ls    3f
    ldr     x15, [x12, #BlockNode_parent_payload]
    ldr     x11, [x12, #BlockNode_parent]
    cmn     x11, #1
    b.eq    9f
    madd    x12, x11, x4, x3
    b       2b
3:  cmp     x11, x1                         /* the same root, and the same status or a pending node */
    b.ne    4f
    cmp     x2, #PAYLOAD_STATUS_PENDING
    ccmp    x15, x2, #4, ne
    b.ne    4f
    ldr     x13, [x6, #StoreValidator_effective_balance]
    adds    x8, x8, x13
    cinc    x9, x9, cs
4:  add     x6, x6, #StoreValidator__mem
    b       1b
5:  cbnz    x9, 8f
    mov     x1, x8
    mov     x0, #LANTERN_OK
    ret
8:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
9:  mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    ret
END_FUNCTION lantern_attestation_score
.else
/*
 * x0 = status, x1 = get_attestation_score(store x0, node x1) with the store's balances.
 * A leaf; uses x2-x13. An overflow is reported after the sum, as the spec's Gwei does.
 */
LOCAL_FUNCTION lantern_attestation_score
    UNWIND_END_PROLOGUE
    LDQ     x2, x0, Store_blocks
    add     x2, x0, x2                      /* the nodes */
    mov     x3, #BlockNode__mem
    madd    x4, x1, x3, x2
    ldr     x4, [x4, #BlockNode_slot]       /* store.blocks[node.root].slot */
    PART    x5, x6, x0, Store_validators
    mov     x7, #0                          /* the sum */
    mov     x12, #0                         /* carries */
1:  cbz     x6, 5f
    sub     x6, x6, #1
    ldr     x8, [x5, #StoreValidator_flags]
    and     x8, x8, #(STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING)
    cmp     x8, #STORE_ACTIVE_UNSLASHED     /* unslashed and active, not equivocating */
    b.ne    4f
    ldr     x9, [x5, #StoreValidator_latest_node]
    cmn     x9, #1                          /* index in store.latest_messages */
    b.eq    4f
    madd    x10, x9, x3, x2                 /* not a vote for an INVALIDATED block (optimistic sync) */
    ldr     x11, [x10, #BlockNode_payload_status]
    cmp     x11, #PAYLOAD_STATUS_INVALIDATED
    b.eq    4f
2:  madd    x10, x9, x3, x2                 /* is_ancestor(latest message node, node) */
    ldr     x11, [x10, #BlockNode_slot]
    cmp     x11, x4
    b.ls    3f
    ldr     x9, [x10, #BlockNode_parent]
    cmn     x9, #1
    b.ne    2b
    mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    ret
3:  cmp     x9, x1
    b.ne    4f
    ldr     x10, [x5, #StoreValidator_effective_balance]
    adds    x7, x7, x10
    cinc    x12, x12, cs
4:  add     x5, x5, #StoreValidator__mem
    b       1b
5:  cbnz    x12, 9f
    mov     x1, x7
    mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_attestation_score
.endif

/* calculate_committee_fraction. Pointers to total balance, percent and output. */
LOCAL_FUNCTION lantern_committee_fraction
    UNWIND_END_PROLOGUE
    ldr     x3, [x0]
    lsr     x3, x3, #LOG2_SLOTS_PER_EPOCH
    ldr     x4, [x1]
    umulh   x5, x3, x4
    cmp     x5, #0
    b.ne    9f
    mul     x3, x3, x4
    mov     x4, #100
    udiv    x3, x3, x4
    str     x3, [x2]
    mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_committee_fraction

.if FORK >= FORK_GLOAS
.macro PTC_WORD pair
    ldr     x12, [x0, #(\pair + 8)]
    ldr     x13, [x0, #32]
    eor     x12, x12, x13
    ldr     x13, [x0, #\pair]
    and     x12, x12, x13
    mov     x13, x12
    lsr     x13, x13, #1
    ldr     x15, [x0]
    and     x13, x13, x15
    and     x12, x12, x15
    add     x12, x12, x13
    mov     x13, x12
    lsr     x13, x13, #2
    ldr     x15, [x0, #8]
    and     x13, x13, x15
    and     x12, x12, x15
    add     x12, x12, x13
    mov     x13, x12
    lsr     x13, x13, #4
    ldr     x15, [x0, #16]
    and     x13, x13, x15
    and     x12, x12, x15
    add     x12, x12, x13
    mov     x13, x12
    lsr     x13, x13, #8
    ldr     x15, [x0, #24]
    and     x13, x13, x15
    and     x12, x12, x15
    add     x12, x12, x13
.endm
/*
 * Count votes in parallel lanes. Two adjacent fields merge at each shift,
 * then eight partial counts accumulate without a carry out of any lane.
 */
LOCAL_FUNCTION lantern_payload_vote
    UNWIND_END_PROLOGUE
    PTC_WORD 56
    mov     x10, x12
    PTC_WORD 72
    add     x10, x10, x12
    PTC_WORD 88
    add     x10, x10, x12
    PTC_WORD 104
    add     x10, x10, x12
    PTC_WORD 120
    add     x10, x10, x12
    PTC_WORD 136
    add     x10, x10, x12
    PTC_WORD 152
    add     x10, x10, x12
    PTC_WORD 168
    add     x10, x10, x12
    /* Sum the four 16-bit lanes. */
    mov     x12, x10
    lsr     x12, x12, #32
    add     x10, x10, x12
    mov     x12, x10
    lsr     x12, x12, #16
    add     x10, x10, x12
    lsl     x10, x10, #48
    lsr     x10, x10, #48
    /* Strict majority if verified, the negative side otherwise. */
    ldr     x12, [x0, #48]
    sub     x12, x12, x10
    lsr     x12, x12, #63
    ldr     x13, [x0, #32]
    lsr     x13, x13, #63
    eor     x12, x12, x13
    ldr     x15, [x0, #40]
    and     x12, x12, x15
    eor     x12, x12, x13
    mov     x10, x12
    str     x10, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_payload_vote

.macro CHECK_PTC base, votes, side
    mov     x9, #0x5555555555555555
    str     x9, [sp, #(\base + 0)]
    mov     x9, #0x3333333333333333
    str     x9, [sp, #(\base + 8)]
    mov     x9, #0x0f0f0f0f0f0f0f0f
    str     x9, [sp, #(\base + 16)]
    mov     x9, #0x00ff00ff00ff00ff
    str     x9, [sp, #(\base + 24)]
    mov     x9, #(\side - 1)
    str     x9, [sp, #(\base + 32)]
    ldr     x9, [x0, #BlockNode_payload_verified]
    str     x9, [sp, #(\base + 40)]
    mov     x9, #(PTC_SIZE / 2)
    str     x9, [sp, #(\base + 48)]
.if PTC_SIZE == 512
    ldr     x9, [x0, #(\votes + 0)]
    str     x9, [sp, #(\base + 56)]
    ldr     x9, [x0, #(\votes + 64)]
    str     x9, [sp, #(\base + 64)]
    ldr     x9, [x0, #(\votes + 8)]
    str     x9, [sp, #(\base + 72)]
    ldr     x9, [x0, #(\votes + 72)]
    str     x9, [sp, #(\base + 80)]
    ldr     x9, [x0, #(\votes + 16)]
    str     x9, [sp, #(\base + 88)]
    ldr     x9, [x0, #(\votes + 80)]
    str     x9, [sp, #(\base + 96)]
    ldr     x9, [x0, #(\votes + 24)]
    str     x9, [sp, #(\base + 104)]
    ldr     x9, [x0, #(\votes + 88)]
    str     x9, [sp, #(\base + 112)]
    ldr     x9, [x0, #(\votes + 32)]
    str     x9, [sp, #(\base + 120)]
    ldr     x9, [x0, #(\votes + 96)]
    str     x9, [sp, #(\base + 128)]
    ldr     x9, [x0, #(\votes + 40)]
    str     x9, [sp, #(\base + 136)]
    ldr     x9, [x0, #(\votes + 104)]
    str     x9, [sp, #(\base + 144)]
    ldr     x9, [x0, #(\votes + 48)]
    str     x9, [sp, #(\base + 152)]
    ldr     x9, [x0, #(\votes + 112)]
    str     x9, [sp, #(\base + 160)]
    ldr     x9, [x0, #(\votes + 56)]
    str     x9, [sp, #(\base + 168)]
    ldr     x9, [x0, #(\votes + 120)]
    str     x9, [sp, #(\base + 176)]
.elseif PTC_SIZE == 16
    ldrh    w9, [x0, #(\votes + 0)]
    str     x9, [sp, #(\base + 56)]
    ldrh    w9, [x0, #(\votes + 2)]
    str     x9, [sp, #(\base + 64)]
    mov     x9, #0
    str     x9, [sp, #(\base + 72)]
    str     x9, [sp, #(\base + 80)]
    str     x9, [sp, #(\base + 88)]
    str     x9, [sp, #(\base + 96)]
    str     x9, [sp, #(\base + 104)]
    str     x9, [sp, #(\base + 112)]
    str     x9, [sp, #(\base + 120)]
    str     x9, [sp, #(\base + 128)]
    str     x9, [sp, #(\base + 136)]
    str     x9, [sp, #(\base + 144)]
    str     x9, [sp, #(\base + 152)]
    str     x9, [sp, #(\base + 160)]
    str     x9, [sp, #(\base + 168)]
    str     x9, [sp, #(\base + 176)]
.else
.error "unsupported PTC size"
.endif
    add     x0, sp, #(\base + 0)
    add     x1, sp, #(\base + 184)
    bl      lantern_payload_vote
    ldr     x0, [sp, #(\base + 184)]
.endm

/* Extend a verified previous-slot payload given affirmative votes and boost facts. */
LOCAL_FUNCTION lantern_should_extend_payload
    UNWIND_END_PROLOGUE
    ldr     x2, [x0]
    ldr     x3, [x0, #8]
    ldr     x4, [x0, #16]
    ldr     x5, [x0, #24]
    ldr     x6, [x0, #32]
    and     x3, x3, x4
    eor     x5, x5, #1
    orr     x5, x5, x6
    orr     x3, x3, x5
    and     x4, x3, x2
    str     x4, [x1]
    RETURN_OK
END_FUNCTION lantern_should_extend_payload

/* Resolved Gloas head, requested slot and the two negative PTC results. */
LOCAL_FUNCTION lantern_should_build_on_full
    UNWIND_END_PROLOGUE
    ldr     x2, [x0]
    adds    x2, x2, #1
    b.cs    9f
    ldr     x3, [x0, #8]
    ldr     x4, [x0, #16]
    cmp     x2, x3
    b.ne    1f
    ldr     x5, [x0, #24]
    ldr     x6, [x0, #32]
    orr     x5, x5, x6
    bic     x4, x4, x5
1:  str     x4, [x1]
    RETURN_OK
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_should_build_on_full

/* L+0 vote query, L+184 vote result, L+192 decision, L+232 answer, L+240 block pointer.
 * The callers already resolved the block. Skip both votes outside the previous full slot.
 */
.macro BUILD_ON_FULL fail
    str     x5, [sp, #336]
    ldr     x6, [x5, #BlockNode_slot]
    stp     x6, x2, [sp, #288]
    stp     x4, xzr, [sp, #304]
    str     xzr, [sp, #320]
    adds    x6, x6, #1
    b.cs    81f
    cmp     x6, x2
    b.ne    81f
    cbz     x4, 81f
    ldr     x0, [sp, #336]
    CHECK_PTC 96, BlockNode_timeliness_set, 0
    str     x0, [sp, #312]
    cbnz    x0, 81f
    ldr     x0, [sp, #336]
    CHECK_PTC 96, BlockNode_availability_set, 0
    str     x0, [sp, #320]
81: add     x0, sp, #288
    add     x1, sp, #328
    bl      lantern_should_build_on_full
    cbnz    x0, \fail
    ldr     x0, [sp, #328]
.endm

.endif

.if FORK >= FORK_FULU                           /* from fulu for the proposer_preferences of the epoch before the gloas fork */
/*
 * x0 = is_valid_dependent_root(store x0, node x1, dependent_slot x2) with x3 the node of get_head(store):
 * 1 when node x1 is the head, or a node whose parent is x1 has a slot above dependent_slot. A leaf;
 * uses x4-x6.
 */
LOCAL_FUNCTION lantern_is_valid_dependent_root
    UNWIND_END_PROLOGUE
    cmp     x1, x3
    b.eq    9f
    PART    x4, x5, x0, Store_blocks
1:  cbz     x5, 8f
    ldr     x6, [x4, #BlockNode_parent]
    cmp     x6, x1
    b.ne    2f
    ldr     x6, [x4, #BlockNode_slot]
    cmp     x6, x2
    b.hi    9f
2:  add     x4, x4, #BlockNode__mem
    sub     x5, x5, #1
    b       1b
8:  mov     x0, #0
    ret
9:  mov     x0, #1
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
    ldr     x8, [x2, #8]
    ldr     x9, [x0, #Store_validators]
    add     x9, x9, x0
    ldr     x10, [x0, #(Store_validators + 8)]
    mov     x12, #(STORE_BOOST_COMMITTEE | STORE_EQUIVOCATING | STORE_IN_REGISTRY)
1:  cbz     x10, 3f
    ldr     x11, [x9, #StoreValidator_flags]
    and     x11, x11, x12
    cmp     x11, #(STORE_BOOST_COMMITTEE | STORE_EQUIVOCATING)
    b.eq    9f
    cmp     x11, #(STORE_BOOST_COMMITTEE | STORE_EQUIVOCATING | STORE_IN_REGISTRY)
    b.ne    2f
    ldr     x11, [x9, #StoreValidator_effective_balance]
    adds    x8, x8, x11
    b.cs    8f
2:  add     x9, x9, #StoreValidator__mem
    sub     x10, x10, #1
    b       1b
3:  ldr     x11, [x2]
    cmp     x8, x11
    b.hs    6f
    ldr     x2, [x1, #BlockNode_slot]
    ldr     x8, [x1, #BlockNode_proposer_index]
    ldr     x9, [x0, #Store_blocks]
    add     x9, x9, x0
    ldr     x10, [x0, #(Store_blocks + 8)]
4:  cbz     x10, 6f
    cmp     x9, x1
    b.eq    5f
    ldr     x11, [x9, #BlockNode_timely]
    and     x11, x11, #(1 << PTC_TIMELINESS_INDEX)
    cbz     x11, 5f
    ldr     x11, [x9, #BlockNode_proposer_index]
    cmp     x11, x8
    b.ne    5f
    ldr     x11, [x9, #BlockNode_slot]
    cmp     x11, x2
    b.eq    7f
5:  add     x9, x9, #BlockNode__mem
    sub     x10, x10, #1
    b       4b
6:  mov     x11, #1
    str     x11, [x3]
    mov     x0, #LANTERN_OK
    ret
7:  mov     x0, #LANTERN_OK
    str     x0, [x3]
    ret
8:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
9:  mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    ret
END_FUNCTION lantern_boost_applies

/*
 * (node, ptc, vote, count). The vote supplies four u64 words in order,
 * validator index, payload present, blob data available, write flag.
 * Count every occurrence, including repeats. Record both votes if requested.
 */
LOCAL_FUNCTION lantern_ptc_vote
    UNWIND_END_PROLOGUE
    mov     x15, x3
    ldr     x3, [x2, #8]
    ldr     x4, [x2, #16]
    ldr     x5, [x2, #24]
    ldr     x2, [x2]
    mov     x6, #0
    mov     x7, #0
1:  cmp     x6, #PTC_SIZE
    b.hs    9f
    ldr     x8, [x1, x6, lsl #3]
    cmp     x8, x2
    b.ne    3f
    add     x7, x7, #1
    cbz     x5, 3f
    lsr     x9, x6, #3                      /* byte and bit of position x6 */
    and     x10, x6, #7
    mov     x11, #1
    lsl     x11, x11, x10
    add     x12, x0, x9
    ldrb    w13, [x12, #BlockNode_timeliness_set]
    orr     w13, w13, w11
    strb    w13, [x12, #BlockNode_timeliness_set]
    ldrb    w13, [x12, #BlockNode_availability_set]
    orr     w13, w13, w11
    strb    w13, [x12, #BlockNode_availability_set]
    ldrb    w13, [x12, #BlockNode_timeliness_value]
    bic     w13, w13, w11
    cmp     x3, #0
    csel    w14, w11, wzr, ne
    orr     w13, w13, w14
    strb    w13, [x12, #BlockNode_timeliness_value]
    ldrb    w13, [x12, #BlockNode_availability_value]
    bic     w13, w13, w11
    cmp     x4, #0
    csel    w14, w11, wzr, ne
    orr     w13, w13, w14
    strb    w13, [x12, #BlockNode_availability_value]
3:  add     x6, x6, #1
    b       1b
9:  str     x7, [x15]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_ptc_vote

/*
 * x0 = get_weight(store x0, node (x1, payload status x2)) with the store's balances, as a status; x1 the
 * weight. x19 store, x20 node, x21 status, x22 score, x23 the boosted node.
 */
LOCAL_FUNCTION lantern_weight
    ENTER (0 + 64)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    cmp     x21, #PAYLOAD_STATUS_PENDING    /* is_previous_slot_payload_decision: 0 */
    b.eq    1f
    STORE_SLOT x9, x19, 9f
    NODE    x10, x19, x20
    ldr     x10, [x10, #BlockNode_slot]
    adds    x10, x10, #1
    b.cs    9f
    cmp     x10, x9
    b.ne    1f
    mov     x1, #0
    mov     x0, #LANTERN_OK
    LEAVE (0 + 64)
1:  mov     x0, x19                         /* get_attestation_score(store, node, state) */
    mov     x1, x20
    mov     x2, x21
    bl      lantern_attestation_score
    cbnz    x0, 7f
    mov     x22, x1
    add     x1, x19, #Store_proposer_boost_root     /* should_apply_proposer_boost: a boost root */
    ldp     x9, x10, [x1]
    ldp     x11, x12, [x1, #16]
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x9, x9, x11
    cbz     x9, 6f
    mov     x0, x19
    FIND_STORE_NODE (L + 0)
    cmn     x0, #1
    b.eq    8f
    mov     x23, x0
    NODE    x9, x19, x23                    /* no boost from a removed node (optimistic sync) */
    ldr     x10, [x9, #BlockNode_payload_parent]
    cmn     x10, #1
    b.eq    2f
    NODE    x11, x19, x10
    ldr     x11, [x11, #BlockNode_payload_status]
    cmp     x11, #PAYLOAD_STATUS_INVALIDATED
    b.eq    6f
2:  ldr     x10, [x9, #BlockNode_parent]
    cmn     x10, #1
    b.eq    8f
    NODE    x11, x19, x10
    ldr     x12, [x11, #BlockNode_slot]
    add     x12, x12, #1
    ldr     x13, [x9, #BlockNode_slot]
    cmp     x12, x13                        /* parent.slot + 1 < slot: apply */
    b.lo    3f
    str     x11, [sp, #(L + 16)]
    mov     x0, x19                         /* else is_head_weak of the parent, with its pending score */
    mov     x1, x10
    mov     x2, #PAYLOAD_STATUS_PENDING
    bl      lantern_attestation_score
    cbnz    x0, 7f
    str     x1, [sp, #(L + 8)]
    add     x0, x19, #Store_balances_total
    add     x1, x19, #(Store_config + CONFIG_REORG_HEAD_WEIGHT_THRESHOLD)
    add     x2, sp, #L
    bl      lantern_committee_fraction
    cbnz    x0, 7f
    add     x2, sp, #(L + 0)
    ldr     x1, [sp, #(L + 16)]
    add     x3, sp, #(L + 24)
    mov     x0, x19
    bl      lantern_boost_applies
    cbnz    x0, 7f
    ldr     x1, [sp, #(L + 24)]
    cbz     x1, 6f
3:  mov     x0, x19                         /* is_ancestor(store, (proposer_boost_root, PENDING), node) */
    mov     x1, x23
    NODE    x9, x19, x20
    ldr     x2, [x9, #BlockNode_slot]
    ANCESTOR_AT (L)
    cbnz    x0, 7f
    cmp     x1, x20
    b.ne    6f
    cmp     x21, #PAYLOAD_STATUS_PENDING
    ccmp    x7, x21, #4, ne
    b.ne    6f
    add     x0, x19, #Store_balances_total
    add     x1, x19, #(Store_config + CONFIG_PROPOSER_SCORE_BOOST)
    add     x2, sp, #L
    bl      lantern_committee_fraction
    cbnz    x0, 7f
    ldr     x1, [sp, #L]
    adds    x22, x22, x1
    b.cs    9f
6:  mov     x1, x22
    mov     x0, #LANTERN_OK
7:  LEAVE (0 + 64)
8:  mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE (0 + 64)
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE (0 + 64)
END_FUNCTION lantern_weight
.else
/* x0 = status, x1 = get_weight(store x0, node x1) with the store's balances. x19 store, x20 node, x21 score. */
LOCAL_FUNCTION lantern_weight
    ENTER (0 + 64)
    mov     x19, x0
    mov     x20, x1
    bl      lantern_attestation_score
    cbnz    x0, 7f
    mov     x21, x1
    add     x1, x19, #Store_proposer_boost_root
    ldp     x9, x10, [x1]
    ldp     x11, x12, [x1, #16]
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x9, x9, x11
    cbz     x9, 6f                          /* no proposer_boost_root: the attestation score */
    mov     x0, x19
    FIND_STORE_NODE (L + 0)
    cmn     x0, #1
    b.eq    8f
    NODE    x9, x19, x0                     /* no boost from an INVALIDATED block (optimistic sync) */
    ldr     x9, [x9, #BlockNode_payload_status]
    cmp     x9, #PAYLOAD_STATUS_INVALIDATED
    b.eq    6f
    mov     x1, x0                          /* is_ancestor(store, proposer_boost_node, node) */
    NODE    x9, x19, x20
    ldr     x2, [x9, #BlockNode_slot]
    mov     x0, x19
    ANCESTOR_AT (L)
    cbnz    x0, 7f
    cmp     x1, x20
    b.ne    6f
    add     x0, x19, #Store_balances_total
    add     x1, x19, #(Store_config + CONFIG_PROPOSER_SCORE_BOOST)
    add     x2, sp, #L
    bl      lantern_committee_fraction
    cbnz    x0, 7f
    ldr     x1, [sp, #L]
    adds    x21, x21, x1
    b.cs    9f
6:  mov     x1, x21
    mov     x0, #LANTERN_OK
7:  LEAVE (0 + 64)
8:  mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE (0 + 64)
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE (0 + 64)
END_FUNCTION lantern_weight
.endif

SPEC_FUNCTION get_weight
    FRAME 16
    str     x2, [sp, #16]
    NEED_BALANCES x0, 8f
.if FORK >= FORK_GLOAS
    ldp     x1, x2, [x1]                    /* the node and its payload status */
.else
    ldr     x1, [x1]
.endif
    bl      lantern_weight
    cbnz    x0, 7f
    ldr     x2, [sp, #16]
    str     x1, [x2]
7:  UNFRAME 16
8:  mov     x0, #LANTERN_NEED_JUSTIFIED_STATE
    UNFRAME 16
SPEC_END get_weight

/* ---------------------------------------------------------------- get_head */

.if FORK >= FORK_GLOAS
/* dst = F_FULLOK when the full node of the BlockNode at nd exists: its payload is verified and not INVALIDATED. Uses x16. */
.macro FULL_OK dst, nd
    ldr     \dst, [\nd, #BlockNode_payload_verified]
    ldr     x16, [\nd, #BlockNode_payload_status]
    cmp     x16, #PAYLOAD_STATUS_INVALIDATED
    csel    \dst, xzr, \dst, eq
    cmp     \dst, #0
    mov     x16, #F_FULLOK
    csel    \dst, x16, xzr, ne
.endm

/*
 * (store, node index, current epoch, answer) -> status. Select the voting source
 * and check its epoch before walking to the finalized checkpoint. Even a failed
 * justification must propagate errors from the checkpoint walk.
 */
LOCAL_FUNCTION lantern_viable_leaf
    UNWIND_END_PROLOGUE
    ldr     x12, [x2]
    ldr     x5, [x1]
    ldr     x4, [x0, #Store_blocks]
    add     x4, x0, x4
    mov     x8, #BlockNode__mem
    madd    x5, x5, x8, x4
    ldr     x6, [x5, #BlockNode_slot]
    lsr     x6, x6, #LOG2_SLOTS_PER_EPOCH
    ldr     x7, [x5, #BlockNode_justified_checkpoint]
    ldr     x9, [x5, #BlockNode_unrealized_justified_checkpoint]
    cmp     x12, x6
    csel    x7, x9, x7, hi
    mov     x11, #1
    ldr     x6, [x0, #Store_justified_checkpoint]
    cbz     x6, 3f
    cmp     x7, x6
    b.eq    3f
    adds    x7, x7, #2
    b.cs    4f
    cmp     x7, x12
    b.cs    3f
    mov     x11, #0
3:  add     x2, x0, #Store_finalized_checkpoint
    ldr     x9, [x2]
    lsl     x10, x9, #LOG2_SLOTS_PER_EPOCH
    lsr     x9, x9, #(64 - LOG2_SLOTS_PER_EPOCH)
    cbnz    x9, 4f
    ldr     x4, [x0, #Store_blocks]
    add     x4, x0, x4
    ldr     x1, [x1]
    mov     x8, #BlockNode__mem
1:  madd    x5, x1, x8, x4
    ldr     x6, [x5, #BlockNode_slot]
    cmp     x6, x10
    b.ls    2f
    ldr     x1, [x5, #BlockNode_parent]
    cmn     x1, #1
    b.ne    1b
    mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    ret
4:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
2:  ldr     x4, [x5]
    ldr     x6, [x2, #8]
    eor     x4, x4, x6
    ldr     x7, [x5, #8]
    ldr     x6, [x2, #16]
    eor     x7, x7, x6
    orr     x4, x4, x7
    ldr     x7, [x5, #16]
    ldr     x6, [x2, #24]
    eor     x7, x7, x6
    orr     x4, x4, x7
    ldr     x7, [x5, #24]
    ldr     x6, [x2, #32]
    eor     x7, x7, x6
    orr     x4, x4, x7
    cmp     x4, #0
    cset    x4, eq
    ldr     x6, [x2]
    cmp     x6, #0
    csel    x4, x11, x4, eq
    and     x4, x4, x11
    str     x4, [x3]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_viable_leaf

/*
 * get_filtered_node_tree(store x0) from (justified, PENDING), with scratch x1 of S(1) for the node
 * count: x0 = status, x1 = the flags of each node at the end of scratch (F_VIABLE: its pending node is
 * in the tree, F_VIABLE_E and F_VIABLE_F: its empty and full nodes), x2 = the justified node.
 * x19 store, x20 flags, x21 node count, x22 justified node, x23 current epoch, x24 i, x25 the leaf
 * check of node i (-1 before it is made), x28 nodes.
 */
LOCAL_FUNCTION lantern_filter_tree
    ENTER ((16 + 16) + 64)
    mov     x19, x0
    LDQ     x21, x19, Store_blocks + 8
    ldr     x9, [x1]                        /* scratch: the flags at its end */
    lsl     x10, x21, #3
    add     x11, x10, #LIST_FIXED
    MOVQ    x12, LANTERN_SCRATCH_FIXED
    add     x11, x11, x12
    cmp     x9, x11
    b.lo    9f
    sub     x9, x9, x10
    add     x20, x1, x9
    LDQ     x28, x19, Store_blocks
    add     x28, x19, x28
    mov     x0, x19
    add     x1, x19, #(Store_justified_checkpoint + Checkpoint_root)
    FIND_STORE_NODE (L + (16 + 16))
    cmn     x0, #1
    b.eq    8f
    mov     x22, x0
    STORE_SLOT x23, x19, 10f
    lsr     x23, x23, #LOG2_SLOTS_PER_EPOCH /* get_current_store_epoch(store) */
    mov     x0, x20
    lsl     x1, x21, #3
    ZERO_SPAN x0, x1, (L + 16)
    mov     x9, #BlockNode__mem             /* the nodes below (justified, PENDING): parents come first */
    madd    x13, x22, x9, x28
    FULL_OK x12, x13
    orr     x12, x12, #F_SUBTREE
    str     x12, [x20, x22, lsl #3]
    add     x24, x22, #1
1:  cmp     x24, x21
    b.hs    2f
    madd    x10, x24, x9, x28
    ldr     x11, [x10, #BlockNode_parent]
    cmn     x11, #1
    b.eq    15f
    ldr     x12, [x20, x11, lsl #3]
    tbz     x12, #0, 15f
    ldr     x13, [x10, #BlockNode_parent_payload]   /* get_node_children of the parent's empty or full node */
    cmp     x13, #PAYLOAD_STATUS_FULL
    b.ne    11f
    tbz     x12, #9, 15f                    /* no full node: verified, and not removed (optimistic sync) */
    orr     x12, x12, #F_HAS_F
    b       12f
11: orr     x12, x12, #F_CHILD
12: str     x12, [x20, x11, lsl #3]
    FULL_OK x12, x10
    orr     x12, x12, #F_SUBTREE
    str     x12, [x20, x24, lsl #3]
15: add     x24, x24, #1
    b       1b
2:  sub     x24, x21, #1                    /* filter_node_tree: children come before their parent */
3:  cmp     x24, x22
    b.lt    6f
    ldr     x12, [x20, x24, lsl #3]
    tbz     x12, #0, 5f
    mov     x25, #-1
    tbz     x12, #1, 31f                    /* the empty node: viable when a child is, or a viable leaf */
    tbz     x12, #3, 33f
    b       32f
31: mov     x0, x19
    str     x24, [sp, #L]
    str     x23, [sp, #(L + 8)]
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    add     x3, sp, #(L + 16)
    bl      lantern_viable_leaf
    cbnz    x0, 7f
    ldr     x25, [sp, #(L + 16)]
    ldr     x12, [x20, x24, lsl #3]
    cbz     x25, 33f
32: orr     x12, x12, #F_VIABLE_E
33: tbz     x12, #9, 36f                    /* the full node, when it exists: the same */
    tbz     x12, #5, 34f
    tbz     x12, #6, 36f
    b       35f
34: cmn     x25, #1
    b.ne    341f
    str     x12, [x20, x24, lsl #3]
    mov     x0, x19
    str     x24, [sp, #L]
    str     x23, [sp, #(L + 8)]
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    add     x3, sp, #(L + 16)
    bl      lantern_viable_leaf
    cbnz    x0, 7f
    ldr     x25, [sp, #(L + 16)]
    ldr     x12, [x20, x24, lsl #3]
341: cbz    x25, 36f
35: orr     x12, x12, #F_VIABLE_F
36: tst     x12, #(F_VIABLE_E | F_VIABLE_F)     /* the pending node: viable when one of its two is; so is the parent's */
    b.eq    4f
    orr     x12, x12, #F_VIABLE
    cmp     x24, x22
    b.eq    4f
    mov     x9, #BlockNode__mem
    madd    x13, x24, x9, x28
    ldr     x11, [x13, #BlockNode_parent]
    ldr     x14, [x13, #BlockNode_parent_payload]
    mov     x15, #F_CHILD_VIABLE
    cmp     x14, #PAYLOAD_STATUS_FULL
    mov     x14, #F_FCHILD_VIABLE
    csel    x15, x14, x15, eq
    ldr     x14, [x20, x11, lsl #3]
    orr     x14, x14, x15
    str     x14, [x20, x11, lsl #3]
4:  str     x12, [x20, x24, lsl #3]
5:  sub     x24, x24, #1
    b       3b
6:  mov     x1, x20
    mov     x2, x22
    mov     x0, #LANTERN_OK
7:  LEAVE ((16 + 16) + 64)
8:  mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE ((16 + 16) + 64)
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE ((16 + 16) + 64)
10: mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE ((16 + 16) + 64)
END_FUNCTION lantern_filter_tree

/*
 * The weights of all nodes at once (fork-choice.md, lantern_get_head): store x0, weights x1 (24 bytes a
 * node: the get_weight of its pending, empty and full nodes, before is_previous_slot_payload_decision)
 * and flags x2: x0 = the status of the proposer boost. A sum past 2^64 - 1 sets F_OVERFLOW, F_OVERFLOW_E
 * or F_OVERFLOW_F in the node's flags. x19 store, x20 flags, x21 node count, x23 the weights, x24 i,
 * x25 the boosted node, x26 its parent, x28 nodes. Locals: L the status of the boost.
 */
LOCAL_FUNCTION lantern_weights
    ENTER ((16 + 16) + 64)
    mov     x19, x0
    mov     x23, x1
    mov     x20, x2
    LDQ     x21, x19, Store_blocks + 8
    LDQ     x28, x19, Store_blocks
    add     x28, x19, x28
    mov     x0, x23
    mov     x9, #24
    mul     x1, x21, x9
    ZERO_SPAN x0, x1, (L + 16)
    PART    x5, x6, x19, Store_validators   /* each counted latest message, on its supported node */
    mov     x3, #BlockNode__mem
1:  cbz     x6, 3f
    sub     x6, x6, #1
    ldr     x8, [x5, #StoreValidator_flags]
    and     x7, x8, #(STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING)
    cmp     x7, #STORE_ACTIVE_UNSLASHED     /* unslashed and active, not equivocating */
    b.ne    2f
    ldr     x9, [x5, #StoreValidator_latest_node]
    cmn     x9, #1
    b.eq    2f
    madd    x10, x9, x3, x28
    ldr     x11, [x10, #BlockNode_slot]     /* get_supported_node */
    ldr     x12, [x5, #StoreValidator_latest_epoch]
    mov     x13, #PAYLOAD_STATUS_PENDING
    cmp     x11, x12
    b.hs    11f
    ubfx    x13, x8, #3, #1
11: ldr     x11, [x10, #BlockNode_payload_parent]   /* not below a removed full node (optimistic sync) */
    cmn     x11, #1
    b.eq    12f
    madd    x12, x11, x3, x28
    ldr     x12, [x12, #BlockNode_payload_status]
    cmp     x12, #PAYLOAD_STATUS_INVALIDATED
    b.eq    2f
12: cmp     x13, #PAYLOAD_STATUS_FULL       /* nor the full node of an INVALIDATED payload */
    b.ne    13f
    ldr     x12, [x10, #BlockNode_payload_status]
    cmp     x12, #PAYLOAD_STATUS_INVALIDATED
    b.eq    2f
13: ldr     x10, [x5, #StoreValidator_effective_balance]
    mov     x11, #24
    madd    x11, x9, x11, x23
    ldr     x12, [x11]                      /* the pending node */
    adds    x12, x12, x10
    str     x12, [x11]
    b.cc    14f
    ldr     x14, [x20, x9, lsl #3]
    orr     x14, x14, #F_OVERFLOW
    str     x14, [x20, x9, lsl #3]
14: cmp     x13, #PAYLOAD_STATUS_PENDING    /* and the empty or full node */
    b.eq    2f
    add     x11, x11, x13, lsl #3
    ldr     x12, [x11, #8]
    adds    x12, x12, x10
    str     x12, [x11, #8]
    b.cc    2f
    mov     x15, #F_OVERFLOW_E
    lsl     x15, x15, x13
    ldr     x14, [x20, x9, lsl #3]
    orr     x14, x14, x15
    str     x14, [x20, x9, lsl #3]
2:  add     x5, x5, #StoreValidator__mem
    b       1b
3:  sub     x24, x21, #1                    /* from the last node to the first: onto the parent's nodes */
31: cbz     x24, 4f
    madd    x10, x24, x3, x28
    ldr     x11, [x10, #BlockNode_parent]
    cmn     x11, #1
    b.eq    35f
    mov     x9, #24
    madd    x12, x24, x9, x23
    madd    x13, x11, x9, x23
    ldr     x14, [x12]                      /* the subtree's sum */
    ldr     x15, [x20, x24, lsl #3]
    and     x15, x15, #F_OVERFLOW
    ldr     x6, [x20, x11, lsl #3]
    ldr     x7, [x13]
    adds    x7, x7, x14
    str     x7, [x13]
    cset    x8, cs
    orr     x6, x6, x15
    cbz     x8, 32f
    orr     x6, x6, #F_OVERFLOW
32: ldr     x8, [x10, #BlockNode_parent_payload]    /* the parent's empty or full node */
    add     x13, x13, x8, lsl #3
    ldr     x7, [x13, #8]
    adds    x7, x7, x14
    str     x7, [x13, #8]
    cset    x9, cs
    orr     x9, x9, x15
    cbz     x9, 33f
    mov     x7, #F_OVERFLOW_E
    lsl     x7, x7, x8
    orr     x6, x6, x7
33: str     x6, [x20, x11, lsl #3]
35: sub     x24, x24, #1
    b       31b
4:  str     xzr, [sp, #L]                   /* the proposer boost: should_apply_proposer_boost */
    add     x1, x19, #Store_proposer_boost_root
    ldp     x9, x10, [x1]
    ldp     x11, x12, [x1, #16]
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x9, x9, x11
    cbz     x9, 60f
    mov     x0, x19
    FIND_STORE_NODE (L + (16 + 16))
    cmn     x0, #1
    b.eq    59f
    mov     x25, x0
    NODE    x9, x19, x25                    /* no boost from a removed node (optimistic sync) */
    ldr     x10, [x9, #BlockNode_payload_parent]
    cmn     x10, #1
    b.eq    41f
    NODE    x11, x19, x10
    ldr     x11, [x11, #BlockNode_payload_status]
    cmp     x11, #PAYLOAD_STATUS_INVALIDATED
    b.eq    60f
41: ldr     x26, [x9, #BlockNode_parent]
    cmn     x26, #1
    b.eq    59f
    NODE    x11, x19, x26
    ldr     x12, [x11, #BlockNode_slot]
    add     x12, x12, #1
    ldr     x13, [x9, #BlockNode_slot]
    cmp     x12, x13                        /* parent.slot + 1 < slot: apply */
    b.lo    45f
    ldr     x9, [x20, x26, lsl #3]          /* else is_head_weak, with the parent's pending score */
    tst     x9, #F_OVERFLOW
    b.eq    43f
    mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [sp, #L]
    b       60f
43: str     x11, [sp, #(L + 24)]
    mov     x9, #24
    mul     x9, x26, x9
    ldr     x2, [x23, x9]
    str     x2, [sp, #(L + 16)]
    add     x0, x19, #Store_balances_total
    add     x1, x19, #(Store_config + CONFIG_REORG_HEAD_WEIGHT_THRESHOLD)
    add     x2, sp, #(L + 8)
    bl      lantern_committee_fraction
    cbz     x0, 471f
    str     x0, [sp, #L]
    b       60f
471: add     x2, sp, #(L + 8)
    ldr     x1, [sp, #(L + 24)]
    add     x3, sp, #(L + 32)
    mov     x0, x19
    bl      lantern_boost_applies
    cbz     x0, 44f
    str     x0, [sp, #L]
    b       60f
44: ldr     x1, [sp, #(L + 32)]
    cbz     x1, 60f
45: add     x0, x19, #Store_balances_total
    add     x1, x19, #(Store_config + CONFIG_PROPOSER_SCORE_BOOST)
    add     x2, sp, #(L + 8)
    bl      lantern_committee_fraction
    cbz     x0, 46f
    str     x0, [sp, #L]
    b       60f
46: ldr     x1, [sp, #(L + 8)]
    mov     x9, #24                         /* the boosted pending node, and each node it descends from */
    madd    x12, x25, x9, x23
    ldr     x7, [x12]
    adds    x7, x7, x1
    str     x7, [x12]
    b.cc    47f
    ldr     x15, [x20, x25, lsl #3]
    orr     x15, x15, #F_OVERFLOW
    str     x15, [x20, x25, lsl #3]
47: mov     x24, x25
48: NODE    x10, x19, x24
    ldr     x11, [x10, #BlockNode_parent]
    cmn     x11, #1
    b.eq    60f
    ldr     x8, [x10, #BlockNode_parent_payload]
    madd    x13, x11, x9, x23
    ldr     x15, [x20, x11, lsl #3]
    ldr     x7, [x13]
    adds    x7, x7, x1
    str     x7, [x13]
    b.cc    481f
    orr     x15, x15, #F_OVERFLOW
481: add    x13, x13, x8, lsl #3
    ldr     x7, [x13, #8]
    adds    x7, x7, x1
    str     x7, [x13, #8]
    b.cc    482f
    mov     x7, #F_OVERFLOW_E
    lsl     x7, x7, x8
    orr     x15, x15, x7
482: str    x15, [x20, x11, lsl #3]
    mov     x24, x11
    b       48b
59: mov     x9, #LANTERN_INVALID_UNKNOWN_BLOCK
    str     x9, [sp, #L]
60: ldr     x0, [sp, #L]
    LEAVE ((16 + 16) + 64)
END_FUNCTION lantern_weights

/*
 * For node (x25, status s) of lantern_head: x1 = get_weight, x2 = get_payload_status_tiebreaker; a
 * failure goes to 7f with x0 set, an overflow to 8f.
 */
.macro EF_KEY s
    NODE    x9, x19, x25
    ldr     x10, [x9, #BlockNode_slot]
    adds    x10, x10, #1
    b.cs    10f
    ldr     x11, [sp, #((L + 256) + 8)]
    cmp     x10, x11
    b.ne    91f
    mov     x1, #0                          /* is_previous_slot_payload_decision: weight 0 */
    .if \s == PAYLOAD_STATUS_EMPTY
    mov     x2, #1
    .else
    /* L+0 vote or lookup, L+192 decision, L+232 result, L+240 node. */
    str     x9, [sp, #336]
    ldr     x10, [x9, #BlockNode_payload_verified]
    stp     x10, xzr, [sp, #288]
    stp     xzr, xzr, [sp, #304]
    str     xzr, [sp, #320]
    cbz     x10, 89f
    ldr     x0, [sp, #336]
    CHECK_PTC L, BlockNode_timeliness_set, 1
    str     x0, [sp, #296]
    ldr     x0, [sp, #336]
    CHECK_PTC L, BlockNode_availability_set, 1
    str     x0, [sp, #304]
    ldr     x9, [sp, #296]
    tst     x9, x0
    b.ne    89f
    add     x1, x19, #Store_proposer_boost_root
    ldp     x9, x10, [x1]
    ldp     x11, x12, [x1, #16]
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x9, x9, x11
    cbz     x9, 89f
    mov     x0, x19
    FIND_STORE_NODE L
    cmn     x0, #1
    b.ne    88f
    mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    b       7f
88: NODE    x9, x19, x0
    add     x14, x9, #BlockNode_parent_root
    ldr     x15, [sp, #336]
    NE32    x14, x15, 89f
    ldr     x10, [x9, #BlockNode_parent_payload]
    cmp     x10, #PAYLOAD_STATUS_FULL
    cset    x10, eq
    mov     x11, #1
    stp     x11, x10, [sp, #312]
89: add     x0, sp, #288
    add     x1, sp, #328
    bl      lantern_should_extend_payload
    cbnz    x0, 7f
    ldr     x1, [sp, #328]
    lsl     x2, x1, #1
    mov     x1, #0
    .endif
    b       92f
91: ldr     x0, [sp, #(L + 256)]                    /* a failure of the boost */
    cbnz    x0, 7f
    ldr     x12, [x20, x25, lsl #3]
    tst     x12, #(F_OVERFLOW_E << \s)
    b.ne    8f
    mov     x9, #24
    madd    x9, x25, x9, x23
    ldr     x1, [x9, #(8 + 8 * \s)]
    mov     x2, #\s
92:
.endm

/*
 * get_head(store x0) with scratch x1 of S(4) for the node count: x0 = status, x1 = the head node, x2 its
 * payload status, with the weights of lantern_weights. x19 store, x20 flags, x21 node count, x22 justified
 * node, x23 the weights, x24 i, x25 head, x26 its payload status, x27 the best child, x28 nodes.
 * Locals: (L + 256) the status of the boost, (L + 256)+8 current slot, (L + 256)+16 the best key (weight, tiebreaker).
 */
LOCAL_FUNCTION lantern_head
    ENTER 288
    mov     x19, x0
    LDQ     x21, x19, Store_blocks + 8
    ldr     x9, [x1]                        /* the weights: 24 bytes a node, before lantern_filter_tree's flags */
    lsl     x10, x21, #5
    add     x11, x10, #LIST_FIXED
    MOVQ    x12, LANTERN_SCRATCH_FIXED
    add     x11, x11, x12
    cmp     x9, x11
    b.lo    9f
    sub     x9, x9, x10
    add     x23, x1, x9
    mov     x0, x19
    bl      lantern_filter_tree             /* nodes = get_filtered_node_tree(store) */
    cbnz    x0, 7f
    mov     x20, x1
    mov     x22, x2
    LDQ     x28, x19, Store_blocks
    add     x28, x19, x28
    ldr     x9, [x20, x22, lsl #3]
    tbnz    x9, #2, 1f
    mov     x1, x22                         /* no viable node: the justified node's empty node */
    mov     x2, #PAYLOAD_STATUS_EMPTY
    mov     x0, #LANTERN_OK
    LEAVE 288
1:  STORE_SLOT x9, x19, 10f
    str     x9, [sp, #((L + 256) + 8)]
    mov     x0, x19                         /* the weights of all nodes at once */
    mov     x1, x23
    mov     x2, x20
    bl      lantern_weights
    str     x0, [sp, #(L + 256)]
    mov     x25, x22                        /* head = (justified, PENDING) */
    mov     x26, #PAYLOAD_STATUS_PENDING
60: cmp     x26, #PAYLOAD_STATUS_PENDING
    b.ne    70f
    mov     x27, #-1                        /* a pending head: its empty, then its full node, in nodes */
    ldr     x12, [x20, x25, lsl #3]
    tbz     x12, #7, 61f
    EF_KEY  PAYLOAD_STATUS_EMPTY
    mov     x27, #PAYLOAD_STATUS_EMPTY
    stp     x1, x2, [sp, #((L + 256) + 16)]
61: ldr     x12, [x20, x25, lsl #3]
    tbz     x12, #8, 63f
    EF_KEY  PAYLOAD_STATUS_FULL
    cmn     x27, #1
    b.eq    62f
    ldp     x9, x10, [sp, #((L + 256) + 16)]        /* max by (weight, root, tiebreaker): the first of equal keys */
    cmp     x1, x9
    b.hi    62f
    b.lo    63f
    cmp     x2, x10
    b.ls    63f
62: mov     x27, #PAYLOAD_STATUS_FULL
63: cmn     x27, #1
    b.eq    66f
    mov     x26, x27
    b       60b
70: mov     x27, #-1                        /* an empty or full head: the pending children on it, in nodes */
    add     x24, x25, #1
71: cmp     x24, x21
    b.hs    75f
    mov     x9, #BlockNode__mem
    madd    x13, x24, x9, x28
    ldr     x11, [x13, #BlockNode_parent]
    cmp     x11, x25
    b.ne    74f
    ldr     x11, [x13, #BlockNode_parent_payload]
    cmp     x11, x26
    b.ne    74f
    ldr     x12, [x20, x24, lsl #3]
    tbz     x12, #2, 74f
    ldr     x0, [sp, #(L + 256)]                    /* its weight: a failure of the boost, or a sum past 2^64 - 1 */
    cbnz    x0, 7f
    tst     x12, #F_OVERFLOW
    b.ne    8f
    mov     x9, #24
    mul     x9, x24, x9
    ldr     x1, [x23, x9]
    cmn     x27, #1
    b.eq    73f
    ldr     x10, [sp, #((L + 256) + 16)]
    cmp     x1, x10                         /* max by (weight, root) */
    b.hi    73f
    b.lo    74f
    mov     x9, #BlockNode__mem
    madd    x13, x24, x9, x28
    madd    x14, x27, x9, x28
    ROOT_GT x13, x14, 73f, 74f
73: mov     x27, x24
    str     x1, [sp, #((L + 256) + 16)]
74: add     x24, x24, #1
    b       71b
75: cmn     x27, #1
    b.eq    66f
    mov     x25, x27
    mov     x26, #PAYLOAD_STATUS_PENDING
    b       60b
66: mov     x1, x25
    mov     x2, x26
    mov     x0, #LANTERN_OK
7:  LEAVE 288
8:  mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE 288
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 288
10: mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE 288
END_FUNCTION lantern_head
.else
/*
 * get_filtered_node_tree(store x0), with scratch x1 of S(1) for the node count: x0 = status,
 * x1 = the flags of each node at the end of scratch (F_VIABLE: in the tree), x2 = the justified node.
 * x19 store, x20 flags, x21 node count, x22 justified node, x23 current epoch, x24 i,
 * x26 correct_justified, x28 nodes.
 */
LOCAL_FUNCTION lantern_filter_tree
    ENTER ((16 + 16) + 64)
    mov     x19, x0
    LDQ     x21, x19, Store_blocks + 8
    ldr     x9, [x1]                        /* scratch: the flags at its end */
    lsl     x10, x21, #3
    add     x11, x10, #LIST_FIXED
    MOVQ    x12, LANTERN_SCRATCH_FIXED
    add     x11, x11, x12
    cmp     x9, x11
    b.lo    9f
    sub     x9, x9, x10
    add     x20, x1, x9
    LDQ     x28, x19, Store_blocks
    add     x28, x19, x28
    mov     x0, x19
    add     x1, x19, #(Store_justified_checkpoint + Checkpoint_root)
    FIND_STORE_NODE (L + (16 + 16))
    cmn     x0, #1
    b.eq    8f
    mov     x22, x0
    STORE_SLOT x23, x19, 10f
    lsr     x23, x23, #LOG2_SLOTS_PER_EPOCH /* get_current_store_epoch(store) */
    mov     x0, x20
    lsl     x1, x21, #3
    ZERO_SPAN x0, x1, (L + 16)
    mov     x9, #F_SUBTREE                  /* the subtree of the justified node: parents come first */
    str     x9, [x20, x22, lsl #3]
    add     x24, x22, #1
1:  cmp     x24, x21
    b.hs    2f
    mov     x9, #BlockNode__mem
    madd    x10, x24, x9, x28
    ldr     x11, [x10, #BlockNode_parent]
    cmn     x11, #1
    b.eq    15f
    ldr     x12, [x10, #BlockNode_payload_status]
    cmp     x12, #PAYLOAD_STATUS_INVALIDATED    /* removed from fork choice (optimistic sync) */
    b.eq    15f
    ldr     x12, [x20, x11, lsl #3]
    tbz     x12, #0, 15f
    orr     x12, x12, #F_CHILD
    str     x12, [x20, x11, lsl #3]
    mov     x12, #F_SUBTREE
    str     x12, [x20, x24, lsl #3]
15: add     x24, x24, #1
    b       1b
2:  sub     x24, x21, #1                    /* filter_node_tree: children come before their parent */
3:  cmp     x24, x22
    b.lt    6f
    ldr     x12, [x20, x24, lsl #3]
    tbz     x12, #0, 5f
    tbz     x12, #1, 31f
    tbz     x12, #3, 5f                     /* with children: viable when a child is */
    b       4f
31: mov     x9, #BlockNode__mem             /* a leaf */
    madd    x13, x24, x9, x28
    ldr     x10, [x13, #BlockNode_slot]     /* voting_source = get_voting_source(store, node.root) */
    lsr     x10, x10, #LOG2_SLOTS_PER_EPOCH
    add     x14, x13, #BlockNode_justified_checkpoint
    add     x15, x13, #BlockNode_unrealized_justified_checkpoint
    cmp     x23, x10                        /* current_epoch > block_epoch: the pulled up source */
    csel    x14, x15, x14, hi
    ldr     x14, [x14, #Checkpoint_epoch]
    mov     x26, #1                         /* correct_justified */
    ldr     x15, [x19, #(Store_justified_checkpoint + Checkpoint_epoch)]
    cbz     x15, 34f                        /* store.justified_checkpoint.epoch == GENESIS_EPOCH */
    cmp     x14, x15
    b.eq    34f
    adds    x14, x14, #2                    /* voting_source.epoch + 2 >= current_epoch */
    b.cs    10f
    cmp     x14, x23
    b.hs    34f
    mov     x26, #0
34: mov     x0, x19                         /* finalized_checkpoint_block */
    mov     x1, x24
    ldr     x2, [x19, #(Store_finalized_checkpoint + Checkpoint_epoch)]
    CHECKPOINT_AT (L + 32), 7f
    ldr     x9, [x19, #(Store_finalized_checkpoint + Checkpoint_epoch)]
    cbz     x9, 35f                         /* correct_finalized */
    NODE    x14, x19, x1
    add     x15, x19, #(Store_finalized_checkpoint + Checkpoint_root)
    NE32    x14, x15, 5f
35: cbz     x26, 5f
4:  ldr     x12, [x20, x24, lsl #3]         /* viable: so is its parent */
    orr     x12, x12, #F_VIABLE
    str     x12, [x20, x24, lsl #3]
    cmp     x24, x22
    b.eq    5f
    mov     x9, #BlockNode__mem
    madd    x13, x24, x9, x28
    ldr     x11, [x13, #BlockNode_parent]
    ldr     x12, [x20, x11, lsl #3]
    orr     x12, x12, #F_CHILD_VIABLE
    str     x12, [x20, x11, lsl #3]
5:  sub     x24, x24, #1
    b       3b
6:  mov     x1, x20
    mov     x2, x22
    mov     x0, #LANTERN_OK
7:  LEAVE ((16 + 16) + 64)
8:  mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE ((16 + 16) + 64)
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE ((16 + 16) + 64)
10: mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE ((16 + 16) + 64)
END_FUNCTION lantern_filter_tree

/*
 * The weights of all nodes at once (fork-choice.md, lantern_get_head): store x0, weights x1 and
 * flags x2, 8 bytes a node: x0 = the status of the proposer boost, LANTERN_OK or a failure of its
 * node or get_proposer_score. Each weight is get_weight of its node; a sum past 2^64 - 1 sets
 * F_OVERFLOW in the flags of the node and of each node above it. x19 store, x20 flags, x21 node
 * count, x23 the weights, x24 i, x28 nodes. Locals: L the status of the boost.
 */
LOCAL_FUNCTION lantern_weights
    ENTER ((16 + 16) + 64)
    mov     x19, x0
    mov     x23, x1
    mov     x20, x2
    LDQ     x21, x19, Store_blocks + 8
    LDQ     x28, x19, Store_blocks
    add     x28, x19, x28
    mov     x0, x23
    lsl     x1, x21, #3
    ZERO_SPAN x0, x1, (L + 16)
    PART    x5, x6, x19, Store_validators   /* each counted latest message, on its node */
    mov     x3, #BlockNode__mem
1:  cbz     x6, 3f
    sub     x6, x6, #1
    ldr     x8, [x5, #StoreValidator_flags]
    and     x8, x8, #(STORE_ACTIVE_UNSLASHED | STORE_EQUIVOCATING)
    cmp     x8, #STORE_ACTIVE_UNSLASHED     /* unslashed and active, not equivocating */
    b.ne    2f
    ldr     x9, [x5, #StoreValidator_latest_node]
    cmn     x9, #1
    b.eq    2f
    madd    x10, x9, x3, x28                /* not a vote for an INVALIDATED block (optimistic sync) */
    ldr     x11, [x10, #BlockNode_payload_status]
    cmp     x11, #PAYLOAD_STATUS_INVALIDATED
    b.eq    2f
    ldr     x10, [x5, #StoreValidator_effective_balance]
    ldr     x11, [x23, x9, lsl #3]
    adds    x11, x11, x10
    b.cc    11f
    ldr     x12, [x20, x9, lsl #3]
    orr     x12, x12, #F_OVERFLOW
    str     x12, [x20, x9, lsl #3]
11: str     x11, [x23, x9, lsl #3]
2:  add     x5, x5, #StoreValidator__mem
    b       1b
3:  str     xzr, [sp, #L]                   /* the proposer boost, on its node */
    add     x1, x19, #Store_proposer_boost_root
    ldp     x9, x10, [x1]
    ldp     x11, x12, [x1, #16]
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x9, x9, x11
    cbz     x9, 4f
    mov     x0, x19
    FIND_STORE_NODE (L + (16 + 16))
    cmn     x0, #1
    b.ne    31f
    mov     x9, #LANTERN_INVALID_UNKNOWN_BLOCK
    str     x9, [sp, #L]
    b       4f
31: mov     x24, x0
    mov     x9, #BlockNode__mem             /* no boost from an INVALIDATED block (optimistic sync) */
    madd    x9, x24, x9, x28
    ldr     x9, [x9, #BlockNode_payload_status]
    cmp     x9, #PAYLOAD_STATUS_INVALIDATED
    b.eq    4f
    add     x0, x19, #Store_balances_total
    add     x1, x19, #(Store_config + CONFIG_PROPOSER_SCORE_BOOST)
    add     x2, sp, #(L + 8)
    bl      lantern_committee_fraction
    cbz     x0, 32f
    str     x0, [sp, #L]
    b       4f
32: ldr     x1, [sp, #(L + 8)]
    ldr     x11, [x23, x24, lsl #3]
    adds    x11, x11, x1
    b.cc    33f
    ldr     x12, [x20, x24, lsl #3]
    orr     x12, x12, #F_OVERFLOW
    str     x12, [x20, x24, lsl #3]
33: str     x11, [x23, x24, lsl #3]
4:  sub     x24, x21, #1                    /* from the last node to the first: onto the parent */
    mov     x3, #BlockNode__mem
41: cbz     x24, 60f
    madd    x10, x24, x3, x28
    ldr     x11, [x10, #BlockNode_parent]
    cmn     x11, #1
    b.eq    44f
    ldr     x12, [x23, x24, lsl #3]
    ldr     x13, [x23, x11, lsl #3]
    ldr     x14, [x20, x24, lsl #3]
    ldr     x15, [x20, x11, lsl #3]
    and     x14, x14, #F_OVERFLOW
    orr     x15, x15, x14
    adds    x13, x13, x12
    b.cc    43f
    orr     x15, x15, #F_OVERFLOW
43: str     x13, [x23, x11, lsl #3]
    str     x15, [x20, x11, lsl #3]
44: sub     x24, x24, #1
    b       41b
60: ldr     x0, [sp, #L]
    LEAVE ((16 + 16) + 64)
END_FUNCTION lantern_weights

/*
 * get_head(store x0) with scratch x1 of S(2) for the node count: x0 = status, x1 = the head
 * node, with the weights of weights. x19 store, x20 flags, x21 node count, x22 justified node,
 * x23 the weights, x24 i, x25 head, x26 the best child, x27 its weight, x28 nodes. Locals: L the
 * status of the boost.
 */
LOCAL_FUNCTION lantern_head
    ENTER 16
    mov     x19, x0
    LDQ     x21, x19, Store_blocks + 8
    ldr     x9, [x1]                        /* the weights: 8 bytes a node, before lantern_filter_tree's flags */
    lsl     x10, x21, #4
    add     x11, x10, #LIST_FIXED
    MOVQ    x12, LANTERN_SCRATCH_FIXED
    add     x11, x11, x12
    cmp     x9, x11
    b.lo    9f
    sub     x9, x9, x10
    add     x23, x1, x9
    mov     x0, x19
    bl      lantern_filter_tree                     /* nodes = get_filtered_node_tree(store) */
    cbnz    x0, 7f
    mov     x20, x1
    mov     x22, x2
    LDQ     x28, x19, Store_blocks
    add     x28, x19, x28
    mov     x0, x19                         /* the weights of all nodes at once */
    mov     x1, x23
    mov     x2, x20
    bl      lantern_weights
    str     x0, [sp, #L]
60: mov     x25, x22                        /* head = the justified node */
61: mov     x26, #-1                        /* the best child so far */
    mov     x27, #0
    add     x24, x25, #1
62: cmp     x24, x21
    b.hs    65f
    mov     x9, #BlockNode__mem
    madd    x13, x24, x9, x28
    ldr     x11, [x13, #BlockNode_parent]
    cmp     x11, x25
    b.ne    64f
    ldr     x12, [x20, x24, lsl #3]
    tbz     x12, #2, 64f                    /* a child in nodes */
    ldr     x0, [sp, #L]                    /* its weight: a failure of the boost, or a sum past 2^64 - 1 */
    cbnz    x0, 7f
    tst     x12, #F_OVERFLOW
    b.ne    8f
    ldr     x1, [x23, x24, lsl #3]
    cmn     x26, #1
    b.eq    63f
    cmp     x1, x27                         /* max by (weight, root) */
    b.hi    63f
    b.lo    64f
    mov     x9, #BlockNode__mem
    madd    x13, x24, x9, x28
    madd    x14, x26, x9, x28
    ROOT_GT x13, x14, 63f, 64f
63: mov     x26, x24
    mov     x27, x1
64: add     x24, x24, #1
    b       62b
65: cmn     x26, #1
    b.eq    66f
    mov     x25, x26
    b       61b
66: mov     x1, x25
    mov     x0, #LANTERN_OK
7:  LEAVE 16
8:  mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
END_FUNCTION lantern_head
.endif

/* x19 store, x20 out. */
SPEC_FUNCTION get_filtered_node_tree
    ENTER 0
    mov     x19, x0
    mov     x20, x2
    bl      lantern_filter_tree
    cbnz    x0, 7f
    LDQ     x9, x19, Store_blocks + 8
    mov     x10, #0                         /* the nodes in the tree */
    mov     x11, #0
1:  cmp     x11, x9
    b.hs    2f
    ldr     x12, [x1, x11, lsl #3]
.if FORK >= FORK_GLOAS
    ubfx    x14, x12, #2, #1                /* its pending, empty and full nodes */
    add     x10, x10, x14
    ubfx    x14, x12, #7, #1
    add     x10, x10, x14
    ubfx    x14, x12, #8, #1
    add     x10, x10, x14
.else
    tst     x12, #F_VIABLE
    cinc    x10, x10, ne
.endif
    add     x11, x11, #1
    b       1b
.if FORK >= FORK_GLOAS
2:  lsl     x12, x10, #4                    /* 16 bytes a ForkChoiceNode */
.else
2:  lsl     x12, x10, #3
.endif
    add     x12, x12, #LIST_FIXED
    ldr     x13, [x20]
    cmp     x13, x12
    b.lo    9f
    mov     x12, #LIST_FIXED
    str     x12, [x20, #LIST_OFFSET]
    str     x10, [x20, #LIST_COUNT]
    add     x13, x20, #LIST_FIXED
    mov     x11, #0
3:  cmp     x11, x9
    b.hs    4f
    ldr     x12, [x1, x11, lsl #3]
.if FORK >= FORK_GLOAS
    tbz     x12, #7, 32f                    /* by (node, payload status): empty, full, pending */
    mov     x14, #PAYLOAD_STATUS_EMPTY
    stp     x11, x14, [x13], #16
32: tbz     x12, #8, 33f
    mov     x14, #PAYLOAD_STATUS_FULL
    stp     x11, x14, [x13], #16
33: tbz     x12, #2, 31f
    mov     x14, #PAYLOAD_STATUS_PENDING
    stp     x11, x14, [x13], #16
.else
    tbz     x12, #2, 31f
    str     x11, [x13], #8
.endif
31: add     x11, x11, #1
    b       3b
4:  mov     x0, #LANTERN_OK
7:  LEAVE 0
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 0
SPEC_END get_filtered_node_tree

SPEC_FUNCTION get_head
    FRAME 16
    str     x2, [sp, #16]
    NEED_BALANCES x0, 8f
    bl      lantern_head
    cbnz    x0, 7f
.if FORK >= FORK_GLOAS
    ldr     x3, [sp, #16]
    stp     x1, x2, [x3]                    /* the node and its payload status */
.else
    ldr     x2, [sp, #16]
    str     x1, [x2]
.endif
7:  UNFRAME 16
8:  mov     x0, #LANTERN_NEED_JUSTIFIED_STATE
    UNFRAME 16
SPEC_END get_head

/* ---------------------------------------------------------------- Checkpoints and time */

/* lantern_update_checkpoints(store x0, justified x1, finalized x2). A leaf; uses x3, x16, x17. */
LOCAL_FUNCTION lantern_update_checkpoints
    UNWIND_END_PROLOGUE
    add     x3, x0, #Store_justified_checkpoint
    RAISE   x3, x1
    add     x3, x0, #Store_finalized_checkpoint
    RAISE   x3, x2
    ret
END_FUNCTION lantern_update_checkpoints

/* lantern_update_unrealized_checkpoints(store x0, justified x1, finalized x2). A leaf; uses x3, x16, x17. */
LOCAL_FUNCTION lantern_update_unrealized_checkpoints
    UNWIND_END_PROLOGUE
    add     x3, x0, #Store_unrealized_justified_checkpoint
    RAISE   x3, x1
    add     x3, x0, #Store_unrealized_finalized_checkpoint
    RAISE   x3, x2
    ret
END_FUNCTION lantern_update_unrealized_checkpoints

/* lantern_on_tick_per_slot(store x0, time_ms x1), with time_ms not before genesis_time_ms. A leaf. */
LOCAL_FUNCTION lantern_on_tick_per_slot
    UNWIND_END_PROLOGUE
    STORE_SLOT x2, x0, 9f                   /* previous_slot */
    str     x1, [x0, #Store_time_ms]
    STORE_SLOT x3, x0, 9f                   /* current_slot */
    cmp     x3, x2
    b.ls    9f
    stp     xzr, xzr, [x0, #Store_proposer_boost_root]     /* a new slot: proposer_boost_root = Root() */
    stp     xzr, xzr, [x0, #(Store_proposer_boost_root + 16)]
    tst     x3, #(SLOTS_PER_EPOCH - 1)      /* a new epoch: pull up the unrealized checkpoints */
    b.ne    9f
    add     x1, x0, #Store_unrealized_justified_checkpoint
    add     x2, x0, #Store_unrealized_finalized_checkpoint
    b       lantern_update_checkpoints
9:  ret
END_FUNCTION lantern_on_tick_per_slot

/* Catch-up ticks only reset the boost and raise checkpoints. Repeating
 * either effect is idempotent. Compare slot and epoch numbers directly. */
SPEC_FUNCTION on_tick
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    ldr     x4, [x0, #Store_genesis_time_ms]
    ldr     x5, [x0, #Store_time_ms]
    ldr     x6, [x0, #(Store_config + CONFIG_SLOT_DURATION_MS)]
    cmp     x3, x4
    b.lo    8f
    cmp     x5, x4
    b.lo    8f
    sub     x7, x3, x4
    sub     x5, x5, x4
    udiv    x7, x7, x6
    udiv    x5, x5, x6
    str     xzr, [x2]
    str     x3, [x0, #Store_time_ms]
    cmp     x5, x7
    b.hs    9f
    str     xzr, [x0, #Store_proposer_boost_root]
    str     xzr, [x0, #(Store_proposer_boost_root + 8)]
    str     xzr, [x0, #(Store_proposer_boost_root + 16)]
    str     xzr, [x0, #(Store_proposer_boost_root + 24)]
    lsr     x5, x5, #LOG2_SLOTS_PER_EPOCH
    lsr     x7, x7, #LOG2_SLOTS_PER_EPOCH
    cmp     x5, x7
    b.hs    9f
    ldr     x3, [x0, #Store_justified_checkpoint]
    ldr     x4, [x0, #Store_unrealized_justified_checkpoint]
    cmp     x3, x4
    b.hs    1f
    str     x4, [x0, #Store_justified_checkpoint]
    ldr     x4, [x0, #(Store_unrealized_justified_checkpoint + 8)]
    str     x4, [x0, #(Store_justified_checkpoint + 8)]
    ldr     x4, [x0, #(Store_unrealized_justified_checkpoint + 16)]
    str     x4, [x0, #(Store_justified_checkpoint + 16)]
    ldr     x4, [x0, #(Store_unrealized_justified_checkpoint + 24)]
    str     x4, [x0, #(Store_justified_checkpoint + 24)]
    ldr     x4, [x0, #(Store_unrealized_justified_checkpoint + 32)]
    str     x4, [x0, #(Store_justified_checkpoint + 32)]
1:  ldr     x3, [x0, #Store_finalized_checkpoint]
    ldr     x4, [x0, #Store_unrealized_finalized_checkpoint]
    cmp     x3, x4
    b.hs    9f
    str     x4, [x0, #Store_finalized_checkpoint]
    ldr     x4, [x0, #(Store_unrealized_finalized_checkpoint + 8)]
    str     x4, [x0, #(Store_finalized_checkpoint + 8)]
    ldr     x4, [x0, #(Store_unrealized_finalized_checkpoint + 16)]
    str     x4, [x0, #(Store_finalized_checkpoint + 16)]
    ldr     x4, [x0, #(Store_unrealized_finalized_checkpoint + 24)]
    str     x4, [x0, #(Store_finalized_checkpoint + 24)]
    ldr     x4, [x0, #(Store_unrealized_finalized_checkpoint + 32)]
    str     x4, [x0, #(Store_finalized_checkpoint + 32)]
9:  mov     x0, #0
    ret
8:  mov     x3, #LANTERN_INVALID_OVERFLOW
    str     x3, [x2]
    mov     x0, #0
    ret
SPEC_END on_tick

/* ---------------------------------------------------------------- The store */

/*
 * x0 store, x1 state; x2 entries, x3 entry count, x4 validators, x5 validator count,
 * x6 epoch, x7 total, x8 i.
 */
SPEC_LEAF store_justified_checkpoint_state
    PART    x2, x3, x0, Store_validators
    PART    x4, x5, x1, BeaconState_validators
    cmp     x5, x3
    b.hi    9f
    LDQ     x6, x1, BeaconState_slot
    lsr     x6, x6, #LOG2_SLOTS_PER_EPOCH   /* get_current_epoch(state) */
    mov     x7, #0
    mov     x8, #0
    mov     x9, x4
1:  cmp     x8, x5                          /* get_total_balance of the active unslashed, before any change */
    b.hs    2f
    ACTIVE_UNSLASHED x10, x9, x6
    cbz     x10, 11f
    ldr     x11, [x9, #Validator_effective_balance]
    adds    x7, x7, x11
    b.cs    8f
11: add     x9, x9, #Validator__mem
    add     x8, x8, #1
    b       1b
2:  MOVQ    x9, EFFECTIVE_BALANCE_INCREMENT
    cmp     x7, x9
    csel    x7, x7, x9, hs
    str     x7, [x0, #Store_balances_total]
    mov     x8, #0
3:  cmp     x8, x3
    b.hs    5f
    ldr     x12, [x2, #StoreValidator_flags]
    mov     x11, #(STORE_EQUIVOCATING | STORE_PAYLOAD_PRESENT | STORE_BOOST_COMMITTEE)  /* the flags of the store */
    and     x12, x12, x11
    mov     x11, #0
    cmp     x8, x5
    b.hs    4f
    ACTIVE_UNSLASHED x10, x4, x6
    orr     x12, x12, #STORE_IN_REGISTRY
    orr     x12, x12, x10
    ldr     x11, [x4, #Validator_effective_balance]
    add     x4, x4, #Validator__mem
4:  str     x11, [x2, #StoreValidator_effective_balance]
    str     x12, [x2, #StoreValidator_flags]
    add     x2, x2, #StoreValidator__mem
    add     x8, x8, #1
    b       3b
5:  add     x9, x0, #Store_balances_checkpoint
    add     x10, x0, #Store_justified_checkpoint
    COPY40  x9, x10
    RETURN_OK
8:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
SPEC_END store_justified_checkpoint_state

/*
 * x19 anchor state, x20 anchor block, x21 config, x22 room, x23 scratch, x24 store,
 * x25 node capacity, x26 validator capacity, x27 anchor epoch, x28 the anchor node.
 * Locals: L state root (32), L+32 anchor root (32), L+64 size.
 */
SPEC_FUNCTION get_forkchoice_store
    ENTER (80 + 16)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    ldp     x25, x26, [x22]
    cbz     x25, 9f
    LDQ     x9, x19, BeaconState_validators + 8
    cmp     x26, x9
    b.lo    9f
    mov     x0, x22
    add     x1, sp, #(L + 64)
    CALL_GLOBAL lantern_store_size
    cbnz    x0, 9f
    ldr     x9, [sp, #(L + 64)]
    ldr     x10, [x24]
    cmp     x10, x9
    b.lo    9f
    ldr     x9, [x23]
    MOVQ    x10, LANTERN_SCRATCH_FIXED
    cmp     x9, x10
    b.lo    9f
    ADDRESS x0, lantern_type_BeaconState    /* assert anchor_block.state_root == hash_tree_root(anchor_state) */
    mov     x1, x19
    mov     x2, x23
    add     x3, sp, #L
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
    add     x14, x20, #BeaconBlock_state_root
    add     x15, sp, #L
    NE32    x14, x15, 6f
    ADDRESS x0, lantern_type_BeaconBlock    /* anchor_root = hash_tree_root(anchor_block) */
    mov     x1, x20
    mov     x2, x23
    add     x3, sp, #(L + 32)
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
    LDQ     x9, x19, BeaconState_genesis_time       /* genesis_time_ms = seconds_to_milliseconds(genesis_time) */
    mov     x10, #1000
    umulh   x11, x9, x10
    mul     x9, x9, x10
    cmp     x11, #0
    csinv   x9, x9, xzr, eq                 /* UINT64_MAX when it does not fit */
    LDQ     x10, x19, BeaconState_slot      /* time_ms = compute_time_at_slot_ms(genesis_time_ms, anchor_state.slot) */
    ldr     x11, [x21, #CONFIG_SLOT_DURATION_MS]
    umulh   x12, x10, x11
    cbnz    x12, 5f
    mul     x12, x10, x11
    adds    x12, x12, x9
    b.cs    5f
    str     x12, [x24, #Store_time_ms]
    str     x9, [x24, #Store_genesis_time_ms]
    lsr     x27, x10, #LOG2_SLOTS_PER_EPOCH /* anchor_epoch = get_current_epoch(anchor_state) */
    add     x10, sp, #(L + 32)              /* the four checkpoints: (anchor_epoch, anchor_root) */
    str     x27, [x24, #Store_justified_checkpoint]
    add     x9, x24, #(Store_justified_checkpoint + Checkpoint_root)
    COPY32  x9, x10
    str     x27, [x24, #Store_finalized_checkpoint]
    add     x9, x24, #(Store_finalized_checkpoint + Checkpoint_root)
    COPY32  x9, x10
    str     x27, [x24, #Store_unrealized_justified_checkpoint]
    add     x9, x24, #(Store_unrealized_justified_checkpoint + Checkpoint_root)
    COPY32  x9, x10
    str     x27, [x24, #Store_unrealized_finalized_checkpoint]
    add     x9, x24, #(Store_unrealized_finalized_checkpoint + Checkpoint_root)
    COPY32  x9, x10
    add     x9, x24, #Store_proposer_boost_root
    stp     xzr, xzr, [x9]
    stp     xzr, xzr, [x9, #16]
    MOVQ    x9, STORE_FIXED                 /* the parts: the anchor node, then the validators */
    str     x9, [x24, #Store_blocks]
    mov     x10, #1
    str     x10, [x24, #(Store_blocks + 8)]
    mov     x10, #BlockNode__mem
    madd    x10, x25, x10, x9
    str     x10, [x24, #Store_validators]
    str     x26, [x24, #(Store_validators + 8)]
    add     x0, x24, #Store_config
    mov     x1, x21
    MOVQ    x2, CONFIG_SIZE
    bl      lantern_copy
    MOVQ    x9, STORE_FIXED                 /* blocks = {anchor_root: anchor_block} */
    add     x28, x24, x9
    add     x9, sp, #(L + 32)
    COPY32  x28, x9
    add     x9, x28, #BlockNode_parent_root
    add     x10, x20, #BeaconBlock_parent_root
    COPY32  x9, x10
    ldr     x9, [x20, #BeaconBlock_slot]
    str     x9, [x28, #BlockNode_slot]
    ldr     x9, [x20, #BeaconBlock_proposer_index]
    str     x9, [x28, #BlockNode_proposer_index]
    mov     x9, #-1
    str     x9, [x28, #BlockNode_parent]
    add     x9, x28, #BlockNode_justified_checkpoint        /* block_states[anchor_root].current_justified_checkpoint */
    ADDQ    x10, x19, BeaconState_current_justified_checkpoint
    COPY40  x9, x10
    LDQ     x9, x19, BeaconState_finalized_checkpoint + Checkpoint_epoch   /* and its finalized_checkpoint */
    str     x9, [x28, #BlockNode_finalized_epoch]
    add     x9, x28, #BlockNode_finalized_root
    ADDQ    x10, x19, BeaconState_finalized_checkpoint + Checkpoint_root
    COPY32  x9, x10
    str     x27, [x28, #BlockNode_unrealized_justified_checkpoint]     /* unrealized_justifications */
    add     x9, x28, #(BlockNode_unrealized_justified_checkpoint + Checkpoint_root)
    add     x10, sp, #(L + 32)
    COPY32  x9, x10
    add     x0, x28, #BlockNode_gas_limit   /* gas_limit 0, payload_timeliness_vote and payload_data_availability_vote: [None] * PTC_SIZE */
    mov     x1, #(8 + PTC_SIZE / 2)
    ZERO_SPAN x0, x1, (L + 80)
.if FORK >= FORK_GLOAS
    mov     x9, #((1 << ATTESTATION_TIMELINESS_INDEX) | (1 << PTC_TIMELINESS_INDEX))   /* block_timeliness: [True, True] */
    str     x9, [x28, #BlockNode_timely]
    PART    x9, x10, x20, BeaconBlock_body  /* the hashes of the anchor block's bid */
    PART    x11, x10, x9, BeaconBlockBody_signed_execution_payload_bid
    PART    x9, x10, x11, SignedExecutionPayloadBid_message
    add     x10, x9, #ExecutionPayloadBid_block_hash
    add     x11, x28, #BlockNode_block_hash
    COPY32  x11, x10
    add     x10, x9, #ExecutionPayloadBid_parent_block_hash
    add     x11, x28, #BlockNode_parent_block_hash
    COPY32  x11, x10
    ldr     x10, [x9, #ExecutionPayloadBid_gas_limit]
    str     x10, [x28, #BlockNode_gas_limit]
    str     xzr, [x28, #BlockNode_payload_verified]     /* payloads = {} */
    mov     x9, #PAYLOAD_STATUS_VALID
.else
    str     xzr, [x28, #BlockNode_timely]
.if FORK >= FORK_BELLATRIX
    LDQ     x9, x19, BeaconState_latest_execution_payload_header  /* the anchor state's payload hash, VALID */
    add     x9, x19, x9
    add     x9, x9, #ExecutionPayloadHeader_block_hash
    add     x10, x28, #BlockNode_block_hash
    COPY32  x10, x9
    PART    x9, x10, x20, BeaconBlock_body  /* and the parent hash of the anchor block's payload */
    PART    x11, x10, x9, BeaconBlockBody_execution_payload
    add     x9, x11, #ExecutionPayload_parent_hash
    add     x10, x28, #BlockNode_parent_block_hash
    COPY32  x10, x9
.else
    stp     xzr, xzr, [x28, #BlockNode_block_hash]          /* no payload before bellatrix: zero hashes */
    stp     xzr, xzr, [x28, #(BlockNode_block_hash + 16)]
    stp     xzr, xzr, [x28, #BlockNode_parent_block_hash]
    stp     xzr, xzr, [x28, #(BlockNode_parent_block_hash + 16)]
.endif
    mov     x9, #1
    str     x9, [x28, #BlockNode_payload_verified]
    mov     x9, #PAYLOAD_STATUS_VALID
.endif
    str     x9, [x28, #BlockNode_payload_status]
    mov     x9, #PAYLOAD_STATUS_FULL
    str     x9, [x28, #BlockNode_parent_payload]
    mov     x9, #-1
    str     x9, [x28, #BlockNode_payload_parent]
    PART    x9, x10, x24, Store_validators  /* latest_messages = {} */
    mov     x11, #-1
1:  cbz     x10, 2f
    stp     xzr, x11, [x9, #StoreValidator_latest_epoch]
    stp     xzr, xzr, [x9, #StoreValidator_effective_balance]
    add     x9, x9, #StoreValidator__mem
    sub     x10, x10, #1
    b       1b
2:  mov     x0, x24                         /* checkpoint_states = {justified_checkpoint: anchor_state} */
    mov     x1, x19
    bl      lantern_store_justified_checkpoint_state
7:  LEAVE (80 + 16)
5:  mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE (80 + 16)
6:  mov     x0, #LANTERN_INVALID_ANCHOR
    LEAVE (80 + 16)
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (80 + 16)
SPEC_END get_forkchoice_store

/* ---------------------------------------------------------------- Attestations */

/*
 * x0 = validate_on_attestation(store x0, data x1, is_from_block x2 as a value), as a status;
 * x1 = the node of the head vote. x19 store, x20 data, x21 target node, x22 head node.
 */
LOCAL_FUNCTION lantern_validate_attestation
    ENTER (0 + 64)
    mov     x19, x0
    mov     x20, x1
    ldr     x9, [x20, #(AttestationData_target + Checkpoint_epoch)]
    cbnz    x2, 1f
    STORE_SLOT x10, x19, 10f                /* validate_target_epoch_against_current_time */
    lsr     x10, x10, #LOG2_SLOTS_PER_EPOCH /* current_epoch */
    subs    x11, x10, #1
    csel    x11, x11, xzr, hs               /* previous_epoch = saturating_sub(current_epoch, 1) */
    cmp     x9, x10
    ccmp    x9, x11, #4, ne
    b.ne    6f
1:  ldr     x10, [x20, #AttestationData_slot]
    cmp     x9, x10, lsr #LOG2_SLOTS_PER_EPOCH      /* target.epoch == compute_epoch_at_slot(slot) */
    b.ne    6f
    mov     x0, x19                         /* target.root in store.blocks */
    add     x1, x20, #(AttestationData_target + Checkpoint_root)
    FIND_STORE_NODE (L + 0)
    cmn     x0, #1
    b.eq    8f
    mov     x21, x0
    mov     x0, x19                         /* beacon_block_root in store.blocks */
    add     x1, x20, #AttestationData_beacon_block_root
    FIND_STORE_NODE (L + 0)
    cmn     x0, #1
    b.eq    8f
    mov     x22, x0
    NODE    x9, x19, x22
    ldr     x9, [x9, #BlockNode_slot]
    ldr     x10, [x20, #AttestationData_slot]
    cmp     x9, x10
    b.hi    5f
.if FORK >= FORK_GLOAS
    ldr     x11, [x20, #AttestationData_index]
    cmp     x11, #1                         /* data.index in [0, 1] */
    b.hi    3f
    b.ne    2f
    cmp     x9, x10                         /* block_slot == data.slot: index 0 */
    b.eq    3f
    NODE    x12, x19, x22                   /* index 1: is_payload_verified(beacon_block_root) */
    ldr     x12, [x12, #BlockNode_payload_verified]
    cbz     x12, 3f
2:
.endif
    mov     x0, x19                         /* target.root == get_checkpoint_block(beacon_block_root, target.epoch) */
    mov     x1, x22
    ldr     x2, [x20, #(AttestationData_target + Checkpoint_epoch)]
    CHECKPOINT_AT L, 7f
    cmp     x1, x21
    b.ne    6f
    ldr     x10, [x20, #AttestationData_slot]       /* get_current_slot(store) >= slot + 1 */
    adds    x10, x10, #1
    b.cs    10f
    STORE_SLOT x9, x19, 10f
    cmp     x9, x10
    b.lo    4f
    mov     x1, x22
    mov     x0, #LANTERN_OK
7:  LEAVE (0 + 64)
4:  mov     x0, #LANTERN_INVALID_FUTURE_SLOT
    LEAVE (0 + 64)
5:  mov     x0, #LANTERN_INVALID_ATTESTATION_SLOT
    LEAVE (0 + 64)
6:  mov     x0, #LANTERN_INVALID_ATTESTATION_TARGET
    LEAVE (0 + 64)
8:  mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE (0 + 64)
10: mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE (0 + 64)
.if FORK >= FORK_GLOAS
3:  mov     x0, #LANTERN_INVALID_ATTESTATION
    LEAVE (0 + 64)
.endif
END_FUNCTION lantern_validate_attestation

SPEC_FUNCTION validate_on_attestation
    FRAME 0
    add     x1, x1, #Attestation_data
    ldr     x2, [x2]
    bl      lantern_validate_attestation
    UNFRAME 0
SPEC_END validate_on_attestation

/* Local: sp+16 the start slot. */
SPEC_FUNCTION store_target_checkpoint_state
    FRAME 16
    ldr     x9, [x1, #Checkpoint_epoch]
    lsr     x10, x9, #(64 - LOG2_SLOTS_PER_EPOCH)
    cbnz    x10, 6f
    lsl     x9, x9, #LOG2_SLOTS_PER_EPOCH   /* compute_start_slot_at_epoch(target.epoch) */
    str     x9, [sp, #16]
    LDQ     x10, x0, BeaconState_slot
    cmp     x10, x9
    b.hs    5f
    add     x1, sp, #16                     /* process_slots(base_state, start slot) */
    bl      lantern_process_slots
    UNFRAME 16
5:  str     xzr, [x4]
    mov     x0, #LANTERN_OK
    UNFRAME 16
6:  mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [x4]
    mov     x0, #LANTERN_OK
    UNFRAME 16
SPEC_END store_target_checkpoint_state

/*
 * x19 store, x20 attestation, x21 is_from_block, x22 target state, x23 scratch, x24 result,
 * x25 scratch size for callees, x26 indexed attestation, x27 head vote node. Locals: L valid.
 */
SPEC_FUNCTION on_attestation
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    str     xzr, [x24]
    NEED_SCRATCH_B x23, x22, 8, FC_ATTEST_EXTRA, 9f
    ldr     x9, [x23]                       /* own scratch at the end: the indexed attestation */
    LDQ     x10, x22, BeaconState_validators + 8
    lsl     x10, x10, #3
    MOVQ    x11, IndexedAttestation__fixed + 8
    add     x10, x10, x11
    sub     x25, x9, x10
    add     x26, x23, x25
    str     x10, [x26]
    mov     x0, x19                         /* validate_on_attestation(store, attestation, is_from_block) */
    add     x1, x20, #Attestation_data
    ldr     x2, [x21]
    bl      lantern_validate_attestation
    cbnz    x0, 6f
    mov     x27, x1
    str     x25, [x23]                      /* get_indexed_attestation(target_state, attestation) */
    mov     x0, x22
    mov     x1, x20
    mov     x3, x23
    mov     x4, x26
    ldr     x2, [x19, #(Store_config + CONFIG_COMMITTEE_CACHE)]
    bl      lantern_get_indexed_attestation
    CHECK_STATUS x24, 7f, 8f
    str     x25, [x23]                      /* assert is_valid_indexed_attestation(target_state, indexed_attestation) */
    mov     x0, x22
    mov     x1, x26
    mov     x3, x23
    add     x4, sp, #L
    ldr     x2, [x19, #(Store_config + CONFIG_PUBKEY_CACHE)]
    mov     x5, x20                         /* with the attestation and its CommitteeCache: key sums */
    ldr     x6, [x19, #(Store_config + CONFIG_COMMITTEE_CACHE)]
    bl      lantern_indexed_attestation_valid
    CHECK_STATUS x24, 7f, 8f
    ldr     x9, [sp, #L]
    mov     x0, #LANTERN_INVALID_ATTESTATION
    cbz     x9, 6f
    PART    x9, x10, x26, IndexedAttestation_attesting_indices      /* update_latest_messages */
    PART    x11, x12, x19, Store_validators
    cbz     x10, 8f
    sub     x13, x10, #1                    /* the indices ascend: the last needs an entry */
    ldr     x13, [x9, x13, lsl #3]
    cmp     x13, x12
    b.hs    9f
.if FORK >= FORK_GLOAS
    ldr     x14, [x20, #(Attestation_data + AttestationData_slot)]
    ldr     x16, [x20, #(Attestation_data + AttestationData_index)]
    cmp     x16, #1
    cset    x16, eq                         /* payload_present = attestation.data.index == 1 */
.else
    ldr     x14, [x20, #(Attestation_data + AttestationData_target + Checkpoint_epoch)]
.endif
1:  cbz     x10, 8f
    ldr     x13, [x9], #8
    add     x13, x11, x13, lsl #5
    ldr     x15, [x13, #StoreValidator_flags]
    tbnz    x15, #1, 2f                     /* in store.equivocating_indices */
    ldp     x15, x12, [x13]                 /* latest epoch and node */
    cmn     x12, #1
    b.eq    3f
    cmp     x14, x15                        /* target.epoch > latest_messages[i].epoch; gloas: slot > its slot */
    b.ls    2f
3:  stp     x14, x27, [x13]
.if FORK >= FORK_GLOAS
    ldr     x15, [x13, #StoreValidator_flags]
    bic     x15, x15, #STORE_PAYLOAD_PRESENT
    orr     x15, x15, x16, lsl #3
    str     x15, [x13, #StoreValidator_flags]
.endif
2:  sub     x10, x10, #1
    b       1b
8:  mov     x0, #LANTERN_OK
7:  LEAVE 16
6:  str     x0, [x24]
    mov     x0, #LANTERN_OK
    LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END on_attestation

/*
 * x19 store, x20 attester slashing, x21 state, x22 scratch, x23 result, x24 attestation_1,
 * x25 attestation_2, x26 scratch size. Locals: L out.
 */
SPEC_FUNCTION on_attester_slashing
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    str     xzr, [x23]
    NEED_SCRATCH x22, x21, 7, 9f
    ldr     x26, [x22]
    PART    x24, x9, x20, AttesterSlashing_attestation_1
    PART    x25, x9, x20, AttesterSlashing_attestation_2
    add     x0, x24, #IndexedAttestation_data       /* assert is_slashable_attestation_data(...) */
    add     x1, x25, #IndexedAttestation_data
    add     x2, sp, #L
    bl      lantern_is_slashable_attestation_data
    ldr     x9, [sp, #L]
    cbz     x9, 6f
    mov     x0, x21                         /* assert is_valid_indexed_attestation(state, attestation_1) */
    mov     x1, x24
    mov     x3, x22
    add     x4, sp, #L
    ldr     x2, [x19, #(Store_config + CONFIG_PUBKEY_CACHE)]
    bl      lantern_is_valid_indexed_attestation
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    7f
    cbnz    x0, 6f
    ldr     x9, [sp, #L]
    cbz     x9, 6f
    str     x26, [x22]                      /* and attestation_2 */
    mov     x0, x21
    mov     x1, x25
    mov     x3, x22
    add     x4, sp, #L
    ldr     x2, [x19, #(Store_config + CONFIG_PUBKEY_CACHE)]
    bl      lantern_is_valid_indexed_attestation
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    7f
    cbnz    x0, 6f
    ldr     x9, [sp, #L]
    cbz     x9, 6f
    PART    x13, x14, x19, Store_validators /* the common indices: both lists ascend */
    PART    x9, x10, x24, IndexedAttestation_attesting_indices
    PART    x11, x12, x25, IndexedAttestation_attesting_indices
1:  cbz     x10, 3f                         /* first, every common index needs an entry */
    cbz     x12, 3f
    ldr     x2, [x9]
    ldr     x3, [x11]
    cmp     x2, x3
    b.lo    11f
    b.hi    12f
    cmp     x2, x14
    b.hs    9f
    add     x9, x9, #8
    sub     x10, x10, #1
12: add     x11, x11, #8
    sub     x12, x12, #1
    b       1b
11: add     x9, x9, #8
    sub     x10, x10, #1
    b       1b
3:  PART    x9, x10, x24, IndexedAttestation_attesting_indices      /* then equivocating_indices.add(index) */
    PART    x11, x12, x25, IndexedAttestation_attesting_indices
4:  cbz     x10, 8f
    cbz     x12, 8f
    ldr     x2, [x9]
    ldr     x3, [x11]
    cmp     x2, x3
    b.lo    41f
    b.hi    42f
    add     x4, x13, x2, lsl #5
    ldr     x5, [x4, #StoreValidator_flags]
    orr     x5, x5, #STORE_EQUIVOCATING
    str     x5, [x4, #StoreValidator_flags]
    add     x9, x9, #8
    sub     x10, x10, #1
42: add     x11, x11, #8
    sub     x12, x12, #1
    b       4b
41: add     x9, x9, #8
    sub     x10, x10, #1
    b       4b
8:  mov     x0, #LANTERN_OK
7:  LEAVE 16
6:  mov     x9, #LANTERN_INVALID_ATTESTER_SLASHING
    str     x9, [x23]
    mov     x0, #LANTERN_OK
    LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END on_attester_slashing

/* ---------------------------------------------------------------- get_proposer_head */

/*
 * x0 = is_proposer_equivocation(store x0, node x1): 1 when more than one node has the proposer index
 * and the slot of node x1, else 0. A leaf; uses x2-x8, x16, x17.
 */
LOCAL_FUNCTION lantern_is_proposer_equivocation
    UNWIND_END_PROLOGUE
    NODE    x2, x0, x1
    ldr     x3, [x2, #BlockNode_proposer_index]
    ldr     x4, [x2, #BlockNode_slot]
    PART    x5, x6, x0, Store_blocks
    mov     x7, #0
1:  cbz     x6, 2f
    ldr     x8, [x5, #BlockNode_proposer_index]
    ldr     x2, [x5, #BlockNode_slot]
    cmp     x8, x3
    ccmp    x2, x4, #0, eq
    cinc    x7, x7, eq
    add     x5, x5, #BlockNode__mem
    sub     x6, x6, #1
    b       1b
2:  cmp     x7, #1
    cset    x0, hi
    ret
END_FUNCTION lantern_is_proposer_equivocation

/*
 * x19 store, x20 head node, x21 slot, x22 head state, x23 scratch, x24 out, x25 parent node,
 * x26 the conditions, x27 scratch size, x28 head weight.
 * Locals: L committee count, L+8 index, L+16 epoch, L+24 committee, L+32 reorg threshold, L+40 gloas:
 * the head node's payload status.
 * Condition bits: 1 head_late, 2 ffg_competitive, 4 finalization_ok, 8 proposing_on_time,
 * 16 single_slot_reorg, 32 head_weak, 64 parent_strong, 128 current_time_ok, 256 proposer_equivocation.
 */
SPEC_FUNCTION get_proposer_head
    ENTER 48
    mov     x19, x0
.if FORK >= FORK_GLOAS
    ldr     x9, [x1, #8]
    str     x9, [sp, #(L + 40)]
.endif
    ldr     x20, [x1]
    ldr     x21, [x2]
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    NEED_BALANCES x19, 4f
    NEED_SCRATCH x23, x22, 3, 9f
    ldr     x27, [x23]
    NODE    x9, x19, x20                    /* head_block */
    ldr     x25, [x9, #BlockNode_parent]    /* parent_block = store.blocks[parent_root] */
    cmn     x25, #1
    b.eq    8f
    NODE    x8, x19, x25
    ldr     x10, [x9, #BlockNode_timely]    /* head_late = is_head_late(store, head_node.root) */
    tst     x10, #(1 << ATTESTATION_TIMELINESS_INDEX)
    cset    x26, eq
    add     x14, x9, #BlockNode_unrealized_justified_checkpoint    /* ffg_competitive */
    add     x15, x8, #BlockNode_unrealized_justified_checkpoint
    NE40    x14, x15, 1f
    orr     x26, x26, #2
1:  lsr     x10, x21, #LOG2_SLOTS_PER_EPOCH /* finalization_ok = is_finalization_ok(store, slot) */
    ldr     x11, [x19, #(Store_finalized_checkpoint + Checkpoint_epoch)]
    subs    x10, x10, x11
    b.lo    10f
    LDQ     x11, x19, Store_config + CONFIG_REORG_MAX_EPOCHS_SINCE_FINALIZATION
    cmp     x10, x11
    b.hi    2f
    orr     x26, x26, #4
2:  STORE_SLOT x10, x19, 10f                /* proposing_on_time: get_time_into_slot_ms(store) <= cutoff */
    LDQ     x11, x19, Store_config + CONFIG_SLOT_DURATION_MS
    ldr     x12, [x19, #Store_genesis_time_ms]
    madd    x10, x10, x11, x12
    ldr     x12, [x19, #Store_time_ms]
    sub     x10, x12, x10
    LDQ     x12, x19, Store_config + CONFIG_PROPOSER_REORG_CUTOFF_BPS
    umulh   x13, x12, x11
    cbnz    x13, 10f
    mul     x12, x12, x11
    mov     x13, #(BASIS_POINTS / 2)
    adds    x12, x12, x13
    b.cs    10f
    mov     x13, #BASIS_POINTS
    udiv    x12, x12, x13                   /* get_proposer_reorg_cutoff_ms(), rounded to the nearest ms */
    cmp     x10, x12
    b.hi    3f
    orr     x26, x26, #8
3:  ldr     x10, [x8, #BlockNode_slot]      /* parent_slot_ok = parent_block.slot + 1 == head_block.slot */
    adds    x10, x10, #1
    b.cs    10f
    ldr     x11, [x9, #BlockNode_slot]
    cmp     x10, x11
    cset    x12, eq
    adds    x13, x11, #1                    /* current_time_ok = head_block.slot + 1 == slot */
    b.cs    10f
    cmp     x13, x21
    cset    x13, eq
    orr     x26, x26, x13, lsl #7
    and     x12, x12, x13
    orr     x26, x26, x12, lsl #4           /* single_slot_reorg */
    add     x14, x19, #Store_proposer_boost_root    /* assert store.proposer_boost_root != head_node.root */
    NE32    x14, x9, 31f
    mov     x0, #LANTERN_INVALID_PROPOSER_BOOST
    b       7f
31: add     x0, x19, #Store_balances_total
    add     x1, x19, #(Store_config + CONFIG_REORG_HEAD_WEIGHT_THRESHOLD)
    add     x2, sp, #L
    bl      lantern_committee_fraction
    cbnz    x0, 7f
    ldr     x1, [sp, #L]
    str     x1, [sp, #(L + 32)]
    mov     x0, x19                         /* head_weight = get_attestation_score(store, head_node, justified_state) */
    mov     x1, x20
.if FORK >= FORK_GLOAS
    mov     x2, #PAYLOAD_STATUS_PENDING     /* gloas: the head's pending node */
.endif
    bl      lantern_attestation_score
    cbnz    x0, 7f
    mov     x28, x1
    NODE    x9, x19, x20
    ldr     x9, [x9, #BlockNode_slot]
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    str     x9, [sp, #(L + 16)]
    mov     x0, x22                         /* get_committee_count_per_slot(head_state, epoch) */
    add     x1, sp, #(L + 16)
    mov     x3, x23
    add     x4, sp, #L
    ldr     x2, [x19, #(Store_config + CONFIG_COMMITTEE_CACHE)]
    bl      lantern_get_committee_count_per_slot
    cbnz    x0, 7f
    str     xzr, [sp, #(L + 8)]
5:  ldr     x9, [sp, #(L + 8)]
    ldr     x10, [sp, #L]
    cmp     x9, x10
    b.hs    6f
    LDQ     x9, x22, BeaconState_validators + 8
    SCRATCH_LIST x10, x23, x27, 0, x9       /* the committee, at the end of scratch */
    str     x10, [sp, #(L + 24)]
    SCRATCH_GIVE x23, x27, 1, x9
    mov     x0, x22                         /* get_beacon_committee(head_state, head_block.slot, index) */
    NODE    x1, x19, x20
    add     x1, x1, #BlockNode_slot
    add     x2, sp, #(L + 8)
    mov     x4, x23
    ldr     x5, [sp, #(L + 24)]
    ldr     x3, [x19, #(Store_config + CONFIG_COMMITTEE_CACHE)]
    bl      lantern_get_beacon_committee
    cbnz    x0, 7f
    ldr     x9, [sp, #(L + 24)]
    ldr     x10, [x9, #LIST_COUNT]
    add     x11, x9, #LIST_FIXED
    PART    x12, x13, x19, Store_validators
51: cbz     x10, 52f                        /* the equivocating members' effective balances */
    ldr     x14, [x11], #8
    sub     x10, x10, #1
    cmp     x14, x13
    b.hs    51b
    add     x15, x12, x14, lsl #5
    ldr     x16, [x15, #StoreValidator_flags]
    tbz     x16, #1, 51b
    tbz     x16, #2, 11f                    /* justified_state.validators[index] does not exist */
    ldr     x16, [x15, #StoreValidator_effective_balance]
    adds    x28, x28, x16
    b.cs    10f
    b       51b
52: ldr     x9, [sp, #(L + 8)]
    add     x9, x9, #1
    str     x9, [sp, #(L + 8)]
    b       5b
6:  ldr     x9, [sp, #(L + 32)]             /* head_weak = head_weight < reorg_threshold */
    cmp     x28, x9
    b.hs    61f
    orr     x26, x26, #32
61: add     x0, x19, #Store_balances_total
    add     x1, x19, #(Store_config + CONFIG_REORG_PARENT_WEIGHT_THRESHOLD)
    add     x2, sp, #L
    bl      lantern_committee_fraction
    cbnz    x0, 7f
    ldr     x1, [sp, #L]
    mov     x28, x1
    mov     x0, x19
    mov     x1, x25
.if FORK >= FORK_GLOAS
    mov     x2, #PAYLOAD_STATUS_PENDING     /* gloas: the parent's pending node */
.endif
    bl      lantern_attestation_score
    cbnz    x0, 7f
    cmp     x1, x28
    b.ls    62f
    orr     x26, x26, #64
62: mov     x0, x19                         /* is_proposer_equivocation */
    mov     x1, x20
    bl      lantern_is_proposer_equivocation
    cbz     x0, 65f
    orr     x26, x26, #256
65:
.if FORK >= FORK_FULU
    orr     x26, x26, #512                  /* fulu drops the shuffling_stable condition */
.else
    tst     x21, #(SLOTS_PER_EPOCH - 1)     /* shuffling_stable = is_shuffling_stable(slot): slot % SLOTS_PER_EPOCH != 0 */
    b.eq    651f
    orr     x26, x26, #512
651:
.endif
    mov     x9, #(1 | 2 | 4 | 8 | 16 | 32 | 64 | 512)
    and     x10, x26, x9
    cmp     x10, x9
    b.eq    66f
    mov     x9, #(32 | 128 | 256)           /* head_weak, current_time_ok and proposer_equivocation */
    and     x10, x26, x9
    cmp     x10, x9
    b.eq    66f
.if FORK >= FORK_GLOAS
    ldr     x9, [sp, #(L + 40)]             /* the head node */
    stp     x20, x9, [x24]
    b       67f
66: NODE    x9, x19, x20                    /* the parent node: (parent_root, get_parent_payload_status) */
    ldr     x9, [x9, #BlockNode_parent_payload]
    stp     x25, x9, [x24]
.else
    str     x20, [x24]
    b       67f
66: str     x25, [x24]                      /* the parent node */
.endif
67: mov     x0, #LANTERN_OK
7:  LEAVE 48
4:  mov     x0, #LANTERN_NEED_JUSTIFIED_STATE
    LEAVE 48
8:  mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE 48
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 48
10: mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE 48
11: mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    LEAVE 48
SPEC_END get_proposer_head

/* ---------------------------------------------------------------- The merge block */

.if FORK == FORK_BELLATRIX
/* x0 = 1 when the Uint256 at x0 is below the one at x1, else 0. A leaf; uses x2-x4. */
LOCAL_FUNCTION lantern_u256_lo
    UNWIND_END_PROLOGUE
    mov     x4, #24                         /* from the most significant u64 down */
1:  ldr     x2, [x0, x4]
    ldr     x3, [x1, x4]
    cmp     x2, x3
    b.lo    2f
    b.hi    3f
    subs    x4, x4, #8
    b.hs    1b
3:  mov     x0, #0
    ret
2:  mov     x0, #1
    ret
END_FUNCTION lantern_u256_lo

/* (block, parent, config, out). Locals: sp+16 block, parent, config, out; sp+48 the first condition. */
SPEC_FUNCTION is_valid_terminal_pow_block
    FRAME 48
    stp     x0, x1, [sp, #16]
    stp     x2, x3, [sp, #32]
    add     x0, x0, #PowBlock_total_difficulty  /* is_total_difficulty_reached = block.total_difficulty >= TERMINAL_TOTAL_DIFFICULTY */
    add     x1, x2, #CONFIG_TERMINAL_TOTAL_DIFFICULTY
    bl      lantern_u256_lo
    eor     x9, x0, #1
    str     x9, [sp, #48]
    ldr     x0, [sp, #24]                   /* is_parent_total_difficulty_valid = parent.total_difficulty < TERMINAL_TOTAL_DIFFICULTY */
    add     x0, x0, #PowBlock_total_difficulty
    ldr     x1, [sp, #32]
    add     x1, x1, #CONFIG_TERMINAL_TOTAL_DIFFICULTY
    bl      lantern_u256_lo
    ldr     x9, [sp, #48]
    and     x9, x9, x0
    ldr     x3, [sp, #40]
    str     x9, [x3]
    mov     x0, #LANTERN_OK
    UNFRAME 48
SPEC_END is_valid_terminal_pow_block

/* Read the payload reference once. Validate the override or the two PoW links
 * and the high-to-low unsigned difficulty comparisons without a stack frame. */
SPEC_FUNCTION validate_merge_block
    UNWIND_END_PROLOGUE
    ldr     x4, [x0, #BeaconBlock_body]
    add     x4, x4, x0
    ldr     x5, [x4, #BeaconBlockBody_execution_payload]
    add     x4, x4, x5
    /* A nonzero override selects the activation check. */
    ldr     x5, [x3, #CONFIG_TERMINAL_BLOCK_HASH]
    cbnz    x5, .Lmerge_activation
    ldr     x5, [x3, #(CONFIG_TERMINAL_BLOCK_HASH + 8)]
    cbnz    x5, .Lmerge_activation
    ldr     x5, [x3, #(CONFIG_TERMINAL_BLOCK_HASH + 16)]
    cbnz    x5, .Lmerge_activation
    ldr     x5, [x3, #(CONFIG_TERMINAL_BLOCK_HASH + 24)]
    cbnz    x5, .Lmerge_activation
    /* Both PoW lookups are required. */
    cbz     x1, .Lmerge_bad
    cbz     x2, .Lmerge_bad
    /* Check the requested block hash. */
    ldr     x5, [x4, #ExecutionPayload_parent_hash]
    ldr     x6, [x1, #PowBlock_block_hash]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    ldr     x5, [x4, #(ExecutionPayload_parent_hash + 8)]
    ldr     x6, [x1, #(PowBlock_block_hash + 8)]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    ldr     x5, [x4, #(ExecutionPayload_parent_hash + 16)]
    ldr     x6, [x1, #(PowBlock_block_hash + 16)]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    ldr     x5, [x4, #(ExecutionPayload_parent_hash + 24)]
    ldr     x6, [x1, #(PowBlock_block_hash + 24)]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    /* Check its parent link. */
    ldr     x5, [x1, #PowBlock_parent_hash]
    ldr     x6, [x2, #PowBlock_block_hash]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    ldr     x5, [x1, #(PowBlock_parent_hash + 8)]
    ldr     x6, [x2, #(PowBlock_block_hash + 8)]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    ldr     x5, [x1, #(PowBlock_parent_hash + 16)]
    ldr     x6, [x2, #(PowBlock_block_hash + 16)]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    ldr     x5, [x1, #(PowBlock_parent_hash + 24)]
    ldr     x6, [x2, #(PowBlock_block_hash + 24)]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    /* The terminal block must reach the threshold. */
    ldr     x5, [x1, #(PowBlock_total_difficulty + 24)]
    ldr     x6, [x3, #(CONFIG_TERMINAL_TOTAL_DIFFICULTY + 24)]
    cmp     x5, x6
    b.lo    .Lmerge_bad
    b.ne    .Lmerge_prior3
    ldr     x5, [x1, #(PowBlock_total_difficulty + 16)]
    ldr     x6, [x3, #(CONFIG_TERMINAL_TOTAL_DIFFICULTY + 16)]
    cmp     x5, x6
    b.lo    .Lmerge_bad
    b.ne    .Lmerge_prior3
    ldr     x5, [x1, #(PowBlock_total_difficulty + 8)]
    ldr     x6, [x3, #(CONFIG_TERMINAL_TOTAL_DIFFICULTY + 8)]
    cmp     x5, x6
    b.lo    .Lmerge_bad
    b.ne    .Lmerge_prior3
    ldr     x5, [x1, #PowBlock_total_difficulty]
    ldr     x6, [x3, #CONFIG_TERMINAL_TOTAL_DIFFICULTY]
    cmp     x5, x6
    b.lo    .Lmerge_bad
    /* Its parent must be strictly below the threshold. */
.Lmerge_prior3:
    ldr     x5, [x2, #(PowBlock_total_difficulty + 24)]
    ldr     x6, [x3, #(CONFIG_TERMINAL_TOTAL_DIFFICULTY + 24)]
    cmp     x5, x6
    b.lo    .Lmerge_ok
    b.ne    .Lmerge_bad
    ldr     x5, [x2, #(PowBlock_total_difficulty + 16)]
    ldr     x6, [x3, #(CONFIG_TERMINAL_TOTAL_DIFFICULTY + 16)]
    cmp     x5, x6
    b.lo    .Lmerge_ok
    b.ne    .Lmerge_bad
    ldr     x5, [x2, #(PowBlock_total_difficulty + 8)]
    ldr     x6, [x3, #(CONFIG_TERMINAL_TOTAL_DIFFICULTY + 8)]
    cmp     x5, x6
    b.lo    .Lmerge_ok
    b.ne    .Lmerge_bad
    ldr     x5, [x2, #PowBlock_total_difficulty]
    ldr     x6, [x3, #CONFIG_TERMINAL_TOTAL_DIFFICULTY]
    cmp     x5, x6
    b.lo    .Lmerge_ok
.Lmerge_bad:
    mov     x0, #LANTERN_INVALID_MERGE_BLOCK
    ret
    /* The override must be active at the block epoch. */
.Lmerge_activation:
    ldr     x5, [x0, #BeaconBlock_slot]
    lsr     x5, x5, #LOG2_SLOTS_PER_EPOCH
    ldr     x6, [x3, #CONFIG_TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH]
    cmp     x5, x6
    b.lo    .Lmerge_bad
    /* The payload must build on the configured hash. */
    ldr     x5, [x4, #ExecutionPayload_parent_hash]
    ldr     x6, [x3, #CONFIG_TERMINAL_BLOCK_HASH]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    ldr     x5, [x4, #(ExecutionPayload_parent_hash + 8)]
    ldr     x6, [x3, #(CONFIG_TERMINAL_BLOCK_HASH + 8)]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    ldr     x5, [x4, #(ExecutionPayload_parent_hash + 16)]
    ldr     x6, [x3, #(CONFIG_TERMINAL_BLOCK_HASH + 16)]
    cmp     x5, x6
    b.ne    .Lmerge_bad
    ldr     x5, [x4, #(ExecutionPayload_parent_hash + 24)]
    ldr     x6, [x3, #(CONFIG_TERMINAL_BLOCK_HASH + 24)]
    cmp     x5, x6
    b.ne    .Lmerge_bad
.Lmerge_ok:
    RETURN_OK
SPEC_END validate_merge_block
.endif

/* ---------------------------------------------------------------- on_block */

/*
 * x19 store, x20 signed block, x21 state, x22 options, x23 scratch, x24 result, x25 block,
 * x26 scratch size for callees, x27 parent node, x28 dependent slot, then the new node.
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
    ENTER (ON_BLOCK_LOCALS + 48)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    str     xzr, [x24]
    PART    x25, x9, x20, SignedBeaconBlock_message
    ldr     x26, [x23]
    ADDRESS x0, lantern_type_BeaconBlock    /* block_root = hash_tree_root(block) */
    mov     x1, x25
    mov     x2, x23
    add     x3, sp, #L
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
    mov     x0, x19                         /* return early if the block is already known */
    add     x1, sp, #L
    FIND_STORE_NODE (L + 32)                /* only the block root is live in the locals */
    cmn     x0, #1
    b.ne    8f
    mov     x0, x19                         /* assert block.parent_root in store.block_states */
    add     x1, x25, #BeaconBlock_parent_root
    FIND_STORE_NODE (L + 32)                /* only the block root is live in the locals */
    mov     x27, x0
    cmn     x27, #1
    mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    b.eq    6f
.if FORK >= FORK_GLOAS
    PART    x9, x10, x25, BeaconBlock_body  /* get_parent_payload_status(store, block) */
    PART    x11, x10, x9, BeaconBlockBody_signed_execution_payload_bid
    PART    x9, x10, x11, SignedExecutionPayloadBid_message
    add     x14, x9, #ExecutionPayloadBid_parent_block_hash
    NODE    x15, x19, x27
    add     x15, x15, #BlockNode_block_hash
    mov     x9, #PAYLOAD_STATUS_EMPTY
    NE32    x14, x15, 1f
    mov     x9, #PAYLOAD_STATUS_FULL
1:  str     x9, [sp, #(L + 304)]
    cmp     x9, #PAYLOAD_STATUS_FULL        /* is_parent_node_full: assert is_payload_verified(store, block.parent_root) */
    b.ne    2f
    NODE    x10, x19, x27
    ldr     x10, [x10, #BlockNode_payload_verified]
    mov     x0, #LANTERN_INVALID_PARENT_PAYLOAD
    cbz     x10, 6f
2:
.else
    NODE    x9, x19, x27                    /* the parent's payload is not INVALIDATED (optimistic sync) */
    ldr     x9, [x9, #BlockNode_payload_status]
    cmp     x9, #PAYLOAD_STATUS_INVALIDATED
    mov     x0, #LANTERN_INVALID_PARENT_PAYLOAD
    b.eq    6f
.endif
    STORE_SLOT x9, x19, 5f                  /* assert get_current_slot(store) >= block.slot */
    str     x9, [sp, #(L + 56)]
    ldr     x10, [x25, #BeaconBlock_slot]
    cmp     x9, x10
    mov     x0, #LANTERN_INVALID_FUTURE_SLOT
    b.lo    6f
    ldr     x9, [x19, #(Store_finalized_checkpoint + Checkpoint_epoch)]
    lsr     x11, x9, #(64 - LOG2_SLOTS_PER_EPOCH)
    cbnz    x11, 5f
    lsl     x11, x9, #LOG2_SLOTS_PER_EPOCH  /* assert block.slot > finalized_slot */
    cmp     x10, x11
    mov     x0, #LANTERN_INVALID_NOT_FINALIZED
    b.ls    6f
    mov     x0, x19                         /* finalized_checkpoint_block of the parent */
    mov     x1, x27
    mov     x2, x9
    CHECKPOINT_AT (L + ON_BLOCK_LOCALS), 6f
    NODE    x14, x19, x1
    add     x15, x19, #(Store_finalized_checkpoint + Checkpoint_root)
    mov     x0, #LANTERN_INVALID_NOT_FINALIZED
    NE32    x14, x15, 6f
.if FORK >= FORK_DENEB && FORK <= FORK_FULU
    ldr     x9, [x22, #BlockOptions_data_available]     /* assert is_data_available(block_root) */
    mov     x0, #LANTERN_INVALID_DATA_UNAVAILABLE
    cbz     x9, 6f
.endif
    LDQ     x9, x19, Store_blocks + 8       /* before the state changes: room for the node */
    LDQ     x10, x19, Store_blocks
    LDQ     x11, x19, Store_validators
    sub     x11, x11, x10
    mov     x12, #BlockNode__mem
    udiv    x11, x11, x12
    cmp     x9, x11
    b.hs    9f
.if FORK >= FORK_GLOAS
    LDQ     x10, x21, BeaconState_validators + 8    /* an entry for each validator of the pre-state, for the marks */
    LDQ     x11, x19, Store_validators + 8
    cmp     x10, x11
    b.hi    9f
    lsl     x11, x10, #3                    /* scratch: S(4) for them, for lantern_boost_committee */
    add     x11, x11, #LIST_FIXED
    lsl     x12, x11, #2
    MOVQ    x13, LANTERN_SCRATCH_FIXED
    add     x12, x12, x13
    cmp     x26, x12
    b.lo    9f
    str     x26, [sp, #(L + 312)]
    sub     x26, x26, x11                   /* callees get scratch without its last list, the members */
.endif
    NEED_BALANCES x19, 4f                   /* the justified checkpoint state, for get_head */
    lsl     x9, x9, #3                      /* scratch for get_head: S(2) for the nodes; gloas S(4) */
    add     x9, x9, #LIST_FIXED
.if FORK >= FORK_GLOAS
    lsl     x9, x9, #2
.else
    lsl     x9, x9, #1
.endif
    MOVQ    x10, LANTERN_SCRATCH_FIXED
    add     x9, x9, x10
    cmp     x26, x9
    b.lo    9f
.if FORK >= FORK_GLOAS
    str     xzr, [sp, #(L + 320)]           /* the members of the parent slot's committees, when it is the previous slot */
    NODE    x9, x19, x27
    ldr     x2, [x9, #BlockNode_slot]
    add     x10, x2, #1
    ldr     x11, [x25, #BeaconBlock_slot]
    cmp     x10, x11
    b.ne    3f
    ldr     x9, [sp, #(L + 312)]
    str     x9, [x23]
    mov     x0, x19
    mov     x1, x21
    mov     x3, x23
    bl      lantern_boost_committee
    CHECK_STATUS x24, 7f, 8f
    str     x1, [sp, #(L + 320)]
3:
.endif
.if FORK == FORK_BELLATRIX
    mov     x0, x21                         /* is_merge_transition_block(pre_state, block.body), before the state changes */
    PART    x1, x9, x25, BeaconBlock_body
    add     x2, sp, #(L + 296)
    bl      lantern_is_merge_transition_block
.endif
    mov     x9, #1                          /* state_transition(state, signed_block, validate_result=True) */
    ldr     x10, [x22, #BlockOptions_payload_status]
    cmp     x10, #PAYLOAD_STATUS_INVALIDATED
    cset    x10, ne                         /* execution_valid: VALID or NOT_VALIDATED */
    stp     x9, x10, [sp, #(L + 32)]
    ldr     x9, [x22, #BlockOptions_slots_done]
    str     x9, [sp, #(L + 48)]
    str     x26, [x23]
    mov     x0, x21
    mov     x1, x20
    add     x2, sp, #(L + 32)
    add     x3, x19, #Store_config
    mov     x4, x23
    mov     x5, x24
    bl      lantern_state_transition
    cbnz    x0, 7f
    ldr     x9, [x24]
    cbnz    x9, 8f
.if FORK == FORK_BELLATRIX
    ldr     x9, [sp, #(L + 296)]            /* if is_merge_transition_block(pre_state, block.body): validate_merge_block(block) */
    cbz     x9, 1f
    mov     x0, x25
    ldr     x9, [x22, #BlockOptions_has_pow_block]  /* the PowBlocks of options, 0 for None */
    add     x1, x22, #BlockOptions_pow_block
    cmp     x9, #0
    csel    x1, x1, xzr, ne
    ldr     x9, [x22, #BlockOptions_has_pow_parent]
    add     x2, x22, #BlockOptions_pow_parent
    cmp     x9, #0
    csel    x2, x2, xzr, ne
    add     x3, x19, #Store_config
    bl      lantern_validate_merge_block
    cbnz    x0, 6f
1:
.endif
    str     x26, [x23]                      /* head = get_head(store), before the block is added */
    mov     x0, x19
    mov     x1, x23
    bl      lantern_head
    cbnz    x0, 6f
    str     x1, [sp, #(L + 48)]
    ADDQ    x14, x21, BeaconState_justification_bits    /* compute_pulled_up_tip: on a copy of the fields it changes */
    ldrb    w9, [x14]
    str     x9, [sp, #(L + 144)]
    ADDQ    x14, x21, BeaconState_previous_justified_checkpoint
    add     x15, sp, #(L + 152)
    COPY40  x15, x14
    ADDQ    x14, x21, BeaconState_current_justified_checkpoint
    add     x15, sp, #(L + 192)
    COPY40  x15, x14
    ADDQ    x14, x21, BeaconState_finalized_checkpoint
    add     x15, sp, #(L + 232)
    COPY40  x15, x14
    str     x26, [x23]
    mov     x0, x21                         /* process_justification_and_finalization(state) */
    add     x1, x19, #Store_config
    mov     x2, x23
    add     x3, sp, #(L + 272)
    bl      lantern_process_justification_and_finalization
    mov     x28, x0
    ADDQ    x14, x21, BeaconState_current_justified_checkpoint
    add     x15, sp, #(L + 64)
    COPY40  x15, x14
    ADDQ    x14, x21, BeaconState_finalized_checkpoint
    add     x15, sp, #(L + 104)
    COPY40  x15, x14
    ldr     x9, [sp, #(L + 144)]            /* the post-state again */
    ADDQ    x14, x21, BeaconState_justification_bits
    strb    w9, [x14]
    ADDQ    x14, x21, BeaconState_previous_justified_checkpoint
    add     x15, sp, #(L + 152)
    COPY40  x14, x15
    ADDQ    x14, x21, BeaconState_current_justified_checkpoint
    add     x15, sp, #(L + 192)
    COPY40  x14, x15
    ADDQ    x14, x21, BeaconState_finalized_checkpoint
    add     x15, sp, #(L + 232)
    COPY40  x14, x15
    mov     x0, x28
    cbnz    x0, 7f
    ldr     x0, [sp, #(L + 272)]
    cbnz    x0, 6f
.if FORK >= FORK_GLOAS
    mov     x0, x19                         /* the checks of notify_ptc_messages(store, state, block.body.payload_attestations) */
    mov     x1, x21
    PART    x2, x9, x25, BeaconBlock_body
    mov     x3, #0
    bl      lantern_notify_ptc_messages
    cbnz    x0, 6f
.endif
    ldr     x9, [sp, #(L + 56)]             /* record_block_timeliness */
    LDQ     x10, x19, Store_config + CONFIG_SLOT_DURATION_MS
    ldr     x11, [x19, #Store_genesis_time_ms]
    madd    x12, x9, x10, x11
    ldr     x13, [x19, #Store_time_ms]
    sub     x12, x13, x12                   /* time_into_slot_ms */
.if FORK >= FORK_GLOAS
    LDQ     x13, x19, Store_config + CONFIG_PAYLOAD_ATTESTATION_DUE_BPS /* gloas: get_payload_attestation_due_ms() */
    umulh   x14, x13, x10
    cbnz    x14, 5f
    mul     x13, x13, x10
    mov     x14, #(BASIS_POINTS / 2)
    adds    x13, x13, x14
    b.cs    5f
    mov     x14, #BASIS_POINTS
    udiv    x13, x13, x14
    cmp     x12, x13
    cset    x15, lo
    lsl     x15, x15, #PTC_TIMELINESS_INDEX
    LDQ     x13, x19, Store_config + CONFIG_ATTESTATION_DUE_BPS_GLOAS
.else
    mov     x15, #0
    LDQ     x13, x19, Store_config + CONFIG_ATTESTATION_DUE_BPS
.endif
    umulh   x14, x13, x10
    cbnz    x14, 5f
    mul     x13, x13, x10
    mov     x14, #(BASIS_POINTS / 2)
    adds    x13, x13, x14
    b.cs    5f
    mov     x14, #BASIS_POINTS
    udiv    x13, x13, x14                   /* get_attestation_due_ms(), rounded to the nearest ms */
    cmp     x12, x13
    cset    x14, lo                         /* is_before_attesting_interval */
    orr     x14, x15, x14, lsl #ATTESTATION_TIMELINESS_INDEX
    ldr     x15, [x25, #BeaconBlock_slot]
    cmp     x9, x15                         /* gloas: is_current_slot */
    csel    x14, x14, xzr, eq               /* is_timely; gloas: both bits */
    str     x14, [sp, #(L + 280)]
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH   /* update_proposer_boost_root: the dependent slot of the current epoch */
    subs    x9, x9, #MIN_SEED_LOOKAHEAD
    csel    x9, x9, xzr, hs
    lsl     x9, x9, #LOG2_SLOTS_PER_EPOCH
    subs    x9, x9, #1
    csel    x28, x9, xzr, hs
    mov     x0, x19                         /* head_dependent_root */
    ldr     x1, [sp, #(L + 48)]
    mov     x2, x28
    ANCESTOR_AT (L + ON_BLOCK_LOCALS)
    cbnz    x0, 6f
    str     x1, [sp, #(L + 288)]
    LDQ     x10, x19, Store_blocks + 8      /* block_dependent_root: the new node, or an ancestor of its parent */
    ldr     x9, [x25, #BeaconBlock_slot]
    cmp     x9, x28
    b.ls    41f
    mov     x0, x19
    mov     x1, x27
    mov     x2, x28
    ANCESTOR_AT (L + ON_BLOCK_LOCALS)
    cbnz    x0, 6f
    mov     x10, x1
41: ldr     x9, [sp, #(L + 288)]
    cmp     x9, x10
    cset    x9, eq                          /* is_same_dependent_root */
    ldr     x10, [sp, #(L + 280)]           /* block_timeliness[root][ATTESTATION_TIMELINESS_INDEX] */
    lsr     x10, x10, #ATTESTATION_TIMELINESS_INDEX
    and     x9, x9, x10
    add     x14, x19, #Store_proposer_boost_root    /* is_first_block */
    ldp     x10, x11, [x14]
    ldp     x12, x13, [x14, #16]
    orr     x10, x10, x11
    orr     x12, x12, x13
    orr     x10, x10, x12
    cmp     x10, #0
    csel    x9, x9, xzr, eq
    str     x9, [sp, #(L + 288)]
    LDQ     x9, x19, Store_blocks + 8       /* every check holds: the writes, in spec order */
    add     x10, x9, #1
    STQ     x10, x19, Store_blocks + 8
    NODE    x28, x19, x9                    /* store.blocks[block_root] = block */
    add     x9, sp, #L
    COPY32  x28, x9
    add     x9, x28, #BlockNode_parent_root
    add     x10, x25, #BeaconBlock_parent_root
    COPY32  x9, x10
    ldr     x9, [x25, #BeaconBlock_slot]
    str     x9, [x28, #BlockNode_slot]
    ldr     x9, [x25, #BeaconBlock_proposer_index]
    str     x9, [x28, #BlockNode_proposer_index]
    str     x27, [x28, #BlockNode_parent]
    add     x9, x28, #BlockNode_justified_checkpoint    /* block_states[block_root].current_justified_checkpoint */
    ADDQ    x10, x21, BeaconState_current_justified_checkpoint
    COPY40  x9, x10
    LDQ     x9, x21, BeaconState_finalized_checkpoint + Checkpoint_epoch   /* and its finalized_checkpoint */
    str     x9, [x28, #BlockNode_finalized_epoch]
    add     x9, x28, #BlockNode_finalized_root
    ADDQ    x10, x21, BeaconState_finalized_checkpoint + Checkpoint_root
    COPY32  x9, x10
    add     x9, x28, #BlockNode_unrealized_justified_checkpoint     /* unrealized_justifications[block_root] */
    add     x10, sp, #(L + 64)
    COPY40  x9, x10
    ldr     x9, [sp, #(L + 280)]            /* block_timeliness[block_root] */
    str     x9, [x28, #BlockNode_timely]
    add     x0, x28, #BlockNode_gas_limit   /* gas_limit 0, payload_timeliness_vote, payload_data_availability_vote: [None] * PTC_SIZE */
    mov     x1, #(8 + PTC_SIZE / 2)
    ZERO_SPAN x0, x1, (L + ON_BLOCK_LOCALS)
.if FORK >= FORK_GLOAS
    PART    x9, x10, x25, BeaconBlock_body  /* the hashes of its bid: of the payload it commits to, and its parent's */
    PART    x11, x10, x9, BeaconBlockBody_signed_execution_payload_bid
    PART    x9, x10, x11, SignedExecutionPayloadBid_message
    add     x10, x9, #ExecutionPayloadBid_block_hash
    add     x11, x28, #BlockNode_block_hash
    COPY32  x11, x10
    add     x10, x9, #ExecutionPayloadBid_parent_block_hash
    add     x11, x28, #BlockNode_parent_block_hash
    COPY32  x11, x10
    ldr     x10, [x9, #ExecutionPayloadBid_gas_limit]
    str     x10, [x28, #BlockNode_gas_limit]
    ldr     x9, [sp, #(L + 304)]            /* get_parent_payload_status */
    str     x9, [x28, #BlockNode_parent_payload]
    mov     x10, x27                        /* the node whose payload its payload builds on */
    cmp     x9, #PAYLOAD_STATUS_FULL
    b.eq    45f
    NODE    x10, x19, x27
    ldr     x10, [x10, #BlockNode_payload_parent]
45: str     x10, [x28, #BlockNode_payload_parent]
    str     xzr, [x28, #BlockNode_payload_verified]     /* not in store.payloads: its envelope comes apart */
    mov     x9, #PAYLOAD_STATUS_NOT_VALIDATED
.else
.if FORK >= FORK_BELLATRIX
    PART    x9, x10, x25, BeaconBlock_body  /* the payload's hash and parent hash */
    PART    x11, x10, x9, BeaconBlockBody_execution_payload
    add     x9, x11, #ExecutionPayload_block_hash
    add     x10, x28, #BlockNode_block_hash
    COPY32  x10, x9
    add     x9, x11, #ExecutionPayload_parent_hash
    add     x10, x28, #BlockNode_parent_block_hash
    COPY32  x10, x9
.else
    stp     xzr, xzr, [x28, #BlockNode_block_hash]          /* no payload before bellatrix: zero hashes */
    stp     xzr, xzr, [x28, #(BlockNode_block_hash + 16)]
    stp     xzr, xzr, [x28, #BlockNode_parent_block_hash]
    stp     xzr, xzr, [x28, #(BlockNode_parent_block_hash + 16)]
.endif
    mov     x9, #PAYLOAD_STATUS_FULL
    str     x9, [x28, #BlockNode_parent_payload]
    str     x27, [x28, #BlockNode_payload_parent]
    mov     x9, #1
    str     x9, [x28, #BlockNode_payload_verified]
    ldr     x9, [x22, #BlockOptions_payload_status]     /* the payload's status */
.endif
    str     x9, [x28, #BlockNode_payload_status]
    cbnz    x9, 44f                         /* VALID: so are its NOT_VALIDATED ancestors */
    mov     x10, x27
43: cmn     x10, #1
    b.eq    44f
    NODE    x11, x19, x10
    ldr     x12, [x11, #BlockNode_payload_status]
    cmp     x12, #PAYLOAD_STATUS_NOT_VALIDATED
    b.ne    44f
    str     xzr, [x11, #BlockNode_payload_status]
    ldr     x10, [x11, #BlockNode_parent]
    b       43b
44:
.if FORK >= FORK_GLOAS
    mov     x0, x19                         /* notify_ptc_messages(store, state, block.body.payload_attestations) */
    mov     x1, x21
    PART    x2, x9, x25, BeaconBlock_body
    mov     x3, #1
    bl      lantern_notify_ptc_messages
.endif
    ldr     x9, [sp, #(L + 288)]            /* proposer_boost_root = block_root */
    cbz     x9, 42f
    add     x9, x19, #Store_proposer_boost_root
    add     x10, sp, #L
    COPY32  x9, x10
.if FORK >= FORK_GLOAS
    PART    x9, x10, x19, Store_validators  /* STORE_BOOST_COMMITTEE: the members of the committees of its parent's slot */
46: cbz     x10, 47f
    ldr     x11, [x9, #StoreValidator_flags]
    bic     x11, x11, #STORE_BOOST_COMMITTEE
    str     x11, [x9, #StoreValidator_flags]
    add     x9, x9, #StoreValidator__mem
    sub     x10, x10, #1
    b       46b
47: ldr     x12, [sp, #(L + 320)]
    cbz     x12, 42f
    PART    x13, x9, x19, Store_validators
    ldr     x10, [x12, #LIST_COUNT]
    add     x12, x12, #LIST_FIXED
48: cbz     x10, 42f
    ldr     x11, [x12], #8
    add     x11, x13, x11, lsl #5
    ldr     x14, [x11, #StoreValidator_flags]
    orr     x14, x14, #STORE_BOOST_COMMITTEE
    str     x14, [x11, #StoreValidator_flags]
    sub     x10, x10, #1
    b       48b
.endif
42: mov     x0, x19                         /* lantern_update_checkpoints(store, state.current_justified, state.finalized) */
    ADDQ    x1, x21, BeaconState_current_justified_checkpoint
    ADDQ    x2, x21, BeaconState_finalized_checkpoint
    bl      lantern_update_checkpoints
    mov     x0, x19                         /* compute_pulled_up_tip */
    add     x1, sp, #(L + 64)
    add     x2, sp, #(L + 104)
    bl      lantern_update_unrealized_checkpoints
    ldr     x9, [x25, #BeaconBlock_slot]
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    ldr     x10, [sp, #(L + 56)]
    lsr     x10, x10, #LOG2_SLOTS_PER_EPOCH
    cmp     x9, x10                         /* a block from a prior epoch: the realized values */
    b.hs    8f
    mov     x0, x19
    add     x1, sp, #(L + 64)
    add     x2, sp, #(L + 104)
    bl      lantern_update_checkpoints
8:  mov     x0, #LANTERN_OK
7:  LEAVE (ON_BLOCK_LOCALS + 48)
6:  str     x0, [x24]
    mov     x0, #LANTERN_OK
    LEAVE (ON_BLOCK_LOCALS + 48)
5:  mov     x0, #LANTERN_INVALID_OVERFLOW
    b       6b
4:  mov     x0, #LANTERN_NEED_JUSTIFIED_STATE
    LEAVE (ON_BLOCK_LOCALS + 48)
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (ON_BLOCK_LOCALS + 48)
SPEC_END on_block

.if FORK >= FORK_GLOAS
/* ---------------------------------------------------------------- Gloas: payloads and the PTC */

/*
 * The members of the committees of slot x2 in state x1, for is_head_weak of should_apply_proposer_boost
 * (STORE_BOOST_COMMITTEE): x0 = status, x1 = an IndexList of them, the last list of scratch x3, which is
 * S(4) for the state's validators; store x0 gives the CommitteeCache. x19 store, x20 state, x21 scratch,
 * x22 scratch size, x23 the members, x24 a committee. Locals: L slot, L+8 epoch, L+16 count, L+24 index.
 */
LOCAL_FUNCTION lantern_boost_committee
    ENTER 32
    mov     x19, x0
    mov     x20, x1
    str     x2, [sp, #L]
    lsr     x9, x2, #LOG2_SLOTS_PER_EPOCH   /* epoch = compute_epoch_at_slot(head_block.slot) */
    str     x9, [sp, #(L + 8)]
    mov     x21, x3
    ldr     x22, [x21]
    LDQ     x9, x20, BeaconState_validators + 8
    SCRATCH_LIST x23, x21, x22, 0, x9       /* the members: committees of one slot are disjoint, so at most n */
    mov     x10, #LIST_FIXED
    str     x10, [x23, #LIST_OFFSET]
    str     xzr, [x23, #LIST_COUNT]
    SCRATCH_LIST x24, x21, x22, 1, x9
    SCRATCH_GIVE x21, x22, 2, x9
    mov     x0, x20                         /* get_committee_count_per_slot(head_state, epoch) */
    add     x1, sp, #(L + 8)
    ldr     x2, [x19, #(Store_config + CONFIG_COMMITTEE_CACHE)]
    mov     x3, x21
    add     x4, sp, #(L + 16)
    bl      lantern_get_committee_count_per_slot
    cbnz    x0, 7f
    str     xzr, [sp, #(L + 24)]
1:  ldr     x9, [sp, #(L + 24)]
    ldr     x10, [sp, #(L + 16)]
    cmp     x9, x10
    b.hs    3f
    LDQ     x9, x20, BeaconState_validators + 8
    SCRATCH_GIVE x21, x22, 2, x9
    lsl     x10, x9, #3
    add     x10, x10, #LIST_FIXED
    str     x10, [x24]
    mov     x0, x20                         /* get_beacon_committee(head_state, head_block.slot, index) */
    add     x1, sp, #L
    add     x2, sp, #(L + 24)
    ldr     x3, [x19, #(Store_config + CONFIG_COMMITTEE_CACHE)]
    mov     x4, x21
    mov     x5, x24
    bl      lantern_get_beacon_committee
    cbnz    x0, 7f
    ldr     x10, [x24, #LIST_COUNT]
    add     x9, x24, #LIST_FIXED
    ldr     x11, [x23, #LIST_COUNT]
    add     x12, x23, #LIST_FIXED
    add     x12, x12, x11, lsl #3
    add     x11, x11, x10
    str     x11, [x23, #LIST_COUNT]
2:  cbz     x10, 21f
    ldr     x13, [x9], #8
    str     x13, [x12], #8
    sub     x10, x10, #1
    b       2b
21: ldr     x9, [sp, #(L + 24)]
    add     x9, x9, #1
    str     x9, [sp, #(L + 24)]
    b       1b
3:  mov     x1, x23
    mov     x0, #LANTERN_OK
7:  LEAVE 32
END_FUNCTION lantern_boost_committee

/*
 * notify_ptc_messages(store x0, state x1, body x2): with x3 0, the checks of its on_payload_attestation_message
 * calls, as a status (LANTERN_OK, or the spec failure of the first that fails); with x3 1, their votes.
 * x19 store, x20 state, x21 payload attestation, x22 left, x23 write, x24 PTC, x25 the node, x26 k.
 */
LOCAL_FUNCTION lantern_notify_ptc_messages
    ENTER 128
    mov     x19, x0
    mov     x20, x1
    mov     x23, x3
    PART    x21, x22, x2, BeaconBlockBody_payload_attestations
    LDQ     x9, x20, BeaconState_slot       /* state.slot == 0: return */
    cbz     x9, 6f
1:  cbz     x22, 6f
    mov     x0, x20                         /* get_indexed_payload_attestation: ptc = get_ptc(state, data.slot) */
    ldr     x1, [x21, #(PayloadAttestation_data + PayloadAttestationData_slot)]
    add     x2, x19, #Store_config
    PTC_ADDRESS 160
    cbnz    x0, 7f
    mov     x24, x1
    add     x9, x21, #PayloadAttestation_aggregation_bits   /* an attesting index: on_payload_attestation_message */
    mov     x10, #0
    mov     x11, #0
11: ldrb    w12, [x9, x10]
    orr     x11, x11, x12
    add     x10, x10, #1
    cmp     x10, #(PTC_SIZE / 8)
    b.lo    11b
    cbz     x11, 5f
    mov     x0, x19                         /* assert data.beacon_block_root in store.block_states */
    add     x1, x21, #(PayloadAttestation_data + PayloadAttestationData_beacon_block_root)
    FIND_STORE_NODE (L + 0)
    cmn     x0, #1
    b.eq    8f
    NODE    x25, x19, x0
    ldr     x9, [x25, #BlockNode_slot]      /* data.slot != state.slot: return early */
    ldr     x10, [x21, #(PayloadAttestation_data + PayloadAttestationData_slot)]
    cmp     x9, x10
    b.ne    5f
    cbz     x23, 5f                         /* each index is in the PTC: it has a position */
    mov     x26, #0
2:  add     x9, x21, #PayloadAttestation_aggregation_bits
    lsr     x10, x26, #3
    ldrb    w10, [x9, x10]
    and     x11, x26, #7
    lsr     w10, w10, w11
    tbz     w10, #0, 3f
    mov     x0, x25                         /* each position of validator ptc[k] takes the vote */
    mov     x1, x24
    ldr     x2, [x24, x26, lsl #3]
    ldrb    w3, [x21, #(PayloadAttestation_data + PayloadAttestationData_payload_present)]
    ldrb    w4, [x21, #(PayloadAttestation_data + PayloadAttestationData_blob_data_available)]
    mov     x5, #1
    stp     x2, x3, [sp, #(L + 16)]
    stp     x4, x5, [sp, #(L + 32)]
    add     x2, sp, #(L + 16)
    add     x3, sp, #(L + 48)
    bl      lantern_ptc_vote
3:  add     x26, x26, #1
    cmp     x26, #PTC_SIZE
    b.lo    2b
5:  MOVQ    x9, PayloadAttestation__mem
    add     x21, x21, x9
    sub     x22, x22, #1
    b       1b
6:  mov     x0, #LANTERN_OK
7:  LEAVE 128
8:  mov     x0, #LANTERN_INVALID_UNKNOWN_BLOCK
    LEAVE 128
END_FUNCTION lantern_notify_ptc_messages

/* The bytes of the IndexedPayloadAttestation of one index that on_payload_attestation_message keeps in scratch. */
.set PAM_OWN, (IndexedPayloadAttestation__fixed + 8 + 7) / 8 * 8
/* Its scratch: that and is_valid_indexed_payload_attestation's for one index. */
.set PAM_SCRATCH, LANTERN_SCRATCH_FIXED + PAM_OWN + (24 + 48 + 7) / 8 * 8

/*
 * x19 store, x20 message, x21 is_from_block, x22 state, x23 scratch, x24 result, x25 the node, x26 PTC,
 * x27 the IndexedPayloadAttestation, x28 scratch size. Locals: L valid.
 */
SPEC_FUNCTION on_payload_attestation_message
    ENTER 144
    mov     x19, x0
    mov     x20, x1
    ldr     x21, [x2]
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    str     xzr, [x24]
    ldr     x28, [x23]
    MOVQ    x9, PAM_SCRATCH
    cmp     x28, x9
    b.lo    9f
    mov     x0, x19                         /* assert data.beacon_block_root in store.block_states */
    add     x1, x20, #(PayloadAttestationMessage_data + PayloadAttestationData_beacon_block_root)
    FIND_STORE_NODE (L + 16)
    cmn     x0, #1
    mov     x9, #LANTERN_INVALID_UNKNOWN_BLOCK
    b.eq    6f
    NODE    x25, x19, x0
    ldr     x9, [x25, #BlockNode_slot]      /* data.slot != state.slot: return early */
    ldr     x1, [x20, #(PayloadAttestationMessage_data + PayloadAttestationData_slot)]
    cmp     x9, x1
    b.ne    8f
    mov     x0, x22                         /* ptc = get_ptc(state, data.slot) */
    add     x2, x19, #Store_config
    PTC_ADDRESS 176
    mov     x9, x0
    cbnz    x0, 6f
    mov     x26, x1
    mov     x0, x25                         /* assert len(ptc_indices) > 0 */
    mov     x1, x26
    ldr     x2, [x20, #PayloadAttestationMessage_validator_index]
    mov     x3, #0
    mov     x4, #0
    mov     x5, #0
    stp     x2, x3, [sp, #(L + 16)]
    stp     x4, x5, [sp, #(L + 32)]
    add     x2, sp, #(L + 16)
    add     x3, sp, #(L + 48)
    bl      lantern_ptc_vote
    mov     x9, #LANTERN_INVALID_PAYLOAD_ATTESTATION
    ldr     x10, [sp, #(L + 48)]
    cbz     x10, 6f
    cbnz    x21, 5f
    STORE_SLOT x10, x19, 10f                /* not from a block: assert data.slot == get_current_slot(store) */
    ldr     x11, [x20, #(PayloadAttestationMessage_data + PayloadAttestationData_slot)]
    cmp     x10, x11
    b.ne    6f
    MOVQ    x9, PAM_OWN                     /* the IndexedPayloadAttestation of the one index, at the end of scratch */
    sub     x10, x28, x9
    add     x27, x23, x10
    str     x9, [x27]
    MOVQ    x11, IndexedPayloadAttestation__fixed
    str     x11, [x27, #IndexedPayloadAttestation_attesting_indices]
    mov     x12, #1
    str     x12, [x27, #(IndexedPayloadAttestation_attesting_indices + 8)]
    ldr     x12, [x20, #PayloadAttestationMessage_validator_index]
    str     x12, [x27, x11]
    add     x0, x27, #IndexedPayloadAttestation_data
    add     x1, x20, #PayloadAttestationMessage_data
    mov     x2, #PayloadAttestationData__mem
    bl      lantern_copy
    add     x0, x27, #IndexedPayloadAttestation_signature
    add     x1, x20, #PayloadAttestationMessage_signature
    mov     x2, #96
    bl      lantern_copy
    MOVQ    x9, PAM_OWN                     /* assert is_valid_indexed_payload_attestation(state, ...) */
    sub     x9, x28, x9
    str     x9, [x23]
    mov     x0, x22
    mov     x1, x27
    ldr     x2, [x19, #(Store_config + CONFIG_PUBKEY_CACHE)]
    mov     x3, x23
    add     x4, sp, #L
    bl      lantern_is_valid_indexed_payload_attestation
    CHECK_STATUS x24, 7f, 8f
    ldr     x10, [sp, #L]
    mov     x9, #LANTERN_INVALID_PAYLOAD_ATTESTATION
    cbz     x10, 6f
5:  mov     x0, x25                         /* each position takes payload_present and blob_data_available */
    mov     x1, x26
    ldr     x2, [x20, #PayloadAttestationMessage_validator_index]
    ldrb    w3, [x20, #(PayloadAttestationMessage_data + PayloadAttestationData_payload_present)]
    ldrb    w4, [x20, #(PayloadAttestationMessage_data + PayloadAttestationData_blob_data_available)]
    mov     x5, #1
    stp     x2, x3, [sp, #(L + 16)]
    stp     x4, x5, [sp, #(L + 32)]
    add     x2, sp, #(L + 16)
    add     x3, sp, #(L + 48)
    bl      lantern_ptc_vote
8:  mov     x0, #LANTERN_OK
7:  LEAVE 144
6:  str     x9, [x24]
    mov     x0, #LANTERN_OK
    LEAVE 144
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 144
10: mov     x9, #LANTERN_INVALID_OVERFLOW
    b       6b
SPEC_END on_payload_attestation_message

/* dst = the larger of the Withdrawal counts of payload p and state st. Uses x16, x17. */
.macro ENV_WCOUNT dst, p, st
    LDQ     \dst, \p, ExecutionPayload_withdrawals + 8
    LDQ     x17, \st, BeaconState_payload_expected_withdrawals + 8
    cmp     \dst, x17
    csel    \dst, \dst, x17, hs
.endm

/*
 * Locals L+160 = hash_tree_root of the Withdrawals of part ref of value; at the end of scratch x23 of size x28,
 * as a standalone value. A failure goes to 7f.
 */
.macro ENV_WROOT value, ref, out
    PART    x1, x10, \value, \ref
    mov     x9, #Withdrawal__mem
    mul     x2, x10, x9
    add     x11, x2, #LIST_FIXED
    sub     x12, x28, x11
    str     x12, [x23]
    add     x0, x23, x12
    str     x0, [sp, #(L + 160)]
    str     x11, [x0, #LIST_SIZE]
    mov     x9, #LIST_FIXED
    str     x9, [x0, #LIST_OFFSET]
    str     x10, [x0, #LIST_COUNT]
    add     x0, x0, #LIST_FIXED
    bl      lantern_copy
    ADDRESS x0, lantern_type_Withdrawals
    ldr     x1, [sp, #(L + 160)]
    mov     x2, x23
    add     x3, sp, #(\out)
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
.endm

/*
 * x19 state, x20 signed envelope, x21 options, x22 config, x23 scratch, x24 result, x25 envelope,
 * x26 payload, x27 the bid, x28 scratch size. Locals: L valid, L+8 header (BeaconBlockHeader__mem), L+120 a root,
 * L+152 time, L+160 a withdrawal list.
 */
SPEC_FUNCTION verify_execution_payload_envelope
    ENTER 176
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    str     xzr, [x24]
    ldr     x28, [x23]
    PART    x25, x9, x20, SignedExecutionPayloadEnvelope_message
    PART    x26, x9, x25, ExecutionPayloadEnvelope_payload
    PART    x27, x9, x19, BeaconState_latest_execution_payload_bid
    ENV_WCOUNT x9, x26, x19                 /* scratch: the larger withdrawal list at its end, before any check */
    mov     x10, #Withdrawal__mem
    umulh   x11, x9, x10
    cbnz    x11, 9f
    mul     x9, x9, x10
    MOVQ    x10, LANTERN_SCRATCH_FIXED + LIST_FIXED
    adds    x9, x9, x10
    b.cs    9f
    cmp     x28, x9
    b.lo    9f
    mov     x0, x19                         /* assert verify_execution_payload_envelope_signature(state, signed_envelope) */
    mov     x1, x20
    mov     x2, x22
    mov     x3, x23
    add     x4, sp, #L
    bl      lantern_verify_execution_payload_envelope_signature
    CHECK_STATUS x24, 7f, 8f
    ldr     x9, [sp, #L]
    cbz     x9, 5f
    add     x0, sp, #(L + 8)                /* header = state.latest_block_header.copy() */
    ADDQ    x1, x19, BeaconState_latest_block_header
    mov     x2, #BeaconBlockHeader__mem
    bl      lantern_copy
    str     x28, [x23]                      /* header.state_root = hash_tree_root(state) */
    mov     x0, x19
    LDQ     x1, x22, CONFIG_STATE_CACHE
    mov     x2, x23
    add     x3, sp, #(L + 8 + BeaconBlockHeader_state_root)
    bl      lantern_state_root
    cbnz    x0, 7f
    str     x28, [x23]                      /* assert envelope.beacon_block_root == hash_tree_root(header) */
    ADDRESS x0, lantern_type_BeaconBlockHeader
    add     x1, sp, #(L + 8)
    mov     x2, x23
    add     x3, sp, #(L + 120)
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
    add     x14, x25, #ExecutionPayloadEnvelope_beacon_block_root
    add     x15, sp, #(L + 120)
    NE32    x14, x15, 5f
    add     x14, x25, #ExecutionPayloadEnvelope_parent_beacon_block_root    /* == latest_block_header.parent_root */
    add     x15, sp, #(L + 8 + BeaconBlockHeader_parent_root)
    NE32    x14, x15, 5f
    ldr     x9, [x25, #ExecutionPayloadEnvelope_builder_index]  /* consistency with the committed bid */
    ldr     x10, [x27, #ExecutionPayloadBid_builder_index]
    cmp     x9, x10
    b.ne    5f
    add     x14, x26, #ExecutionPayload_prev_randao
    add     x15, x27, #ExecutionPayloadBid_prev_randao
    NE32    x14, x15, 5f
    ldr     x9, [x26, #ExecutionPayload_gas_limit]
    ldr     x10, [x27, #ExecutionPayloadBid_gas_limit]
    cmp     x9, x10
    b.ne    5f
    add     x14, x26, #ExecutionPayload_block_hash
    add     x15, x27, #ExecutionPayloadBid_block_hash
    NE32    x14, x15, 5f
    str     x28, [x23]                      /* hash_tree_root(envelope.execution_requests) == bid.execution_requests_root */
    ADDRESS x0, lantern_type_ExecutionRequests
    PART    x1, x9, x25, ExecutionPayloadEnvelope_execution_requests
    mov     x2, x23
    add     x3, sp, #(L + 120)
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
    add     x14, x27, #ExecutionPayloadBid_execution_requests_root
    add     x15, sp, #(L + 120)
    NE32    x14, x15, 5f
    ldr     x9, [x26, #ExecutionPayload_slot_number]    /* payload.slot_number == state.slot */
    LDQ     x10, x19, BeaconState_slot
    cmp     x9, x10
    b.ne    5f
    add     x14, x26, #ExecutionPayload_parent_hash     /* payload.parent_hash == state.latest_block_hash */
    ADDQ    x15, x19, BeaconState_latest_block_hash
    NE32    x14, x15, 5f
    ADDQ    x0, x19, BeaconState_genesis_time   /* payload.timestamp == compute_time_at_slot(state.genesis_time, state.slot) */
    ADDQ    x1, x19, BeaconState_slot
    mov     x2, x22
    add     x3, sp, #(L + 152)
    bl      lantern_compute_time_at_slot
    cbnz    x0, 6f
    ldr     x9, [x26, #ExecutionPayload_timestamp]
    ldr     x10, [sp, #(L + 152)]
    cmp     x9, x10
    b.ne    5f
    ENV_WROOT x26, ExecutionPayload_withdrawals, L + 120    /* hash_tree_root(payload.withdrawals) */
    ENV_WROOT x19, BeaconState_payload_expected_withdrawals, L + 8  /* == hash_tree_root(state.payload_expected_withdrawals) */
    add     x14, sp, #(L + 8)
    add     x15, sp, #(L + 120)
    NE32    x14, x15, 5f
    ldr     x9, [x21, #BlockOptions_payload_status]     /* assert execution_engine.verify_and_notify_new_payload(...) */
    cmp     x9, #PAYLOAD_STATUS_INVALIDATED
    mov     x0, #LANTERN_INVALID_PAYLOAD
    b.eq    6f
8:  mov     x0, #LANTERN_OK
7:  LEAVE 176
5:  mov     x0, #LANTERN_INVALID_ENVELOPE
6:  str     x0, [x24]
    mov     x0, #LANTERN_OK
    LEAVE 176
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 176
SPEC_END verify_execution_payload_envelope

/* x19 store, x20 signed envelope, x21 state, x22 options, x23 scratch, x24 result, x25 the node. */
SPEC_FUNCTION on_execution_payload_envelope
    ENTER (0 + 64)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    str     xzr, [x24]
    PART    x9, x10, x20, SignedExecutionPayloadEnvelope_message
    mov     x0, x19                         /* assert envelope.beacon_block_root in store.block_states */
    add     x1, x9, #ExecutionPayloadEnvelope_beacon_block_root
    FIND_STORE_NODE (L + 0)
    cmn     x0, #1
    mov     x9, #LANTERN_INVALID_UNKNOWN_BLOCK
    b.eq    6f
    NODE    x25, x19, x0
    ldr     x10, [x25, #BlockNode_payload_parent]   /* the payload it builds on is not INVALIDATED (optimistic sync) */
    cmn     x10, #1
    b.eq    1f
    NODE    x11, x19, x10
    ldr     x11, [x11, #BlockNode_payload_status]
    cmp     x11, #PAYLOAD_STATUS_INVALIDATED
    mov     x9, #LANTERN_INVALID_PARENT_PAYLOAD
    b.eq    6f
1:  ldr     x10, [x22, #BlockOptions_data_available]    /* assert is_data_available(envelope.beacon_block_root) */
    mov     x9, #LANTERN_INVALID_DATA_UNAVAILABLE
    cbz     x10, 6f
    mov     x0, x21                         /* verify_execution_payload_envelope(state, signed_envelope, EXECUTION_ENGINE) */
    mov     x1, x20
    mov     x2, x22
    add     x3, x19, #Store_config
    mov     x4, x23
    mov     x5, x24
    bl      lantern_verify_execution_payload_envelope
    cbnz    x0, 7f
    ldr     x9, [x24]
    cbnz    x9, 8f
    mov     x9, #1                          /* store.payloads[envelope.beacon_block_root] = envelope */
    str     x9, [x25, #BlockNode_payload_verified]
    ldr     x9, [x25, #BlockNode_payload_status]
    cmp     x9, #PAYLOAD_STATUS_NOT_VALIDATED
    b.ne    8f
    ldr     x9, [x22, #BlockOptions_payload_status]     /* the execution engine's answer */
    str     x9, [x25, #BlockNode_payload_status]
    cbnz    x9, 8f                          /* VALID: so are the NOT_VALIDATED payloads it builds on */
    ldr     x10, [x25, #BlockNode_payload_parent]
2:  cmn     x10, #1
    b.eq    8f
    NODE    x11, x19, x10
    ldr     x12, [x11, #BlockNode_payload_status]
    cmp     x12, #PAYLOAD_STATUS_NOT_VALIDATED
    b.ne    8f
    str     xzr, [x11, #BlockNode_payload_status]
    ldr     x10, [x11, #BlockNode_payload_parent]
    b       2b
8:  mov     x0, #LANTERN_OK
7:  LEAVE (0 + 64)
6:  str     x9, [x24]
    mov     x0, #LANTERN_OK
    LEAVE (0 + 64)
SPEC_END on_execution_payload_envelope
.endif

/* ---------------------------------------------------------------- Data availability */

.if FORK == FORK_DENEB || FORK == FORK_ELECTRA
/*
 * (blob_kzg_commitments, blobs, proofs, settings, scratch, out): verify_blob_kzg_proof_batch of the blobs
 * and proofs that retrieve_blobs_and_proofs gave. Locals: sp+16 out.
 */
SPEC_FUNCTION is_data_available
    FRAME 16
    str     x5, [sp, #16]
    mov     x9, x0
    mov     x10, x2
    mov     x0, x3                          /* asm-crypto: settings, blobs, commitments, proofs, scratch, valid */
    mov     x2, x9
    mov     x3, x10
    CALL_GLOBAL crypto_kzg_verify_blob_kzg_proof_batch
    cmp     x0, #CRYPTO_BUFFER_TOO_SMALL
    b.eq    9f
    cbz     x0, 8f
    ldr     x9, [sp, #16]                   /* a KZG input that fails its checks: the spec's exception, not available */
    str     xzr, [x9]
8:  mov     x0, #LANTERN_OK
    UNFRAME 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    UNFRAME 16
SPEC_END is_data_available
.endif

.if FORK >= FORK_GLOAS
/* Gloas (sidecar x0, bid x1, out x2): the bid's blob_kzg_commitments are the commitments. */
SPEC_LEAF verify_data_column_sidecar
    str     xzr, [x2]
    ldr     x9, [x0, #DataColumnSidecar_index]      /* sidecar.index < NUMBER_OF_COLUMNS */
    cmp     x9, #NUMBER_OF_COLUMNS
    b.hs    8f
    LDQ     x9, x0, DataColumnSidecar_column + 8
    cbz     x9, 8f                          /* a sidecar for zero blobs is invalid */
    LDQ     x10, x1, ExecutionPayloadBid_blob_kzg_commitments + 8
    cmp     x9, x10                         /* as many cells as commitments */
    b.ne    8f
    LDQ     x10, x0, DataColumnSidecar_kzg_proofs + 8
    cmp     x9, x10                         /* as many cells as proofs */
    b.ne    8f
    mov     x9, #1
    str     x9, [x2]
8:  RETURN_OK
SPEC_END verify_data_column_sidecar
.endif

.if FORK >= FORK_FULU
.if FORK == FORK_FULU
/* x19 sidecar, x20 config, x21 out. Locals: L epoch, L+8 blob parameters (16). */
SPEC_FUNCTION verify_data_column_sidecar
    ENTER 32
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    str     xzr, [x21]
    ldr     x9, [x19, #DataColumnSidecar_index]     /* sidecar.index < NUMBER_OF_COLUMNS */
    cmp     x9, #NUMBER_OF_COLUMNS
    b.hs    8f
    LDQ     x9, x19, DataColumnSidecar_kzg_commitments + 8
    cbz     x9, 8f                          /* a sidecar for zero blobs is invalid */
    LDQ     x10, x19, DataColumnSidecar_signed_block_header + SignedBeaconBlockHeader_message + BeaconBlockHeader_slot
    lsr     x10, x10, #LOG2_SLOTS_PER_EPOCH
    str     x10, [sp, #L]
    add     x0, sp, #L                      /* get_blob_parameters(epoch).max_blobs_per_block */
    mov     x1, x20
    add     x2, sp, #(L + 8)
    bl      lantern_get_blob_parameters
    LDQ     x9, x19, DataColumnSidecar_kzg_commitments + 8
    ldr     x10, [sp, #(L + 16)]
    cmp     x9, x10
    b.hi    8f
    LDQ     x10, x19, DataColumnSidecar_column + 8
    cmp     x10, x9
    b.ne    8f
    LDQ     x10, x19, DataColumnSidecar_kzg_proofs + 8
    cmp     x10, x9
    b.ne    8f
    mov     x9, #1
    str     x9, [x21]
8:  mov     x0, #LANTERN_OK
    LEAVE 32
SPEC_END verify_data_column_sidecar
.endif

/* A list of x23 entries of stride bytes at the end of scratch x21, below x28: reg = its address. Uses x9, x10. */
.macro DA_LIST reg, stride
    MOVQ    x9, \stride
    mul     x9, x23, x9
    add     x9, x9, #LIST_FIXED
    sub     x28, x28, x9
    add     \reg, x21, x28
    mov     x10, #LIST_FIXED
    stp     x9, x10, [\reg]
    str     x23, [\reg, #LIST_COUNT]
.endm

/*
 * x19 sidecar, x20 settings, x21 scratch, x22 out, x23 n, x24 commitments, x25 cell indices,
 * x26 cells, x27 proofs, x28 scratch size left. Locals: L valid, L+8 gloas: the bid.
 * Fulu (sidecar, settings, scratch, out); gloas (sidecar, bid, settings, scratch, out).
 */
SPEC_FUNCTION verify_data_column_sidecar_kzg_proofs
    ENTER 16
    mov     x19, x0
.if FORK >= FORK_GLOAS
    str     x1, [sp, #(L + 8)]
    mov     x20, x2
    mov     x21, x3
    mov     x22, x4
    str     xzr, [x22]
    LDQ     x23, x1, ExecutionPayloadBid_blob_kzg_commitments + 8
.else
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    str     xzr, [x22]
    LDQ     x23, x19, DataColumnSidecar_kzg_commitments + 8
.endif
    MOVQ    x9, DA_SCRATCH_PER_BLOB
    umulh   x10, x23, x9
    cbnz    x10, 9f
    mul     x9, x23, x9
    MOVQ    x10, DA_SCRATCH_FIXED
    adds    x9, x9, x10
    b.cs    9f
    ldr     x28, [x21]
    cmp     x28, x9
    b.lo    9f
    DA_LIST x24, 48                         /* commitments_bytes = sidecar.kzg_commitments; gloas: the bid's */
    DA_LIST x25, 8                          /* cell_indices = [sidecar.index] * len(sidecar.column) */
    DA_LIST x26, CRYPTO_KZG_CELL_SIZE       /* cells = sidecar.column */
    DA_LIST x27, 48                         /* proofs_bytes = sidecar.kzg_proofs */
    add     x0, x24, #LIST_FIXED
.if FORK >= FORK_GLOAS
    ldr     x9, [sp, #(L + 8)]
    PART    x1, x2, x9, ExecutionPayloadBid_blob_kzg_commitments
.else
    PART    x1, x2, x19, DataColumnSidecar_kzg_commitments
.endif
    mov     x9, #48
    mul     x2, x2, x9
    bl      lantern_copy
    ldr     x9, [x19, #DataColumnSidecar_index]
    add     x10, x25, #LIST_FIXED
    mov     x11, x23
1:  cbz     x11, 2f
    str     x9, [x10], #8
    sub     x11, x11, #1
    b       1b
2:  add     x0, x26, #LIST_FIXED
    PART    x1, x2, x19, DataColumnSidecar_column
    lsl     x2, x2, #11
    bl      lantern_copy
    add     x0, x27, #LIST_FIXED
    PART    x1, x2, x19, DataColumnSidecar_kzg_proofs
    mov     x9, #48
    mul     x2, x2, x9
    bl      lantern_copy
    str     x28, [x21]                      /* asm-crypto's scratch: the front */
    mov     x0, x20
    mov     x1, x24
    mov     x2, x25
    mov     x3, x26
    mov     x4, x27
    mov     x5, x21
    add     x6, sp, #L
    CALL_GLOBAL crypto_kzg_verify_cell_kzg_proof_batch
    cmp     x0, #CRYPTO_BUFFER_TOO_SMALL
    b.eq    9f
    cbnz    x0, 8f                          /* an input that does not decode: the spec raises */
    ldr     x9, [sp, #L]
    str     x9, [x22]
8:  mov     x0, #LANTERN_OK
    LEAVE 16
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
SPEC_END verify_data_column_sidecar_kzg_proofs

.if CRYPTO_KZG_CELL_SIZE != 2048
.error "lantern_verify_data_column_sidecar_kzg_proofs sizes cells with a shift by 11"
.endif
.endif

.if FORK == FORK_FULU

/*
 * x19 sidecar, x20 settings, x21 config, x22 scratch, x23 out, x24 sidecars left, x25 scratch size,
 * x26 beacon_block_root. Locals: L the header's root (32).
 */
SPEC_FUNCTION is_data_available
    ENTER 32
    mov     x26, x0
    PART    x19, x24, x1, 8                 /* a standalone list: its PartRef at 8 */
    mov     x20, x2
    mov     x21, x3
    mov     x22, x4
    mov     x23, x5
    ldr     x25, [x22]
    mov     x9, #1                          /* all([]) is True */
    str     x9, [x23]
1:  cbz     x24, 8f
    str     x25, [x22]                      /* hash_tree_root(column_sidecar.signed_block_header.message) == beacon_block_root */
    ADDRESS x0, lantern_type_BeaconBlockHeader
    add     x1, x19, #(DataColumnSidecar_signed_block_header + SignedBeaconBlockHeader_message)
    mov     x2, x22
    add     x3, sp, #L
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 9f
    add     x9, sp, #L
    NE32    x9, x26, 6f
    mov     x0, x19                         /* and verify_data_column_sidecar(column_sidecar) */
    mov     x1, x21
    mov     x2, x23
    bl      lantern_verify_data_column_sidecar
    ldr     x9, [x23]
    cbz     x9, 8f
    str     x25, [x22]                      /* and verify_data_column_sidecar_inclusion_proof(column_sidecar) */
    mov     x0, x19
    mov     x1, x22
    mov     x2, x23
    bl      lantern_verify_data_column_sidecar_inclusion_proof
    cbnz    x0, 7f
    ldr     x9, [x23]
    cbz     x9, 8f
    str     x25, [x22]                      /* and verify_data_column_sidecar_kzg_proofs(column_sidecar) */
    mov     x0, x19
    mov     x1, x20
    mov     x2, x22
    mov     x3, x23
    bl      lantern_verify_data_column_sidecar_kzg_proofs
    cbnz    x0, 7f
    ldr     x9, [x23]
    cbz     x9, 8f
    ldr     x9, [x19]
    add     x19, x19, x9
    sub     x24, x24, #1
    b       1b
6:  str     xzr, [x23]
8:  mov     x0, #LANTERN_OK
7:  str     x25, [x22]
    LEAVE 32
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    b       7b
SPEC_END is_data_available
.endif
