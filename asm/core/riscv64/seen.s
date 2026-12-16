/*
 * Sizing, making, growing and pruning Seen, RISC-V: it reads no fork's layouts.
 * Requirements: docs/reference/networking.md.
 */

.if SeenKey__mem != 32 || SeenBits__mem != 320 || SeenBlock__mem != 48 || SeenRoot__mem != 128 || SEEN_BITS_BYTES * 8 < MAX_VALIDATORS_PER_COMMITTEE || SEEN_BITS_BYTES * 8 < SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT
.error "the gossip code assumes the Seen layouts of include/lantern.inc"
.endif

/* Copy the entries of stride bytes of part ref of seen s1 into out s3, and set the part's count. Uses s4. */
.macro SEEN_PART_COPY ref, stride
    PART    a1, s4, s1, \ref
    LDQ     a0, s3, \ref
    add     a0, s3, a0
    li      t0, \stride
    mul     a2, s4, t0
    call    lantern_copy
    STQ     s4, s3, (\ref) + 8
.endm

/* dst = the slots of the index of a Seen of keys keys: the smallest power of two at or above 2 * keys. Uses t. */
.macro SEEN_SLOTS dst, keys, t
    slli    \t, \keys, 1
    li      \dst, 1
100: bgeu   \dst, \t, 101f
    slli    \dst, \dst, 1
    j       100b
101:
.endm

LEAF lantern_seen_size
    ld      t0, SeenRoom_keys(a0)
    ld      t1, SeenRoom_bits(a0)
    ld      t2, SeenRoom_blocks(a0)
    ld      t3, SeenRoom_header_bytes(a0)
    li      t4, SEEN_FIXED
    srli    t5, t0, 31                      # below SEEN_KEYS_MAX: the index, 4 bytes a slot, whole words
    bnez    t5, 9f
    SEEN_SLOTS t5, t0, t6
    slli    t5, t5, 2
    addi    t5, t5, 7
    andi    t5, t5, -8
    add     t4, t4, t5
    slli    t5, t0, 5                       # keys * 32
    add     t4, t4, t5
    li      t5, SeenBits__mem
    mulhu   t6, t1, t5
    bnez    t6, 9f
    mul     t5, t1, t5
    add     t6, t4, t5
    bltu    t6, t4, 9f
    mv      t4, t6
    li      t5, SeenBlock__mem
    mulhu   t6, t2, t5
    bnez    t6, 9f
    mul     t5, t2, t5
    add     t6, t4, t5
    bltu    t6, t4, 9f
    add     t5, t6, t3
    bltu    t5, t6, 9f
    ld      t2, SeenRoom_roots(a0)          # roots * 128
    srli    t6, t2, (64 - 7)
    bnez    t6, 9f
    slli    t2, t2, 7
    add     t6, t5, t2
    bltu    t6, t5, 9f
    mv      t5, t6
    sd      t5, 0(a1)
    li      a0, LANTERN_OK
    ret
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_seen_size

/* Locals: sp+0 room, sp+8 seen, sp+16 size. */
FUNCTION lantern_seen_init
    FRAME 32
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    addi    a1, sp, 16
    call    lantern_seen_size
    bnez    a0, 9f
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    ld      t0, 16(sp)
    ld      t1, 0(a1)
    bltu    t1, t0, 9f
    ld      t1, SeenRoom_keys(a0)           # each part empty, at the offsets of room's capacities: the index
    SEEN_SLOTS t2, t1, t3
    sd      t2, (Seen_index + 8)(a1)
    li      t0, SEEN_FIXED
    sd      t0, Seen_index(a1)
    slli    t2, t2, 2
    addi    t2, t2, (SEEN_FIXED + 7)
    andi    t0, t2, -8
    sd      t0, Seen_keys(a1)
    sd      zero, (Seen_keys + 8)(a1)
    ld      t1, SeenRoom_keys(a0)
    slli    t1, t1, 5
    add     t0, t0, t1
    sd      t0, Seen_bits(a1)
    sd      zero, (Seen_bits + 8)(a1)
    ld      t1, SeenRoom_bits(a0)
    li      t2, SeenBits__mem
    mul     t1, t1, t2
    add     t0, t0, t1
    sd      t0, Seen_blocks(a1)
    sd      zero, (Seen_blocks + 8)(a1)
    ld      t1, SeenRoom_blocks(a0)
    li      t2, SeenBlock__mem
    mul     t1, t1, t2
    add     t0, t0, t1
    sd      t0, Seen_roots(a1)
    sd      zero, (Seen_roots + 8)(a1)
    ld      t1, SeenRoom_roots(a0)
    slli    t1, t1, 7
    add     t0, t0, t1
    sd      t0, Seen_headers(a1)
    sd      zero, (Seen_headers + 8)(a1)
    sd      zero, Seen_header_bytes(a1)
    ld      t0, 0(a1)                       # every byte of the parts zero
    addi    a0, a1, SEEN_FIXED
    addi    a1, t0, -SEEN_FIXED
    ZERO_SPAN a0, a1, (8 + 32)
    li      a0, LANTERN_OK
    UNFRAME 32
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    UNFRAME 32
END_FUNCTION lantern_seen_init

/* s1 seen, s2 room, s3 out, s4 count. */
FUNCTION lantern_seen_copy
    ENTER 0
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    ld      t0, SeenRoom_keys(s2)           # each capacity holds what seen holds
    ld      t1, (Seen_keys + 8)(s1)
    bltu    t0, t1, 9f
    ld      t0, SeenRoom_bits(s2)
    ld      t1, (Seen_bits + 8)(s1)
    bltu    t0, t1, 9f
    ld      t0, SeenRoom_blocks(s2)
    ld      t1, (Seen_blocks + 8)(s1)
    bltu    t0, t1, 9f
    ld      t0, SeenRoom_header_bytes(s2)
    ld      t1, Seen_header_bytes(s1)
    bltu    t0, t1, 9f
    ld      t0, SeenRoom_roots(s2)
    ld      t1, (Seen_roots + 8)(s1)
    bltu    t0, t1, 9f
    mv      a0, s2
    mv      a1, s3
    call    lantern_seen_init
    bnez    a0, 7f
    SEEN_PART_COPY Seen_keys, SeenKey__mem
    SEEN_PART_COPY Seen_bits, SeenBits__mem
    SEEN_PART_COPY Seen_blocks, SeenBlock__mem
    SEEN_PART_COPY Seen_roots, SeenRoot__mem
    SEEN_PART_COPY Seen_headers, 0
    ld      a1, Seen_headers(s1)            # the headers: their bytes in use
    add     a1, s1, a1
    ld      a0, Seen_headers(s3)
    add     a0, s3, a0
    ld      a2, Seen_header_bytes(s1)
    sd      a2, Seen_header_bytes(s3)
    call    lantern_copy
    mv      a0, s3                          # the index of its keys
    call    lantern_seen_index
7:  LEAVE 0
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 0
END_FUNCTION lantern_seen_copy

/* Locals: sp+0 seen, sp+8 root, sp+16 payload_status, sp+24 slot. */
FUNCTION lantern_seen_add_block
    FRAME 96
    ld      a2, 0(a2)
    ld      a3, 0(a3)
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    sd      a3, 24(sp)
    FIND_ROOT_ROW lantern_seen_find_block, Seen_blocks, SeenBlock__mem, 32
    bnez    a0, 2f
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    PART    t0, t1, a0, Seen_blocks         # room for one more
    ld      t2, Seen_roots(a0)
    ld      t3, Seen_blocks(a0)
    sub     t2, t2, t3
    li      t3, SeenBlock__mem
    divu    t2, t2, t3
    bgeu    t1, t2, 9f
    mul     t2, t1, t3
    add     t0, t0, t2
    addi    t1, t1, 1
    sd      t1, (Seen_blocks + 8)(a0)
    COPY32  t0, a1
    mv      a0, t0
2:  ld      a2, 16(sp)
    sd      a2, SeenBlock_payload_status(a0)
    ld      a2, 24(sp)
    sd      a2, SeenBlock_slot(a0)
    li      a0, LANTERN_OK
    UNFRAME 96
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    UNFRAME 96
END_FUNCTION lantern_seen_add_block

.if SLOTS_PER_EPOCH == 32
.set SEEN_EPOCH_SHIFT, 5
.elseif SLOTS_PER_EPOCH == 8
.set SEEN_EPOCH_SHIFT, 3
.else
.error "unsupported SLOTS_PER_EPOCH for lantern_seen_floors"
.endif

/* StoreTimeView and a writable three-word result. The same restoring
 * division as the Store slot helper gives zero before genesis or at zero
 * duration. Keep four epochs, two sync slots and saturate the finalized slot. */
LOCAL_FUNCTION lantern_seen_floors
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    li      t5, 0
    ld      t0, StoreTimeView_time_ms(a0)
    ld      t1, StoreTimeView_genesis_time_ms(a0)
    bltu    t0, t1, 3f
    sub     t0, t0, t1
    ld      t1, StoreTimeView_slot_duration_ms(a0)
    beqz    t1, 3f
    li      t2, 0
    li      t3, 64
    # Consume one numerator bit and append one quotient bit each round.
1:  srli    t4, t0, 63
    slli    t0, t0, 1
    slli    t2, t2, 1
    add     t2, t2, t4
    slli    t5, t5, 1
    bltu    t2, t1, 2f
    sub     t2, t2, t1
    addi    t5, t5, 1
2:  addi    t3, t3, -1
    bnez    t3, 1b
3:  li      t2, 0
    beq     t5, zero, 4f
    addi    t2, t5, -1
4:  srli    t3, t5, SEEN_EPOCH_SHIFT
    li      t4, SEEN_EPOCHS - 1
    bgeu    t3, t4, 5f
    li      t3, SEEN_EPOCHS - 1
5:  sub     t3, t3, t4
    ld      t0, (Store_finalized_checkpoint - Store_time_ms)(a0)
    slli    t1, t0, SEEN_EPOCH_SHIFT
    srli    t0, t0, (64 - SEEN_EPOCH_SHIFT)
    beq     t0, zero, 6f
    li      t1, -1
6:  sd      t3, 0(a1)
    sd      t2, 8(a1)
    sd      t1, 16(a1)
    li      a0, 0
    ret
    .option pop
END_FUNCTION lantern_seen_floors

/*
 * (seen, store): networking.md. s1 seen, s2 store, s4 the first epoch kept, s5 the first sync slot kept, s6
 * the finalized slot; t3 the entry read, a2 the entry written, t4 the entries left; for roots s7, s9, s8.
 */
FUNCTION lantern_seen_prune
    ENTER 80
    mv      s1, a0
    mv      s2, a1
    addi    a0, s2, Store_time_ms
    addi    a1, sp, L
    call    lantern_seen_floors
    ld      s4, L(sp)
    ld      s5, (L + 8)(sp)
    ld      s6, (L + 16)(sp)
    PART    t3, t4, s1, Seen_keys           # the keys that stay, moved down; zero after them
    mv      a2, t3
1:  beqz    t4, 19f
    ld      t0, 0(t3)
    ld      t1, 8(t3)
    li      t2, SEEN_ATTESTATION
    beq     t0, t2, 11f
    li      t2, SEEN_AGGREGATOR_EPOCH
    beq     t0, t2, 11f
    li      t2, SEEN_DATA_COLUMN
    beq     t0, t2, 12f
    li      t2, SEEN_BLOB_SIDECAR
    beq     t0, t2, 12f
    li      t2, SEEN_PROPOSER_SLOT
    beq     t0, t2, 12f
    li      t2, SEEN_SYNC_CONTRIBUTION
    beq     t0, t2, 13f
    li      t2, SEEN_PAYLOAD_ATTESTATION
    beq     t0, t2, 13f
    li      t2, SEEN_SYNC_MESSAGE
    bne     t0, t2, 15f
13: bltu    t1, s5, 16f                     # a sync or payload attestation slot: kept from s - 1
    j       15f
11: bltu    t1, s4, 16f                     # an epoch: kept from the first epoch kept
    j       15f
12: bgeu    s6, t1, 16f                     # a block's slot: kept above the finalized slot
15: beq     t3, a2, 17f
    ld      t0, 0(t3)
    ld      t1, 8(t3)
    ld      t2, 16(t3)
    ld      t5, 24(t3)
    sd      t0, 0(a2)
    sd      t1, 8(a2)
    sd      t2, 16(a2)
    sd      t5, 24(a2)
17: addi    a2, a2, SeenKey__mem
16: addi    t3, t3, SeenKey__mem
    addi    t4, t4, -1
    j       1b
19: ld      t0, Seen_keys(s1)
    add     t0, s1, t0
    sub     t1, a2, t0
    srli    t1, t1, 5
    ld      t2, (Seen_keys + 8)(s1)
    sd      t1, (Seen_keys + 8)(s1)
    sub     a1, t2, t1
    slli    a1, a1, 5
    mv      a0, a2
    ZERO_SPAN a0, a1, .Lframe_padding
    mv      a0, s1                          # the index of the keys that stay
    call    lantern_seen_index
    PART    t3, t4, s1, Seen_bits           # the bits that stay, moved down; zero after them
    mv      a2, t3
2:  beqz    t4, 29f
    ld      t0, SeenBits_kind(t3)
    li      t2, SEEN_AGGREGATE
    bne     t0, t2, 21f
    ld      t1, SeenBits_b(t3)              # an aggregate: its target epoch kept from the first epoch kept
    bltu    t1, s4, 26f
    j       25f
21: li      t2, SEEN_CONTRIBUTION
    bne     t0, t2, 25f
    ld      t1, SeenBits_a(t3)              # a contribution: its slot kept from s - 1
    bltu    t1, s5, 26f
25: beq     t3, a2, 27f
    li      t5, 0
24: add     t0, t3, t5
    ld      t1, 0(t0)
    ld      t2, 8(t0)
    add     t0, a2, t5
    sd      t1, 0(t0)
    sd      t2, 8(t0)
    addi    t5, t5, 16
    li      t0, SeenBits__mem
    bltu    t5, t0, 24b
27: addi    a2, a2, SeenBits__mem
26: addi    t3, t3, SeenBits__mem
    addi    t4, t4, -1
    j       2b
29: ld      t0, Seen_bits(s1)
    add     t0, s1, t0
    sub     t1, a2, t0
    li      t2, SeenBits__mem
    divu    t1, t1, t2
    ld      t3, (Seen_bits + 8)(s1)
    sd      t1, (Seen_bits + 8)(s1)
    sub     a1, t3, t1
    mul     a1, a1, t2
    mv      a0, a2
    ZERO_SPAN a0, a1, .Lframe_padding
    PART    s7, s8, s1, Seen_roots          # the roots that stay, moved down; zero after them
    mv      s9, s7
3:  beqz    s8, 39f
    ld      t0, SeenRoot_kind(s7)
    ld      t1, SeenRoot_keep(s7)
    li      t2, SEEN_ROOT_PAYLOAD
    bleu    t0, t2, 31f
    bltu    t1, s5, 36f                     # a bid count, best bid or preferences: kept from s - 1
    j       35f
31: bgeu    t1, s6, 35f                     # a column, envelope or payload: kept from f,
    PART    a0, a4, s2, Store_blocks
    mv      a1, sp
    li      a5, BlockNode__mem
    sd      a4, 48(a1)
    sd      a5, 40(a1)
    beq     t0, t2, 32f
    PART    a2, a6, s1, Seen_blocks
    addi    a7, s7, SeenRoot_root
    li      a5, SeenBlock__mem
    j       33f
32: addi    a2, a0, BlockNode_parent_block_hash
    addi    a0, a0, BlockNode_block_hash
    mv      a6, a4
    addi    a7, s7, SeenRoot_hash
33: bnez    a4, 38f
    mv      a0, a2
38: add     a4, a4, a6
    sd      a4, 32(a1)
    sd      a5, 56(a1)
    .irp    off, 0, 8, 16, 24
    ld      t1, \off(a7)
    sd      t1, \off(a1)
    .endr
    addi    a3, a1, 64
    call    lantern_seen_known
    ld      t1, 64(sp)
    li      t2, -1
    beq     t1, t2, 36f
35: beq     s7, s9, 37f
    li      t5, 0
34: add     t0, s7, t5
    ld      t1, 0(t0)
    ld      t2, 8(t0)
    add     t0, s9, t5
    sd      t1, 0(t0)
    sd      t2, 8(t0)
    addi    t5, t5, 16
    li      t0, SeenRoot__mem
    bltu    t5, t0, 34b
37: addi    s9, s9, SeenRoot__mem
36: addi    s7, s7, SeenRoot__mem
    addi    s8, s8, -1
    j       3b
39: ld      t0, Seen_roots(s1)
    add     t0, s1, t0
    sub     t1, s9, t0
    srli    t1, t1, 7
    ld      t2, (Seen_roots + 8)(s1)
    sd      t1, (Seen_roots + 8)(s1)
    sub     a1, t2, t1
    slli    a1, a1, 7
    mv      a0, s9
    ZERO_SPAN a0, a1, .Lframe_padding
    li      a0, LANTERN_OK
    LEAVE 80
END_FUNCTION lantern_seen_prune

/* Search the two strided root views selected by prune. The query holds
 * the key, total count, first stride, split index and second stride.
 * The first argument points to row zero even when the first view is empty. */
LOCAL_FUNCTION lantern_seen_known
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    li      t0, 0
1:  ld      t1, 32(a1)
    bltu    t0, t1, 2f
    li      t0, -1
    sd      t0, 0(a3)
    .option pop
    li      a0, 0
    ret
    .option push
    .option norvc
2:  ld      t1, 0(a0)
    ld      t2, 0(a1)
    xor     t1, t1, t2
    ld      t2, 8(a0)
    ld      t3, 8(a1)
    xor     t2, t2, t3
    or      t1, t1, t2
    ld      t2, 16(a0)
    ld      t3, 16(a1)
    xor     t2, t2, t3
    or      t1, t1, t2
    ld      t2, 24(a0)
    ld      t3, 24(a1)
    xor     t2, t2, t3
    or      t1, t1, t2
    bne     t1, zero, 3f
    sd      t0, 0(a3)
    .option pop
    li      a0, 0
    ret
    .option push
    .option norvc
3:  addi    t0, t0, 1
    ld      t1, 48(a1)
    bltu    t0, t1, 4f
    beq     t0, t1, 5f
    ld      t1, 56(a1)
    add     a0, a0, t1
    bne     t0, zero, 1b
4:  ld      t1, 40(a1)
    add     a0, a0, t1
    bne     t0, zero, 1b
5:  addi    a0, a2, 0
    bne     t0, zero, 1b
    .option pop
END_FUNCTION lantern_seen_known

/* Part ref of seen s1 takes the count at s2 + at; zero the bytes of the entries past it, of size bytes each. */
.macro SEEN_RESTORE ref, at, size
    ld      t0, \at(s2)
    ld      t1, ((\ref) + 8)(s1)
    sd      t0, ((\ref) + 8)(s1)
    bgeu    t0, t1, 107f
    sub     a1, t1, t0
    li      t2, (\size)
    mul     a1, a1, t2
    mul     t0, t0, t2
    ld      a0, (\ref)(s1)
    add     a0, s1, a0
    add     a0, a0, t0
    ZERO_SPAN a0, a1, (88)
107:
.endm

/* (seen, counts): networking.md. s1 seen, s2 counts. */
FUNCTION lantern_seen_restore
    ENTER 0
    mv      s1, a0
    mv      s2, a1
    ld      s3, (Seen_keys + 8)(s1)         # keys removed: the index of those left
    SEEN_RESTORE Seen_keys, 0, SeenKey__mem
    ld      t0, 0(s2)
    beq     t0, s3, 1f
    mv      a0, s1
    call    lantern_seen_index
1:
    SEEN_RESTORE Seen_bits, 8, SeenBits__mem
    SEEN_RESTORE Seen_blocks, 16, SeenBlock__mem
    SEEN_RESTORE Seen_roots, 40, SeenRoot__mem
    ld      t0, 24(s2)                      # the headers: their count, and zero after their bytes
    sd      t0, (Seen_headers + 8)(s1)
    ld      t0, 32(s2)
    ld      t1, Seen_header_bytes(s1)
    sd      t0, Seen_header_bytes(s1)
    bgeu    t0, t1, 9f
    sub     a1, t1, t0
    ld      a0, Seen_headers(s1)
    add     a0, s1, a0
    add     a0, a0, t0
    ZERO_SPAN a0, a1, (88)
9:  li      a0, LANTERN_OK
    LEAVE 0
END_FUNCTION lantern_seen_restore
