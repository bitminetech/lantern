/*
 * Sizing, making, growing and pruning Seen, ARM64: it reads no fork's layouts.
 * Requirements: docs/reference/networking.md.
 */

.if SeenKey__mem != 32 || SeenBits__mem != 320 || SeenBlock__mem != 48 || SeenRoot__mem != 128 || SEEN_BITS_BYTES * 8 < MAX_VALIDATORS_PER_COMMITTEE || SEEN_BITS_BYTES * 8 < SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT
.error "the gossip code assumes the Seen layouts of include/lantern.inc"
.endif

/* Copy the count entries of stride x3 of part x2 of seen x19 into out x21, and set the part's count. */
.macro SEEN_PART_COPY ref, stride
    PART    x1, x22, x19, \ref
    LDQ     x0, x21, \ref
    add     x0, x21, x0
    mov     x9, #\stride
    mul     x2, x22, x9
    bl      lantern_copy
    STQ     x22, x21, (\ref) + 8
.endm

/* dst = the slots of the index of a Seen of keys keys: the smallest power of two at or above 2 * keys. Uses t. */
.macro SEEN_SLOTS dst, keys, t
    lsl     \t, \keys, #1
    mov     \dst, #1
100: cmp    \dst, \t
    b.hs    101f
    lsl     \dst, \dst, #1
    b       100b
101:
.endm

LEAF lantern_seen_size
    ldp     x2, x3, [x0, #SeenRoom_keys]
    ldp     x4, x5, [x0, #SeenRoom_blocks]
    MOVQ    x6, SEEN_FIXED
    lsr     x7, x2, #31                     /* below SEEN_KEYS_MAX: the index, 4 bytes a slot, whole words */
    cbnz    x7, 9f
    SEEN_SLOTS x7, x2, x8
    lsl     x7, x7, #2
    add     x7, x7, #7
    and     x7, x7, #-8
    add     x6, x6, x7
    add     x6, x6, x2, lsl #5              /* keys * 32 */
    mov     x7, #SeenBits__mem
    umulh   x8, x3, x7
    cbnz    x8, 9f
    mul     x8, x3, x7
    adds    x6, x6, x8
    b.cs    9f
    mov     x7, #SeenBlock__mem
    umulh   x8, x4, x7
    cbnz    x8, 9f
    mul     x8, x4, x7
    adds    x6, x6, x8
    b.cs    9f
    adds    x6, x6, x5
    b.cs    9f
    ldr     x4, [x0, #SeenRoom_roots]
    lsr     x8, x4, #(64 - 7)               /* roots * 128 */
    cbnz    x8, 9f
    adds    x6, x6, x4, lsl #7
    b.cs    9f
    str     x6, [x1]
    RETURN_OK
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_seen_size

/* Locals: sp+16 room, sp+24 seen, sp+32 size. */
FUNCTION lantern_seen_init
    FRAME (32 + 16)
    stp     x0, x1, [sp, #16]
    add     x1, sp, #32
    bl      lantern_seen_size
    cbnz    x0, 9f
    ldp     x0, x1, [sp, #16]
    ldr     x9, [sp, #32]
    ldr     x10, [x1]
    cmp     x10, x9
    b.lo    9f
    ldr     x10, [x0, #SeenRoom_keys]       /* each part empty, at the offsets of room's capacities: the index */
    SEEN_SLOTS x11, x10, x12
    MOVQ    x9, SEEN_FIXED
    stp     x9, x11, [x1, #Seen_index]
    lsl     x11, x11, #2
    add     x11, x11, #(SEEN_FIXED + 7)
    and     x9, x11, #-8
    stp     x9, xzr, [x1, #Seen_keys]
    ldr     x10, [x0, #SeenRoom_keys]
    add     x9, x9, x10, lsl #5
    stp     x9, xzr, [x1, #Seen_bits]
    ldr     x10, [x0, #SeenRoom_bits]
    mov     x11, #SeenBits__mem
    madd    x9, x10, x11, x9
    stp     x9, xzr, [x1, #Seen_blocks]
    ldr     x10, [x0, #SeenRoom_blocks]
    mov     x11, #SeenBlock__mem
    madd    x9, x10, x11, x9
    stp     x9, xzr, [x1, #Seen_roots]
    ldr     x10, [x0, #SeenRoom_roots]
    add     x9, x9, x10, lsl #7
    stp     x9, xzr, [x1, #Seen_headers]
    str     xzr, [x1, #Seen_header_bytes]
    ldr     x9, [x1]                        /* every byte of the parts zero */
    sub     x9, x9, #SEEN_FIXED
    add     x0, x1, #SEEN_FIXED
    mov     x1, x9
    ZERO_SPAN x0, x1, (16 + 32)
    mov     x0, #LANTERN_OK
    UNFRAME (32 + 16)
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    UNFRAME (32 + 16)
END_FUNCTION lantern_seen_init

/* x19 seen, x20 room, x21 out, x22 count. */
FUNCTION lantern_seen_copy
    ENTER 0
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x9, [x20, #SeenRoom_keys]       /* each capacity holds what seen holds */
    ldr     x10, [x19, #(Seen_keys + 8)]
    cmp     x9, x10
    b.lo    9f
    ldr     x9, [x20, #SeenRoom_bits]
    ldr     x10, [x19, #(Seen_bits + 8)]
    cmp     x9, x10
    b.lo    9f
    ldr     x9, [x20, #SeenRoom_blocks]
    ldr     x10, [x19, #(Seen_blocks + 8)]
    cmp     x9, x10
    b.lo    9f
    ldr     x9, [x20, #SeenRoom_header_bytes]
    ldr     x10, [x19, #Seen_header_bytes]
    cmp     x9, x10
    b.lo    9f
    ldr     x9, [x20, #SeenRoom_roots]
    ldr     x10, [x19, #(Seen_roots + 8)]
    cmp     x9, x10
    b.lo    9f
    mov     x0, x20
    mov     x1, x21
    bl      lantern_seen_init
    cbnz    x0, 7f
    SEEN_PART_COPY Seen_keys, SeenKey__mem
    SEEN_PART_COPY Seen_bits, SeenBits__mem
    SEEN_PART_COPY Seen_blocks, SeenBlock__mem
    SEEN_PART_COPY Seen_roots, SeenRoot__mem
    SEEN_PART_COPY Seen_headers, 0
    LDQ     x1, x19, Seen_headers           /* the headers: their bytes in use */
    add     x1, x19, x1
    LDQ     x0, x21, Seen_headers
    add     x0, x21, x0
    ldr     x2, [x19, #Seen_header_bytes]
    str     x2, [x21, #Seen_header_bytes]
    bl      lantern_copy
    mov     x0, x21                         /* the index of its keys */
    bl      lantern_seen_index
7:  LEAVE 0
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 0
END_FUNCTION lantern_seen_copy

/* Locals: sp+16 seen, sp+24 root, sp+32 payload_status, sp+40 slot. */
FUNCTION lantern_seen_add_block
    FRAME 96
    ldr     x2, [x2]
    ldr     x3, [x3]
    stp     x0, x1, [sp, #16]
    stp     x2, x3, [sp, #32]
    FIND_ROOT_ROW lantern_seen_find_block, Seen_blocks, SeenBlock__mem, 48
    cbnz    x0, 2f
    ldp     x0, x1, [sp, #16]
    PART    x9, x10, x0, Seen_blocks        /* room for one more */
    ldr     x11, [x0, #Seen_roots]
    ldr     x12, [x0, #Seen_blocks]
    sub     x11, x11, x12
    mov     x12, #SeenBlock__mem
    udiv    x11, x11, x12
    cmp     x10, x11
    b.hs    9f
    madd    x9, x10, x12, x9
    add     x10, x10, #1
    str     x10, [x0, #(Seen_blocks + 8)]
    COPY32  x9, x1
    mov     x0, x9
2:  ldp     x2, x3, [sp, #32]
    stp     x2, x3, [x0, #SeenBlock_payload_status]
    mov     x0, #LANTERN_OK
    UNFRAME 96
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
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
    mov     x14, #0
    ldr     x9, [x0, #StoreTimeView_time_ms]
    ldr     x10, [x0, #StoreTimeView_genesis_time_ms]
    subs    x9, x9, x10
    b.lo    3f
    ldr     x10, [x0, #StoreTimeView_slot_duration_ms]
    cbz     x10, 3f
    mov     x11, #0
    mov     x12, #64
    /* Consume one numerator bit and append one quotient bit each round. */
1:  lsr     x13, x9, #63
    lsl     x9, x9, #1
    lsl     x11, x11, #1
    add     x11, x11, x13
    lsl     x14, x14, #1
    cmp     x11, x10
    b.lo    2f
    sub     x11, x11, x10
    add     x14, x14, #1
2:  subs    x12, x12, #1
    b.ne    1b
3:  subs    x11, x14, #1
    b.hs    4f
    mov     x11, #0
4:  lsr     x12, x14, #SEEN_EPOCH_SHIFT
    subs    x12, x12, #(SEEN_EPOCHS - 1)
    b.hs    5f
    mov     x12, #0
5:  ldr     x9, [x0, #(Store_finalized_checkpoint - Store_time_ms)]
    lsl     x10, x9, #SEEN_EPOCH_SHIFT
    lsr     x9, x9, #(64 - SEEN_EPOCH_SHIFT)
    cbz     x9, 6f
    mov     x10, #-1
6:  str     x12, [x1]
    str     x11, [x1, #8]
    str     x10, [x1, #16]
    mov     x0, #0
    ret
END_FUNCTION lantern_seen_floors

/*
 * (seen, store): networking.md. x19 seen, x20 store, x22 the first epoch kept, x23 the first sync slot kept,
 * x24 the finalized slot; x4 the entry read, x6 the entry written, x5 the entries left; for roots x25, x27, x26.
 */
FUNCTION lantern_seen_prune
    ENTER 80
    mov     x19, x0
    mov     x20, x1
    add     x0, x20, #Store_time_ms
    add     x1, sp, #L
    bl      lantern_seen_floors
    ldr     x22, [sp, #L]
    ldr     x23, [sp, #(L + 8)]
    ldr     x24, [sp, #(L + 16)]
    PART    x4, x5, x19, Seen_keys          /* the keys that stay, moved down; zero after them */
    mov     x6, x4
1:  cbz     x5, 19f
    ldp     x11, x12, [x4]
    cmp     x11, #SEEN_ATTESTATION
    b.eq    11f
    cmp     x11, #SEEN_AGGREGATOR_EPOCH
    b.eq    11f
    cmp     x11, #SEEN_DATA_COLUMN
    b.eq    12f
    cmp     x11, #SEEN_BLOB_SIDECAR
    b.eq    12f
    cmp     x11, #SEEN_PROPOSER_SLOT
    b.eq    12f
    cmp     x11, #SEEN_SYNC_CONTRIBUTION
    b.eq    13f
    cmp     x11, #SEEN_PAYLOAD_ATTESTATION
    b.eq    13f
    cmp     x11, #SEEN_SYNC_MESSAGE
    b.ne    15f
13: cmp     x12, x23                        /* a sync or payload attestation slot: kept from s - 1 */
    b.lo    16f
    b       15f
11: cmp     x12, x22                        /* an epoch: kept from the first epoch kept */
    b.lo    16f
    b       15f
12: cmp     x12, x24                        /* a block's slot: kept above the finalized slot */
    b.ls    16f
15: cmp     x4, x6
    b.eq    17f
    ldp     x11, x12, [x4]
    ldp     x13, x14, [x4, #16]
    stp     x11, x12, [x6]
    stp     x13, x14, [x6, #16]
17: add     x6, x6, #SeenKey__mem
16: add     x4, x4, #SeenKey__mem
    sub     x5, x5, #1
    b       1b
19: ldr     x11, [x19, #Seen_keys]
    add     x11, x19, x11
    sub     x12, x6, x11
    ldr     x13, [x19, #(Seen_keys + 8)]
    lsr     x12, x12, #5
    str     x12, [x19, #(Seen_keys + 8)]
    sub     x1, x13, x12
    lsl     x1, x1, #5
    mov     x0, x6
    ZERO_SPAN x0, x1, (L)
    mov     x0, x19                         /* the index of the keys that stay */
    bl      lantern_seen_index
    PART    x4, x5, x19, Seen_bits          /* the bits that stay, moved down; zero after them */
    mov     x6, x4
2:  cbz     x5, 29f
    ldr     x11, [x4, #SeenBits_kind]
    cmp     x11, #SEEN_AGGREGATE
    b.ne    21f
    ldr     x12, [x4, #SeenBits_b]          /* an aggregate: its target epoch kept from the first epoch kept */
    cmp     x12, x22
    b.lo    26f
    b       25f
21: cmp     x11, #SEEN_CONTRIBUTION
    b.ne    25f
    ldr     x12, [x4, #SeenBits_a]          /* a contribution: its slot kept from s - 1 */
    cmp     x12, x23
    b.lo    26f
25: cmp     x4, x6
    b.eq    27f
    mov     x7, #0
24: add     x13, x4, x7
    ldp     x11, x12, [x13]
    add     x14, x6, x7
    stp     x11, x12, [x14]
    add     x7, x7, #16
    cmp     x7, #SeenBits__mem
    b.lo    24b
27: add     x6, x6, #SeenBits__mem
26: add     x4, x4, #SeenBits__mem
    sub     x5, x5, #1
    b       2b
29: ldr     x11, [x19, #Seen_bits]
    add     x11, x19, x11
    sub     x12, x6, x11
    mov     x13, #SeenBits__mem
    udiv    x12, x12, x13
    ldr     x14, [x19, #(Seen_bits + 8)]
    str     x12, [x19, #(Seen_bits + 8)]
    sub     x1, x14, x12
    mul     x1, x1, x13
    mov     x0, x6
    ZERO_SPAN x0, x1, (L)
    PART    x25, x26, x19, Seen_roots       /* the roots that stay, moved down; zero after them */
    mov     x27, x25
3:  cbz     x26, 39f
    ldr     x11, [x25, #SeenRoot_kind]
    ldr     x12, [x25, #SeenRoot_keep]
    cmp     x11, #SEEN_ROOT_PAYLOAD
    b.ls    31f
    cmp     x12, x23                        /* a bid count, best bid or preferences: kept from s - 1 */
    b.lo    36f
    b       35f
31: cmp     x12, x24                        /* a column, envelope or payload: kept from f, */
    b.hs    35f
    PART    x0, x8, x20, Store_blocks
    add     x1, sp, #L
    mov     x9, #BlockNode__mem
    str     x8, [x1, #48]
    str     x9, [x1, #40]
    cmp     x11, #SEEN_ROOT_PAYLOAD
    b.eq    32f
    PART    x2, x10, x19, Seen_blocks
    add     x12, x25, #SeenRoot_root
    mov     x9, #SeenBlock__mem
    b       33f
32: add     x2, x0, #BlockNode_parent_block_hash
    add     x0, x0, #BlockNode_block_hash
    mov     x10, x8
    add     x12, x25, #SeenRoot_hash
33: cmp     x8, #0
    csel    x0, x2, x0, eq
    add     x8, x8, x10
    str     x8, [x1, #32]
    str     x9, [x1, #56]
    ldp     x9, x10, [x12]
    stp     x9, x10, [x1]
    ldp     x9, x10, [x12, #16]
    stp     x9, x10, [x1, #16]
    add     x3, x1, #64
    bl      lantern_seen_known
    ldr     x9, [sp, #(L + 64)]
    cmn     x9, #1
    b.eq    36f
35: cmp     x25, x27
    b.eq    37f
    mov     x7, #0
34: add     x13, x25, x7
    ldp     x11, x12, [x13]
    add     x14, x27, x7
    stp     x11, x12, [x14]
    add     x7, x7, #16
    cmp     x7, #SeenRoot__mem
    b.lo    34b
37: add     x27, x27, #SeenRoot__mem
36: add     x25, x25, #SeenRoot__mem
    sub     x26, x26, #1
    b       3b
39: ldr     x11, [x19, #Seen_roots]
    add     x11, x19, x11
    sub     x12, x27, x11
    lsr     x12, x12, #7
    ldr     x14, [x19, #(Seen_roots + 8)]
    str     x12, [x19, #(Seen_roots + 8)]
    sub     x1, x14, x12
    lsl     x1, x1, #7
    mov     x0, x27
    ZERO_SPAN x0, x1, (L)
    mov     x0, #LANTERN_OK
    LEAVE 80
END_FUNCTION lantern_seen_prune

/* Search the two strided root views selected by prune. The query holds
 * the key, total count, first stride, split index and second stride.
 * The first argument points to row zero even when the first view is empty. */
LOCAL_FUNCTION lantern_seen_known
    UNWIND_END_PROLOGUE
    mov     x9, #0
1:  ldr     x10, [x1, #32]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    eor     x10, x10, x11
    ldr     x11, [x0, #8]
    ldr     x12, [x1, #8]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #16]
    ldr     x12, [x1, #16]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #24]
    ldr     x12, [x1, #24]
    eor     x11, x11, x12
    orr     x10, x10, x11
    cmp     x10, xzr
    b.eq    3f
    add     x9, x9, #1
    ldr     x10, [x1, #48]
    cmp     x9, x10
    b.lo    4f
    b.eq    5f
    ldr     x10, [x1, #56]
    add     x0, x0, x10
    b       1b
4:  ldr     x10, [x1, #40]
    add     x0, x0, x10
    b       1b
5:  add     x0, x2, #0
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x3]
    mov     x0, #0
    ret
END_FUNCTION lantern_seen_known

/* Part ref of seen x19 takes the count at x20 + at; zero the bytes of the entries past it, of size bytes each. */
.macro SEEN_RESTORE ref, at, size
    ldr     x9, [x20, #\at]
    ldr     x10, [x19, #((\ref) + 8)]
    str     x9, [x19, #((\ref) + 8)]
    subs    x1, x10, x9
    b.ls    107f
    mov     x11, #(\size)
    mul     x1, x1, x11
    ldr     x0, [x19, #(\ref)]
    add     x0, x19, x0
    madd    x0, x9, x11, x0
    ZERO_SPAN x0, x1, (L)
107:
.endm

/* (seen, counts): networking.md. x19 seen, x20 counts. */
FUNCTION lantern_seen_restore
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    ldr     x21, [x19, #(Seen_keys + 8)]    /* keys removed: the index of those left */
    SEEN_RESTORE Seen_keys, 0, SeenKey__mem
    ldr     x9, [x20]
    cmp     x9, x21
    b.eq    1f
    mov     x0, x19
    bl      lantern_seen_index
1:
    SEEN_RESTORE Seen_bits, 8, SeenBits__mem
    SEEN_RESTORE Seen_blocks, 16, SeenBlock__mem
    SEEN_RESTORE Seen_roots, 40, SeenRoot__mem
    ldr     x9, [x20, #24]                  /* the headers: their count, and zero after their bytes */
    str     x9, [x19, #(Seen_headers + 8)]
    ldr     x9, [x20, #32]
    ldr     x10, [x19, #Seen_header_bytes]
    str     x9, [x19, #Seen_header_bytes]
    subs    x1, x10, x9
    b.ls    9f
    ldr     x0, [x19, #Seen_headers]
    add     x0, x19, x0
    add     x0, x0, x9
    ZERO_SPAN x0, x1, (L)
9:  mov     x0, #LANTERN_OK
    LEAVE 16
END_FUNCTION lantern_seen_restore
