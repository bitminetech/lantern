/*
 * The index of the stored history, ARM64: in the common object. Requirements: docs/reference/db.md.
 */

/* (room, size): DB_FIXED + the room of each part; roots a power of two. A leaf; uses x9-x13. */
FUNCTION lantern_db_size
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #DbRoom_roots]
    cbz     x9, 9f
    sub     x10, x9, #1
    tst     x9, x10
    b.ne    9f
    lsr     x10, x9, #61
    cbnz    x10, 9f
    lsl     x12, x9, #3
    ldr     x10, [x0, #DbRoom_slots]
    mov     x11, #DbSlot__mem
    umulh   x13, x10, x11
    cbnz    x13, 9f
    mul     x10, x10, x11
    adds    x12, x12, x10
    b.cs    9f
    adds    x12, x12, #DB_FIXED
    b.cs    9f
    str     x12, [x1]
    mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_db_size

/* (room, layout): two PartRefs at Db_slots, with offsets from the Db base. See docs/reference/db.md. */
LOCAL_FUNCTION lantern_db_layout
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #DbRoom_slots]
    mov     x10, #DB_FIXED
    stp     x10, x9, [x1]
    mov     x11, #DbSlot__mem
    madd    x10, x9, x11, x10
    ldr     x9, [x0, #DbRoom_roots]
    stp     x10, x9, [x1, #(Db_roots - Db_slots)]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_db_layout

/* The root at x1 goes in the root table of the Db x0 with the value at x2, at the first free entry from its first 8 bytes. Uses x9-x12. */
LOCAL_FUNCTION lantern_db_insert
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #Db_roots]
    ldr     x10, [x0, #(Db_roots + 8)]
    add     x9, x0, x9
    sub     x10, x10, #1
    ldr     x11, [x1]
    and     x11, x11, x10
1:  ldr     x12, [x9, x11, lsl #3]
    cbz     x12, 2f
    add     x11, x11, #1
    and     x11, x11, x10
    b       1b
2:  ldr     x12, [x2]
    str     x12, [x9, x11, lsl #3]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_db_insert

/* Write the zero-based slot index or UINT64_MAX and return LANTERN_OK. */
LOCAL_FUNCTION lantern_db_find
    UNWIND_END_PROLOGUE
    ldr     x12, [x0, #Db_roots]
    add     x12, x0, x12
    ldr     x11, [x0, #(Db_roots + 8)]
    sub     x9, x11, #1
    ldr     x16, [x0, #Db_slots]
    add     x16, x0, x16
    ldr     x10, [x1]
    and     x10, x10, x9
1:  ldr     x17, [x12, x10, lsl #3]
    cbz     x17, 3f
    sub     x17, x17, #1
    mov     x13, #DbSlot__mem
    madd    x13, x17, x13, x16
    ldr     x14, [x13]
    ldr     x15, [x1]
    cmp     x14, x15
    b.ne    2f
    ldr     x14, [x13, #8]
    ldr     x15, [x1, #8]
    cmp     x14, x15
    b.ne    2f
    ldr     x14, [x13, #16]
    ldr     x15, [x1, #16]
    cmp     x14, x15
    b.ne    2f
    ldr     x14, [x13, #24]
    ldr     x15, [x1, #24]
    cmp     x14, x15
    b.eq    4f
2:  sub     x11, x11, #1
    cbz     x11, 3f
    add     x10, x10, #1
    and     x10, x10, x9
    b       1b
3:  mov     x17, #-1
4:  str     x17, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_db_find

/*
 * The root table of the Db x0 again from its entries: zeroed, then the root of each block;
 * blocks their count. x19 db, x20 an entry, x21 its index, x22 the entries in use.
 */
LOCAL_FUNCTION lantern_db_rehash
    ENTER 48
    mov     x19, x0
    ldp     x9, x10, [x19, #Db_roots]
    add     x0, x19, x9
    lsl     x1, x10, #3
    ZERO_SPAN x0, x1, (L)
    str     xzr, [x19, #Db_blocks]
    ldp     x9, x10, [x19, #Db_first_slot]
    sub     x22, x10, x9
    ldr     x20, [x19, #Db_slots]
    add     x20, x19, x20
    mov     x21, #0
1:  cmp     x21, x22
    b.hs    9f
    ldr     x9, [x20, #DbSlot_block]
    cbz     x9, 2f
    mov     x0, x19
    ldp     x9, x10, [x20]
    ldp     x11, x12, [x20, #16]
    stp     x9, x10, [sp, #(L + 8)]
    stp     x11, x12, [sp, #(L + 24)]
    add     x1, sp, #(L + 8)
    add     x2, x21, #1
    str     x2, [sp, #L]
    add     x2, sp, #L
    bl      lantern_db_insert
    ldr     x9, [x19, #Db_blocks]
    add     x9, x9, #1
    str     x9, [x19, #Db_blocks]
2:  add     x20, x20, #DbSlot__mem
    add     x21, x21, #1
    b       1b
9:  LEAVE 48
END_FUNCTION lantern_db_rehash

/* Validate the exact Db size before writing. Initialise the six header words
 * and clear the block count and both empty tables, preserving any extra room. */
FUNCTION lantern_db_init
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #DbRoom_roots]
    cbz     x9, 9f
    sub     x10, x9, #1
    tst     x9, x10
    b.ne    9f
    lsr     x10, x9, #61
    cbnz    x10, 9f
    lsl     x12, x9, #3
    ldr     x10, [x0, #DbRoom_slots]
    mov     x11, #DbSlot__mem
    umulh   x13, x10, x11
    cbnz    x13, 9f
    mul     x10, x10, x11
    adds    x12, x12, x10
    b.cs    9f
    adds    x12, x12, #DB_FIXED
    b.cs    9f
    ldr     x13, [x2]
    cmp     x13, x12
    b.lo    8f
    ldr     x13, [x1]
    str     x13, [x2, #Db_first_slot]
    str     x13, [x2, #Db_end_slot]
    mov     x11, #DB_FIXED
    str     x11, [x2, #Db_slots]
    ldr     x13, [x0, #DbRoom_slots]
    str     x13, [x2, #(Db_slots + 8)]
    add     x10, x10, #DB_FIXED
    str     x10, [x2, #Db_roots]
    str     x9, [x2, #(Db_roots + 8)]
    add     x10, x2, #Db_blocks
    sub     x12, x12, #Db_blocks
1:  str     xzr, [x10]
    add     x10, x10, #8
    sub     x12, x12, #8
    cbnz    x12, 1b
    mov     x0, #LANTERN_OK
    ret
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_db_init

/*
 * (db, room, out): the index in out with the capacities of room. x19 db, x20 room, x21 out,
 * x22 the entries in use. Locals: L the size.
 */
FUNCTION lantern_db_copy
    ENTER (16 + 16)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x0, x20
    add     x1, sp, #L
    bl      lantern_db_size
    cbnz    x0, 9f
    ldr     x9, [x21]
    ldr     x10, [sp, #L]
    cmp     x9, x10
    b.lo    8f
    ldp     x9, x10, [x19, #Db_first_slot]
    sub     x22, x10, x9
    ldr     x9, [x20, #DbRoom_slots]       /* room for the entries in use, and the table at most half full */
    cmp     x9, x22
    b.lo    8f
    ldr     x9, [x20, #DbRoom_roots]
    ldr     x10, [x19, #Db_blocks]
    lsl     x10, x10, #1
    cmp     x9, x10
    b.lo    8f
    add     x0, x21, #8
    ldr     x1, [sp, #L]
    sub     x1, x1, #8
    ZERO_SPAN x0, x1, (L + 16)
    ldp     x9, x10, [x19, #Db_first_slot]
    stp     x9, x10, [x21, #Db_first_slot]
    mov     x0, x20
    add     x1, x21, #Db_slots
    bl      lantern_db_layout
    ldr     x0, [x21, #Db_slots]            /* the entries in use, then each root again */
    add     x0, x21, x0
    ldr     x1, [x19, #Db_slots]
    add     x1, x19, x1
    mov     x9, #DbSlot__mem
    mul     x2, x22, x9
    bl      lantern_copy
    mov     x0, x21
    bl      lantern_db_rehash
    mov     x0, #LANTERN_OK
9:  LEAVE (16 + 16)
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (16 + 16)
END_FUNCTION lantern_db_copy

/*
 * (db, record, offset): one record at an offset of its segment into the index; nothing changes on
 * a status. x19 db, x20 the record, x21 the offset, x22 the entry index, x23 the entry.
 */
FUNCTION lantern_db_add
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    ldr     x21, [x2]
    tst     x21, #7                         /* an offset of a multiple of 8, below DB_OFFSET_MAX */
    b.ne    7f
    lsr     x9, x21, #44
    cbnz    x9, 7f
    ldr     x9, [x20, #DbRecord_length]     /* length at most DB_RECORD_MAX */
    mov     x10, #1
    lsl     x10, x10, #32
    cmp     x9, x10
    b.hi    7f
    add     x9, x9, #24                     /* its ByteList header: size 24 + length, offset 24 */
    ldr     x10, [x20, #DbRecord_bytes]
    cmp     x9, x10
    b.ne    7f
    ldr     x10, [x20, #(DbRecord_bytes + 8)]
    cmp     x10, #24
    b.ne    7f
    ldr     x22, [x20, #DbRecord_slot]      /* a slot from first_slot, in the room */
    ldr     x9, [x19, #Db_first_slot]
    subs    x22, x22, x9
    b.lo    7f
    ldr     x9, [x19, #(Db_slots + 8)]
    cmp     x22, x9
    b.hs    8f
    ldr     x23, [x19, #Db_slots]
    add     x23, x19, x23
    mov     x9, #DbSlot__mem
    madd    x23, x22, x9, x23
    ldr     x9, [x20, #DbRecord_kind]
    cmp     x9, #DB_BLOCK
    b.eq    1f
    cmp     x9, #DB_STATE
    b.eq    4f
    cmp     x9, #DB_STATE_DIFF
    b.eq    4f
    cmp     x9, #DB_ENVELOPE
    b.eq    5f
    cmp     x9, #DB_BLOB_SIDECAR
    ccmp    x9, #DB_COLUMN_SIDECAR, #4, ne
    b.ne    7f
    ldr     x9, [x23, #DbSlot_block]        /* a sidecar: of a slot with a block, an index below DB_SIDECAR_INDICES */
    cbz     x9, 7f
    ldr     x11, [x20, #DbRecord_index]
    cmp     x11, #DB_SIDECAR_INDICES
    b.hs    7f
    ldr     x12, [x20, #DbRecord_length]    /* its size: 64 + length rounded up to 8 */
    add     x12, x12, #(DbRecord__mem + 7)
    and     x12, x12, #~7
    ldr     x9, [x23, #DbSlot_sidecars]
    cbz     x9, 2f
    ldr     x10, [x23, #DbSlot_sidecar_end] /* after the slot's sidecars, of their size, with a higher index */
    cmp     x10, x21
    b.ne    7f
    sub     x10, x10, x9
    add     x10, x10, #1                    /* the bytes of the slot's sidecars */
    ldr     x13, [x23, #DbSlot_sidecar_count]
    mul     x13, x13, x12
    cmp     x13, x10
    b.ne    7f
    ldr     x10, [x23, #DbSlot_sidecar_last]
    cmp     x11, x10
    b.ls    7f
    b       3f
2:  add     x9, x21, #1
    str     x9, [x23, #DbSlot_sidecars]
3:  ldr     x9, [x23, #DbSlot_sidecar_count]
    add     x9, x9, #1
    str     x9, [x23, #DbSlot_sidecar_count]
    add     x9, x12, x21
    str     x9, [x23, #DbSlot_sidecar_end]
    str     x11, [x23, #DbSlot_sidecar_last]
    lsr     x9, x11, #3                     /* its bit in indices */
    add     x9, x9, #DbSlot_indices
    ldrb    w10, [x23, x9]
    and     x13, x11, #7
    mov     x14, #1
    lsl     x14, x14, x13
    orr     x10, x10, x14
    strb    w10, [x23, x9]
    b       9f
1:  ldr     x9, [x23, #DbSlot_block]        /* a block: none in its slot, its root in no other */
    cbnz    x9, 7f
    mov     x0, x19
    add     x1, x20, #DbRecord_root
    add     x2, sp, #L
    bl      lantern_db_find
    ldr     x0, [sp, #L]
    cmn     x0, #1
    b.ne    7f
    ldr     x9, [x19, #Db_blocks]           /* the table at most half full */
    add     x9, x9, #1
    lsl     x9, x9, #1
    ldr     x10, [x19, #(Db_roots + 8)]
    cmp     x9, x10
    b.hi    8f
    add     x9, x20, #DbRecord_root
    COPY32  x23, x9
    add     x9, x21, #1
    str     x9, [x23, #DbSlot_block]
    mov     x0, x19
    add     x1, x20, #DbRecord_root
    add     x2, x22, #1
    str     x2, [sp, #L]
    add     x2, sp, #L
    bl      lantern_db_insert
    ldr     x9, [x19, #Db_blocks]
    add     x9, x9, #1
    str     x9, [x19, #Db_blocks]
    ldr     x9, [x20, #DbRecord_slot]       /* end_slot past it */
    add     x9, x9, #1
    ldr     x10, [x19, #Db_end_slot]
    cmp     x9, x10
    csel    x9, x9, x10, hi
    str     x9, [x19, #Db_end_slot]
    b       9f
4:  ldr     x10, [x20, #DbRecord_index]     /* a state: index 0, its slot's block of its root, no state yet */
    cbnz    x10, 7f
    ldr     x10, [x23, #DbSlot_block]
    cbz     x10, 7f
    ldr     x10, [x23, #DbSlot_state]
    cbnz    x10, 7f
    cmp     x21, #0                         /* DB_STATE at offset 0, DB_STATE_DIFF above it */
    cset    x10, eq
    cmp     x9, #DB_STATE
    cset    x11, eq
    cmp     x10, x11
    b.ne    7f
    add     x14, x23, #DbSlot_root          /* its root */
    add     x15, x20, #DbRecord_root
    NE32    x14, x15, 7f
    add     x10, x21, #1
    str     x10, [x23, #DbSlot_state]
    b       9f
5:  ldr     x10, [x20, #DbRecord_index]     /* an envelope: index 0, after its slot's block of its root, none yet */
    cbnz    x10, 7f
    ldr     x10, [x23, #DbSlot_block]
    cbz     x10, 7f
    cmp     x21, x10
    b.lo    7f
    ldr     x10, [x23, #DbSlot_envelope]
    cbnz    x10, 7f
    add     x14, x23, #DbSlot_root          /* its root */
    add     x15, x20, #DbRecord_root
    NE32    x14, x15, 7f
    add     x10, x21, #1
    str     x10, [x23, #DbSlot_envelope]
9:  mov     x0, #LANTERN_OK
    LEAVE 16
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
7:  mov     x0, #LANTERN_INVALID_RECORD
    LEAVE 16
END_FUNCTION lantern_db_add

/*
 * (db, segment, segment_kind, bytes, valid): each whole record of a segment's bytes into the index,
 * until one does not fit or is rejected. x19 db, x20 the segment, x21 the segment's kind, x22 the
 * bytes, x23 their count, x24 valid, x25 the position, x26 the segment's first slot, x27 a record.
 * Locals: L the record's size, L+8 its offset.
 */
FUNCTION lantern_db_scan
    ENTER 16
    mov     x19, x0
    ldr     x20, [x1]
    ldr     x21, [x2]
    ldp     x9, x10, [x3, #8]
    add     x22, x3, x9
    mov     x23, x10
    mov     x24, x4
    mov     x25, #0
    MOVQ    x9, DB_SEGMENT_SLOTS
    umulh   x10, x20, x9
    cbnz    x10, 9f
    mul     x26, x20, x9
1:  sub     x9, x23, x25                    /* its header and its size inside the bytes */
    cmp     x9, #DbRecord__mem
    b.lo    9f
    add     x27, x22, x25
    ldr     x10, [x27, #DbRecord_length]
    mov     x11, #1
    lsl     x11, x11, #32
    cmp     x10, x11
    b.hi    9f
    add     x10, x10, #(DbRecord__mem + 7)
    and     x10, x10, #~7
    cmp     x10, x9
    b.hi    9f
    str     x10, [sp, #L]
    ldr     x11, [x27, #DbRecord_slot]      /* a slot of the segment */
    subs    x11, x11, x26
    b.lo    9f
    MOVQ    x12, DB_SEGMENT_SLOTS
    cmp     x11, x12
    b.hs    9f
    ldr     x11, [x27, #DbRecord_kind]      /* the kind of its segment: kind / 2, 0 blocks, 1 sidecars, 2 states; an envelope 0 */
    cmp     x11, #DB_ENVELOPE
    csel    x11, xzr, x11, eq
    lsr     x11, x11, #1
    cmp     x11, x21
    b.ne    9f
    str     x25, [sp, #(L + 8)]
    mov     x0, x19
    mov     x1, x27
    add     x2, sp, #(L + 8)
    bl      lantern_db_add
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8f
    cbnz    x0, 9f
    ldr     x10, [sp, #L]
    add     x25, x25, x10
    b       1b
8:  str     x25, [x24]
    mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
9:  str     x25, [x24]
    mov     x0, #LANTERN_OK
    LEAVE 16
END_FUNCTION lantern_db_scan

/* (db, root, slot): the slot of the root's block, or 2^64 - 1. */
FUNCTION lantern_db_find_root
    FRAME 0
    mov     x6, x0
    mov     x7, x2
    bl      lantern_db_find
    ldr     x0, [x7]
    cmn     x0, #1
    b.eq    1f
    ldr     x9, [x6, #Db_first_slot]
    add     x0, x0, x9
1:  str     x0, [x7]
    mov     x0, #LANTERN_OK
    UNFRAME 0
END_FUNCTION lantern_db_find_root

/*
 * (db, slot): first_slot the slot, at most end_slot; the kept entries to the front, the root table
 * again. A slot not after first_slot changes nothing. x19 db, x20 the new first slot, x21 first_slot,
 * x22 end_slot, x23 the entries dropped, x24 those kept, x25 the entries.
 */
FUNCTION lantern_db_prune
    ENTER 16
    mov     x19, x0
    ldr     x20, [x1]
    ldp     x21, x22, [x19, #Db_first_slot]
    cmp     x20, x21
    b.ls    9f
    cmp     x20, x22
    csel    x20, x20, x22, lo
    sub     x23, x20, x21
    sub     x24, x22, x20
    ldr     x25, [x19, #Db_slots]
    add     x25, x19, x25
    mov     x9, #DbSlot__mem
    mov     x0, x25
    madd    x1, x23, x9, x25
    mul     x2, x24, x9
    bl      lantern_copy
    mov     x9, #DbSlot__mem
    madd    x0, x24, x9, x25
    mul     x1, x23, x9
    ZERO_SPAN x0, x1, (L)
    str     x20, [x19, #Db_first_slot]
    mov     x0, x19
    bl      lantern_db_rehash
9:  mov     x0, #LANTERN_OK
    LEAVE 16
END_FUNCTION lantern_db_prune

/* Clear only the six sidecar words in each expired DbSlot.
 * The end of the prefix is min(slot, Db_end_slot), exclusive. */
FUNCTION lantern_db_drop_sidecars
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    ldr     x10, [x0, #Db_end_slot]
    cmp     x9, x10
    csel    x9, x9, x10, lo
    ldr     x11, [x0, #Db_first_slot]
    cmp     x9, x11
    b.ls    9f
    sub     x11, x9, x11
    ldr     x12, [x0, #Db_slots]
    add     x12, x0, x12
1:  str     xzr, [x12, #DbSlot_sidecars]
    str     xzr, [x12, #DbSlot_sidecar_count]
    str     xzr, [x12, #DbSlot_sidecar_end]
    str     xzr, [x12, #DbSlot_sidecar_last]
    str     xzr, [x12, #DbSlot_indices]
    str     xzr, [x12, #(DbSlot_indices + 8)]
    add     x12, x12, #DbSlot__mem
    sub     x11, x11, #1
    cbnz    x11, 1b
9:  mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_db_drop_sidecars

/* bytes, signed count, out. Decode at most eight bytes without reading padding. */
LOCAL_FUNCTION lantern_db_word
    UNWIND_END_PROLOGUE
    mov     x9, #0
    ldr     x10, [x1]
    cmp     x10, #8
    b.lo    1f
    lsr     x11, x10, #63
    cbnz    x11, 2f
    mov     x10, #8
1:  cbz     x10, 2f
    sub     x10, x10, #1
    add     x11, x0, x10
    ldrb    w11, [x11]
    lsl     x9, x9, #8
    add     x9, x9, x11
    b       1b
2:  str     x9, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_db_word

/* Compare the selected little-endian word of the state with the zero-extended
 * base. The range contains the shared byte count, state length and word index.
 * Both the fast path and the partial loop branch only on public lengths. */
LOCAL_FUNCTION lantern_db_differ
    UNWIND_END_PROLOGUE
    ldr     x9, [x2]
    ldr     x10, [x2, #8]
    ldr     x11, [x2, #16]
    lsl     x11, x11, #3
    add     x12, x11, #8
    cmp     x9, x12
    b.lo    1f
    add     x13, x1, x11
    ldr     x13, [x13]
    add     x14, x0, x11
    ldr     x14, [x14]
    eor     x13, x13, x14
    b       4f
1:  mov     x13, #0
2:  add     x14, x1, x11
    ldrb    w14, [x14]
    cmp     x11, x9
    b.hs    3f
    add     x15, x0, x11
    ldrb    w15, [x15]
    eor     x14, x14, x15
3:  orr     x13, x13, x14
    add     x11, x11, #1
    cmp     x11, x10
    b.hs    4f
    cmp     x11, x12
    b.lo    2b
4:  cmp     x13, #0
    cset    x13, ne
    str     x13, [x3]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_db_differ

/*
 * (base, state, out, size): the diff of the state's bytes against the base's (db.md, the state
 * diffs): a pass that counts, then one that writes. x19 the base's bytes, x20 min(their count, the
 * state's), x21 the state's bytes, x22 their count, x23 its words, x24 the diff's bytes (0 while
 * counting), x25 the diff's length so far, x26 the word, x27 a run's first word, x28 its last.
 * Locals: L out, L+8 size, L+16 the first equal word after a group.
 */
FUNCTION lantern_db_state_diff
    ENTER 80
    stp     x2, x3, [sp, #L]
    ldp     x9, x10, [x0, #8]
    add     x19, x0, x9
    mov     x20, x10
    ldp     x9, x10, [x1, #8]
    add     x21, x1, x9
    mov     x22, x10
    cmp     x20, x22
    csel    x20, x20, x22, lo
    stp     x20, x22, [sp, #(L + 48)]
    add     x23, x22, #7
    lsr     x23, x23, #3
    mov     x24, #0
10: mov     x25, #8                         /* the length, then the runs */
    cbz     x24, 11f
    str     x22, [x24]
11: mov     x26, #0
12: cmp     x26, x23
    b.hs    30f
    str     x26, [sp, #(L + 64)]
    mov     x0, x19
    mov     x1, x21
    add     x2, sp, #(L + 48)
    add     x3, x2, #24
    bl      lantern_db_differ
    ldr     x0, [sp, #(L + 72)]
    cbnz    x0, 13f
    add     x26, x26, #1
    b       12b
13: mov     x27, x26                        /* a group from this word */
    mov     x28, x26
    add     x26, x26, #1
14: cmp     x26, x23
    b.hs    20f
    str     x26, [sp, #(L + 64)]
    mov     x0, x19
    mov     x1, x21
    add     x2, sp, #(L + 48)
    add     x3, x2, #24
    bl      lantern_db_differ
    ldr     x0, [sp, #(L + 72)]
    cbz     x0, 15f
    mov     x28, x26
    add     x26, x26, #1
    b       14b
15: str     x26, [sp, #(L + 16)]            /* equal words: past them */
16: add     x26, x26, #1
    cmp     x26, x23
    b.hs    20f
    str     x26, [sp, #(L + 64)]
    mov     x0, x19
    mov     x1, x21
    add     x2, sp, #(L + 48)
    add     x3, x2, #24
    bl      lantern_db_differ
    ldr     x0, [sp, #(L + 72)]
    cbz     x0, 16b
    ldr     x9, [sp, #(L + 16)]             /* at most 2 equal words between: the group goes on */
    sub     x9, x26, x9
    cmp     x9, #2
    b.hi    20f
    mov     x28, x26
    add     x26, x26, #1
    b       14b
20: lsl     x9, x27, #3                     /* the run: offset, count, the words; then on from x26 */
    add     x10, x28, #1
    lsl     x10, x10, #3
    cmp     x10, x22
    csel    x10, x10, x22, lo
    sub     x10, x10, x9
    add     x11, x10, #7
    and     x11, x11, #~7
    add     x12, x25, #16
    add     x25, x12, x11
    cbz     x24, 12b
    add     x12, x24, x12
    stp     x9, x10, [x12, #-16]
    mov     x13, x27
21: cmp     x13, x28
    b.hi    12b
    lsl     x14, x13, #3
    add     x1, x21, x14
    sub     x2, x22, x14
    mov     x0, x1
    str     x2, [sp, #(L + 32)]
    add     x1, sp, #(L + 32)
    add     x2, x1, #8
    bl      lantern_db_word
    ldr     x0, [sp, #((L + 32) + 8)]
    str     x0, [x12], #8
    add     x13, x13, #1
    b       21b
30: cbnz    x24, 9f
    ldp     x2, x3, [sp, #L]                /* counted: the size, then the room */
    add     x9, x25, #24
    str     x9, [x3]
    ldr     x10, [x2]
    cmp     x10, x9
    b.lo    8f
    mov     x10, #24
    stp     x10, x25, [x2, #8]
    add     x24, x2, #24
    b       10b
9:  mov     x0, #LANTERN_OK
    LEAVE 80
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 80
END_FUNCTION lantern_db_state_diff

/*
 * (base, diff, out, size): the state's bytes from the base's and the diff (db.md, the state
 * diffs). x19 the base's bytes, x20 min(their count, length), x21 the diff's bytes, x22 their
 * count, x23 length, x24 the out bytes, x25 the position in the diff, x26 the end of the run before.
 */
FUNCTION lantern_db_state_patch
    ENTER 0
    ldp     x9, x10, [x1, #8]
    add     x21, x1, x9
    mov     x22, x10
    cmp     x22, #8
    b.lo    7f
    ldr     x23, [x21]
    adds    x9, x23, #24
    b.cs    7f
    str     x9, [x3]
    ldr     x10, [x2]
    cmp     x10, x9
    b.lo    8f
    mov     x10, #24
    stp     x10, x23, [x2, #8]
    add     x24, x2, #24
    ldp     x9, x10, [x0, #8]
    add     x19, x0, x9
    cmp     x10, x23
    csel    x20, x10, x23, lo
    mov     x9, #0                          /* the base's bytes to min(their count, length) */
1:  add     x10, x9, #8
    cmp     x10, x20
    b.hi    2f
    ldr     x11, [x19, x9]
    str     x11, [x24, x9]
    mov     x9, x10
    b       1b
2:  cmp     x9, x20
    b.hs    3f
    ldrb    w11, [x19, x9]
    strb    w11, [x24, x9]
    add     x9, x9, #1
    b       2b
3:  cmp     x9, x23                         /* zero bytes to length: to a multiple of 8, words, the rest */
    b.hs    4f
    tst     x9, #7
    b.eq    31f
    strb    wzr, [x24, x9]
    add     x9, x9, #1
    b       3b
31: add     x10, x9, #8
    cmp     x10, x23
    b.hi    32f
    str     xzr, [x24, x9]
    mov     x9, x10
    b       31b
32: cmp     x9, x23
    b.hs    4f
    strb    wzr, [x24, x9]
    add     x9, x9, #1
    b       32b
4:  mov     x25, #8
    mov     x26, #0
5:  cmp     x25, x22                        /* the runs end the diff's bytes */
    b.hs    9f
    sub     x9, x22, x25
    cmp     x9, #16
    b.lo    7f
    add     x12, x21, x25
    ldp     x10, x11, [x12]                 /* offset, count */
    cbz     x11, 7f
    tst     x10, #7
    b.ne    7f
    cmp     x10, x26
    b.lo    7f
    cmp     x11, x23
    b.hi    7f
    sub     x13, x23, x11
    cmp     x10, x13
    b.hi    7f
    add     x13, x11, #7
    and     x13, x13, #~7
    sub     x9, x9, #16
    cmp     x13, x9
    b.hi    7f
    add     x12, x12, #16
    mov     x14, x11                        /* zero padding */
6:  cmp     x14, x13
    b.hs    61f
    ldrb    w15, [x12, x14]
    cbnz    w15, 7f
    add     x14, x14, #1
    b       6b
61: add     x15, x24, x10                   /* its bytes at its offset */
    mov     x14, #0
62: add     x9, x14, #8
    cmp     x9, x11
    b.hi    63f
    ldr     x16, [x12, x14]
    str     x16, [x15, x14]
    mov     x14, x9
    b       62b
63: cmp     x14, x11
    b.hs    64f
    ldrb    w16, [x12, x14]
    strb    w16, [x15, x14]
    add     x14, x14, #1
    b       63b
64: add     x26, x10, x11
    add     x25, x25, #16
    add     x25, x25, x13
    b       5b
9:  mov     x0, #LANTERN_OK
    LEAVE 0
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 0
7:  mov     x0, #LANTERN_INVALID_ENCODING
    LEAVE 0
END_FUNCTION lantern_db_state_patch
