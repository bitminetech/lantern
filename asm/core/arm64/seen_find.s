/*
 * Finding a block of Seen, ARM64: a helper of the common object and of each fork's object.
 * Requirements: docs/reference/networking.md.
 */

/* Table, root query, output index. */
LOCAL_FUNCTION lantern_seen_find_block
    UNWIND_END_PROLOGUE
    ROOT_LOOKUP
END_FUNCTION lantern_seen_find_block

/* m = SEEN_HASH_M, 0xFFFFFFFF9E3779B1. */
.macro SEEN_HASH_MUL m
    movn    \m, #0x61c8, lsl #16
    movk    \m, #0x79b1
.endm

/*
 * dst = the index hash of a SeenKey (networking.md, Seen): h = kind, then h = h * M + c, h * M + b,
 * h * M + a, then h xor (h >> 29). m holds M.
 */
.macro SEEN_HASH dst, kind, a, b, c, m
    madd    \dst, \kind, \m, \c
    madd    \dst, \dst, \m, \b
    madd    \dst, \dst, \m, \a
    eor     \dst, \dst, \dst, lsr #29
.endm

/* Seen and SeenKey pointers, then output flag pointer. Returns LANTERN_OK. */
LOCAL_FUNCTION lantern_seen_find_key
    UNWIND_END_PROLOGUE
    SEEN_HASH_MUL x8
    ldr     x5, [x1]
    ldr     x3, [x1, #24]
    madd    x5, x5, x8, x3
    ldr     x3, [x1, #16]
    madd    x5, x5, x8, x3
    ldr     x3, [x1, #8]
    madd    x5, x5, x8, x3
    eor     x5, x5, x5, lsr #29
    ldr     x6, [x0, #(Seen_index + 8)]
    sub     x6, x6, #1
    ldr     x7, [x0, #Seen_index]
    add     x7, x0, x7
    ldr     x8, [x0, #Seen_keys]
    add     x0, x0, x8
    sub     x0, x0, #SeenKey__mem
1:  and     x5, x5, x6
    ldr     w8, [x7, x5, lsl #2]
    cbz     w8, 3f
    add     x8, x0, x8, lsl #5
    ldr     x3, [x1, #0]
    ldr     x4, [x8, #0]
    cmp     x3, x4
    b.ne    2f
    ldr     x3, [x1, #8]
    ldr     x4, [x8, #8]
    cmp     x3, x4
    b.ne    2f
    ldr     x3, [x1, #16]
    ldr     x4, [x8, #16]
    cmp     x3, x4
    b.ne    2f
    ldr     x3, [x1, #24]
    ldr     x4, [x8, #24]
    cmp     x3, x4
    b.eq    4f
2:  add     x5, x5, #1
    b       1b
3:  mov     x3, #0
    b       5f
4:  mov     x3, #1
5:  str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_seen_find_key

/* Seen and SeenKey pointers. Returns LANTERN_OK. */
LOCAL_FUNCTION lantern_seen_add_key
    UNWIND_END_PROLOGUE
    SEEN_HASH_MUL x8
    ldr     x5, [x1]
    ldr     x3, [x1, #24]
    madd    x5, x5, x8, x3
    ldr     x3, [x1, #16]
    madd    x5, x5, x8, x3
    ldr     x3, [x1, #8]
    madd    x5, x5, x8, x3
    eor     x5, x5, x5, lsr #29
    ldr     x6, [x0, #(Seen_index + 8)]
    sub     x6, x6, #1
    ldr     x7, [x0, #Seen_index]
    add     x7, x0, x7
1:  and     x5, x5, x6
    ldr     w8, [x7, x5, lsl #2]
    cbz     w8, 3f
2:  add     x5, x5, #1
    b       1b
3:  ldr     x6, [x0, #(Seen_keys + 8)]
    ldr     x8, [x0, #Seen_keys]
    add     x8, x0, x8
    add     x8, x8, x6, lsl #5
    ldr     x3, [x1, #0]
    str     x3, [x8, #0]
    ldr     x3, [x1, #8]
    str     x3, [x8, #8]
    ldr     x3, [x1, #16]
    str     x3, [x8, #16]
    ldr     x3, [x1, #24]
    str     x3, [x8, #24]
    add     x6, x6, #1
    str     x6, [x0, #(Seen_keys + 8)]
    str     w6, [x7, x5, lsl #2]
    mov     x0, #0
    ret
END_FUNCTION lantern_seen_add_key

/* The caller reserves 48 bytes for the key, result and live registers. */
.macro SEEN_FIND_KEY off
    stp     x1, x2, [sp, #(L + \off + 0)]
    stp     x3, x4, [sp, #(L + \off + 16)]
    add     x1, sp, #(L + \off)
    add     x2, x1, #32
    bl      lantern_seen_find_key
    ldp     x1, x2, [sp, #(L + \off + 0)]
    ldp     x3, x4, [sp, #(L + \off + 16)]
    ldr     x0, [sp, #(L + \off + 32)]
.endm

.macro SEEN_ADD_KEY off
    stp     x1, x2, [sp, #(L + \off + 0)]
    stp     x3, x4, [sp, #(L + \off + 16)]
    stp     x7, x8, [sp, #(L + \off + 32)]
    add     x1, sp, #(L + \off)
    bl      lantern_seen_add_key
    ldp     x1, x2, [sp, #(L + \off + 0)]
    ldp     x3, x4, [sp, #(L + \off + 16)]
    ldp     x7, x8, [sp, #(L + \off + 32)]
.endm

/*
 * The index of seen x0 from its keys: every slot empty, then each key's position + 1, in key order, at the
 * first empty slot from its hash; x0 = 0. A leaf; uses x1-x9. x1 the mask, x2 the slots, x3 the key, x4 the
 * keys, x5 its position + 1, x6 a slot, x9 M.
 */
LOCAL_FUNCTION lantern_seen_index
    UNWIND_END_PROLOGUE
    ldr     x1, [x0, #(Seen_index + 8)]
    ldr     x2, [x0, #Seen_index]
    add     x2, x0, x2
    mov     x3, #0
1:  cmp     x3, x1
    b.hs    2f
    str     wzr, [x2, x3, lsl #2]
    add     x3, x3, #1
    b       1b
2:  sub     x1, x1, #1
    PART    x3, x4, x0, Seen_keys
    SEEN_HASH_MUL x9
    mov     x5, #0
3:  cmp     x5, x4
    b.hs    9f
    add     x5, x5, #1
    ldp     x6, x7, [x3]
    ldr     x8, [x3, #24]
    madd    x6, x6, x9, x8
    ldr     x8, [x3, #16]
    madd    x6, x6, x9, x8
    madd    x6, x6, x9, x7
    eor     x6, x6, x6, lsr #29
4:  and     x6, x6, x1
    ldr     w8, [x2, x6, lsl #2]
    cbz     w8, 5f
    add     x6, x6, #1
    b       4b
5:  str     w5, [x2, x6, lsl #2]
    add     x3, x3, #SeenKey__mem
    b       3b
9:  mov     x0, #0
    ret
END_FUNCTION lantern_seen_index
