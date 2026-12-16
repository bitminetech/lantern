/*
 * Finding a block of Seen, RISC-V: a helper of the common object and of each fork's object.
 * Requirements: docs/reference/networking.md.
 */

/* Table, root query, output index. */
LOCAL_FUNCTION lantern_seen_find_block
    UNWIND_END_PROLOGUE
    ROOT_LOOKUP
END_FUNCTION lantern_seen_find_block

/*
 * dst = the index hash of a SeenKey (networking.md, Seen): h = kind, then h = h * M + c, h * M + b,
 * h * M + a, then h xor (h >> 29). m holds SEEN_HASH_M; t a register.
 */
.macro SEEN_HASH dst, kind, a, b, c, m, t
    mul     \dst, \kind, \m
    add     \dst, \dst, \c
    mul     \dst, \dst, \m
    add     \dst, \dst, \b
    mul     \dst, \dst, \m
    add     \dst, \dst, \a
    srli    \t, \dst, 29
    xor     \dst, \dst, \t
.endm

/* Seen and SeenKey pointers, then output flag pointer. Returns LANTERN_OK. */
LOCAL_FUNCTION lantern_seen_find_key
    UNWIND_END_PROLOGUE
    li      t0, SEEN_HASH_M
    ld      a5, 0(a1)
    mul     a5, a5, t0
    ld      a3, 24(a1)
    add     a5, a5, a3
    mul     a5, a5, t0
    ld      a3, 16(a1)
    add     a5, a5, a3
    mul     a5, a5, t0
    ld      a3, 8(a1)
    add     a5, a5, a3
    srli    t1, a5, 29
    xor     a5, a5, t1
    ld      t1, (Seen_index + 8)(a0)
    addi    t1, t1, -1
    ld      a3, Seen_index(a0)
    add     a3, a0, a3
    ld      a4, Seen_keys(a0)
    add     a0, a0, a4
    addi    a0, a0, -SeenKey__mem
1:  and     a5, a5, t1
    slli    a4, a5, 2
    add     a4, a3, a4
    lwu     t0, 0(a4)
    beqz    t0, 3f
    slli    a4, t0, 5
    add     a4, a0, a4
    ld      t0, 0(a1)
    ld      a6, 0(a4)
    bne     t0, a6, 2f
    ld      t0, 8(a1)
    ld      a6, 8(a4)
    bne     t0, a6, 2f
    ld      t0, 16(a1)
    ld      a6, 16(a4)
    bne     t0, a6, 2f
    ld      t0, 24(a1)
    ld      a6, 24(a4)
    beq     t0, a6, 4f
2:  addi    a5, a5, 1
    j       1b
3:  li      a3, 0
    j       5f
4:  li      a3, 1
5:  sd      a3, 0(a2)
    li      a0, 0
    ret
END_FUNCTION lantern_seen_find_key

/* Seen and SeenKey pointers. Returns LANTERN_OK. */
LOCAL_FUNCTION lantern_seen_add_key
    UNWIND_END_PROLOGUE
    li      t0, SEEN_HASH_M
    ld      a5, 0(a1)
    mul     a5, a5, t0
    ld      a3, 24(a1)
    add     a5, a5, a3
    mul     a5, a5, t0
    ld      a3, 16(a1)
    add     a5, a5, a3
    mul     a5, a5, t0
    ld      a3, 8(a1)
    add     a5, a5, a3
    srli    t1, a5, 29
    xor     a5, a5, t1
    ld      t1, (Seen_index + 8)(a0)
    addi    t1, t1, -1
    ld      a3, Seen_index(a0)
    add     a3, a0, a3
1:  and     a5, a5, t1
    slli    a4, a5, 2
    add     a4, a3, a4
    lwu     t0, 0(a4)
    beqz    t0, 3f
2:  addi    a5, a5, 1
    j       1b
3:  ld      t1, (Seen_keys + 8)(a0)
    ld      a3, Seen_keys(a0)
    add     a3, a0, a3
    slli    a5, t1, 5
    add     a3, a3, a5
    ld      t0, 0(a1)
    sd      t0, 0(a3)
    ld      t0, 8(a1)
    sd      t0, 8(a3)
    ld      t0, 16(a1)
    sd      t0, 16(a3)
    ld      t0, 24(a1)
    sd      t0, 24(a3)
    addi    t1, t1, 1
    sd      t1, (Seen_keys + 8)(a0)
    sw      t1, 0(a4)
    li      a0, 0
    ret
END_FUNCTION lantern_seen_add_key

/* The caller reserves 48 bytes for the key, result and live registers. */
.macro SEEN_FIND_KEY off
    sd      a1, (L + \off + 0)(sp)
    sd      a2, (L + \off + 8)(sp)
    sd      a3, (L + \off + 16)(sp)
    sd      a4, (L + \off + 24)(sp)
    sd      a6, (L + \off + 32)(sp)
    addi    a1, sp, (L + \off)
    addi    a2, a1, 40
    call    lantern_seen_find_key
    ld      a1, (L + \off + 0)(sp)
    ld      a2, (L + \off + 8)(sp)
    ld      a3, (L + \off + 16)(sp)
    ld      a4, (L + \off + 24)(sp)
    ld      a6, (L + \off + 32)(sp)
    ld      a0, (L + \off + 40)(sp)
.endm

.macro SEEN_ADD_KEY off
    sd      a1, (L + \off + 0)(sp)
    sd      a2, (L + \off + 8)(sp)
    sd      a3, (L + \off + 16)(sp)
    sd      a4, (L + \off + 24)(sp)
    sd      t1, (L + \off + 32)(sp)
    addi    a1, sp, (L + \off)
    call    lantern_seen_add_key
    ld      a1, (L + \off + 0)(sp)
    ld      a2, (L + \off + 8)(sp)
    ld      a3, (L + \off + 16)(sp)
    ld      a4, (L + \off + 24)(sp)
    ld      t1, (L + \off + 32)(sp)
.endm

/*
 * The index of seen a0 from its keys: every slot empty, then each key's position + 1, in key order, at the
 * first empty slot from its hash; a0 = 0. A leaf; uses a1-a7, t0, t1. a1 the mask, a2 the slots, a3 the key,
 * a4 the keys, a5 its position + 1, a6 a slot, a7 M.
 */
LOCAL_FUNCTION lantern_seen_index
    UNWIND_END_PROLOGUE
    ld      a1, (Seen_index + 8)(a0)
    ld      a2, Seen_index(a0)
    add     a2, a0, a2
    li      a3, 0
1:  bgeu    a3, a1, 2f
    slli    t0, a3, 2
    add     t0, a2, t0
    sw      zero, 0(t0)
    addi    a3, a3, 1
    j       1b
2:  addi    a1, a1, -1
    PART    a3, a4, a0, Seen_keys
    li      a7, SEEN_HASH_M
    li      a5, 0
3:  bgeu    a5, a4, 9f
    addi    a5, a5, 1
    ld      a6, 0(a3)
    ld      t0, 24(a3)
    mul     a6, a6, a7
    add     a6, a6, t0
    ld      t0, 16(a3)
    mul     a6, a6, a7
    add     a6, a6, t0
    ld      t0, 8(a3)
    mul     a6, a6, a7
    add     a6, a6, t0
    srli    t0, a6, 29
    xor     a6, a6, t0
4:  and     a6, a6, a1
    slli    t0, a6, 2
    add     t0, a2, t0
    lwu     t1, 0(t0)
    beqz    t1, 5f
    addi    a6, a6, 1
    j       4b
5:  sw      a5, 0(t0)
    addi    a3, a3, SeenKey__mem
    j       3b
9:  li      a0, 0
    ret
END_FUNCTION lantern_seen_index
