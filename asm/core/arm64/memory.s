/*
 * Copy and zero, ARM64: helpers that every object of the core includes.
 */

LOCAL_FUNCTION lantern_copy
    UNWIND_END_PROLOGUE
    cmp     x2, #64
    b.lo    2f
1:  ldp     q0, q1, [x1]
    ldp     q2, q3, [x1, #32]
    add     x1, x1, #64
    stp     q0, q1, [x0]
    stp     q2, q3, [x0, #32]
    add     x0, x0, #64
    sub     x2, x2, #64
    cmp     x2, #64
    b.hs    1b
2:  cbz     x2, 4f
3:  ldrb    w3, [x1], #1
    strb    w3, [x0], #1
    subs    x2, x2, #1
    b.ne    3b
4:  ret
END_FUNCTION lantern_copy

/* In: aligned little-endian u64 length pointer, aligned output. Status: LANTERN_OK. */
LOCAL_FUNCTION lantern_zero
    UNWIND_END_PROLOGUE
    ldr     x0, [x0]
    cmp     x0, #16
    b.lo    2f
1:  stp     xzr, xzr, [x1], #16
    sub     x0, x0, #16
    cmp     x0, #16
    b.hs    1b
2:  cbz     x0, 4f
3:  strb    wzr, [x1], #1
    subs    x0, x0, #1
    b.ne    3b
4:  ret
END_FUNCTION lantern_zero

/* Pass an aligned fixed length word and an aligned destination. */
.macro ZERO_LENGTH dst, length
    mov     x1, \dst
    ADDRESS x0, \length
    bl      lantern_zero
.endm

/* The caller's length word at slot is separate from the aligned destination. */
.macro ZERO_ALIGNED dst, bytes, slot
    str     \bytes, [sp, #(\slot)]
    mov     x1, \dst
    add     x0, sp, #(\slot)
    bl      lantern_zero
.endm

/*
 * Zero a span that may start inside a packed field. Write only its unaligned
 * prefix here, then pass the remaining aligned span to lantern_zero. The caller
 * reserves an aligned frame word at slot, separate from the destination.
 */
.macro ZERO_SPAN dst, bytes, slot
1251:
    tst     \dst, #7
    b.eq    1252f
    cbz     \bytes, 1253f
    strb    wzr, [\dst], #1
    sub     \bytes, \bytes, #1
    b       1251b
1252:
    str     \bytes, [sp, #(\slot)]
    mov     x1, \dst
    add     x0, sp, #(\slot)
    bl      lantern_zero
    b       1254f
1253:
    mov     x0, #LANTERN_OK
1254:
.endm
