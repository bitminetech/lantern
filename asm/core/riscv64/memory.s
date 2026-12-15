/*
 * Copy and zero, RISC-V: helpers that every object of the core includes.
 */

/* dst a0, src a1, n a2: 32 bytes at a time when both are 8-aligned, else a byte at a time. */
LOCAL_FUNCTION lantern_copy
    UNWIND_END_PROLOGUE
    or      a3, a0, a1
    andi    a3, a3, 7
    bnez    a3, 3f
    li      a3, 32
1:  bltu    a2, a3, 2f
    ld      a4, 0(a1)
    ld      a5, 8(a1)
    ld      a6, 16(a1)
    ld      a7, 24(a1)
    sd      a4, 0(a0)
    sd      a5, 8(a0)
    sd      a6, 16(a0)
    sd      a7, 24(a0)
    addi    a1, a1, 32
    addi    a0, a0, 32
    addi    a2, a2, -32
    j       1b
2:  li      a3, 8
21: bltu    a2, a3, 3f
    ld      a4, 0(a1)
    sd      a4, 0(a0)
    addi    a1, a1, 8
    addi    a0, a0, 8
    addi    a2, a2, -8
    j       21b
3:  beqz    a2, 4f
    lbu     a4, 0(a1)
    sb      a4, 0(a0)
    addi    a1, a1, 1
    addi    a0, a0, 1
    addi    a2, a2, -1
    j       3b
4:  ret
END_FUNCTION lantern_copy

/* In: aligned little-endian u64 length pointer, aligned output. Status: LANTERN_OK. */
LOCAL_FUNCTION lantern_zero
    UNWIND_END_PROLOGUE
    ld      a0, 0(a0)
    li      a2, 8
1:  bltu    a0, a2, 3f
    sd      zero, 0(a1)
    addi    a1, a1, 8
    addi    a0, a0, -8
    j       1b
3:  beqz    a0, 4f
    sb      zero, 0(a1)
    addi    a1, a1, 1
    addi    a0, a0, -1
    j       3b
4:  ret
END_FUNCTION lantern_zero

/* Pass an aligned fixed length word and an aligned destination. */
.macro ZERO_LENGTH dst, length
    mv      a1, \dst
    ADDRESS a0, \length
    call    lantern_zero
.endm

/* Keep the length word in local storage or the final padding word.
 * The intervening words hold ra and the saved registers. */
.macro CHECK_ZERO_SLOT slot
    .if (\slot) < 0 || ((\slot) & 7) || ((\slot) >= .Lframe_locals && (\slot) != .Lframe_padding)
    .error "zero length word outside locals or frame padding"
    .endif
.endm

/* The caller's length word at slot is separate from the aligned destination. */
.macro ZERO_ALIGNED dst, bytes, slot
    CHECK_ZERO_SLOT \slot
    sd      \bytes, (\slot)(sp)
    mv      a1, \dst
    addi    a0, sp, (\slot)
    call    lantern_zero
.endm

/*
 * Zero a span that may start inside a packed field. Write only its unaligned
 * prefix here, then pass the remaining aligned span to lantern_zero. The caller
 * uses the aligned frame padding word at slot, separate from the destination.
 */
.macro ZERO_SPAN dst, bytes, slot
    CHECK_ZERO_SLOT \slot
1251:
    andi    a2, \dst, 7
    beqz    a2, 1252f
    beqz    \bytes, 1253f
    sb      zero, 0(\dst)
    addi    \dst, \dst, 1
    addi    \bytes, \bytes, -1
    j       1251b
1252:
    sd      \bytes, (\slot)(sp)
    mv      a1, \dst
    addi    a0, sp, (\slot)
    call    lantern_zero
    j       1254f
1253:
    li      a0, LANTERN_OK
1254:
.endm
