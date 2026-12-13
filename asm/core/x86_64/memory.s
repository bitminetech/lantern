/*
 * Copy and zero, x86-64: helpers that every object of the core includes.
 */

/* dst rdi, src rsi, n rdx: forward, so a copy to a lower, overlapping place is right. */
LOCAL_FUNCTION lantern_copy
    UNWIND_END_PROLOGUE
    mov     %rdx, %rcx
    rep movsb
    RETURN_OK
END_FUNCTION lantern_copy

/* In: aligned little-endian u64 length pointer, aligned output. Status: LANTERN_OK. */
LOCAL_FUNCTION lantern_zero
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rcx
    mov     %rsi, %rdi
    xor     %eax, %eax
    rep stosb
    ret
END_FUNCTION lantern_zero

/* Pass an aligned fixed length word and an aligned destination. */
.macro ZERO_LENGTH dst, length
    mov     \dst, %rsi
    ADDRESS %rdi, \length
    call    lantern_zero
.endm

/* The caller's length word at slot is separate from the aligned destination. */
.macro ZERO_ALIGNED dst, bytes, slot
    mov     \bytes, (\slot)(%rsp)
    mov     \dst, %rsi
    lea     (\slot)(%rsp), %rdi
    call    lantern_zero
    mov     (\slot)(%rsp), %rsi
.endm

/*
 * Zero a span that may start inside a packed field. Write only its unaligned
 * prefix here, then pass the remaining aligned span to lantern_zero. The caller
 * reserves two aligned frame words at slot, separate from the destination.
 */
.macro ZERO_SPAN dst, bytes, slot
    mov     \bytes, %rcx
1251:
    testb   $7, %dil
    jz      1252f
    test    %rcx, %rcx
    jz      1253f
    movb    $0, (\dst)
    inc     \dst
    dec     %rcx
    jmp     1251b
1252:
    mov     %rcx, (\slot)(%rsp)
    mov     %rsi, ((\slot) + 8)(%rsp)
    mov     \dst, %rsi
    lea     (\slot)(%rsp), %rdi
    call    lantern_zero
    mov     ((\slot) + 8)(%rsp), %rsi
    jmp     1254f
1253:
    xor     %eax, %eax
1254:
.endm
