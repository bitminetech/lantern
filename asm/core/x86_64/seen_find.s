/*
 * Finding a block of Seen, x86-64: a helper of the common object and of each fork's object.
 * Requirements: docs/reference/networking.md.
 */

/* Table, root query, output index. */
LOCAL_FUNCTION lantern_seen_find_block
    UNWIND_END_PROLOGUE
    ROOT_LOOKUP
END_FUNCTION lantern_seen_find_block

/*
 * dst = the index hash of a SeenKey (networking.md, Seen): h = kind, then h = h * M + c, h * M + b,
 * h * M + a, then h xor (h >> 29). The operands may be memory; tmp a register.
 */
.macro SEEN_HASH dst, kind, a, b, c, tmp
    mov     \kind, \dst
    imul    $SEEN_HASH_M, \dst, \dst
    add     \c, \dst
    imul    $SEEN_HASH_M, \dst, \dst
    add     \b, \dst
    imul    $SEEN_HASH_M, \dst, \dst
    add     \a, \dst
    mov     \dst, \tmp
    shr     $29, \tmp
    xor     \tmp, \dst
.endm

/* Seen and SeenKey pointers, then output flag pointer. Returns LANTERN_OK. */
LOCAL_FUNCTION lantern_seen_find_key
    UNWIND_END_PROLOGUE
    SEEN_HASH %r9, 0(%rsi), 8(%rsi), 16(%rsi), 24(%rsi), %rax
    mov     (Seen_index + 8)(%rdi), %r10
    dec     %r10
    mov     Seen_index(%rdi), %r11
    add     %rdi, %r11
1:  and     %r10, %r9
    mov     (%r11,%r9,4), %eax
    test    %eax, %eax
    jz      3f
    shl     $5, %rax
    add     Seen_keys(%rdi), %rax
    mov     0(%rsi), %rcx
    cmp     %rcx, -32(%rdi,%rax)
    jne     2f
    mov     8(%rsi), %rcx
    cmp     %rcx, -24(%rdi,%rax)
    jne     2f
    mov     16(%rsi), %rcx
    cmp     %rcx, -16(%rdi,%rax)
    jne     2f
    mov     24(%rsi), %rcx
    cmp     %rcx, -8(%rdi,%rax)
    je      4f
2:  inc     %r9
    jmp     1b
3:  xor     %eax, %eax
    jmp     5f
4:  mov     $1, %eax
5:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_seen_find_key

/* Seen and SeenKey pointers. Returns LANTERN_OK. */
LOCAL_FUNCTION lantern_seen_add_key
    UNWIND_END_PROLOGUE
    SEEN_HASH %r9, 0(%rsi), 8(%rsi), 16(%rsi), 24(%rsi), %rax
    mov     (Seen_index + 8)(%rdi), %r10
    dec     %r10
    mov     Seen_index(%rdi), %r11
    add     %rdi, %r11
1:  and     %r10, %r9
    mov     (%r11,%r9,4), %eax
    test    %eax, %eax
    jz      3f
2:  inc     %r9
    jmp     1b
3:  mov     (Seen_keys + 8)(%rdi), %rax
    mov     %rax, %r10
    shl     $5, %r10
    add     Seen_keys(%rdi), %r10
    add     %rdi, %r10
    mov     0(%rsi), %rcx
    mov     %rcx, 0(%r10)
    mov     8(%rsi), %rcx
    mov     %rcx, 8(%r10)
    mov     16(%rsi), %rcx
    mov     %rcx, 16(%r10)
    mov     24(%rsi), %rcx
    mov     %rcx, 24(%r10)
    inc     %rax
    mov     %rax, (Seen_keys + 8)(%rdi)
    mov     %eax, (%r11,%r9,4)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_seen_add_key

/* The caller reserves 48 bytes for the key, result and live registers. */
.macro SEEN_FIND_KEY off
    mov     %rsi, (L + \off + 0)(%rsp)
    mov     %rdx, (L + \off + 8)(%rsp)
    mov     %rcx, (L + \off + 16)(%rsp)
    mov     %r8, (L + \off + 24)(%rsp)
    lea     (L + \off + 0)(%rsp), %rsi
    lea     (L + \off + 32)(%rsp), %rdx
    call    lantern_seen_find_key
    mov     (L + \off + 0)(%rsp), %rsi
    mov     (L + \off + 8)(%rsp), %rdx
    mov     (L + \off + 16)(%rsp), %rcx
    mov     (L + \off + 24)(%rsp), %r8
    mov     (L + \off + 32)(%rsp), %rax
.endm

.macro SEEN_ADD_KEY off
    mov     %rsi, (L + \off + 0)(%rsp)
    mov     %rdx, (L + \off + 8)(%rsp)
    mov     %rcx, (L + \off + 16)(%rsp)
    mov     %r8, (L + \off + 24)(%rsp)
    mov     %rax, (L + \off + 32)(%rsp)
    mov     %r11, (L + \off + 40)(%rsp)
    lea     (L + \off + 0)(%rsp), %rsi
    call    lantern_seen_add_key
    mov     (L + \off + 0)(%rsp), %rsi
    mov     (L + \off + 8)(%rsp), %rdx
    mov     (L + \off + 16)(%rsp), %rcx
    mov     (L + \off + 24)(%rsp), %r8
    mov     (L + \off + 32)(%rsp), %rax
    mov     (L + \off + 40)(%rsp), %r11
.endm

/*
 * The index of seen rdi from its keys: every slot empty, then each key's position + 1, in key order, at the
 * first empty slot from its hash; rax = 0. A leaf; uses rcx, rdx, rsi, r8-r11. rsi the key, rdx the keys
 * left, r8 its position + 1, r9 a slot, r10 the mask, r11 the slots.
 */
LOCAL_FUNCTION lantern_seen_index
    UNWIND_END_PROLOGUE
    mov     (Seen_index + 8)(%rdi), %r10
    mov     Seen_index(%rdi), %r11
    add     %rdi, %r11
    mov     %r10, %rcx
1:  test    %rcx, %rcx
    jz      2f
    dec     %rcx
    movl    $0, (%r11,%rcx,4)
    jmp     1b
2:  dec     %r10
    PART    %rsi, %rdx, %rdi, Seen_keys
    xor     %r8d, %r8d
3:  test    %rdx, %rdx
    jz      9f
    inc     %r8
    SEEN_HASH %r9, 0(%rsi), 8(%rsi), 16(%rsi), 24(%rsi), %rax
4:  and     %r10, %r9
    cmpl    $0, (%r11,%r9,4)
    je      5f
    inc     %r9
    jmp     4b
5:  mov     %r8d, (%r11,%r9,4)
    add     $SeenKey__mem, %rsi
    dec     %rdx
    jmp     3b
9:  xor     %eax, %eax
    ret
END_FUNCTION lantern_seen_index
