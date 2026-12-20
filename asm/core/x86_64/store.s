/*
 * The fork choice Store's own functions, x86-64: they read no fork's layouts.
 * Requirements: docs/reference/fork-choice.md.
 */

LEAF lantern_store_size
    mov     StoreRoom_validators(%rdi), %r8
    mov     %r8, %rcx
    shr     $59, %rcx
    jnz     9f
    shl     $5, %r8
    mov     StoreRoom_nodes(%rdi), %rax
    mov     $BlockNode__mem, %ecx
    mul     %rcx
    jc      9f
    add     %rax, %r8
    jc      9f
    add     $STORE_FIXED, %r8
    jc      9f
    mov     %r8, (%rsi)
    RETURN_OK
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_store_size

/* Check the new validator offset before subtracting it from the output
 * size. Dividing the remainder by the validator stride avoids overflow.
 * Preserve the caller's size word and skip unused block capacity. */
.if StoreValidator__mem != 32 || (BlockNode__mem % 8) != 0 || (STORE_FIXED % 8) != 0
.error "unexpected Store layout"
.endif
LEAF lantern_store_copy
    mov     %rdx, %r8
    mov     %rdi, %r9
    mov     StoreRoom_nodes(%rsi), %rax
    mov     StoreRoom_validators(%rsi), %r10
    cmp     (Store_blocks + 8)(%r9), %rax
    jb      9f
    cmp     (Store_validators + 8)(%r9), %r10
    jb      9f
    mov     $BlockNode__mem, %ecx
    mul     %rcx
    jc      9f
    add     $STORE_FIXED, %rax
    jc      9f
    mov     %rax, %r11
    mov     (%r8), %rcx
    cmp     %rax, %rcx
    jb      9f
    sub     %rax, %rcx
    shr     $5, %rcx
    cmp     %r10, %rcx
    jb      9f

    mov     %r9, %rsi
    add     $8, %rsi
    mov     %r8, %rdi
    add     $8, %rdi
    mov     $(STORE_FIXED - 8), %ecx
    rep movsb
    mov     $STORE_FIXED, %eax
    mov     %rax, Store_blocks(%r8)
    mov     %r11, Store_validators(%r8)
    mov     %r10, (Store_validators + 8)(%r8)

    mov     Store_blocks(%r9), %rsi
    add     %r9, %rsi
    mov     (Store_blocks + 8)(%r9), %rax
    mov     $BlockNode__mem, %ecx
    mul     %rcx
    mov     %rax, %rcx
    rep movsb
    mov     %r8, %rdi
    add     %r11, %rdi
    mov     Store_validators(%r9), %rsi
    add     %r9, %rsi
    mov     (Store_validators + 8)(%r9), %rcx
    sub     %rcx, %r10
    shl     $5, %rcx
    rep movsb

    test    %r10, %r10
    jz      8f
    mov     $0, %eax
    mov     $-1, %rcx
1:  mov     %rax, (%rdi)
    mov     %rcx, 8(%rdi)
    mov     %rax, 16(%rdi)
    mov     %rax, 24(%rdi)
    add     $StoreValidator__mem, %rdi
    sub     $1, %r10
    jnz     1b
8:  RETURN_OK
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION lantern_store_copy

/*
 * Optimistic sync: rdi store, rsi node, rdx payload_status, rcx result. rsi node index,
 * r8 node count, r9 nodes, rax the node.
 */
LEAF lantern_store_payload_status
    mov     (%rsi), %rsi
    mov     (%rdx), %rdx
    mov     (Store_blocks + 8)(%rdi), %r8
    cmp     %r8, %rsi
    jae     8f
    mov     Store_blocks(%rdi), %r9
    add     %rdi, %r9
    imul    $BlockNode__mem, %rsi, %rax
    add     %r9, %rax
    cmpq    $PAYLOAD_STATUS_NOT_VALIDATED, BlockNode_payload_status(%rax)
    jne     6f                              # only NOT_VALIDATED blocks change
    test    %rdx, %rdx
    jz      3f
    cmp     $PAYLOAD_STATUS_INVALIDATED, %rdx
    jne     6f
    movq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%rax)    # the payload and those that build on it: children come after parents
    inc     %rsi
1:  cmp     %r8, %rsi
    jae     6f
    imul    $BlockNode__mem, %rsi, %rax
    add     %r9, %rax
    mov     BlockNode_payload_parent(%rax), %rdx
    cmp     $-1, %rdx
    je      2f
    imul    $BlockNode__mem, %rdx, %rdx
    cmpq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%r9,%rdx)
    jne     2f
    cmpq    $PAYLOAD_STATUS_NOT_VALIDATED, BlockNode_payload_status(%rax)
    jne     2f
    movq    $PAYLOAD_STATUS_INVALIDATED, BlockNode_payload_status(%rax)
2:  inc     %rsi
    jmp     1b
3:  movq    $PAYLOAD_STATUS_VALID, BlockNode_payload_status(%rax)  # VALID: the payload and the NOT_VALIDATED payloads it builds on
    mov     BlockNode_payload_parent(%rax), %rsi
    cmp     $-1, %rsi
    je      6f
    imul    $BlockNode__mem, %rsi, %rax
    add     %r9, %rax
    cmpq    $PAYLOAD_STATUS_NOT_VALIDATED, BlockNode_payload_status(%rax)
    je      3b
6:  xor     %eax, %eax
    mov     %rax, (%rcx)
    ret
8:  movq    $LANTERN_INVALID_UNKNOWN_BLOCK, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_store_payload_status

/*
 * (store, scratch): rbx store, rbp the new index of each node (a u64 each at the end of scratch,
 * NODE_NONE when dropped), r12 the node count, r13 the finalized node, r14 the nodes, r15 i,
 * r8 the nodes kept, r9 a kept node's new place.
 */
FUNCTION lantern_store_prune
    ENTER 0
    mov     %rdi, %rbx
    mov     (Store_blocks + 8)(%rbx), %r12
    mov     (%rsi), %rax                    # scratch: S(1), the map at its end
    lea     (LIST_FIXED + LANTERN_SCRATCH_FIXED)(,%r12,8), %rcx
    cmp     %rcx, %rax
    jb      9f
    and     $-8, %rax                       # stop at the last complete scratch word
    lea     (%rsi,%rax), %rbp
    mov     %r12, %rcx
    shl     $3, %rcx
    sub     %rcx, %rbp
    mov     Store_blocks(%rbx), %r14
    add     %rbx, %r14
    lea     (Store_finalized_checkpoint + 8)(%rbx), %rsi    # the finalized node, newest first
    mov     %r12, %r13
1:  test    %r13, %r13
    jz      8f
    dec     %r13
    imul    $BlockNode__mem, %r13, %rdi
    add     %r14, %rdi
    mov     (%rdi), %rax
    cmp     (%rsi), %rax
    jne     1b
    mov     8(%rdi), %rax
    cmp     8(%rsi), %rax
    jne     1b
    mov     16(%rdi), %rax
    cmp     16(%rsi), %rax
    jne     1b
    mov     24(%rdi), %rax
    cmp     24(%rsi), %rax
    jne     1b
    xor     %r15d, %r15d                    # the map: parents come first
    xor     %r8d, %r8d
2:  cmp     %r12, %r15
    jae     5f
    mov     $-1, %rax
    cmp     %r13, %r15
    jb      4f
    je      3f
    imul    $BlockNode__mem, %r15, %rdi
    add     %r14, %rdi
    mov     BlockNode_parent(%rdi), %rcx
    cmp     $-1, %rcx
    je      4f
    cmp     %r13, %rcx
    jb      4f
    cmpq    $-1, (%rbp,%rcx,8)
    je      4f
3:  mov     %r8, %rax
    inc     %r8
4:  mov     %rax, (%rbp,%r15,8)
    inc     %r15
    jmp     2b
5:  mov     %r13, %r15                      # the kept nodes move down, with their new parents
6:  cmp     %r12, %r15
    jae     7f
    mov     (%rbp,%r15,8), %rax
    cmp     $-1, %rax
    je      65f
    imul    $BlockNode__mem, %r15, %rsi
    add     %r14, %rsi
    imul    $BlockNode__mem, %rax, %rdi
    add     %r14, %rdi
    mov     %rdi, %r9
    mov     $-1, %rdx
    cmp     %r13, %r15
    je      61f
    mov     BlockNode_parent(%rsi), %rcx
    mov     (%rbp,%rcx,8), %rdx
61: mov     BlockNode_payload_parent(%rsi), %r10    # and payload parents, NODE_NONE when dropped
    cmp     $-1, %r10
    je      611f
    mov     (%rbp,%r10,8), %r10
611: cmp    %rsi, %rdi
    je      64f
    mov     $(BlockNode__mem / 8), %ecx
    rep movsq
64: mov     %rdx, BlockNode_parent(%r9)
    mov     %r10, BlockNode_payload_parent(%r9)
65: inc     %r15
    jmp     6b
7:  PART    %rsi, %rcx, %rbx, Store_validators      # each latest_node to its new index
71: test    %rcx, %rcx
    jz      73f
    mov     StoreValidator_latest_node(%rsi), %rax
    cmp     %r12, %rax
    jae     72f
    mov     (%rbp,%rax,8), %rax
    mov     %rax, StoreValidator_latest_node(%rsi)
72: add     $StoreValidator__mem, %rsi
    dec     %rcx
    jmp     71b
73: mov     %r8, (Store_blocks + 8)(%rbx)
    xor     %eax, %eax
    LEAVE 0
8:  mov     $LANTERN_INVALID_UNKNOWN_BLOCK, %eax
    LEAVE 0
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 0
END_FUNCTION lantern_store_prune
