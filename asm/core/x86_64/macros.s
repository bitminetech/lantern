/*
 * Macros of the x86-64 core. Included once by lantern.s. AT&T syntax.
 * Register use follows the ARM64 core: rbx, rbp, r12-r15 for its x19-x24, and the
 * stack slots S7-S10 for x25-x28; rax, rcx, rdx, rsi, rdi, r8 and r9 for temporaries;
 * r10 and r11 for these macros; xmm0-xmm2 for 32-byte copies and compares.
 */

/*
 * Frame of a non-leaf function: rbx, rbp, r12-r15 pushed, then the slots S7-S10 at
 * rsp + 0 and the locals at rsp + L. locals: a multiple of 16.
 */
.macro ENTER locals
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    push    %r13
    UNWIND_PUSH %r13
    push    %r14
    UNWIND_PUSH %r14
    push    %r15
    UNWIND_PUSH %r15
    sub     $(\locals + 40), %rsp
    UNWIND_ALLOC (\locals + 40)
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE locals
    UNWIND_BEGIN_EPILOGUE
    add     $(\locals + 40), %rsp
    UNWIND_FREE (\locals + 40)
    pop     %r15
    UNWIND_POP %r15
    pop     %r14
    UNWIND_POP %r14
    pop     %r13
    UNWIND_POP %r13
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
.endm

/* The four saved slots, then the locals of a non-leaf function. */
.set S7, 0
.set S8, 8
.set S9, 16
.set S10, 24
.set L, 32

/* Frame of a small non-leaf function: locals at rsp + 0. locals: a multiple of 16. */
.macro FRAME locals
    sub     $(\locals + 8), %rsp
    UNWIND_ALLOC (\locals + 8)
    UNWIND_END_PROLOGUE
.endm

.macro UNFRAME locals
    UNWIND_BEGIN_EPILOGUE
    add     $(\locals + 8), %rsp
    UNWIND_FREE (\locals + 8)
    UNWIND_END_EPILOGUE
    ret
.endm

/* A leaf function needs no frame. */
.macro LEAF name
    FUNCTION \name
    UNWIND_END_PROLOGUE
.endm

.macro RETURN_OK
    xor     %eax, %eax
    ret
.endm

/* reg = imm, for any 64-bit imm. */
.macro MOVQ reg, imm
.if ((\imm) >= -0x80000000) && ((\imm) <= 0x7fffffff)
    mov     $(\imm), \reg
.else
    movabs  $(\imm), \reg
.endif
.endm

/* A part of a value: base = value + its PartRef's offset, count = the PartRef's count. base is not value. */
.macro PART base, count, value, ref
    mov     ((\ref) + 8)(\value), \count
    mov     (\ref)(\value), \base
    add     \value, \base
.endm

/* dst = &state.validators[idx] of state st. dst is not st or idx. Uses r11. */
.macro VALIDATOR dst, st, idx
    mov     BeaconState_validators(\st), \dst
    add     \st, \dst
    mov     \idx, %r11
    shl     $7, %r11
    add     %r11, \dst
.endm

/* dst = 32 bytes at src. Uses xmm0, xmm1. */
.macro COPY32 dst, src
    movdqu  (\src), %xmm0
    movdqu  16(\src), %xmm1
    movdqu  %xmm0, (\dst)
    movdqu  %xmm1, 16(\dst)
.endm

/* The NODE_BID_BYTES (72) of a block's bid fields from src to dst. Uses xmm0, xmm1. */
.macro COPY_BID dst, src
    COPY32  \dst, \src
    movdqu  32(\src), %xmm0
    movdqu  48(\src), %xmm1
    movdqu  %xmm0, 32(\dst)
    movdqu  %xmm1, 48(\dst)
    movq    64(\src), %xmm0
    movq    %xmm0, 64(\dst)
.endm

/* Branch to label when the 32 bytes at a and at b differ. Uses xmm0-xmm2, r11. */
.macro NE32 a, b, label
    movdqu  (\a), %xmm0
    movdqu  (\b), %xmm1
    pcmpeqb %xmm1, %xmm0
    movdqu  16(\a), %xmm1
    movdqu  16(\b), %xmm2
    pcmpeqb %xmm2, %xmm1
    pand    %xmm1, %xmm0
    pmovmskb %xmm0, %r11d
    cmp     $0xffff, %r11d
    jne     \label
.endm

/* Branch to fail when scratch s has fewer than S(k) + extra bytes for the validators of state st. Uses r10, r11. */
.macro NEED_SCRATCH_B s, st, k, extra, fail
    mov     (BeaconState_validators + 8)(\st), %r10
    lea     LIST_FIXED(,%r10,8), %r10
    imul    $(\k), %r10, %r10
    MOVQ    %r11, (LANTERN_SCRATCH_FIXED + (\extra))
    add     %r11, %r10
    cmp     %r10, (\s)
    jb      \fail
.endm

.macro NEED_SCRATCH s, st, k, fail
    NEED_SCRATCH_B \s, \st, \k, 0, \fail
.endm

/* dst = list i of scratch s, whose size is tot: s + tot - (i + 1) * L(n), with its size set. Uses r10, r11. */
.macro SCRATCH_LIST dst, s, tot, i, nreg
    lea     LIST_FIXED(,\nreg,8), %r10
    imul    $((\i) + 1), %r10, %r11
    mov     \tot, \dst
    sub     %r11, \dst
    add     \s, \dst
    mov     %r10, (\dst)
.endm

/* dst = list number ireg (a register) of scratch s, whose size is tot, with its size set. Uses r10, r11. */
.macro SCRATCH_LIST_R dst, s, tot, ireg, nreg
    lea     LIST_FIXED(,\nreg,8), %r10
    lea     1(\ireg), %r11
    imul    %r10, %r11
    mov     \tot, \dst
    sub     %r11, \dst
    add     \s, \dst
    mov     %r10, (\dst)
.endm

/* Give a callee scratch s without its last k lists: its size becomes tot - k * L(n). Uses r10, r11. */
.macro SCRATCH_GIVE s, tot, k, nreg
    lea     LIST_FIXED(,\nreg,8), %r10
    imul    $(\k), %r10, %r10
    mov     \tot, %r11
    sub     %r10, %r11
    mov     %r11, (\s)
.endm

/*
 * Walk the ascending list at cursor cur (end end) to the first entry >= v;
 * set flag to 1 when it equals v, else 0. Uses r11.
 */
.macro IN_SORTED v, cur, end, flag
    mov     $0, \flag
95: cmp     \end, \cur
    jae     98f
    mov     (\cur), %r11
    cmp     \v, %r11
    jae     97f
    add     $8, \cur
    jmp     95b
97: jne     98f
    mov     $1, \flag
98:
.endm

/*
 * After a call to a function that changes no state, with its status in rax:
 * go on when 0; return rax through fail when it is LANTERN_BUFFER_TOO_SMALL;
 * else write it to the result at register res and branch to done.
 */
.macro CHECK_STATUS res, fail, done
    test    %rax, %rax
    jz      99f
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      \fail
    mov     %rax, (\res)
    jmp     \done
99:
.endm

/* reg = the address of label, in this object. */
.macro ADDRESS reg, label
    lea     \label(%rip), \reg
.endm

/* Call lantern_<fork>_<name> for the fork in r10 (FORK_PHASE0 to FORK_GLOAS). */
.macro FORK_CALL name
    cmp     $FORK_ALTAIR, %r10
    jae     81f
    CALL_GLOBAL lantern_phase0_\name
    jmp     89f
81: cmp     $FORK_BELLATRIX, %r10
    jae     82f
    CALL_GLOBAL lantern_altair_\name
    jmp     89f
82: cmp     $FORK_CAPELLA, %r10
    jae     83f
    CALL_GLOBAL lantern_bellatrix_\name
    jmp     89f
83: cmp     $FORK_DENEB, %r10
    jae     84f
    CALL_GLOBAL lantern_capella_\name
    jmp     89f
84: cmp     $FORK_ELECTRA, %r10
    jae     85f
    CALL_GLOBAL lantern_deneb_\name
    jmp     89f
85: cmp     $FORK_FULU, %r10
    jae     86f
    CALL_GLOBAL lantern_electra_\name
    jmp     89f
86: cmp     $FORK_GLOAS, %r10
    jae     87f
    CALL_GLOBAL lantern_fulu_\name
    jmp     89f
87: CALL_GLOBAL lantern_gloas_\name
89:
.endm

/* Call lantern_<fork>_<name> for the fork in r10, bellatrix to gloas. */
.macro FORK_CALL_BELLATRIX name
    cmp     $FORK_CAPELLA, %r10
    jae     91f
    CALL_GLOBAL lantern_bellatrix_\name
    jmp     96f
91: cmp     $FORK_DENEB, %r10
    jae     92f
    CALL_GLOBAL lantern_capella_\name
    jmp     96f
92: cmp     $FORK_ELECTRA, %r10
    jae     93f
    CALL_GLOBAL lantern_deneb_\name
    jmp     96f
93: cmp     $FORK_FULU, %r10
    jae     94f
    CALL_GLOBAL lantern_electra_\name
    jmp     96f
94: cmp     $FORK_GLOAS, %r10
    jae     95f
    CALL_GLOBAL lantern_fulu_\name
    jmp     96f
95: CALL_GLOBAL lantern_gloas_\name
96:
.endm

/*
 * Call the total node slot query. The caller reserves these bytes at the end of its
 * fixed frame. The first word is the output, followed by saves for the registers
 * used across the call. Leave the clock projection and output disjoint.
 * Status zero supplies the slot. Treat any nonzero status as an unavailable slot
 * and use the zero-slot fallback without consuming an uninitialized word.
 */
.set NODE_CURRENT_SLOT_BYTES, 48

.macro NODE_CURRENT_SLOT slot
    mov     %rdi, (\slot + 8)(%rsp)
    mov     %rsi, (\slot + 16)(%rsp)
    mov     %r8, (\slot + 24)(%rsp)
    mov     %r9, (\slot + 32)(%rsp)
    lea     Store_time_ms(%rdi), %rdi
    lea     \slot(%rsp), %rsi
    call    lantern_node_store_slot
    test    %rax, %rax
    jz      991f
    movq    $0, \slot(%rsp)
991:
    mov     \slot(%rsp), %rax
    mov     (\slot + 8)(%rsp), %rdi
    mov     (\slot + 16)(%rsp), %rsi
    mov     (\slot + 24)(%rsp), %r8
    mov     (\slot + 32)(%rsp), %r9
.endm

/* Two private words hold the scalar slot and fork output. Preserve rdi. */
.set NODE_FORK_LOCALS, 16
.macro NODE_FORK off
    mov     %rdi, \off(%rsp)
    lea     \off(%rsp), %rdi
    lea     (\off + 8)(%rsp), %rdx
    call    lantern_node_fork
    test    %rax, %rax
    jz      992f
    movq    $0, (\off + 8)(%rsp)
992:
    mov     (\off + 8)(%rsp), %rax
    mov     \off(%rsp), %rdi
.endm

/* Search a table by its first 32 bytes. The query contains the root,
 * row count and byte stride. Write the first index or UINT64_MAX. */
.macro ROOT_LOOKUP
    xor     %eax, %eax
1:  cmp     32(%rsi), %rax
    jae     2f
    mov     (%rdi), %rcx
    xor     (%rsi), %rcx
    mov     8(%rdi), %r8
    xor     8(%rsi), %r8
    or      %r8, %rcx
    mov     16(%rdi), %r8
    xor     16(%rsi), %r8
    or      %r8, %rcx
    mov     24(%rdi), %r8
    xor     24(%rsi), %r8
    or      %r8, %rcx
    je      3f
    add     40(%rsi), %rdi
    add     $(1), %rax
    jmp     1b
2:  mov     $-1, %rax
3:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
.endm

/* The owner and key arrive in the first two argument registers. Reserve
 * 64 bytes at the caller's stack offset for query, index and saved base.
 * Convert the result index to a borrowed row address, or zero on a miss. */
.macro FIND_ROOT_ROW target, field, stride, at
    mov     \field(%rdi), %rax
    mov     (\field + 8)(%rdi), %rcx
    add     %rax, %rdi
    mov     %rdi, (\at + 56)(%rsp)
    mov     %rcx, (\at + 32)(%rsp)
    movq    $\stride, (\at + 40)(%rsp)
    mov     0(%rsi), %rax
    mov     %rax, (\at + 0)(%rsp)
    mov     8(%rsi), %rax
    mov     %rax, (\at + 8)(%rsp)
    mov     16(%rsi), %rax
    mov     %rax, (\at + 16)(%rsp)
    mov     24(%rsi), %rax
    mov     %rax, (\at + 24)(%rsp)
    lea     \at(%rsp), %rsi
    lea     (\at + 48)(%rsp), %rdx
    call    \target
    mov     (\at + 48)(%rsp), %rax
    cmp     $-1, %rax
    je      981f
    imul    $\stride, %rax, %rax
    add     (\at + 56)(%rsp), %rax
    jmp     982f
981:
    xor     %eax, %eax
982:
.endm

/* Search each row's leading 48-byte public key. The query ends with the
 * row count and byte stride. Return the first index or UINT64_MAX via out. */
.macro PUBKEY_LOOKUP
    xor     %eax, %eax
1:  cmp     48(%rsi), %rax
    jae     2f
    mov     (%rdi), %rcx
    xor     (%rsi), %rcx
    mov     8(%rdi), %r8
    xor     8(%rsi), %r8
    or      %r8, %rcx
    mov     16(%rdi), %r8
    xor     16(%rsi), %r8
    or      %r8, %rcx
    mov     24(%rdi), %r8
    xor     24(%rsi), %r8
    or      %r8, %rcx
    mov     32(%rdi), %r8
    xor     32(%rsi), %r8
    or      %r8, %rcx
    mov     40(%rdi), %r8
    xor     40(%rsi), %r8
    or      %r8, %rcx
    je      3f
    add     56(%rsi), %rdi
    add     $(1), %rax
    jmp     1b
2:  mov     $-1, %rax
3:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
.endm

/* The caller reserves 80 bytes for an aligned key copy, count, stride and
 * output index. Request keys may start four bytes past an aligned address. */
.macro FIND_PUBKEY_INDEX target, field, stride, at
    PART    %rcx, %rdx, %rdi, \field
    mov     %rcx, %rdi
    mov     %rdx, (\at + 48)(%rsp)
    movq    $\stride, (\at + 56)(%rsp)
    .irp off, 0, 8, 16, 24, 32, 40
    mov     \off(%rsi), %rax
    mov     %rax, (\at + \off)(%rsp)
    .endr
    lea     \at(%rsp), %rsi
    lea     (\at + 64)(%rsp), %rdx
    call    \target
    mov     (\at + 64)(%rsp), %rax
.endm

/* The caller constructs a private SeenRoot on its stack. Save its keep
 * and value fields while the query uses those words for count and stride.
 * Restore the fields before using the entry or appending the candidate. */
.macro FIND_SEEN_ROOT at
    mov     (Seen_roots + 8)(%rdi), %rcx
    add     Seen_roots(%rdi), %rdi
    lea     \at(%rsp), %rdx
    mov     %rdi, 8(%rdx)
    mov     %rsi, 16(%rdx)
    mov     88(%rsi), %rax
    mov     %rax, 24(%rdx)
    mov     96(%rsi), %rax
    mov     %rax, 32(%rdx)
    mov     %rcx, 88(%rsi)
    movq    $SeenRoot__mem, 96(%rsi)
    call    lantern_seen_find_root
    lea     \at(%rsp), %rdx
    mov     16(%rdx), %rsi
    mov     24(%rdx), %rax
    mov     %rax, 88(%rsi)
    mov     32(%rdx), %rax
    mov     %rax, 96(%rsi)
    mov     (%rdx), %rax
    cmp     $-1, %rax
    je      987f
    shl     $7, %rax
    add     8(%rdx), %rax
    jmp     988f
987:
    xor     %eax, %eax
988:
.endm

/* Search table, query, second, out. Each stride is the signed byte
 * distance to the next row in its view. Return the combined index. */
.macro SEARCH_ROOT_VIEWS
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
1:  cmp     32(%rsi), %rax
    jae     2f
    mov     (%rdi), %r9
    xor     (%rsi), %r9
    mov     8(%rdi), %r8
    xor     8(%rsi), %r8
    or      %r8, %r9
    mov     16(%rdi), %r8
    xor     16(%rsi), %r8
    or      %r8, %r9
    mov     24(%rdi), %r8
    xor     24(%rsi), %r8
    or      %r8, %r9
    je      3f
    add     $(1), %rax
    cmp     48(%rsi), %rax
    jb      4f
    je      5f
    add     56(%rsi), %rdi
    jmp     1b
4:  add     40(%rsi), %rdi
    jmp     1b
5:  mov     %rdx, %rdi
    jmp     1b
2:  mov     $-1, %rax
3:  mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
.endm

/* Store, Seen, root in the first three argument registers. q is an
 * 88-byte temporary at a fixed stack offset. Decode the index into
 * node, source, payload status and slot before reusing the temporary. */
.macro LOOKUP_BLOCK q
    lea     \q(%rsp), %rcx
    COPY32  %rcx, %rdx
    mov     (Store_blocks + 8)(%rdi), %r8
    add     Store_blocks(%rdi), %rdi
    PART    %rdx, %r9, %rsi, Seen_blocks
    mov     %rdi, 72(%rcx)
    mov     %rdx, 80(%rcx)
    mov     %r8, 48(%rcx)
    add     %r8, %r9
    mov     %r9, 32(%rcx)
    movq    $(-BlockNode__mem), 40(%rcx)
    movq    $SeenBlock__mem, 56(%rcx)
    dec     %r8
    imul    $BlockNode__mem, %r8, %r8
    add     %r8, %rdi
    cmpq    $0, 48(%rcx)
    cmovz   %rdx, %rdi
    mov     %rcx, %rsi
    add     $64, %rcx
    call    lantern_block_lookup
    lea     \q(%rsp), %rsi
    mov     64(%rsi), %rax
    cmp     $-1, %rax
    je      92f
    mov     48(%rsi), %r9
    cmp     %r9, %rax
    jae     91f
    dec     %r9
    sub     %rax, %r9
    mov     %r9, %rax
    imul    $BlockNode__mem, %r9, %r9
    add     72(%rsi), %r9
    mov     BlockNode_payload_status(%r9), %rcx
    mov     BlockNode_slot(%r9), %r8
    mov     $2, %edx
    jmp     93f
91: sub     %r9, %rax
    imul    $SeenBlock__mem, %rax, %rax
    add     80(%rsi), %rax
    mov     SeenBlock_payload_status(%rax), %rcx
    mov     SeenBlock_slot(%rax), %r8
    mov     $-1, %rax
    mov     $1, %edx
    jmp     93f
92: xor     %edx, %edx
    mov     $PAYLOAD_STATUS_NOT_VALIDATED, %ecx
    xor     %r8d, %r8d
93:
.endm

/* Hash a byte span with its separate length, header and digest pointers. */
.macro SHA256_AT_BODY hash
    FRAME 0
    mov     %rdi, %r8
    mov     %rdx, %rdi
    mov     (%rsi), %rdx
    mov     %r8, %rsi
    mov     %rdx, %r8
    shr     $(61), %r8
    jnz     1f
    mov     %rsi, %rax
    sub     %rdi, %rax
    mov     %rax, %r8
    add     %rdx, %r8
    jc      1f
    mov     %r8, (%rdi)
    mov     %rax, 8(%rdi)
    mov     %rdx, 16(%rdi)
    mov     %rcx, %rsi
    CALL_GLOBAL \hash
    jmp     2f
1:  mov     $LANTERN_INVALID_OVERFLOW, %eax
2:  UNFRAME 0
.endm
