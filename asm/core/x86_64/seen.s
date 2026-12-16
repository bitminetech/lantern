/*
 * Sizing, making, growing and pruning Seen, x86-64: it reads no fork's layouts.
 * Requirements: docs/reference/networking.md.
 */

.if SeenKey__mem != 32 || SeenBits__mem != 320 || SeenBlock__mem != 48 || SeenRoot__mem != 128 || SEEN_BITS_BYTES * 8 < MAX_VALIDATORS_PER_COMMITTEE || SEEN_BITS_BYTES * 8 < SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT
.error "the gossip code assumes the Seen layouts of include/lantern.inc"
.endif

/* Copy the entries of stride bytes of part ref of seen rbx into out r12, and set the part's count. Uses r13. */
.macro SEEN_PART_COPY ref, stride
    PART    %rsi, %r13, %rbx, \ref
    mov     \ref(%r12), %rdi
    add     %r12, %rdi
    imul    $(\stride), %r13, %rdx
    call    lantern_copy
    mov     %r13, ((\ref) + 8)(%r12)
.endm

/* rax = the slots of the index of a Seen of rcx keys: the smallest power of two at or above 2 * rcx. Uses rcx. */
.macro SEEN_SLOTS
    add     %rcx, %rcx
    mov     $(1), %eax
100: cmp    %rcx, %rax
    jae     101f
    shl     $(1), %rax
    jmp     100b
101:
.endm

LEAF lantern_seen_size
    mov     %rsi, %r9
    MOVQ    %r8, SEEN_FIXED
    mov     SeenRoom_keys(%rdi), %rcx       # below SEEN_KEYS_MAX: the index, 4 bytes a slot, whole words
    MOVQ    %rax, SEEN_KEYS_MAX
    cmp     %rax, %rcx
    jae     9f
    SEEN_SLOTS
    lea     7(,%rax,4), %rax
    and     $-8, %rax
    add     %rax, %r8
    mov     SeenRoom_keys(%rdi), %rax       # keys * 32
    shl     $5, %rax
    add     %rax, %r8
    mov     SeenRoom_bits(%rdi), %rax
    mov     $SeenBits__mem, %ecx
    mul     %rcx
    jc      9f
    add     %rax, %r8
    jc      9f
    mov     SeenRoom_blocks(%rdi), %rax
    mov     $SeenBlock__mem, %ecx
    mul     %rcx
    jc      9f
    add     %rax, %r8
    jc      9f
    mov     SeenRoom_roots(%rdi), %rax      # roots * 128
    mov     %rax, %rcx
    shr     $(64 - 7), %rcx
    jnz     9f
    shl     $7, %rax
    add     %rax, %r8
    jc      9f
    add     SeenRoom_header_bytes(%rdi), %r8
    jc      9f
    mov     %r8, (%r9)
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_seen_size

/* Locals: rsp+0 room, rsp+8 seen, rsp+16 size. */
FUNCTION lantern_seen_init
    FRAME 32
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    lea     16(%rsp), %rsi
    call    lantern_seen_size
    test    %rax, %rax
    jnz     9f
    mov     0(%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rax
    cmp     %rax, (%rsi)
    jb      9f
    mov     SeenRoom_keys(%rdi), %rcx       # each part empty, at the offsets of room's capacities: the index
    SEEN_SLOTS
    mov     %rax, (Seen_index + 8)(%rsi)
    MOVQ    %rcx, SEEN_FIXED
    mov     %rcx, Seen_index(%rsi)
    lea     (SEEN_FIXED + 7)(,%rax,4), %rax
    and     $-8, %rax
    mov     %rax, Seen_keys(%rsi)
    movq    $0, (Seen_keys + 8)(%rsi)
    mov     SeenRoom_keys(%rdi), %rcx
    shl     $5, %rcx
    add     %rcx, %rax
    mov     %rax, Seen_bits(%rsi)
    movq    $0, (Seen_bits + 8)(%rsi)
    imul    $SeenBits__mem, SeenRoom_bits(%rdi), %rcx
    add     %rcx, %rax
    mov     %rax, Seen_blocks(%rsi)
    movq    $0, (Seen_blocks + 8)(%rsi)
    imul    $SeenBlock__mem, SeenRoom_blocks(%rdi), %rcx
    add     %rcx, %rax
    mov     %rax, Seen_roots(%rsi)
    movq    $0, (Seen_roots + 8)(%rsi)
    mov     SeenRoom_roots(%rdi), %rcx
    shl     $7, %rcx
    add     %rcx, %rax
    mov     %rax, Seen_headers(%rsi)
    movq    $0, (Seen_headers + 8)(%rsi)
    movq    $0, Seen_header_bytes(%rsi)
    mov     (%rsi), %rcx                    # every byte of the parts zero
    sub     $SEEN_FIXED, %rcx
    lea     SEEN_FIXED(%rsi), %rdi
    xor     %eax, %eax
    rep stosb
    xor     %eax, %eax
    UNFRAME 32
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    UNFRAME 32
END_FUNCTION lantern_seen_init

/* rbx seen, rbp room, r12 out, r13 count. */
FUNCTION lantern_seen_copy
    ENTER 0
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     SeenRoom_keys(%rbp), %rax       # each capacity holds what seen holds
    cmp     (Seen_keys + 8)(%rbx), %rax
    jb      9f
    mov     SeenRoom_bits(%rbp), %rax
    cmp     (Seen_bits + 8)(%rbx), %rax
    jb      9f
    mov     SeenRoom_blocks(%rbp), %rax
    cmp     (Seen_blocks + 8)(%rbx), %rax
    jb      9f
    mov     SeenRoom_header_bytes(%rbp), %rax
    cmp     Seen_header_bytes(%rbx), %rax
    jb      9f
    mov     SeenRoom_roots(%rbp), %rax
    cmp     (Seen_roots + 8)(%rbx), %rax
    jb      9f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    call    lantern_seen_init
    test    %rax, %rax
    jnz     7f
    SEEN_PART_COPY Seen_keys, SeenKey__mem
    SEEN_PART_COPY Seen_bits, SeenBits__mem
    SEEN_PART_COPY Seen_blocks, SeenBlock__mem
    SEEN_PART_COPY Seen_roots, SeenRoot__mem
    SEEN_PART_COPY Seen_headers, 0
    mov     Seen_headers(%rbx), %rsi        # the headers: their bytes in use
    add     %rbx, %rsi
    mov     Seen_headers(%r12), %rdi
    add     %r12, %rdi
    mov     Seen_header_bytes(%rbx), %rdx
    mov     %rdx, Seen_header_bytes(%r12)
    call    lantern_copy
    mov     %r12, %rdi                      # the index of its keys
    call    lantern_seen_index
    xor     %eax, %eax
7:  LEAVE 0
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 0
END_FUNCTION lantern_seen_copy

/* Locals: rsp+0 seen, rsp+8 root, rsp+16 payload_status, rsp+24 slot. */
FUNCTION lantern_seen_add_block
    FRAME 96
    mov     (%rdx), %rdx
    mov     (%rcx), %rcx
    mov     %rdi, 0(%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    mov     %rcx, 24(%rsp)
    FIND_ROOT_ROW lantern_seen_find_block, Seen_blocks, SeenBlock__mem, 32
    test    %rax, %rax
    jnz     2f
    mov     0(%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     Seen_roots(%rdi), %rax          # room for one more
    sub     Seen_blocks(%rdi), %rax
    xor     %edx, %edx
    mov     $SeenBlock__mem, %ecx
    div     %rcx
    mov     (Seen_blocks + 8)(%rdi), %r8
    cmp     %rax, %r8
    jae     9f
    imul    $SeenBlock__mem, %r8, %rax
    add     Seen_blocks(%rdi), %rax
    add     %rdi, %rax
    inc     %r8
    mov     %r8, (Seen_blocks + 8)(%rdi)
    COPY32  %rax, %rsi
2:  mov     16(%rsp), %rdx
    mov     %rdx, SeenBlock_payload_status(%rax)
    mov     24(%rsp), %rdx
    mov     %rdx, SeenBlock_slot(%rax)
    xor     %eax, %eax
    UNFRAME 96
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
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
    xor     %edx, %edx
    mov     StoreTimeView_time_ms(%rdi), %rax
    sub     StoreTimeView_genesis_time_ms(%rdi), %rax
    jb      3f
    mov     StoreTimeView_slot_duration_ms(%rdi), %r8
    test    %r8, %r8
    jz      3f
    xor     %r10d, %r10d
    mov     $64, %ecx
    # Restore the remainder whenever the new prefix is smaller than the divisor.
1:  mov     %rax, %r9
    shr     $63, %r9
    add     %rax, %rax
    add     %r10, %r10
    add     %r9, %r10
    add     %rdx, %rdx
    cmp     %r8, %r10
    jb      2f
    sub     %r8, %r10
    add     $1, %rdx
2:  sub     $1, %rcx
    jne     1b
3:  mov     %rdx, %r9
    sub     $1, %r9
    jae     4f
    xor     %r9d, %r9d
4:  shr     $SEEN_EPOCH_SHIFT, %rdx
    sub     $(SEEN_EPOCHS - 1), %rdx
    jae     5f
    xor     %edx, %edx
5:  mov     (Store_finalized_checkpoint - Store_time_ms)(%rdi), %rax
    mov     %rax, %rcx
    shl     $SEEN_EPOCH_SHIFT, %rax
    shr     $(64 - SEEN_EPOCH_SHIFT), %rcx
    jz      6f
    mov     $-1, %rax
6:  mov     %rdx, (%rsi)
    mov     %r9, 8(%rsi)
    mov     %rax, 16(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_seen_floors

/*
 * (seen, store): networking.md. rbx seen, rbp store, r13 the first epoch kept, r14 the first sync slot kept,
 * r15 the finalized slot; rsi the entry read, rdx the entry written, rcx the entries left; for roots r12 the
 * entry read, r13 the entries left, S7 the entry written.
 */
FUNCTION lantern_seen_prune
    ENTER 80
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    lea     Store_time_ms(%rbp), %rdi
    lea     L(%rsp), %rsi
    call    lantern_seen_floors
    mov     L(%rsp), %r13
    mov     (L + 8)(%rsp), %r14
    mov     (L + 16)(%rsp), %r15
    PART    %rsi, %rcx, %rbx, Seen_keys     # the keys that stay, moved down; zero after them
    mov     %rsi, %rdx
1:  test    %rcx, %rcx
    jz      19f
    mov     (%rsi), %rax
    mov     8(%rsi), %r10
    cmp     $SEEN_ATTESTATION, %rax
    je      11f
    cmp     $SEEN_AGGREGATOR_EPOCH, %rax
    je      11f
    cmp     $SEEN_DATA_COLUMN, %rax
    je      12f
    cmp     $SEEN_BLOB_SIDECAR, %rax
    je      12f
    cmp     $SEEN_PROPOSER_SLOT, %rax
    je      12f
    cmp     $SEEN_SYNC_CONTRIBUTION, %rax
    je      13f
    cmp     $SEEN_PAYLOAD_ATTESTATION, %rax
    je      13f
    cmp     $SEEN_SYNC_MESSAGE, %rax
    jne     15f
13: cmp     %r14, %r10                      # a sync or payload attestation slot: kept from s - 1
    jb      16f
    jmp     15f
11: cmp     %r13, %r10                      # an epoch: kept from the first epoch kept
    jb      16f
    jmp     15f
12: cmp     %r15, %r10                      # a block's slot: kept above the finalized slot
    jbe     16f
15: cmp     %rsi, %rdx
    je      17f
    movdqu  0(%rsi), %xmm0
    movdqu  16(%rsi), %xmm1
    movdqu  %xmm0, 0(%rdx)
    movdqu  %xmm1, 16(%rdx)
17: add     $SeenKey__mem, %rdx
16: add     $SeenKey__mem, %rsi
    dec     %rcx
    jmp     1b
19: mov     Seen_keys(%rbx), %rax
    add     %rbx, %rax
    mov     %rdx, %rdi
    sub     %rax, %rdx
    shr     $5, %rdx
    mov     (Seen_keys + 8)(%rbx), %rsi
    mov     %rdx, (Seen_keys + 8)(%rbx)
    sub     %rdx, %rsi
    shl     $5, %rsi
    ZERO_SPAN %rdi, %rsi, (L)
    mov     %rbx, %rdi                      # the index of the keys that stay
    call    lantern_seen_index
    PART    %rsi, %rcx, %rbx, Seen_bits     # the bits that stay, moved down; zero after them
    mov     %rsi, %rdx
2:  test    %rcx, %rcx
    jz      29f
    mov     SeenBits_kind(%rsi), %rax
    cmp     $SEEN_AGGREGATE, %rax
    jne     21f
    cmp     %r13, SeenBits_b(%rsi)          # an aggregate: its target epoch kept from the first epoch kept
    jb      26f
    jmp     25f
21: cmp     $SEEN_CONTRIBUTION, %rax
    jne     25f
    cmp     %r14, SeenBits_a(%rsi)          # a contribution: its slot kept from s - 1
    jb      26f
25: cmp     %rsi, %rdx
    je      27f
    xor     %r11d, %r11d
24: movdqu  (%rsi,%r11), %xmm0
    movdqu  %xmm0, (%rdx,%r11)
    add     $16, %r11
    cmp     $SeenBits__mem, %r11
    jb      24b
27: add     $SeenBits__mem, %rdx
26: add     $SeenBits__mem, %rsi
    dec     %rcx
    jmp     2b
29: mov     Seen_bits(%rbx), %rax
    add     %rbx, %rax
    mov     %rdx, %rdi
    sub     %rax, %rdx
    mov     %rdx, %rax
    xor     %edx, %edx
    mov     $SeenBits__mem, %ecx
    div     %rcx
    mov     (Seen_bits + 8)(%rbx), %rsi
    mov     %rax, (Seen_bits + 8)(%rbx)
    sub     %rax, %rsi
    imul    $SeenBits__mem, %rsi
    ZERO_SPAN %rdi, %rsi, (L)
    PART    %r12, %r13, %rbx, Seen_roots    # the roots that stay, moved down; zero after them
    mov     %r12, S7(%rsp)
3:  test    %r13, %r13
    jz      39f
    mov     SeenRoot_keep(%r12), %rax
    cmpq    $SEEN_ROOT_PAYLOAD, SeenRoot_kind(%r12)
    jbe     31f
    cmp     %r14, %rax                      # a bid count, best bid or preferences: kept from s - 1
    jb      36f
    jmp     35f
31: cmp     %r15, %rax                      # a column, envelope or payload: kept from f,
    jae     35f
    PART    %rdi, %r8, %rbp, Store_blocks
    lea     L(%rsp), %rsi
    mov     %r8, 48(%rsi)
    movq    $BlockNode__mem, 40(%rsi)
    cmpq    $SEEN_ROOT_PAYLOAD, SeenRoot_kind(%r12)
    je      32f
    PART    %rdx, %r9, %rbx, Seen_blocks
    lea     SeenRoot_root(%r12), %r10
    movq    $SeenBlock__mem, 56(%rsi)
    jmp     33f
32: lea     BlockNode_parent_block_hash(%rdi), %rdx
    add     $BlockNode_block_hash, %rdi
    mov     %r8, %r9
    lea     SeenRoot_hash(%r12), %r10
    movq    $BlockNode__mem, 56(%rsi)
33: test    %r8, %r8
    cmovz   %rdx, %rdi
    add     %r9, %r8
    mov     %r8, 32(%rsi)
    .irp    off, 0, 8, 16, 24
    mov     \off(%r10), %rax
    mov     %rax, \off(%rsi)
    .endr
    lea     64(%rsi), %rcx
    call    lantern_seen_known
    cmpq    $-1, (L + 64)(%rsp)
    je      36f
35: mov     S7(%rsp), %rdx
    cmp     %r12, %rdx
    je      37f
    xor     %ecx, %ecx
34: movdqu  (%r12,%rcx), %xmm0
    movdqu  %xmm0, (%rdx,%rcx)
    add     $16, %rcx
    cmp     $SeenRoot__mem, %rcx
    jb      34b
37: addq    $SeenRoot__mem, S7(%rsp)
36: add     $SeenRoot__mem, %r12
    dec     %r13
    jmp     3b
39: mov     Seen_roots(%rbx), %rax
    add     %rbx, %rax
    mov     S7(%rsp), %rdi
    mov     %rdi, %rdx
    sub     %rax, %rdx
    shr     $7, %rdx
    mov     (Seen_roots + 8)(%rbx), %rsi
    mov     %rdx, (Seen_roots + 8)(%rbx)
    sub     %rdx, %rsi
    shl     $7, %rsi
    ZERO_SPAN %rdi, %rsi, (L)
    xor     %eax, %eax
    LEAVE 80
END_FUNCTION lantern_seen_prune

/* Search the two strided root views selected by prune. The query holds
 * the key, total count, first stride, split index and second stride.
 * The first argument points to row zero even when the first view is empty. */
LOCAL_FUNCTION lantern_seen_known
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
END_FUNCTION lantern_seen_known

/* Part ref of seen rbx takes the count at rbp + at; zero the bytes of the entries past it, of size bytes each. */
.macro SEEN_RESTORE ref, at, size
    mov     \at(%rbp), %rax
    mov     ((\ref) + 8)(%rbx), %rcx
    mov     %rax, ((\ref) + 8)(%rbx)
    sub     %rax, %rcx
    jbe     107f
    imul    $(\size), %rcx, %rsi
    imul    $(\size), %rax, %rdi
    add     (\ref)(%rbx), %rdi
    add     %rbx, %rdi
    ZERO_SPAN %rdi, %rsi, (L)
107:
.endm

/* (seen, counts): networking.md. rbx seen, rbp counts. */
FUNCTION lantern_seen_restore
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     (Seen_keys + 8)(%rbx), %r12     # keys removed: the index of those left
    SEEN_RESTORE Seen_keys, 0, SeenKey__mem
    cmp     0(%rbp), %r12
    je      1f
    mov     %rbx, %rdi
    call    lantern_seen_index
1:
    SEEN_RESTORE Seen_bits, 8, SeenBits__mem
    SEEN_RESTORE Seen_blocks, 16, SeenBlock__mem
    SEEN_RESTORE Seen_roots, 40, SeenRoot__mem
    mov     24(%rbp), %rax                  # the headers: their count, and zero after their bytes
    mov     %rax, (Seen_headers + 8)(%rbx)
    mov     32(%rbp), %rax
    mov     Seen_header_bytes(%rbx), %rcx
    mov     %rax, Seen_header_bytes(%rbx)
    sub     %rax, %rcx
    jbe     9f
    mov     %rcx, %rsi
    mov     Seen_headers(%rbx), %rdi
    add     %rbx, %rdi
    add     %rax, %rdi
    ZERO_SPAN %rdi, %rsi, (L)
9:  xor     %eax, %eax
    LEAVE 16
END_FUNCTION lantern_seen_restore
