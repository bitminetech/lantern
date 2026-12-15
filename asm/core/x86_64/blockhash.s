/*
 * compute_execution_block_hash of the gloas p2p spec, with the RLP and the ordered trie it needs, x86-64.
 * Requirements: docs/reference/networking.md.
 */

.if FORK >= FORK_GLOAS

/* ---------------------------------------------------------------- RLP */

/* RlpHeaderRequest (length, base) and a 24-byte output. Write the
 * length octets from right to left, then the tag. Forward construction
 * uses the header size, backward construction its start in the output. */
.macro RLP_HEADER forward
    mov     (%rdi), %rax
    mov     8(%rdi), %rdx
.if \forward
    mov     $1, %r8d
.else
    mov     $23, %r8d
.endif
    mov     %rsi, %rcx
    add     $23, %rcx
    cmp     $56, %rax
    jae     1f
    add     %rax, %rdx
    jmp     3f
1:  add     $55, %rdx
2:  mov     %al, (%rcx)
    sub     $1, %rcx
.if \forward
    add     $1, %r8
.else
    sub     $1, %r8
.endif
    add     $1, %rdx
    shr     $8, %rax
    jnz     2b
3:  mov     %dl, (%rcx)
    mov     %r8, (%rsi)
    xor     %eax, %eax
    ret
.endm

LOCAL_FUNCTION lantern_rlp_head
    UNWIND_END_PROLOGUE
    RLP_HEADER 1
END_FUNCTION lantern_rlp_head

LOCAL_FUNCTION lantern_rlp_prefix
    UNWIND_END_PROLOGUE
    RLP_HEADER 0
END_FUNCTION lantern_rlp_prefix

/* Encode a uint64 in the fixed header output. Zero denotes the empty
 * string, and integers 1 through 127 are already their own encodings. */
LOCAL_FUNCTION lantern_rlp_uint
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     $128, %edx
    mov     $1, %r8d
    mov     %rsi, %rcx
    add     $23, %rcx
    cmp     $128, %rax
    jae     2f
    cmp     $0, %rax
    je      3f
    mov     %rax, %rdx
    jmp     3f
2:  mov     %al, (%rcx)
    sub     $1, %rcx
    add     $1, %r8
    add     $1, %rdx
    shr     $8, %rax
    jnz     2b
3:  mov     %dl, (%rcx)
    mov     %r8, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_rlp_uint

/* Reuse the execution header's request, result and saved cursor slots. */
.macro APPEND_RLP_UINT
    mov     %rsi, (L + 160)(%rsp)
    mov     %rdi, (L + 160 + 40)(%rsp)
    lea     (L + 160)(%rsp), %rdi
    lea     (L + 160 + 16)(%rsp), %rsi
    call    lantern_rlp_uint
    mov     (L + 160 + 16)(%rsp), %rcx
    mov     (L + 160 + 40)(%rsp), %rdi
    lea     (L + 160 + 40)(%rsp), %rsi
    sub     %rcx, %rsi
    rep movsb
    mov     %rdi, %rax
.endm

/* Little-endian Uint256 to a 48-byte output. Find the highest nonzero
 * byte, then write the minimal RLP suffix and publish its length. */
LOCAL_FUNCTION lantern_rlp_uint256
    UNWIND_END_PROLOGUE
    mov     $128, %edx
    mov     $1, %r8d
    mov     %rsi, %rcx
    add     $47, %rcx
    mov     %rdi, %r9
    add     $31, %r9
    mov     $32, %r10d
1:  movzbl  (%r9), %eax
    cmp     $1, %r10
    je      2f
    cmp     $0, %rax
    jne     3f
    sub     $1, %r9
    sub     $1, %r10
    jmp     1b
2:  cmp     $128, %rax
    jae     3f
    cmp     $0, %rax
    je      5f
    mov     %rax, %rdx
    jmp     5f
3:  mov     %rdi, %r9
4:  movzbl  (%r9), %eax
    mov     %al, (%rcx)
    sub     $1, %rcx
    add     $1, %r8
    add     $1, %rdx
    add     $1, %r9
    sub     $1, %r10
    jne     4b
5:  mov     %dl, (%rcx)
    mov     %r8, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_rlp_uint256

/* rax = the end of the RLP of the string of rdx bytes at rsi, written at rdi. Locals: rsp+0 the source, then the end; rsp+8 the length. */
LOCAL_FUNCTION lantern_rlp_string
    FRAME 80
    cmp     $1, %rdx
    jne     1f
    movzbl  (%rsi), %eax
    cmp     $0x80, %eax
    jae     1f
    mov     %al, (%rdi)                     # one byte below 0x80: the byte itself
    lea     1(%rdi), %rax
    UNFRAME 80
1:  mov     %rsi, 0(%rsp)
    mov     %rdx, 8(%rsp)
    mov     %rdx, %rsi
    mov     $0x80, %edx
    mov     %rsi, (16)(%rsp)
    mov     %rdx, (16 + 8)(%rsp)
    mov     %rdi, (16 + 40)(%rsp)
    lea     (16)(%rsp), %rdi
    lea     (16 + 16)(%rsp), %rsi
    call    lantern_rlp_head
    mov     (16 + 16)(%rsp), %rcx
    mov     (16 + 40)(%rsp), %rdi
    lea     (16 + 40)(%rsp), %rsi
    sub     %rcx, %rsi
    rep movsb
    mov     %rdi, %rax
    mov     %rax, %rdi
    mov     0(%rsp), %rsi
    mov     8(%rsp), %rdx
    add     %rdx, %rax
    mov     %rax, 0(%rsp)
    call    lantern_copy
    mov     0(%rsp), %rax
    UNFRAME 80
END_FUNCTION lantern_rlp_string

/*
 * rax = the status of hash function fn of the rdx bytes at rsi, to rcx, with the ByteList header at rdi, which is
 * at least 24 bytes below rsi in the same buffer.
 */
.macro HASH_AT name, fn
LOCAL_FUNCTION \name
    FRAME 0
    mov     %rsi, %rax
    sub     %rdi, %rax
    lea     (%rax,%rdx), %r8
    mov     %r8, (%rdi)
    mov     %rax, 8(%rdi)
    mov     %rdx, 16(%rdi)
    mov     %rcx, %rsi
    CALL_GLOBAL \fn
    UNFRAME 0
END_FUNCTION \name
.endm

HASH_AT lantern_keccak_at, crypto_keccak256
LOCAL_FUNCTION lantern_sha256_at
    FRAME 0
    mov     %rdi, %r8
    mov     %rdx, %rdi
    mov     (%rsi), %rdx
    mov     %r8, %rsi
    mov     %rdx, %r8
    shr     $61, %r8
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
    CALL_GLOBAL crypto_sha256
    jmp     2f
1:  mov     $LANTERN_INVALID_OVERFLOW, %eax
2:  UNFRAME 0
END_FUNCTION lantern_sha256_at

/* ---------------------------------------------------------------- compute_ordered_trie_root */

/* The context of one trie, on the stack of lantern_compute_ordered_trie_root. */
.set TRIE_CTX_ITEMS, 0                  /* count pairs: the address of a value's bytes and their count */
.set TRIE_CTX_M, 8                      /* the keys of one byte: min(count, 128) */
.set TRIE_CTX_HEADER, 16                /* the ByteList header for each hash: scratch + 8 */
.set TRIE_CTX_LIMIT, 24                 /* the end of scratch */
.set TRIE_NODE_ROOM, 9 + 16 * 33 + 1    /* the bytes a node writes before a child's: a list header, 16 references and the value */
.set TRIE_DEPTH_MAX, 11                 /* the nodes on a path: 2 nibbles a byte of a key of 5 bytes at most, and the leaf */
.set TRIE_SCRATCH_FIXED, 32 + TRIE_DEPTH_MAX * TRIE_NODE_ROOM + 32  /* and the largest value */

/* dst = nibble d of the key k, whose bytes are big-endian from bit 63. Uses rcx; dst, k and d are not rcx. */
.macro NIBBLE dst, k, d
    lea     (,\d,4), %rcx
    neg     %rcx
    add     $60, %rcx
    mov     \k, \dst
    shr     %cl, \dst
    and     $15, \dst
.endm

/*
 * From (sorted position, min(count,128)) to (left-aligned RLP key,
 * nibble length, original index). The caller supplies a 32-bit position.
 */
LOCAL_FUNCTION lantern_trie_key
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rdx
    /* Rotate the one-byte keys so that zero sorts after 1 through m-1. */
    mov     %rax, %r9
    add     $1, %r9
    mov     %r9, %rcx
    sub     %rdx, %r9
    sub     %rcx, %rdx
    shr     $63, %r9
    shr     $63, %rdx
    add     %r9, %rax
    mov     $0, %r8d
    sub     %r9, %r8
    sub     %rdx, %r8
    and     %r8, %rax
    /* Tag bit for zero or a multi-byte encoding. */
    mov     $127, %edx
    sub     %rax, %rdx
    shr     $63, %rdx
    mov     %rdx, %r9
    add     $3, %r9
    mov     %rax, %r8
    sub     $1, %r8
    shr     $63, %r8
    add     %r8, %rdx
    shl     $7, %rdx
    /* Subtract one for each absent high byte of the 32-bit index. */
    mov     %rax, %r8
    shr     $8, %r8
    sub     $1, %r8
    shr     $63, %r8
    sub     %r8, %r9
    mov     %rax, %r8
    shr     $16, %r8
    sub     $1, %r8
    shr     $63, %r8
    sub     %r8, %r9
    mov     %rax, %r8
    shr     $24, %r8
    sub     $1, %r8
    shr     $63, %r8
    sub     %r8, %r9
    /* Place the prefix and payload at the high end of the key word. */
    add     %r9, %rdx
    shl     $56, %rdx
    mov     %r9, %r8
    shl     $3, %r8
    mov     $56, %ecx
    sub     %r8, %rcx
    mov     %rax, %r8
    shl     %cl, %r8
    or      %r8, %rdx
    add     $1, %r9
    add     %r9, %r9
    mov     %rdx, (%rsi)
    mov     %r9, 8(%rsi)
    mov     %rax, 16(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_trie_key

/*
 * From (key, first, end, flag) to (RLP word, byte count).
 * The ordered trie has at most ten nibbles in a key.
 */
LOCAL_FUNCTION lantern_trie_hp
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r8
    mov     8(%rdi), %rcx
    mov     16(%rdi), %rax
    mov     24(%rdi), %r9
    /* Drop the leading nibbles. Split the right shift so an empty range shifts out every bit. */
    sub     %rcx, %rax
    shl     $2, %rcx
    shl     %cl, %r8
    shr     $1, %r8
    mov     %rax, %rdx
    shl     $2, %rdx
    mov     $63, %ecx
    sub     %rdx, %rcx
    shr     %cl, %r8
    mov     %r8, %rdx
    /* The low bit of the nibble count selects the odd-path flag. */
    mov     %rax, %rcx
    shr     $1, %rcx
    sub     %rcx, %rax
    sub     %rcx, %rax
    add     %rax, %r9
    shl     $4, %r9
    /* A single compact byte has no RLP prefix. Mask the prefix off in that case. */
    mov     $0, %eax
    sub     %rcx, %rax
    shr     $63, %rax
    mov     $0, %r10d
    sub     %rax, %r10
    mov     %rcx, %r8
    add     $1, %r8
    add     %r8, %rax
    add     $127, %r8
    add     $1, %r8
    and     %r10, %r8
    /* Append the path below the RLP prefix and the flag. */
    shl     $8, %r8
    add     %r9, %r8
    shl     $3, %rcx
    shl     %cl, %r8
    add     %r8, %rdx
    mov     %rax, %r9
    mov     %rdx, (%rsi)
    mov     %r9, 8(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_trie_hp

/*
 * The reference of the child whose RLP is the rcx bytes at rdx, written at r15: the RLP itself below 32 bytes
 * (rdx is at or after r15), else 0xa0 and its keccak256. rbx the context. A failure goes to 7f.
 */
.macro TRIE_REF
    cmp     $(32), %rcx
    jae     101f
102: movzbl (%rdx), %eax
    inc     %rdx
    mov     %al, (%r15)
    inc     %r15
    dec     %rcx
    jnz     102b
    jmp     103f
101: mov    %rdx, %rsi
    mov     %rcx, %rdx
    mov     TRIE_CTX_HEADER(%rbx), %rdi
    lea     L(%rsp), %rcx
    call    lantern_keccak_at
    test    %rax, %rax
    jnz     7f
    movb    $(0xa0), (%r15)
    inc     %r15
    lea     L(%rsp), %rax
    COPY32  %r15, %rax
    add     $(32), %r15
103:
.endm

/*
 * (context rdi, lo rsi, hi rdx, depth rcx, at r8) -> rax status, rdx start, rcx length: the RLP of the node of the
 * sorted keys lo to hi - 1, which share their first depth nibbles, written at or after at.
 * rbx context, rbp lo, r12 hi, r13 depth, r14 at, r15 the write position, S7 a key or an index,
 * S8 a nibble or a position, S9 p, S10 v. Locals: L a hash (32), L + 32 temporary RLP or key buffers (48).
 */
LOCAL_FUNCTION lantern_trie_node
    ENTER 96
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     TRIE_CTX_LIMIT(%rbx), %rax
    sub     %r14, %rax
    cmp     $TRIE_NODE_ROOM, %rax
    jb      9f
    lea     9(%r14), %r15                   # the payload, after room for the list header
    mov     %r12, %rax
    sub     %rbp, %rax
    cmp     $1, %rax
    jne     20f
    mov     %rbp, %rdi                      # a leaf: [hex-prefix of the key's nibbles past depth, value]
    mov     TRIE_CTX_M(%rbx), %rsi
    mov     %rdi, (L + 32)(%rsp)
    mov     %rsi, (L + 40)(%rsp)
    lea     (L + 32)(%rsp), %rdi
    lea     (L + 48)(%rsp), %rsi
    call    lantern_trie_key
    mov     (L + 48)(%rsp), %rax
    mov     (L + 56)(%rsp), %rdx
    mov     (L + 64)(%rsp), %rcx
    mov     %rcx, S7(%rsp)
    mov     %rdx, %rcx
    mov     %rax, %rsi
    mov     %r15, %rdi
    mov     %r13, %rdx
    mov     $2, %r8d
    mov     %rsi, (L + 32)(%rsp)
    mov     %rdx, (L + 40)(%rsp)
    mov     %rcx, (L + 48)(%rsp)
    mov     %r8, (L + 56)(%rsp)
    lea     (L + 32)(%rsp), %rdi
    lea     (L + 64)(%rsp), %rsi
    call    lantern_trie_hp
    mov     (L + 64)(%rsp), %rax
    mov     (L + 72)(%rsp), %rcx
    add     %rcx, %r15
    mov     %r15, %rdx
61: dec     %rdx
    mov     %al, (%rdx)
    shr     $8, %rax
    dec     %rcx
    jnz     61b
    mov     S7(%rsp), %rax
    shl     $4, %rax
    add     TRIE_CTX_ITEMS(%rbx), %rax
    mov     (%rax), %rsi
    mov     8(%rax), %rdx
    mov     TRIE_CTX_LIMIT(%rbx), %rax      # room for the value and its header
    sub     %r15, %rax
    sub     $9, %rax
    jb      9f
    cmp     %rdx, %rax
    jb      9f
    mov     %r15, %rdi
    call    lantern_rlp_string
    mov     %rax, %r15
    jmp     80f
20: mov     %rbp, %rdi                      # the nibbles the first and the last key share
    mov     TRIE_CTX_M(%rbx), %rsi
    mov     %rdi, (L + 32)(%rsp)
    mov     %rsi, (L + 40)(%rsp)
    lea     (L + 32)(%rsp), %rdi
    lea     (L + 48)(%rsp), %rsi
    call    lantern_trie_key
    mov     (L + 48)(%rsp), %rax
    mov     (L + 56)(%rsp), %rdx
    mov     (L + 64)(%rsp), %rcx
    mov     %rax, S7(%rsp)
    lea     -1(%r12), %rdi
    mov     TRIE_CTX_M(%rbx), %rsi
    mov     %rdi, (L + 32)(%rsp)
    mov     %rsi, (L + 40)(%rsp)
    lea     (L + 32)(%rsp), %rdi
    lea     (L + 48)(%rsp), %rsi
    call    lantern_trie_key
    mov     (L + 48)(%rsp), %rax
    mov     (L + 56)(%rsp), %rdx
    mov     (L + 64)(%rsp), %rcx
    xor     S7(%rsp), %rax
    bsr     %rax, %rax                      # the first nibble where they differ: no key is a prefix of another
    xor     $63, %eax
    shr     $2, %eax
    mov     %rax, S8(%rsp)
    cmp     %r13, %rax
    jbe     40f
    mov     %r15, %rdi                      # an extension: [hex-prefix of nibbles depth to it, the child below]
    mov     S7(%rsp), %rsi
    mov     %r13, %rdx
    mov     S8(%rsp), %rcx
    xor     %r8d, %r8d
    mov     %rsi, (L + 32)(%rsp)
    mov     %rdx, (L + 40)(%rsp)
    mov     %rcx, (L + 48)(%rsp)
    mov     %r8, (L + 56)(%rsp)
    lea     (L + 32)(%rsp), %rdi
    lea     (L + 64)(%rsp), %rsi
    call    lantern_trie_hp
    mov     (L + 64)(%rsp), %rax
    mov     (L + 72)(%rsp), %rcx
    add     %rcx, %r15
    mov     %r15, %rdx
61: dec     %rdx
    mov     %al, (%rdx)
    shr     $8, %rax
    dec     %rcx
    jnz     61b
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    mov     S8(%rsp), %rcx
    mov     %r15, %r8
    call    lantern_trie_node
    test    %rax, %rax
    jnz     7f
    TRIE_REF
    jmp     80f
40: mov     %rbp, S9(%rsp)                  # a branch: a child for each nibble at depth, then the empty value
    movq    $0, S10(%rsp)
41: mov     S9(%rsp), %rax                  # the keys of nibble v: S9 to S8 - 1
    mov     %rax, S8(%rsp)
42: mov     S8(%rsp), %rdi
    cmp     %r12, %rdi
    jae     43f
    mov     TRIE_CTX_M(%rbx), %rsi
    mov     %rdi, (L + 32)(%rsp)
    mov     %rsi, (L + 40)(%rsp)
    lea     (L + 32)(%rsp), %rdi
    lea     (L + 48)(%rsp), %rsi
    call    lantern_trie_key
    mov     (L + 48)(%rsp), %rax
    mov     (L + 56)(%rsp), %rdx
    mov     (L + 64)(%rsp), %rcx
    NIBBLE  %rdx, %rax, %r13
    cmp     S10(%rsp), %rdx
    jne     43f
    incq    S8(%rsp)
    jmp     42b
43: mov     S8(%rsp), %rax
    cmp     S9(%rsp), %rax
    jne     44f
    movb    $0x80, (%r15)                   # no child: the empty string
    inc     %r15
    jmp     45f
44: mov     %rbx, %rdi
    mov     S9(%rsp), %rsi
    mov     S8(%rsp), %rdx
    lea     1(%r13), %rcx
    mov     %r15, %r8
    call    lantern_trie_node
    test    %rax, %rax
    jnz     7f
    TRIE_REF
    mov     S8(%rsp), %rax
    mov     %rax, S9(%rsp)
45: incq    S10(%rsp)
    cmpq    $16, S10(%rsp)
    jb      41b
    movb    $0x80, (%r15)
    inc     %r15
80: lea     9(%r14), %rdi                   # the list header before the payload
    mov     %r15, %rsi
    sub     %rdi, %rsi
    mov     $0xc0, %edx
    mov     %rsi, (L + 32)(%rsp)
    mov     %rdx, (L + 32 + 8)(%rsp)
    mov     %rdi, (L + 32 + 40)(%rsp)
    lea     (L + 32)(%rsp), %rdi
    lea     (L + 32 + 16)(%rsp), %rsi
    call    lantern_rlp_prefix
    mov     (L + 32 + 16)(%rsp), %rcx
    mov     (L + 32 + 40)(%rsp), %rdi
    lea     (L + 32 + 40)(%rsp), %rsi
    sub     $24, %rcx
    add     %rcx, %rdi
    neg     %rcx
    mov     %rdi, %rax
    sub     %rcx, %rsi
    rep movsb
    mov     %rax, %rdx
    mov     %r15, %rcx
    sub     %rax, %rcx
    xor     %eax, %eax
7:  LEAVE 96
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 96
END_FUNCTION lantern_trie_node

/*
 * (items, count, scratch, out): networking.md. rbx out. Locals: L the context (32).
 */
LOCAL_FUNCTION lantern_compute_ordered_trie_root
    ENTER 32
    mov     %rcx, %rbx
    mov     (%rdx), %rax
    cmp     $33, %rax
    jb      9f
    lea     (%rdx,%rax), %r8                # the context
    lea     8(%rdx), %r9
    mov     $128, %eax
    cmp     %rax, %rsi
    cmovb   %rsi, %rax
    mov     %rdi, (L + TRIE_CTX_ITEMS)(%rsp)
    mov     %rax, (L + TRIE_CTX_M)(%rsp)
    mov     %r9, (L + TRIE_CTX_HEADER)(%rsp)
    mov     %r8, (L + TRIE_CTX_LIMIT)(%rsp)
    lea     32(%rdx), %r8
    test    %rsi, %rsi
    jnz     1f
    movb    $0x80, (%r8)                    # no value: keccak256 of the RLP of the empty string
    mov     %r9, %rdi
    mov     %r8, %rsi
    mov     $1, %edx
    mov     %rbx, %rcx
    call    lantern_keccak_at
    LEAVE 32
1:  mov     %rsi, %rdx
    lea     L(%rsp), %rdi
    xor     %esi, %esi
    xor     %ecx, %ecx
    call    lantern_trie_node
    test    %rax, %rax
    jnz     7f
    mov     %rdx, %rsi                      # the root: keccak256 of the root node's RLP
    mov     %rcx, %rdx
    mov     (L + TRIE_CTX_HEADER)(%rsp), %rdi
    mov     %rbx, %rcx
    call    lantern_keccak_at
7:  LEAVE 32
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 32
END_FUNCTION lantern_compute_ordered_trie_root

/* ---------------------------------------------------------------- compute_execution_block_hash */

.set WITHDRAWAL_RLP_ROOM, 64            /* the RLP of one withdrawal: at most 1 + 9 + 9 + 21 + 9 bytes */
.set BLOCKHASH_HEADER_ROOM, 9 + 1024    /* the RLP of the header: 23 fields, at most 2 * 9 + 13 * 33 + 21 + 259 + 1 + 6 * 9 + 33 + 9 bytes */
.set REQUEST_KINDS_MAX, 5

/* rbp = the end of the RLP of the 32 bytes at src, written at rbp. src is not rdi or rdx. */
.macro RLP_B32 src
    mov     \src, %rsi
    mov     %rbp, %rdi
    mov     $32, %edx
    call    lantern_rlp_string
    mov     %rax, %rbp
.endm

/* rbp = the end of the RLP of the integer at offset off of the payload rbx, written at rbp. */
.macro RLP_U64 off
    mov     %rbp, %rdi
    mov     (\off)(%rbx), %rsi
    APPEND_RLP_UINT
    mov     %rax, %rbp
.endm

/* rax = a Scratch for a callee: at r13 rounded up to 8, its size the rest up to r12. Branches to 9f when it has no room. Uses rcx. */
.macro SUB_SCRATCH
    lea     7(%r13), %rax
    and     $-8, %rax
    mov     %r12, %rcx
    sub     %rax, %rcx
    jbe     9f
    mov     %rcx, (%rax)
.endm

/*
 * (payload, parent_beacon_block_root, execution_requests, scratch, out): networking.md.
 * rbx payload, rbp a write position, r12 the end of scratch, r13 its arena, r14 the hash header (scratch + 8),
 * r15 a count; S7 parent_beacon_block_root, S8 execution_requests, S9 scratch, S10 out.
 * Locals: L ommers_hash, L+32 transactions_root, L+64 withdrawals_root, L+96 requests_hash,
 * L+128 block_access_list_hash.
 */
LOCAL_FUNCTION lantern_compute_execution_block_hash
    ENTER 224
    mov     %rdi, %rbx
    mov     %rsi, S7(%rsp)
    mov     %rdx, S8(%rsp)
    mov     %rcx, S9(%rsp)
    mov     %r8, S10(%rsp)
    mov     (%rcx), %rax
    cmp     $(32 + 32 * REQUEST_KINDS_MAX), %rax
    jb      9f
    lea     (%rcx,%rax), %r12
    lea     8(%rcx), %r14
    lea     32(%rcx), %r13
    movb    $0xc0, (%r13)                   # ommers_hash = keccak256(rlp_encode([]))
    mov     %r14, %rdi
    mov     %r13, %rsi
    mov     $1, %edx
    lea     L(%rsp), %rcx
    call    lantern_keccak_at
    test    %rax, %rax
    jnz     7f
    PART    %rsi, %r15, %rbx, ExecutionPayload_transactions    # transactions_root: an item for each transaction
    mov     %r12, %rax
    sub     %r13, %rax
    shr     $4, %rax
    cmp     %rax, %r15
    ja      9f
    mov     %r13, %rdi
    mov     %r15, %rcx
1:  test    %rcx, %rcx
    jz      2f
    mov     8(%rsi), %rax                   # the transaction's ByteList: its offset and count
    add     %rsi, %rax
    mov     %rax, (%rdi)
    mov     16(%rsi), %rax
    mov     %rax, 8(%rdi)
    add     $16, %rdi
    add     (%rsi), %rsi
    dec     %rcx
    jmp     1b
2:  mov     %r13, %rbp
    mov     %r15, %rax
    shl     $4, %rax
    add     %rax, %r13
    SUB_SCRATCH
    mov     %rax, %rdx
    mov     %rbp, %rdi
    mov     %r15, %rsi
    lea     (L + 32)(%rsp), %rcx
    call    lantern_compute_ordered_trie_root
    test    %rax, %rax
    jnz     7f
    mov     S9(%rsp), %r13
    add     $32, %r13
    PART    %rsi, %r15, %rbx, ExecutionPayload_withdrawals # withdrawals_root: the RLP of each withdrawal, then its item
    mov     %r12, %rax
    sub     %r13, %rax
    xor     %edx, %edx
    mov     $(WITHDRAWAL_RLP_ROOM + 16), %ecx
    div     %rcx
    cmp     %rax, %r15
    ja      9f
    mov     %rsi, (L + 64)(%rsp)            # the withdrawal and the count done, at the room of withdrawals_root
    movq    $0, (L + 72)(%rsp)
3:  mov     (L + 72)(%rsp), %rax
    cmp     %r15, %rax
    jae     4f
    imul    $WITHDRAWAL_RLP_ROOM, %rax, %rbp
    lea     1(%r13,%rbp), %rbp              # rlp_encode([index, validator_index, address, amount])
    mov     %rbp, %rdi
    mov     (L + 64)(%rsp), %rax
    mov     Withdrawal_index(%rax), %rsi
    APPEND_RLP_UINT
    mov     %rax, %rdi
    mov     (L + 64)(%rsp), %rax
    mov     Withdrawal_validator_index(%rax), %rsi
    APPEND_RLP_UINT
    mov     %rax, %rdi
    mov     (L + 64)(%rsp), %rsi
    add     $Withdrawal_address, %rsi
    mov     $20, %edx
    call    lantern_rlp_string
    mov     %rax, %rdi
    mov     (L + 64)(%rsp), %rax
    mov     Withdrawal_amount(%rax), %rsi
    APPEND_RLP_UINT
    mov     %rax, (L + 80)(%rsp)
    mov     %rbp, %rdi
    mov     %rax, %rsi
    sub     %rbp, %rsi
    mov     $0xc0, %edx
    mov     %rsi, (L + 160)(%rsp)
    mov     %rdx, (L + 160 + 8)(%rsp)
    mov     %rdi, (L + 160 + 40)(%rsp)
    lea     (L + 160)(%rsp), %rdi
    lea     (L + 160 + 16)(%rsp), %rsi
    call    lantern_rlp_prefix
    mov     (L + 160 + 16)(%rsp), %rcx
    mov     (L + 160 + 40)(%rsp), %rdi
    lea     (L + 160 + 40)(%rsp), %rsi
    sub     $24, %rcx
    add     %rcx, %rdi
    neg     %rcx
    mov     %rdi, %rax
    sub     %rcx, %rsi
    rep movsb
    imul    $WITHDRAWAL_RLP_ROOM, %r15, %rdx    # its item, after the RLP of every withdrawal
    add     %r13, %rdx
    mov     (L + 72)(%rsp), %rcx
    shl     $4, %rcx
    add     %rcx, %rdx
    mov     %rax, (%rdx)
    mov     (L + 80)(%rsp), %rcx
    sub     %rax, %rcx
    mov     %rcx, 8(%rdx)
    addq    $Withdrawal__mem, (L + 64)(%rsp)
    incq    (L + 72)(%rsp)
    jmp     3b
4:  imul    $WITHDRAWAL_RLP_ROOM, %r15, %rbp
    add     %r13, %rbp                      # the items
    mov     %r15, %rax
    shl     $4, %rax
    lea     (%rbp,%rax), %r13
    SUB_SCRATCH
    mov     %rax, %rdx
    mov     %rbp, %rdi
    mov     %r15, %rsi
    lea     (L + 64)(%rsp), %rcx
    call    lantern_compute_ordered_trie_root
    test    %rax, %rax
    jnz     7f
    mov     S9(%rsp), %r13                  # requests_hash: the SHA-256 of each element at r13, then the list
    add     $32, %r13
    lea     (32 * REQUEST_KINDS_MAX)(%r13), %rsi
    mov     %r12, %rax
    sub     %rsi, %rax
    cmp     $24, %rax
    jb      9f
    mov     %rax, (%rsi)
    mov     %rsi, %rbp
    mov     S8(%rsp), %rdi
    call    lantern_get_execution_requests_list
    test    %rax, %rax
    jnz     7f
    lea     24(%rbp), %r15
    mov     16(%rbp), %rax
    add     %r15, %rax
    mov     %rax, (L + 96)(%rsp)            # the end of the elements, at the room of requests_hash
    mov     %r13, %rbp
5:  cmp     (L + 96)(%rsp), %r15
    jae     6f
    mov     (%r15), %rdx                    # request_hashes += sha256(request)
    lea     8(%r15), %rsi
    lea     (%rsi,%rdx), %r15
    mov     %rdx, (L + 128)(%rsp)
    mov     %rsi, %r8                       # align down within consumed scratch
    and     $-8, %r8
    cmp     %rsi, %r8
    je      51f
    mov     %r8, %rdi
    mov     %rdx, %rcx
    rep movsb
51: mov     %r8, %rdi
    lea     (L + 128)(%rsp), %rsi
    lea     -24(%r8), %rdx
    mov     %rbp, %rcx
    add     $32, %rbp
    call    lantern_sha256_at
    test    %rax, %rax
    jnz     7f
    jmp     5b
6:  mov     %r13, %rdi                      # requests_hash = sha256(request_hashes)
    mov     %rbp, %rax
    sub     %r13, %rax
    mov     %rax, (L + 128)(%rsp)
    lea     (L + 128)(%rsp), %rsi
    mov     %r14, %rdx
    lea     (L + 96)(%rsp), %rcx
    call    lantern_sha256_at
    test    %rax, %rax
    jnz     7f
    PART    %rsi, %rdx, %rbx, ExecutionPayload_block_access_list  # block_access_list_hash = keccak256(payload.block_access_list)
    mov     %r12, %rax
    sub     %r13, %rax
    cmp     %rax, %rdx
    ja      9f
    mov     %rdx, (L + 128)(%rsp)
    mov     %r13, %rdi
    call    lantern_copy
    mov     %r14, %rdi
    mov     %r13, %rsi
    mov     (L + 128)(%rsp), %rdx
    lea     (L + 128)(%rsp), %rcx
    call    lantern_keccak_at
    test    %rax, %rax
    jnz     7f
    mov     %r12, %rax                      # the header's RLP: room for its fields, extra_data's after them
    sub     %r13, %rax
    PART    %rsi, %rcx, %rbx, ExecutionPayload_extra_data
    add     $(BLOCKHASH_HEADER_ROOM + 9), %rcx
    cmp     %rcx, %rax
    jb      9f
    lea     9(%r13), %rbp
    lea     ExecutionPayload_parent_hash(%rbx), %rax
    RLP_B32 %rax
    lea     L(%rsp), %rax
    RLP_B32 %rax
    mov     %rbp, %rdi                      # fee_recipient
    lea     ExecutionPayload_fee_recipient(%rbx), %rsi
    mov     $20, %edx
    call    lantern_rlp_string
    mov     %rax, %rbp
    lea     ExecutionPayload_state_root(%rbx), %rax
    RLP_B32 %rax
    lea     (L + 32)(%rsp), %rax
    RLP_B32 %rax
    lea     ExecutionPayload_receipts_root(%rbx), %rax
    RLP_B32 %rax
    mov     %rbp, %rdi                      # logs_bloom
    lea     ExecutionPayload_logs_bloom(%rbx), %rsi
    mov     $256, %edx
    call    lantern_rlp_string
    mov     %rax, %rdi                      # difficulty 0
    xor     %esi, %esi
    APPEND_RLP_UINT
    mov     %rax, %rbp
    RLP_U64 ExecutionPayload_block_number
    RLP_U64 ExecutionPayload_gas_limit
    RLP_U64 ExecutionPayload_gas_used
    RLP_U64 ExecutionPayload_timestamp
    mov     %rbp, %rdi                      # extra_data
    PART    %rsi, %rdx, %rbx, ExecutionPayload_extra_data
    call    lantern_rlp_string
    mov     %rax, %rbp
    lea     ExecutionPayload_prev_randao(%rbx), %rax
    RLP_B32 %rax
    movb    $0x88, (%rbp)                   # nonce: Bytes8()
    movq    $0, 1(%rbp)
    add     $9, %rbp
    lea     ExecutionPayload_base_fee_per_gas(%rbx), %rdi
    mov     %rbp, (L + 160 + 48)(%rsp)
    lea     (L + 160)(%rsp), %rsi
    call    lantern_rlp_uint256
    mov     (L + 160)(%rsp), %rcx
    mov     (L + 160 + 48)(%rsp), %rdi
    lea     (L + 160 + 48)(%rsp), %rsi
    sub     %rcx, %rsi
    rep movsb
    mov     %rdi, %rax
    mov     %rax, %rbp
    lea     (L + 64)(%rsp), %rax
    RLP_B32 %rax
    RLP_U64 ExecutionPayload_blob_gas_used
    RLP_U64 ExecutionPayload_excess_blob_gas
    mov     S7(%rsp), %rax
    RLP_B32 %rax
    lea     (L + 96)(%rsp), %rax
    RLP_B32 %rax
    lea     (L + 128)(%rsp), %rax
    RLP_B32 %rax
    RLP_U64 ExecutionPayload_slot_number
    lea     9(%r13), %rdi                   # keccak256(rlp_encode([...]))
    mov     %rbp, %rsi
    sub     %rdi, %rsi
    mov     $0xc0, %edx
    mov     %rsi, (L + 160)(%rsp)
    mov     %rdx, (L + 160 + 8)(%rsp)
    mov     %rdi, (L + 160 + 40)(%rsp)
    lea     (L + 160)(%rsp), %rdi
    lea     (L + 160 + 16)(%rsp), %rsi
    call    lantern_rlp_prefix
    mov     (L + 160 + 16)(%rsp), %rcx
    mov     (L + 160 + 40)(%rsp), %rdi
    lea     (L + 160 + 40)(%rsp), %rsi
    sub     $24, %rcx
    add     %rcx, %rdi
    neg     %rcx
    mov     %rdi, %rax
    sub     %rcx, %rsi
    rep movsb
    mov     %rax, %rsi
    mov     %rbp, %rdx
    sub     %rax, %rdx
    mov     %r14, %rdi
    mov     S10(%rsp), %rcx
    call    lantern_keccak_at
7:  LEAVE 224
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 224
END_FUNCTION lantern_compute_execution_block_hash
.endif
