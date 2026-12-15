/*
 * compute_execution_block_hash of the gloas p2p spec, with the RLP and the ordered trie it needs, RISC-V.
 * Requirements: docs/reference/networking.md.
 */

.if FORK >= FORK_GLOAS

/* ---------------------------------------------------------------- RLP */

/* n = the bytes of the value v, which is not 0. Uses t. */
.macro BYTE_COUNT n, v, t
    mv      \t, \v
    li      \n, 0
110: addi   \n, \n, 1
    srli    \t, \t, 8
    bnez    \t, 110b
.endm

/* RlpHeaderRequest (length, base) and a 24-byte output. Write the
 * length octets from right to left, then the tag. Forward construction
 * uses the header size, backward construction its start in the output. */
.macro RLP_HEADER forward
    .option push
    .option norvc
    ld      t0, 0(a0)
    ld      t1, 8(a0)
.if \forward
    li      t2, 1
.else
    li      t2, 23
.endif
    addi    t3, a1, 23
    li      t4, 56
    bgeu    t0, t4, 1f
    add     t1, t1, t0
    beq     zero, zero, 3f
1:  addi    t1, t1, 55
2:  sb      t0, 0(t3)
    addi    t3, t3, -1
.if \forward
    addi    t2, t2, 1
.else
    addi    t2, t2, -1
.endif
    addi    t1, t1, 1
    srli    t0, t0, 8
    bne     t0, zero, 2b
3:  sb      t1, 0(t3)
    sd      t2, 0(a1)
    li      a0, 0
    ret
    .option pop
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
    .option push
    .option norvc
    ld      t0, 0(a0)
    li      t1, 128
    li      t2, 1
    addi    t3, a1, 23
    li      t4, 128
    bgeu    t0, t4, 2f
    beq     t0, zero, 3f
    addi    t1, t0, 0
    beq     zero, zero, 3f
2:  sb      t0, 0(t3)
    addi    t3, t3, -1
    addi    t2, t2, 1
    addi    t1, t1, 1
    srli    t0, t0, 8
    bne     t0, zero, 2b
3:  sb      t1, 0(t3)
    sd      t2, 0(a1)
    li      a0, 0
    ret
    .option pop
END_FUNCTION lantern_rlp_uint

/* Reuse the execution header's request, result and saved cursor slots. */
.macro APPEND_RLP_UINT
    sd      a1, (L + 160)(sp)
    sd      a0, (L + 160 + 40)(sp)
    addi    a0, sp, L + 160
    addi    a1, sp, L + 160 + 16
    call    lantern_rlp_uint
    ld      t0, (L + 160 + 16)(sp)
    ld      a0, (L + 160 + 40)(sp)
    addi    t1, sp, L + 160 + 40
    sub     t1, t1, t0
    mv      t2, a0
91: lbu     t3, 0(t1)
    sb      t3, 0(t2)
    addi    t1, t1, 1
    addi    t2, t2, 1
    addi    t0, t0, -1
    bnez    t0, 91b
    mv      a0, t2
.endm

/* Little-endian Uint256 to a 48-byte output. Find the highest nonzero
 * byte, then write the minimal RLP suffix and publish its length. */
LOCAL_FUNCTION lantern_rlp_uint256
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    li      t1, 128
    li      t2, 1
    addi    t3, a1, 47
    addi    t4, a0, 31
    li      t5, 32
1:  lbu     t0, 0(t4)
    beq     t5, t2, 2f
    bne     t0, zero, 3f
    addi    t4, t4, -1
    addi    t5, t5, -1
    beq     zero, zero, 1b
2:  bgeu    t0, t1, 3f
    beq     t0, zero, 5f
    addi    t1, t0, 0
    beq     zero, zero, 5f
3:  addi    t4, a0, 0
4:  lbu     t0, 0(t4)
    sb      t0, 0(t3)
    addi    t3, t3, -1
    addi    t2, t2, 1
    addi    t1, t1, 1
    addi    t4, t4, 1
    addi    t5, t5, -1
    bne     t5, zero, 4b
5:  sb      t1, 0(t3)
    sd      t2, 0(a1)
    li      a0, 0
    ret
    .option pop
END_FUNCTION lantern_rlp_uint256

/* a0 = the end of the RLP of the string of a2 bytes at a1, written at a0. Locals: sp+0 the source, sp+8 the length. */
LOCAL_FUNCTION lantern_rlp_string
    FRAME 80
    li      a3, 1
    bne     a2, a3, 1f
    lbu     a3, 0(a1)
    li      a4, 0x80
    bgeu    a3, a4, 1f
    sb      a3, 0(a0)                       # one byte below 0x80: the byte itself
    addi    a0, a0, 1
    UNFRAME 80
1:  sd      a1, 0(sp)
    sd      a2, 8(sp)
    mv      a1, a2
    li      a2, 0x80
    sd      a1, (16)(sp)
    sd      a2, (16 + 8)(sp)
    sd      a0, (16 + 40)(sp)
    addi    a0, sp, 16
    addi    a1, sp, 16 + 16
    call    lantern_rlp_head
    ld      t0, (16 + 16)(sp)
    ld      a0, (16 + 40)(sp)
    addi    t1, sp, 16 + 40
    sub     t1, t1, t0
    mv      t2, a0
91: lbu     t3, 0(t1)
    sb      t3, 0(t2)
    addi    t1, t1, 1
    addi    t2, t2, 1
    addi    t0, t0, -1
    bnez    t0, 91b
    mv      a0, t2
    ld      a1, 0(sp)
    ld      a2, 8(sp)
    add     t0, a0, a2
    sd      t0, 0(sp)
    call    lantern_copy
    ld      a0, 0(sp)
    UNFRAME 80
END_FUNCTION lantern_rlp_string

/*
 * a0 = the status of hash function fn of the a2 bytes at a1, to a3, with the ByteList header at a0, which is
 * at least 24 bytes below a1 in the same buffer.
 */
.macro HASH_AT name, fn
LOCAL_FUNCTION \name
    FRAME 0
    sub     a4, a1, a0
    add     a5, a4, a2
    sd      a5, 0(a0)
    sd      a4, 8(a0)
    sd      a2, 16(a0)
    mv      a1, a3
    CALL_GLOBAL \fn
    UNFRAME 0
END_FUNCTION \name
.endm

HASH_AT lantern_keccak_at, crypto_keccak256
LOCAL_FUNCTION lantern_sha256_at
    FRAME 0
    mv      a4, a0
    mv      a0, a2
    ld      a2, 0(a1)
    mv      a1, a4
    srli    a4, a2, 61
    bnez    a4, 1f
    sub     a4, a1, a0
    add     a5, a4, a2
    bltu    a5, a4, 1f
    sd      a5, 0(a0)
    sd      a4, 8(a0)
    sd      a2, 16(a0)
    mv      a1, a3
    CALL_GLOBAL crypto_sha256
    j       2f
1:  li      a0, LANTERN_INVALID_OVERFLOW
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

/* dst = nibble d of the key at k, whose bytes are big-endian from bit 63. Uses t. */
.macro NIBBLE dst, k, d, t
    slli    \t, \d, 2
    neg     \t, \t
    addi    \t, \t, 60
    srl     \dst, \k, \t
    andi    \dst, \dst, 15
.endm

/*
 * From (sorted position, min(count,128)) to (left-aligned RLP key,
 * nibble length, original index). The caller supplies a 32-bit position.
 */
LOCAL_FUNCTION lantern_trie_key
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t1, 0(a0)
    ld      t3, 8(a0)
    /* Rotate the one-byte keys so that zero sorts after 1 through m-1. */
    mv      t2, t1
    addi    t2, t2, 1
    mv      t4, t2
    sub     t2, t2, t3
    sub     t3, t3, t4
    srli    t2, t2, 63
    srli    t3, t3, 63
    add     t1, t1, t2
    li      t5, 0
    sub     t5, t5, t2
    sub     t5, t5, t3
    and     t1, t1, t5
    /* Tag bit for zero or a multi-byte encoding. */
    li      t3, 127
    sub     t3, t3, t1
    srli    t3, t3, 63
    mv      t2, t3
    addi    t2, t2, 3
    mv      t5, t1
    addi    t5, t5, -1
    srli    t5, t5, 63
    add     t3, t3, t5
    slli    t3, t3, 7
    /* Subtract one for each absent high byte of the 32-bit index. */
    mv      t5, t1
    srli    t5, t5, 8
    addi    t5, t5, -1
    srli    t5, t5, 63
    sub     t2, t2, t5
    mv      t5, t1
    srli    t5, t5, 16
    addi    t5, t5, -1
    srli    t5, t5, 63
    sub     t2, t2, t5
    mv      t5, t1
    srli    t5, t5, 24
    addi    t5, t5, -1
    srli    t5, t5, 63
    sub     t2, t2, t5
    /* Place the prefix and payload at the high end of the key word. */
    add     t3, t3, t2
    slli    t3, t3, 56
    mv      t5, t2
    slli    t5, t5, 3
    li      t4, 56
    sub     t4, t4, t5
    mv      t5, t1
    sll     t5, t5, t4
    or      t3, t3, t5
    addi    t2, t2, 1
    add     t2, t2, t2
    sd      t3, 0(a1)
    sd      t2, 8(a1)
    sd      t1, 16(a1)
    li      a0, 0
    ret
    .option pop
END_FUNCTION lantern_trie_key

/*
 * From (key, first, end, flag) to (RLP word, byte count).
 * The ordered trie has at most ten nibbles in a key.
 */
LOCAL_FUNCTION lantern_trie_hp
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t5, 0(a0)
    ld      t4, 8(a0)
    ld      t1, 16(a0)
    ld      t2, 24(a0)
    /* Drop the leading nibbles. Split the right shift so an empty range shifts out every bit. */
    sub     t1, t1, t4
    slli    t4, t4, 2
    sll     t5, t5, t4
    srli    t5, t5, 1
    mv      t3, t1
    slli    t3, t3, 2
    li      t4, 63
    sub     t4, t4, t3
    srl     t5, t5, t4
    mv      t3, t5
    /* The low bit of the nibble count selects the odd-path flag. */
    mv      t4, t1
    srli    t4, t4, 1
    sub     t1, t1, t4
    sub     t1, t1, t4
    add     t2, t2, t1
    slli    t2, t2, 4
    /* A single compact byte has no RLP prefix. Mask the prefix off in that case. */
    li      t1, 0
    sub     t1, t1, t4
    srli    t1, t1, 63
    li      t6, 0
    sub     t6, t6, t1
    mv      t5, t4
    addi    t5, t5, 1
    add     t1, t1, t5
    addi    t5, t5, 127
    addi    t5, t5, 1
    and     t5, t5, t6
    /* Append the path below the RLP prefix and the flag. */
    slli    t5, t5, 8
    add     t5, t5, t2
    slli    t4, t4, 3
    sll     t5, t5, t4
    add     t3, t3, t5
    mv      t2, t1
    sd      t3, 0(a1)
    sd      t2, 8(a1)
    li      a0, 0
    ret
    .option pop
END_FUNCTION lantern_trie_hp

/*
 * The reference of the child whose RLP is the a2 bytes at a1, written at s6: the RLP itself below 32 bytes
 * (a1 is at or after s6), else 0xa0 and its keccak256, a byte at a time. s1 the context. A failure goes to 7f.
 */
.macro TRIE_REF
    li      t0, 32
    bgeu    a2, t0, 101f
102: lbu    t0, 0(a1)
    addi    a1, a1, 1
    sb      t0, 0(s6)
    addi    s6, s6, 1
    addi    a2, a2, -1
    bnez    a2, 102b
    j       103f
101: ld     a0, TRIE_CTX_HEADER(s1)
    addi    a3, sp, L
    call    lantern_keccak_at
    bnez    a0, 7f
    li      t0, 0xa0
    sb      t0, 0(s6)
    addi    s6, s6, 1
    addi    t1, sp, L
    li      t2, 32
104: lbu    t0, 0(t1)
    sb      t0, 0(s6)
    addi    t1, t1, 1
    addi    s6, s6, 1
    addi    t2, t2, -1
    bnez    t2, 104b
103:
.endm

/*
 * (context a0, lo a1, hi a2, depth a3, at a4) -> a0 status, a1 start, a2 length: the RLP of the node of the
 * sorted keys lo to hi - 1, which share their first depth nibbles, written at or after at.
 * s1 context, s2 lo, s3 hi, s4 depth, s5 at, s6 the write position, s7 a key or an index,
 * s8 a nibble or a position, s9 p, s10 v. Locals: L a hash (32), L + 32 temporary RLP or key buffers (48).
 */
LOCAL_FUNCTION lantern_trie_node
    ENTER 96
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    ld      t0, TRIE_CTX_LIMIT(s1)
    sub     t0, t0, s5
    li      t1, TRIE_NODE_ROOM
    bltu    t0, t1, 9f
    addi    s6, s5, 9                       # the payload, after room for the list header
    sub     t0, s3, s2
    li      t1, 1
    bne     t0, t1, 20f
    mv      a0, s2                          # a leaf: [hex-prefix of the key's nibbles past depth, value]
    ld      a1, TRIE_CTX_M(s1)
    sd      a0, (L + 32)(sp)
    sd      a1, (L + 40)(sp)
    addi    a0, sp, L + 32
    addi    a1, sp, L + 48
    call    lantern_trie_key
    ld      a0, (L + 48)(sp)
    ld      a1, (L + 56)(sp)
    ld      a2, (L + 64)(sp)
    mv      s7, a2
    mv      a3, a1
    mv      a1, a0
    mv      a0, s6
    mv      a2, s4
    li      a4, 2
    sd      a1, (L + 32)(sp)
    sd      a2, (L + 40)(sp)
    sd      a3, (L + 48)(sp)
    sd      a4, (L + 56)(sp)
    addi    a0, sp, L + 32
    addi    a1, sp, L + 64
    call    lantern_trie_hp
    ld      t0, (L + 64)(sp)
    ld      t1, (L + 72)(sp)
    add     s6, s6, t1
    mv      t2, s6
61: addi    t2, t2, -1
    sb      t0, 0(t2)
    srli    t0, t0, 8
    addi    t1, t1, -1
    bnez    t1, 61b
    ld      t0, TRIE_CTX_ITEMS(s1)
    slli    t1, s7, 4
    add     t0, t0, t1
    ld      a1, 0(t0)
    ld      a2, 8(t0)
    ld      t1, TRIE_CTX_LIMIT(s1)          # room for the value and its header
    sub     t1, t1, s6
    li      t2, 9
    bltu    t1, t2, 9f
    addi    t1, t1, -9
    bltu    t1, a2, 9f
    mv      a0, s6
    call    lantern_rlp_string
    mv      s6, a0
    j       80f
20: mv      a0, s2                          # the nibbles the first and the last key share
    ld      a1, TRIE_CTX_M(s1)
    sd      a0, (L + 32)(sp)
    sd      a1, (L + 40)(sp)
    addi    a0, sp, L + 32
    addi    a1, sp, L + 48
    call    lantern_trie_key
    ld      a0, (L + 48)(sp)
    ld      a1, (L + 56)(sp)
    ld      a2, (L + 64)(sp)
    mv      s7, a0
    addi    a0, s3, -1
    ld      a1, TRIE_CTX_M(s1)
    sd      a0, (L + 32)(sp)
    sd      a1, (L + 40)(sp)
    addi    a0, sp, L + 32
    addi    a1, sp, L + 48
    call    lantern_trie_key
    ld      a0, (L + 48)(sp)
    ld      a1, (L + 56)(sp)
    ld      a2, (L + 64)(sp)
    xor     t0, a0, s7                      # the first nibble where they differ: no key is a prefix of another
    li      s8, 0
21: srli    t1, t0, 60
    bnez    t1, 22f
    slli    t0, t0, 4
    addi    s8, s8, 1
    j       21b
22: bgeu    s4, s8, 40f
    mv      a0, s6                          # an extension: [hex-prefix of nibbles depth to it, the child below]
    mv      a1, s7
    mv      a2, s4
    mv      a3, s8
    li      a4, 0
    sd      a1, (L + 32)(sp)
    sd      a2, (L + 40)(sp)
    sd      a3, (L + 48)(sp)
    sd      a4, (L + 56)(sp)
    addi    a0, sp, L + 32
    addi    a1, sp, L + 64
    call    lantern_trie_hp
    ld      t0, (L + 64)(sp)
    ld      t1, (L + 72)(sp)
    add     s6, s6, t1
    mv      t2, s6
61: addi    t2, t2, -1
    sb      t0, 0(t2)
    srli    t0, t0, 8
    addi    t1, t1, -1
    bnez    t1, 61b
    mv      a0, s1
    mv      a1, s2
    mv      a2, s3
    mv      a3, s8
    mv      a4, s6
    call    lantern_trie_node
    bnez    a0, 7f
    TRIE_REF
    j       80f
40: mv      s9, s2                          # a branch: a child for each nibble at depth, then the empty value
    li      s10, 0
41: mv      s8, s9                          # the keys of nibble v: s9 to s8 - 1
42: bgeu    s8, s3, 43f
    mv      a0, s8
    ld      a1, TRIE_CTX_M(s1)
    sd      a0, (L + 32)(sp)
    sd      a1, (L + 40)(sp)
    addi    a0, sp, L + 32
    addi    a1, sp, L + 48
    call    lantern_trie_key
    ld      a0, (L + 48)(sp)
    ld      a1, (L + 56)(sp)
    ld      a2, (L + 64)(sp)
    NIBBLE  t0, a0, s4, t1
    bne     t0, s10, 43f
    addi    s8, s8, 1
    j       42b
43: bne     s8, s9, 44f
    li      t0, 0x80                        # no child: the empty string
    sb      t0, 0(s6)
    addi    s6, s6, 1
    j       45f
44: mv      a0, s1
    mv      a1, s9
    mv      a2, s8
    addi    a3, s4, 1
    mv      a4, s6
    call    lantern_trie_node
    bnez    a0, 7f
    TRIE_REF
    mv      s9, s8
45: addi    s10, s10, 1
    li      t0, 16
    bltu    s10, t0, 41b
    li      t0, 0x80
    sb      t0, 0(s6)
    addi    s6, s6, 1
80: addi    a0, s5, 9                       # the list header before the payload
    sub     a1, s6, a0
    li      a2, 0xc0
    sd      a1, (L + 32)(sp)
    sd      a2, (L + 32 + 8)(sp)
    sd      a0, (L + 32 + 40)(sp)
    addi    a0, sp, L + 32
    addi    a1, sp, L + 32 + 16
    call    lantern_rlp_prefix
    ld      t0, (L + 32 + 16)(sp)
    ld      a0, (L + 32 + 40)(sp)
    addi    t1, sp, L + 32 + 40
    addi    t0, t0, -24
    add     a0, a0, t0
    neg     t0, t0
    sub     t1, t1, t0
    mv      t2, a0
91: lbu     t3, 0(t1)
    sb      t3, 0(t2)
    addi    t1, t1, 1
    addi    t2, t2, 1
    addi    t0, t0, -1
    bnez    t0, 91b
    mv      a1, a0
    sub     a2, s6, a0
    li      a0, LANTERN_OK
7:  LEAVE 96
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 96
END_FUNCTION lantern_trie_node

/*
 * (items, count, scratch, out): networking.md. s1 out. Locals: L the context (32).
 */
LOCAL_FUNCTION lantern_compute_ordered_trie_root
    ENTER 32
    mv      s1, a3
    ld      t0, 0(a2)
    li      t1, 33
    bltu    t0, t1, 9f
    add     t1, a2, t0                      # the context
    addi    t2, a2, 8
    li      t3, 128
    bgeu    a1, t3, 1f
    mv      t3, a1
1:  sd      a0, (L + TRIE_CTX_ITEMS)(sp)
    sd      t3, (L + TRIE_CTX_M)(sp)
    sd      t2, (L + TRIE_CTX_HEADER)(sp)
    sd      t1, (L + TRIE_CTX_LIMIT)(sp)
    addi    a4, a2, 32
    bnez    a1, 2f
    li      t0, 0x80                        # no value: keccak256 of the RLP of the empty string
    sb      t0, 0(a4)
    mv      a0, t2
    mv      a1, a4
    li      a2, 1
    mv      a3, s1
    call    lantern_keccak_at
    LEAVE 32
2:  mv      a2, a1
    addi    a0, sp, L
    li      a1, 0
    li      a3, 0
    call    lantern_trie_node
    bnez    a0, 7f
    ld      a0, (L + TRIE_CTX_HEADER)(sp)   # the root: keccak256 of the root node's RLP
    mv      a3, s1
    call    lantern_keccak_at
7:  LEAVE 32
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 32
END_FUNCTION lantern_compute_ordered_trie_root

/* ---------------------------------------------------------------- compute_execution_block_hash */

.set WITHDRAWAL_RLP_ROOM, 64            /* the RLP of one withdrawal: at most 1 + 9 + 9 + 21 + 9 bytes */
.set BLOCKHASH_HEADER_ROOM, 9 + 1024    /* the RLP of the header: 23 fields, at most 2 * 9 + 13 * 33 + 21 + 259 + 1 + 6 * 9 + 33 + 9 bytes */
.set REQUEST_KINDS_MAX, 5

/* s9 = the end of the RLP of the 32 bytes at src, written at s9. */
.macro RLP_B32 src
    mv      a1, \src
    mv      a0, s9
    li      a2, 32
    call    lantern_rlp_string
    mv      s9, a0
.endm

/* s9 = the end of the RLP of the integer at offset off of the payload s1, written at s9. */
.macro RLP_U64 off
    mv      a0, s9
    LDQ     a1, s1, \off
    APPEND_RLP_UINT
    mv      s9, a0
.endm

/* a0 = scratch s4 with its arena from s7 for a callee: a Scratch at s7 rounded up to 8, its size the rest. Branches to 9f when it has no room. */
.macro SUB_SCRATCH
    addi    a0, s7, 7
    andi    a0, a0, -8
    bgeu    a0, s6, 9f
    sub     t0, s6, a0
    sd      t0, 0(a0)
.endm

/*
 * (payload, parent_beacon_block_root, execution_requests, scratch, out): networking.md.
 * s1 payload, s2 parent_beacon_block_root, s3 execution_requests, s4 scratch, s5 out, s6 the end of
 * scratch, s7 its arena, s8 the hash header (scratch + 8), s9 a write position, s10 a count.
 * Locals: L ommers_hash, L+32 transactions_root, L+64 withdrawals_root, L+96 requests_hash,
 * L+128 block_access_list_hash.
 */
LOCAL_FUNCTION lantern_compute_execution_block_hash
    ENTER 224
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    ld      t0, 0(s4)
    li      t1, 32 + 32 * REQUEST_KINDS_MAX
    bltu    t0, t1, 9f
    add     s6, s4, t0
    addi    s8, s4, 8
    addi    s7, s4, 32
    li      t0, 0xc0                        # ommers_hash = keccak256(rlp_encode([]))
    sb      t0, 0(s7)
    mv      a0, s8
    mv      a1, s7
    li      a2, 1
    addi    a3, sp, L
    call    lantern_keccak_at
    bnez    a0, 7f
    PART    t0, s10, s1, ExecutionPayload_transactions  # transactions_root: an item for each transaction
    sub     t1, s6, s7
    srli    t1, t1, 4
    bltu    t1, s10, 9f
    mv      t1, s7
    mv      t2, s10
1:  beqz    t2, 2f
    ld      t3, 8(t0)                       # the transaction's ByteList: its offset and count
    ld      t4, 16(t0)
    add     t3, t0, t3
    sd      t3, 0(t1)
    sd      t4, 8(t1)
    addi    t1, t1, 16
    ld      t3, 0(t0)
    add     t0, t0, t3
    addi    t2, t2, -1
    j       1b
2:  mv      s9, s7
    slli    t0, s10, 4
    add     s7, s7, t0
    SUB_SCRATCH
    mv      a2, a0
    mv      a0, s9
    mv      a1, s10
    addi    a3, sp, L + 32
    call    lantern_compute_ordered_trie_root
    bnez    a0, 7f
    addi    s7, s4, 32
    PART    t0, s10, s1, ExecutionPayload_withdrawals   # withdrawals_root: the RLP of each withdrawal, then its item
    sub     t1, s6, s7
    li      t2, WITHDRAWAL_RLP_ROOM + 16
    divu    t1, t1, t2
    bltu    t1, s10, 9f
    sd      t0, (L + 64)(sp)                # the withdrawal and the count done, at the room of withdrawals_root
    sd      zero, (L + 72)(sp)
3:  ld      t0, (L + 64)(sp)
    ld      t1, (L + 72)(sp)
    bgeu    t1, s10, 4f
    li      t2, WITHDRAWAL_RLP_ROOM
    mul     s9, t1, t2
    add     s9, s9, s7
    addi    s9, s9, 1                       # rlp_encode([index, validator_index, address, amount])
    mv      a0, s9
    ld      a1, Withdrawal_index(t0)
    APPEND_RLP_UINT
    ld      t0, (L + 64)(sp)
    ld      a1, Withdrawal_validator_index(t0)
    APPEND_RLP_UINT
    ld      t0, (L + 64)(sp)
    addi    a1, t0, Withdrawal_address
    li      a2, 20
    call    lantern_rlp_string
    ld      t0, (L + 64)(sp)
    ld      a1, Withdrawal_amount(t0)
    APPEND_RLP_UINT
    mv      t3, a0
    mv      a0, s9
    sub     a1, t3, s9
    li      a2, 0xc0
    sd      a1, (L + 160)(sp)
    sd      a2, (L + 160 + 8)(sp)
    sd      a0, (L + 160 + 40)(sp)
    sd      t3, (L + 160 + 48)(sp)
    addi    a0, sp, L + 160
    addi    a1, sp, L + 160 + 16
    call    lantern_rlp_prefix
    ld      t0, (L + 160 + 16)(sp)
    ld      a0, (L + 160 + 40)(sp)
    addi    t1, sp, L + 160 + 40
    addi    t0, t0, -24
    add     a0, a0, t0
    neg     t0, t0
    sub     t1, t1, t0
    mv      t2, a0
91: lbu     t3, 0(t1)
    sb      t3, 0(t2)
    addi    t1, t1, 1
    addi    t2, t2, 1
    addi    t0, t0, -1
    bnez    t0, 91b
    ld      t3, (L + 160 + 48)(sp)
    ld      t0, (L + 64)(sp)
    ld      t1, (L + 72)(sp)
    li      t2, WITHDRAWAL_RLP_ROOM         # its item, after the RLP of every withdrawal
    mul     t2, s10, t2
    add     t2, t2, s7
    slli    t4, t1, 4
    add     t2, t2, t4
    sub     t4, t3, a0
    sd      a0, 0(t2)
    sd      t4, 8(t2)
    addi    t0, t0, Withdrawal__mem
    addi    t1, t1, 1
    sd      t0, (L + 64)(sp)
    sd      t1, (L + 72)(sp)
    j       3b
4:  li      t2, WITHDRAWAL_RLP_ROOM
    mul     s9, s10, t2
    add     s9, s9, s7                      # the items
    slli    t0, s10, 4
    add     s7, s9, t0
    SUB_SCRATCH
    mv      a2, a0
    mv      a0, s9
    mv      a1, s10
    addi    a3, sp, L + 64
    call    lantern_compute_ordered_trie_root
    bnez    a0, 7f
    addi    s7, s4, 32                      # requests_hash: the SHA-256 of each element at s7, then the list
    addi    a0, s7, 32 * REQUEST_KINDS_MAX
    sub     t0, s6, a0
    li      t1, 24
    bltu    t0, t1, 9f
    sd      t0, 0(a0)
    mv      s9, a0
    mv      a0, s3
    mv      a1, s9
    call    lantern_get_execution_requests_list
    bnez    a0, 7f
    ld      t0, 16(s9)
    addi    s10, s9, 24
    add     t0, s10, t0
    sd      t0, (L + 96)(sp)                # the end of the elements, at the room of requests_hash
    mv      s9, s7
5:  ld      t0, (L + 96)(sp)
    bgeu    s10, t0, 6f
    li      a2, 0                           # request_hashes += sha256(request): its length, a byte at a time
    li      t1, 0
51: add     t2, s10, t1
    lbu     t2, 0(t2)
    slli    t3, t1, 3
    sll     t2, t2, t3
    or      a2, a2, t2
    addi    t1, t1, 1
    li      t3, 8
    bltu    t1, t3, 51b
    addi    a1, s10, 8
    add     s10, a1, a2
    sd      a2, (L + 128)(sp)
    andi    a0, a1, -8                      # align down within consumed scratch
    beq     a0, a1, 53f
    beqz    a2, 53f
    mv      t0, a0
52: lbu     t1, 0(a1)
    sb      t1, 0(t0)
    addi    a1, a1, 1
    addi    t0, t0, 1
    addi    a2, a2, -1
    bnez    a2, 52b
53: addi    a1, sp, L + 128
    addi    a2, a0, -24
    mv      a3, s9
    addi    s9, s9, 32
    call    lantern_sha256_at
    bnez    a0, 7f
    j       5b
6:  mv      a0, s7                          # requests_hash = sha256(request_hashes)
    sub     t0, s9, s7
    sd      t0, (L + 128)(sp)
    addi    a1, sp, L + 128
    mv      a2, s8
    addi    a3, sp, L + 96
    call    lantern_sha256_at
    bnez    a0, 7f
    PART    a1, a2, s1, ExecutionPayload_block_access_list  # block_access_list_hash = keccak256(payload.block_access_list)
    sub     t0, s6, s7
    bltu    t0, a2, 9f
    sd      a2, (L + 128)(sp)
    mv      a0, s7
    call    lantern_copy
    mv      a0, s8
    mv      a1, s7
    ld      a2, (L + 128)(sp)
    addi    a3, sp, L + 128
    call    lantern_keccak_at
    bnez    a0, 7f
    sub     t0, s6, s7                      # the header's RLP: room for its fields, extra_data's after them
    PART    t1, t2, s1, ExecutionPayload_extra_data
    li      t3, BLOCKHASH_HEADER_ROOM + 9
    add     t2, t2, t3
    bltu    t0, t2, 9f
    addi    s9, s7, 9
    addi    t0, s1, ExecutionPayload_parent_hash
    RLP_B32 t0
    addi    t0, sp, L
    RLP_B32 t0
    mv      a0, s9                          # fee_recipient
    addi    a1, s1, ExecutionPayload_fee_recipient
    li      a2, 20
    call    lantern_rlp_string
    mv      s9, a0
    addi    t0, s1, ExecutionPayload_state_root
    RLP_B32 t0
    addi    t0, sp, L + 32
    RLP_B32 t0
    addi    t0, s1, ExecutionPayload_receipts_root
    RLP_B32 t0
    mv      a0, s9                          # logs_bloom
    addi    a1, s1, ExecutionPayload_logs_bloom
    li      a2, 256
    call    lantern_rlp_string
    li      a1, 0                           # difficulty 0
    APPEND_RLP_UINT
    mv      s9, a0
    RLP_U64 ExecutionPayload_block_number
    RLP_U64 ExecutionPayload_gas_limit
    RLP_U64 ExecutionPayload_gas_used
    RLP_U64 ExecutionPayload_timestamp
    mv      a0, s9                          # extra_data
    PART    a1, a2, s1, ExecutionPayload_extra_data
    call    lantern_rlp_string
    mv      s9, a0
    addi    t0, s1, ExecutionPayload_prev_randao
    RLP_B32 t0
    li      t0, 0x88                        # nonce: Bytes8()
    sb      t0, 0(s9)
    sb      zero, 1(s9)
    sb      zero, 2(s9)
    sb      zero, 3(s9)
    sb      zero, 4(s9)
    sb      zero, 5(s9)
    sb      zero, 6(s9)
    sb      zero, 7(s9)
    sb      zero, 8(s9)
    addi    s9, s9, 9
    addi    a0, s1, ExecutionPayload_base_fee_per_gas
    sd      s9, (L + 160 + 48)(sp)
    addi    a1, sp, L + 160
    call    lantern_rlp_uint256
    ld      t0, (L + 160)(sp)
    ld      a0, (L + 160 + 48)(sp)
    addi    t1, sp, L + 160 + 48
    sub     t1, t1, t0
    mv      t2, a0
91: lbu     t3, 0(t1)
    sb      t3, 0(t2)
    addi    t1, t1, 1
    addi    t2, t2, 1
    addi    t0, t0, -1
    bnez    t0, 91b
    mv      a0, t2
    mv      s9, a0
    addi    t0, sp, L + 64
    RLP_B32 t0
    RLP_U64 ExecutionPayload_blob_gas_used
    RLP_U64 ExecutionPayload_excess_blob_gas
    RLP_B32 s2
    addi    t0, sp, L + 96
    RLP_B32 t0
    addi    t0, sp, L + 128
    RLP_B32 t0
    RLP_U64 ExecutionPayload_slot_number
    addi    a0, s7, 9                       # keccak256(rlp_encode([...]))
    sub     a1, s9, a0
    li      a2, 0xc0
    sd      a1, (L + 160)(sp)
    sd      a2, (L + 160 + 8)(sp)
    sd      a0, (L + 160 + 40)(sp)
    addi    a0, sp, L + 160
    addi    a1, sp, L + 160 + 16
    call    lantern_rlp_prefix
    ld      t0, (L + 160 + 16)(sp)
    ld      a0, (L + 160 + 40)(sp)
    addi    t1, sp, L + 160 + 40
    addi    t0, t0, -24
    add     a0, a0, t0
    neg     t0, t0
    sub     t1, t1, t0
    mv      t2, a0
91: lbu     t3, 0(t1)
    sb      t3, 0(t2)
    addi    t1, t1, 1
    addi    t2, t2, 1
    addi    t0, t0, -1
    bnez    t0, 91b
    mv      a1, a0
    sub     a2, s9, a0
    mv      a0, s8
    mv      a3, s5
    call    lantern_keccak_at
7:  LEAVE 224
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 224
END_FUNCTION lantern_compute_execution_block_hash
.endif
