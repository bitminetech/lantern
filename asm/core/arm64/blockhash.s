/*
 * compute_execution_block_hash of the gloas p2p spec, with the RLP and the ordered trie it needs, ARM64.
 * Requirements: docs/reference/networking.md.
 */

.if FORK >= FORK_GLOAS

/* ---------------------------------------------------------------- RLP */

/* RlpHeaderRequest (length, base) and a 24-byte output. Write the
 * length octets from right to left, then the tag. Forward construction
 * uses the header size, backward construction its start in the output. */
.macro RLP_HEADER forward
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
.if \forward
    mov     x11, #1
.else
    mov     x11, #23
.endif
    add     x12, x1, #23
    cmp     x9, #56
    b.hs    1f
    add     x10, x10, x9
    b       3f
1:  add     x10, x10, #55
2:  strb    w9, [x12]
    sub     x12, x12, #1
.if \forward
    add     x11, x11, #1
.else
    sub     x11, x11, #1
.endif
    add     x10, x10, #1
    lsr     x9, x9, #8
    cbnz    x9, 2b
3:  strb    w10, [x12]
    str     x11, [x1]
    mov     x0, #0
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
    ldr     x9, [x0]
    mov     x10, #128
    mov     x11, #1
    add     x12, x1, #23
    cmp     x9, #128
    b.hs    2f
    cbz     x9, 3f
    add     x10, x9, xzr
    b       3f
2:  strb    w9, [x12]
    sub     x12, x12, #1
    add     x11, x11, #1
    add     x10, x10, #1
    lsr     x9, x9, #8
    cbnz    x9, 2b
3:  strb    w10, [x12]
    str     x11, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_rlp_uint

/* Reuse the execution header's request, result and saved cursor slots. */
.macro APPEND_RLP_UINT
    str     x1, [sp, #(L + 160)]
    str     x0, [sp, #(L + 160 + 40)]
    add     x0, sp, #(L + 160)
    add     x1, sp, #(L + 160 + 16)
    bl      lantern_rlp_uint
    ldr     x9, [sp, #(L + 160 + 16)]
    ldr     x0, [sp, #(L + 160 + 40)]
    add     x10, sp, #(L + 160 + 40)
    sub     x10, x10, x9
    mov     x11, x0
91: ldrb    w12, [x10], #1
    strb    w12, [x11], #1
    subs    x9, x9, #1
    b.ne    91b
    mov     x0, x11
.endm

/* Little-endian Uint256 to a 48-byte output. Find the highest nonzero
 * byte, then write the minimal RLP suffix and publish its length. */
LOCAL_FUNCTION lantern_rlp_uint256
    UNWIND_END_PROLOGUE
    mov     x10, #128
    mov     x11, #1
    add     x12, x1, #47
    add     x13, x0, #31
    mov     x14, #32
1:  ldrb    w9, [x13]
    cmp     x14, #1
    b.eq    2f
    cbnz    x9, 3f
    sub     x13, x13, #1
    sub     x14, x14, #1
    b       1b
2:  cmp     x9, #128
    b.hs    3f
    cbz     x9, 5f
    add     x10, x9, xzr
    b       5f
3:  add     x13, x0, #0
4:  ldrb    w9, [x13]
    strb    w9, [x12]
    sub     x12, x12, #1
    add     x11, x11, #1
    add     x10, x10, #1
    add     x13, x13, #1
    sub     x14, x14, #1
    cbnz    x14, 4b
5:  strb    w10, [x12]
    str     x11, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_rlp_uint256

/* x0 = the end of the RLP of the string of x2 bytes at x1, written at x0. Locals: sp+16 the source, sp+24 the length. */
LOCAL_FUNCTION lantern_rlp_string
    FRAME 80
    cmp     x2, #1
    b.ne    1f
    ldrb    w3, [x1]
    cmp     w3, #0x80
    b.hs    1f
    strb    w3, [x0], #1                    /* one byte below 0x80: the byte itself */
    UNFRAME 80
1:  stp     x1, x2, [sp, #16]
    mov     x1, x2
    mov     x2, #0x80
    stp     x1, x2, [sp, #(32)]
    str     x0, [sp, #(32 + 40)]
    add     x0, sp, #(32)
    add     x1, sp, #(32 + 16)
    bl      lantern_rlp_head
    ldr     x9, [sp, #(32 + 16)]
    ldr     x0, [sp, #(32 + 40)]
    add     x10, sp, #(32 + 40)
    sub     x10, x10, x9
    mov     x11, x0
91: ldrb    w12, [x10], #1
    strb    w12, [x11], #1
    subs    x9, x9, #1
    b.ne    91b
    mov     x0, x11
    ldp     x1, x2, [sp, #16]
    add     x9, x0, x2
    str     x9, [sp, #16]
    bl      lantern_copy
    ldr     x0, [sp, #16]
    UNFRAME 80
END_FUNCTION lantern_rlp_string

/*
 * x0 = the status of hash function fn of the x2 bytes at x1, to x3, with the ByteList header at x0, which is
 * at least 24 bytes below x1 in the same buffer.
 */
.macro HASH_AT name, fn
LOCAL_FUNCTION \name
    FRAME 0
    sub     x4, x1, x0
    add     x5, x4, x2
    stp     x5, x4, [x0]
    str     x2, [x0, #16]
    mov     x1, x3
    CALL_GLOBAL \fn
    UNFRAME 0
END_FUNCTION \name
.endm

HASH_AT lantern_keccak_at, crypto_keccak256
LOCAL_FUNCTION lantern_sha256_at
    FRAME 0
    mov     x4, x0
    mov     x0, x2
    ldr     x2, [x1]
    mov     x1, x4
    lsr     x4, x2, #61
    cbnz    x4, 1f
    sub     x4, x1, x0
    adds    x5, x4, x2
    b.cs    1f
    stp     x5, x4, [x0]
    str     x2, [x0, #16]
    mov     x1, x3
    CALL_GLOBAL crypto_sha256
    b       2f
1:  mov     x0, #LANTERN_INVALID_OVERFLOW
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
    mov     \t, #60
    sub     \t, \t, \d, lsl #2
    lsr     \dst, \k, \t
    and     \dst, \dst, #15
.endm

/*
 * From (sorted position, min(count,128)) to (left-aligned RLP key,
 * nibble length, original index). The caller supplies a 32-bit position.
 */
LOCAL_FUNCTION lantern_trie_key
    UNWIND_END_PROLOGUE
    ldr     x10, [x0]
    ldr     x12, [x0, #8]
    /* Rotate the one-byte keys so that zero sorts after 1 through m-1. */
    mov     x11, x10
    add     x11, x11, #1
    mov     x13, x11
    sub     x11, x11, x12
    sub     x12, x12, x13
    lsr     x11, x11, #63
    lsr     x12, x12, #63
    add     x10, x10, x11
    mov     x14, #0
    sub     x14, x14, x11
    sub     x14, x14, x12
    and     x10, x10, x14
    /* Tag bit for zero or a multi-byte encoding. */
    mov     x12, #127
    sub     x12, x12, x10
    lsr     x12, x12, #63
    mov     x11, x12
    add     x11, x11, #3
    mov     x14, x10
    sub     x14, x14, #1
    lsr     x14, x14, #63
    add     x12, x12, x14
    lsl     x12, x12, #7
    /* Subtract one for each absent high byte of the 32-bit index. */
    mov     x14, x10
    lsr     x14, x14, #8
    sub     x14, x14, #1
    lsr     x14, x14, #63
    sub     x11, x11, x14
    mov     x14, x10
    lsr     x14, x14, #16
    sub     x14, x14, #1
    lsr     x14, x14, #63
    sub     x11, x11, x14
    mov     x14, x10
    lsr     x14, x14, #24
    sub     x14, x14, #1
    lsr     x14, x14, #63
    sub     x11, x11, x14
    /* Place the prefix and payload at the high end of the key word. */
    add     x12, x12, x11
    lsl     x12, x12, #56
    mov     x14, x11
    lsl     x14, x14, #3
    mov     x13, #56
    sub     x13, x13, x14
    mov     x14, x10
    lsl     x14, x14, x13
    orr     x12, x12, x14
    add     x11, x11, #1
    add     x11, x11, x11
    str     x12, [x1]
    str     x11, [x1, #8]
    str     x10, [x1, #16]
    mov     x0, #0
    ret
END_FUNCTION lantern_trie_key

/*
 * From (key, first, end, flag) to (RLP word, byte count).
 * The ordered trie has at most ten nibbles in a key.
 */
LOCAL_FUNCTION lantern_trie_hp
    UNWIND_END_PROLOGUE
    ldr     x14, [x0]
    ldr     x13, [x0, #8]
    ldr     x10, [x0, #16]
    ldr     x11, [x0, #24]
    /* Drop the leading nibbles. Split the right shift so an empty range shifts out every bit. */
    sub     x10, x10, x13
    lsl     x13, x13, #2
    lsl     x14, x14, x13
    lsr     x14, x14, #1
    mov     x12, x10
    lsl     x12, x12, #2
    mov     x13, #63
    sub     x13, x13, x12
    lsr     x14, x14, x13
    mov     x12, x14
    /* The low bit of the nibble count selects the odd-path flag. */
    mov     x13, x10
    lsr     x13, x13, #1
    sub     x10, x10, x13
    sub     x10, x10, x13
    add     x11, x11, x10
    lsl     x11, x11, #4
    /* A single compact byte has no RLP prefix. Mask the prefix off in that case. */
    mov     x10, #0
    sub     x10, x10, x13
    lsr     x10, x10, #63
    mov     x15, #0
    sub     x15, x15, x10
    mov     x14, x13
    add     x14, x14, #1
    add     x10, x10, x14
    add     x14, x14, #127
    add     x14, x14, #1
    and     x14, x14, x15
    /* Append the path below the RLP prefix and the flag. */
    lsl     x14, x14, #8
    add     x14, x14, x11
    lsl     x13, x13, #3
    lsl     x14, x14, x13
    add     x12, x12, x14
    mov     x11, x10
    str     x12, [x1]
    str     x11, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_trie_hp

/*
 * The reference of the child whose RLP is the x2 bytes at x1, written at x24: the RLP itself below 32 bytes
 * (x1 is at or after x24), else 0xa0 and its keccak256. x19 the context. A failure goes to 7f.
 */
.macro TRIE_REF
    cmp     x2, #32
    b.hs    101f
102: ldrb   w9, [x1], #1
    strb    w9, [x24], #1
    subs    x2, x2, #1
    b.ne    102b
    b       103f
101: ldr    x0, [x19, #TRIE_CTX_HEADER]
    add     x3, sp, #L
    bl      lantern_keccak_at
    cbnz    x0, 7f
    mov     w9, #0xa0
    strb    w9, [x24], #1
    add     x9, sp, #L
    COPY32  x24, x9
    add     x24, x24, #32
103:
.endm

/*
 * (context x0, lo x1, hi x2, depth x3, at x4) -> x0 status, x1 start, x2 length: the RLP of the node of the
 * sorted keys lo to hi - 1, which share their first depth nibbles, written at or after at.
 * x19 context, x20 lo, x21 hi, x22 depth, x23 at, x24 the write position, x25 a key or an index,
 * x26 a nibble or a position, x27 p, x28 v. Locals: L a hash (32), L + 32 temporary RLP or key buffers (48).
 */
LOCAL_FUNCTION lantern_trie_node
    ENTER 96
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    ldr     x9, [x19, #TRIE_CTX_LIMIT]
    sub     x9, x9, x23
    cmp     x9, #TRIE_NODE_ROOM
    b.lo    9f
    add     x24, x23, #9                    /* the payload, after room for the list header */
    sub     x9, x21, x20
    cmp     x9, #1
    b.ne    20f
    mov     x0, x20                         /* a leaf: [hex-prefix of the key's nibbles past depth, value] */
    ldr     x1, [x19, #TRIE_CTX_M]
    stp     x0, x1, [sp, #(L + 32)]
    add     x0, sp, #(L + 32)
    add     x1, sp, #(L + 48)
    bl      lantern_trie_key
    ldp     x0, x1, [sp, #(L + 48)]
    ldr     x2, [sp, #(L + 64)]
    mov     x25, x2
    mov     x3, x1
    mov     x1, x0
    mov     x0, x24
    mov     x2, x22
    mov     x4, #2
    stp     x1, x2, [sp, #(L + 32)]
    stp     x3, x4, [sp, #(L + 48)]
    add     x0, sp, #(L + 32)
    add     x1, sp, #(L + 64)
    bl      lantern_trie_hp
    ldp     x9, x10, [sp, #(L + 64)]
    add     x24, x24, x10
    mov     x11, x24
61: strb    w9, [x11, #-1]!
    lsr     x9, x9, #8
    subs    x10, x10, #1
    b.ne    61b
    ldr     x9, [x19, #TRIE_CTX_ITEMS]
    add     x9, x9, x25, lsl #4
    ldp     x1, x2, [x9]
    ldr     x10, [x19, #TRIE_CTX_LIMIT]     /* room for the value and its header */
    sub     x10, x10, x24
    subs    x10, x10, #9
    b.lo    9f
    cmp     x10, x2
    b.lo    9f
    mov     x0, x24
    bl      lantern_rlp_string
    mov     x24, x0
    b       80f
20: mov     x0, x20                         /* the nibbles the first and the last key share */
    ldr     x1, [x19, #TRIE_CTX_M]
    stp     x0, x1, [sp, #(L + 32)]
    add     x0, sp, #(L + 32)
    add     x1, sp, #(L + 48)
    bl      lantern_trie_key
    ldp     x0, x1, [sp, #(L + 48)]
    ldr     x2, [sp, #(L + 64)]
    mov     x25, x0
    sub     x0, x21, #1
    ldr     x1, [x19, #TRIE_CTX_M]
    stp     x0, x1, [sp, #(L + 32)]
    add     x0, sp, #(L + 32)
    add     x1, sp, #(L + 48)
    bl      lantern_trie_key
    ldp     x0, x1, [sp, #(L + 48)]
    ldr     x2, [sp, #(L + 64)]
    eor     x9, x0, x25
    clz     x9, x9
    lsr     x26, x9, #2                     /* the first nibble where they differ: no key is a prefix of another */
    cmp     x26, x22
    b.ls    40f
    mov     x0, x24                         /* an extension: [hex-prefix of nibbles depth to it, the child below] */
    mov     x1, x25
    mov     x2, x22
    mov     x3, x26
    mov     x4, #0
    stp     x1, x2, [sp, #(L + 32)]
    stp     x3, x4, [sp, #(L + 48)]
    add     x0, sp, #(L + 32)
    add     x1, sp, #(L + 64)
    bl      lantern_trie_hp
    ldp     x9, x10, [sp, #(L + 64)]
    add     x24, x24, x10
    mov     x11, x24
61: strb    w9, [x11, #-1]!
    lsr     x9, x9, #8
    subs    x10, x10, #1
    b.ne    61b
    mov     x0, x19
    mov     x1, x20
    mov     x2, x21
    mov     x3, x26
    mov     x4, x24
    bl      lantern_trie_node
    cbnz    x0, 7f
    TRIE_REF
    b       80f
40: mov     x27, x20                        /* a branch: a child for each nibble at depth, then the empty value */
    mov     x28, #0
41: mov     x26, x27                        /* the keys of nibble v: x27 to x26 - 1 */
42: cmp     x26, x21
    b.hs    43f
    mov     x0, x26
    ldr     x1, [x19, #TRIE_CTX_M]
    stp     x0, x1, [sp, #(L + 32)]
    add     x0, sp, #(L + 32)
    add     x1, sp, #(L + 48)
    bl      lantern_trie_key
    ldp     x0, x1, [sp, #(L + 48)]
    ldr     x2, [sp, #(L + 64)]
    NIBBLE  x9, x0, x22, x10
    cmp     x9, x28
    b.ne    43f
    add     x26, x26, #1
    b       42b
43: cmp     x26, x27
    b.ne    44f
    mov     w9, #0x80                       /* no child: the empty string */
    strb    w9, [x24], #1
    b       45f
44: mov     x0, x19
    mov     x1, x27
    mov     x2, x26
    add     x3, x22, #1
    mov     x4, x24
    bl      lantern_trie_node
    cbnz    x0, 7f
    TRIE_REF
    mov     x27, x26
45: add     x28, x28, #1
    cmp     x28, #16
    b.lo    41b
    mov     w9, #0x80
    strb    w9, [x24], #1
80: add     x0, x23, #9                     /* the list header before the payload */
    sub     x1, x24, x0
    mov     x2, #0xc0
    stp     x1, x2, [sp, #(L + 32)]
    str     x0, [sp, #(L + 32 + 40)]
    add     x0, sp, #(L + 32)
    add     x1, sp, #(L + 32 + 16)
    bl      lantern_rlp_prefix
    ldr     x9, [sp, #(L + 32 + 16)]
    ldr     x0, [sp, #(L + 32 + 40)]
    add     x10, sp, #(L + 32 + 40)
    sub     x9, x9, #24
    add     x0, x0, x9
    neg     x9, x9
    sub     x10, x10, x9
    mov     x11, x0
91: ldrb    w12, [x10], #1
    strb    w12, [x11], #1
    subs    x9, x9, #1
    b.ne    91b
    mov     x1, x0
    sub     x2, x24, x0
    mov     x0, #LANTERN_OK
7:  LEAVE 96
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 96
END_FUNCTION lantern_trie_node

/*
 * (items, count, scratch, out): networking.md. x19 out. Locals: L the context (32).
 */
LOCAL_FUNCTION lantern_compute_ordered_trie_root
    ENTER 32
    mov     x19, x3
    ldr     x9, [x2]
    cmp     x9, #33
    b.lo    9f
    add     x10, x2, x9                     /* the context */
    add     x11, x2, #8
    mov     x12, #128
    cmp     x1, x12
    csel    x12, x1, x12, lo
    stp     x0, x12, [sp, #(L + TRIE_CTX_ITEMS)]
    stp     x11, x10, [sp, #(L + TRIE_CTX_HEADER)]
    add     x4, x2, #32
    cbnz    x1, 1f
    mov     w9, #0x80                       /* no value: keccak256 of the RLP of the empty string */
    strb    w9, [x4]
    mov     x0, x11
    mov     x1, x4
    mov     x2, #1
    mov     x3, x19
    bl      lantern_keccak_at
    LEAVE 32
1:  mov     x2, x1
    add     x0, sp, #L
    mov     x1, #0
    mov     x3, #0
    bl      lantern_trie_node
    cbnz    x0, 7f
    ldr     x0, [sp, #(L + TRIE_CTX_HEADER)]    /* the root: keccak256 of the root node's RLP */
    mov     x3, x19
    bl      lantern_keccak_at
7:  LEAVE 32
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 32
END_FUNCTION lantern_compute_ordered_trie_root

/* ---------------------------------------------------------------- compute_execution_block_hash */

.set WITHDRAWAL_RLP_ROOM, 64            /* the RLP of one withdrawal: at most 1 + 9 + 9 + 21 + 9 bytes */
.set BLOCKHASH_HEADER_ROOM, 9 + 1024    /* the RLP of the header: 23 fields, at most 2 * 9 + 13 * 33 + 21 + 259 + 1 + 6 * 9 + 33 + 9 bytes */
.set REQUEST_KINDS_MAX, 5

/* x27 = the end of the RLP of the 32 bytes at src, written at x27. */
.macro RLP_B32 src
    mov     x0, x27
    mov     x1, \src
    mov     x2, #32
    bl      lantern_rlp_string
    mov     x27, x0
.endm

/* x27 = the end of the RLP of the integer at offset off of the payload x19, written at x27. */
.macro RLP_U64 off
    mov     x0, x27
    ldr     x1, [x19, #(\off)]
    APPEND_RLP_UINT
    mov     x27, x0
.endm

/* x0 = scratch x22 with its arena from x25 for a callee: a Scratch at x25 rounded up to 8, its size the rest. Branches to 9f when it has no room. */
.macro SUB_SCRATCH
    add     x0, x25, #7
    and     x0, x0, #-8
    subs    x9, x24, x0
    b.ls    9f
    str     x9, [x0]
.endm

/*
 * (payload, parent_beacon_block_root, execution_requests, scratch, out): networking.md.
 * x19 payload, x20 parent_beacon_block_root, x21 execution_requests, x22 scratch, x23 out, x24 the end of
 * scratch, x25 its arena, x26 the hash header (scratch + 8), x27 a write position, x28 a count.
 * Locals: L ommers_hash, L+32 transactions_root, L+64 withdrawals_root, L+96 requests_hash,
 * L+128 block_access_list_hash.
 */
LOCAL_FUNCTION lantern_compute_execution_block_hash
    ENTER 224
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    ldr     x9, [x22]
    cmp     x9, #(32 + 32 * REQUEST_KINDS_MAX)
    b.lo    9f
    add     x24, x22, x9
    add     x26, x22, #8
    add     x25, x22, #32
    mov     w9, #0xc0                       /* ommers_hash = keccak256(rlp_encode([])) */
    strb    w9, [x25]
    mov     x0, x26
    mov     x1, x25
    mov     x2, #1
    add     x3, sp, #L
    bl      lantern_keccak_at
    cbnz    x0, 7f
    PART    x9, x28, x19, ExecutionPayload_transactions     /* transactions_root: an item for each transaction */
    sub     x10, x24, x25
    lsr     x10, x10, #4
    cmp     x28, x10
    b.hi    9f
    mov     x10, x25
    mov     x11, x28
1:  cbz     x11, 2f
    ldp     x12, x13, [x9, #8]              /* the transaction's ByteList: its offset and count */
    add     x12, x9, x12
    stp     x12, x13, [x10], #16
    ldr     x12, [x9]
    add     x9, x9, x12
    sub     x11, x11, #1
    b       1b
2:  mov     x27, x25
    add     x25, x25, x28, lsl #4
    SUB_SCRATCH
    mov     x2, x0
    mov     x0, x27
    mov     x1, x28
    add     x3, sp, #(L + 32)
    bl      lantern_compute_ordered_trie_root
    cbnz    x0, 7f
    add     x25, x22, #32
    PART    x9, x28, x19, ExecutionPayload_withdrawals  /* withdrawals_root: the RLP of each withdrawal, then its item */
    sub     x10, x24, x25
    mov     x11, #(WITHDRAWAL_RLP_ROOM + 16)
    udiv    x10, x10, x11
    cmp     x28, x10
    b.hi    9f
    stp     x9, xzr, [sp, #(L + 32 + 32)]   /* the withdrawal and the count done, at the room of withdrawals_root */
3:  ldp     x9, x10, [sp, #(L + 64)]
    cmp     x10, x28
    b.hs    4f
    mov     x11, #WITHDRAWAL_RLP_ROOM
    madd    x27, x10, x11, x25
    add     x27, x27, #1                    /* rlp_encode([index, validator_index, address, amount]) */
    mov     x0, x27
    ldr     x1, [x9, #Withdrawal_index]
    APPEND_RLP_UINT
    ldp     x9, x10, [sp, #(L + 64)]
    ldr     x1, [x9, #Withdrawal_validator_index]
    APPEND_RLP_UINT
    ldp     x9, x10, [sp, #(L + 64)]
    add     x1, x9, #Withdrawal_address
    mov     x2, #20
    bl      lantern_rlp_string
    ldp     x9, x10, [sp, #(L + 64)]
    ldr     x1, [x9, #Withdrawal_amount]
    APPEND_RLP_UINT
    mov     x14, x0
    mov     x0, x27
    sub     x1, x14, x27
    mov     x2, #0xc0
    stp     x1, x2, [sp, #(L + 160)]
    str     x0, [sp, #(L + 160 + 40)]
    str     x14, [sp, #(L + 160 + 48)]
    add     x0, sp, #(L + 160)
    add     x1, sp, #(L + 160 + 16)
    bl      lantern_rlp_prefix
    ldr     x9, [sp, #(L + 160 + 16)]
    ldr     x0, [sp, #(L + 160 + 40)]
    add     x10, sp, #(L + 160 + 40)
    sub     x9, x9, #24
    add     x0, x0, x9
    neg     x9, x9
    sub     x10, x10, x9
    mov     x11, x0
91: ldrb    w12, [x10], #1
    strb    w12, [x11], #1
    subs    x9, x9, #1
    b.ne    91b
    ldr     x14, [sp, #(L + 160 + 48)]
    ldp     x9, x10, [sp, #(L + 64)]
    mov     x11, #WITHDRAWAL_RLP_ROOM       /* its item, after the RLP of every withdrawal */
    madd    x11, x28, x11, x25
    add     x11, x11, x10, lsl #4
    sub     x12, x14, x0
    stp     x0, x12, [x11]
    add     x9, x9, #Withdrawal__mem
    add     x10, x10, #1
    stp     x9, x10, [sp, #(L + 64)]
    b       3b
4:  mov     x11, #WITHDRAWAL_RLP_ROOM
    madd    x27, x28, x11, x25              /* the items */
    add     x25, x27, x28, lsl #4
    SUB_SCRATCH
    mov     x2, x0
    mov     x0, x27
    mov     x1, x28
    add     x3, sp, #(L + 64)
    bl      lantern_compute_ordered_trie_root
    cbnz    x0, 7f
    add     x25, x22, #32                   /* requests_hash: the SHA-256 of each element at x25, then the list */
    add     x0, x25, #(32 * REQUEST_KINDS_MAX)
    sub     x9, x24, x0
    cmp     x9, #24
    b.lo    9f
    str     x9, [x0]
    mov     x27, x0
    mov     x0, x21
    mov     x1, x27
    bl      lantern_get_execution_requests_list
    cbnz    x0, 7f
    ldr     x9, [x27, #16]
    add     x28, x27, #24
    add     x9, x28, x9
    str     x9, [sp, #(L + 96)]             /* the end of the elements, at the room of requests_hash */
    mov     x27, x25
5:  ldr     x9, [sp, #(L + 96)]
    cmp     x28, x9
    b.hs    6f
    ldr     x2, [x28], #8                   /* request_hashes += sha256(request) */
    mov     x1, x28
    add     x28, x28, x2
    str     x2, [sp, #(L + 128)]
    and     x0, x1, #-8                     /* align down within consumed scratch */
    cmp     x0, x1
    b.eq    52f
    cbz     x2, 52f
    mov     x10, x0
51: ldrb    w11, [x1], #1
    strb    w11, [x10], #1
    subs    x2, x2, #1
    b.ne    51b
52: add     x1, sp, #(L + 128)
    sub     x2, x0, #24
    mov     x3, x27
    add     x27, x27, #32
    bl      lantern_sha256_at
    cbnz    x0, 7f
    b       5b
6:  mov     x0, x25                         /* requests_hash = sha256(request_hashes) */
    sub     x9, x27, x25
    str     x9, [sp, #(L + 128)]
    add     x1, sp, #(L + 128)
    mov     x2, x26
    add     x3, sp, #(L + 96)
    bl      lantern_sha256_at
    cbnz    x0, 7f
    PART    x1, x2, x19, ExecutionPayload_block_access_list     /* block_access_list_hash = keccak256(payload.block_access_list) */
    sub     x9, x24, x25
    cmp     x2, x9
    b.hi    9f
    str     x2, [sp, #(L + 128)]
    mov     x0, x25
    bl      lantern_copy
    mov     x0, x26
    mov     x1, x25
    ldr     x2, [sp, #(L + 128)]
    add     x3, sp, #(L + 128)
    bl      lantern_keccak_at
    cbnz    x0, 7f
    sub     x9, x24, x25                    /* the header's RLP: room for its fields, extra_data's after them */
    PART    x10, x11, x19, ExecutionPayload_extra_data
    add     x11, x11, #(BLOCKHASH_HEADER_ROOM + 9)
    cmp     x9, x11
    b.lo    9f
    add     x27, x25, #9
    add     x9, x19, #ExecutionPayload_parent_hash
    RLP_B32 x9
    add     x9, sp, #L
    RLP_B32 x9
    mov     x0, x27                         /* fee_recipient */
    add     x1, x19, #ExecutionPayload_fee_recipient
    mov     x2, #20
    bl      lantern_rlp_string
    mov     x27, x0
    add     x9, x19, #ExecutionPayload_state_root
    RLP_B32 x9
    add     x9, sp, #(L + 32)
    RLP_B32 x9
    add     x9, x19, #ExecutionPayload_receipts_root
    RLP_B32 x9
    mov     x0, x27                         /* logs_bloom */
    add     x1, x19, #ExecutionPayload_logs_bloom
    mov     x2, #256
    bl      lantern_rlp_string
    mov     x1, #0                          /* difficulty 0 */
    APPEND_RLP_UINT
    mov     x27, x0
    RLP_U64 ExecutionPayload_block_number
    RLP_U64 ExecutionPayload_gas_limit
    RLP_U64 ExecutionPayload_gas_used
    RLP_U64 ExecutionPayload_timestamp
    mov     x0, x27                         /* extra_data */
    PART    x1, x2, x19, ExecutionPayload_extra_data
    bl      lantern_rlp_string
    mov     x27, x0
    add     x9, x19, #ExecutionPayload_prev_randao
    RLP_B32 x9
    mov     w9, #0x88                       /* nonce: Bytes8() */
    strb    w9, [x27], #1
    str     xzr, [x27], #8
    add     x0, x19, #ExecutionPayload_base_fee_per_gas
    str     x27, [sp, #(L + 160 + 48)]
    add     x1, sp, #(L + 160)
    bl      lantern_rlp_uint256
    ldr     x9, [sp, #(L + 160)]
    ldr     x0, [sp, #(L + 160 + 48)]
    add     x10, sp, #(L + 160 + 48)
    sub     x10, x10, x9
    mov     x11, x0
91: ldrb    w12, [x10], #1
    strb    w12, [x11], #1
    subs    x9, x9, #1
    b.ne    91b
    mov     x0, x11
    mov     x27, x0
    add     x9, sp, #(L + 64)
    RLP_B32 x9
    RLP_U64 ExecutionPayload_blob_gas_used
    RLP_U64 ExecutionPayload_excess_blob_gas
    RLP_B32 x20
    add     x9, sp, #(L + 96)
    RLP_B32 x9
    add     x9, sp, #(L + 128)
    RLP_B32 x9
    RLP_U64 ExecutionPayload_slot_number
    add     x0, x25, #9                     /* keccak256(rlp_encode([...])) */
    sub     x1, x27, x0
    mov     x2, #0xc0
    stp     x1, x2, [sp, #(L + 160)]
    str     x0, [sp, #(L + 160 + 40)]
    add     x0, sp, #(L + 160)
    add     x1, sp, #(L + 160 + 16)
    bl      lantern_rlp_prefix
    ldr     x9, [sp, #(L + 160 + 16)]
    ldr     x0, [sp, #(L + 160 + 40)]
    add     x10, sp, #(L + 160 + 40)
    sub     x9, x9, #24
    add     x0, x0, x9
    neg     x9, x9
    sub     x10, x10, x9
    mov     x11, x0
91: ldrb    w12, [x10], #1
    strb    w12, [x11], #1
    subs    x9, x9, #1
    b.ne    91b
    mov     x1, x0
    sub     x2, x27, x0
    mov     x0, x26
    mov     x3, x23
    bl      lantern_keccak_at
7:  LEAVE 224
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 224
END_FUNCTION lantern_compute_execution_block_hash
.endif
