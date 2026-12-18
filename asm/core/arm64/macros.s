/*
 * Macros of the ARM64 core. Included once by lantern.s.
 */

/* Frame of a non-leaf function: x29, x30, x19-x28, then locals at sp + 96. locals: a multiple of 16. */
.macro ENTER locals
    stp     x29, x30, [sp, #-(96 + \locals)]!
    UNWIND_SAVE_FPLR_X (96 + \locals)
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, (96 + \locals)
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, (96 + \locals)
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, (96 + \locals)
    stp     x25, x26, [sp, #64]
    UNWIND_SAVE_REGP x25, x26, 64, (96 + \locals)
    stp     x27, x28, [sp, #80]
    UNWIND_SAVE_REGP x27, x28, 80, (96 + \locals)
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE locals
    UNWIND_BEGIN_EPILOGUE
    ldp     x27, x28, [sp, #80]
    UNWIND_RESTORE_REGP x27, x28, 80
    ldp     x25, x26, [sp, #64]
    UNWIND_RESTORE_REGP x25, x26, 64
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #(96 + \locals)
    UNWIND_RESTORE_FPLR_X (96 + \locals)
    UNWIND_END_EPILOGUE
    ret
.endm

/* Local of a non-leaf function: the address of byte off of the locals. */
.set L, 96

/*
 * Frame of a non-leaf function that calls functions with arguments on the stack: the frame of
 * ENTER, then out bytes below it for those arguments, from sp. Its locals are at sp + LO.
 * out: a multiple of 16.
 */
.macro ENTER_OUT locals, out
    stp     x29, x30, [sp, #-(96 + \locals)]!
    UNWIND_SAVE_FPLR_X (96 + \locals)
    mov     x29, sp
    UNWIND_SET_FP
    stp     x19, x20, [sp, #16]
    UNWIND_SAVE_REGP x19, x20, 16, (96 + \locals)
    stp     x21, x22, [sp, #32]
    UNWIND_SAVE_REGP x21, x22, 32, (96 + \locals)
    stp     x23, x24, [sp, #48]
    UNWIND_SAVE_REGP x23, x24, 48, (96 + \locals)
    stp     x25, x26, [sp, #64]
    UNWIND_SAVE_REGP x25, x26, 64, (96 + \locals)
    stp     x27, x28, [sp, #80]
    UNWIND_SAVE_REGP x27, x28, 80, (96 + \locals)
    sub     sp, sp, #(\out)
    UNWIND_ALLOC (\out)
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE_OUT locals, out
    UNWIND_BEGIN_EPILOGUE
    add     sp, sp, #(\out)
    UNWIND_FREE (\out)
    ldp     x27, x28, [sp, #80]
    UNWIND_RESTORE_REGP x27, x28, 80
    ldp     x25, x26, [sp, #64]
    UNWIND_RESTORE_REGP x25, x26, 64
    ldp     x23, x24, [sp, #48]
    UNWIND_RESTORE_REGP x23, x24, 48
    ldp     x21, x22, [sp, #32]
    UNWIND_RESTORE_REGP x21, x22, 32
    ldp     x19, x20, [sp, #16]
    UNWIND_RESTORE_REGP x19, x20, 16
    ldp     x29, x30, [sp], #(96 + \locals)
    UNWIND_RESTORE_FPLR_X (96 + \locals)
    UNWIND_END_EPILOGUE
    ret
.endm

/* reg = imm, any 64-bit constant. */
.macro MOVQ reg, imm
    movz    \reg, #((\imm) & 0xffff)
    .if ((\imm) >> 16) & 0xffff
    movk    \reg, #(((\imm) >> 16) & 0xffff), lsl #16
    .endif
    .if ((\imm) >> 32) & 0xffff
    movk    \reg, #(((\imm) >> 32) & 0xffff), lsl #32
    .endif
    .if ((\imm) >> 48) & 0xffff
    movk    \reg, #(((\imm) >> 48) & 0xffff), lsl #48
    .endif
.endm

/* dst = src + imm, for any imm of 0 to 2^32 - 1. Uses x16 when imm is 4096 or more. */
.macro ADDQ dst, src, imm
    .if (\imm) < 4096
    add     \dst, \src, #(\imm)
    .else
    MOVQ    x16, \imm
    add     \dst, \src, x16
    .endif
.endm

/* reg = the u64 at base + off, for any off. Uses x16 when off is too large to encode. */
.macro LDQ reg, base, off
    .if ((\off) < 32768) && (((\off) & 7) == 0)
    ldr     \reg, [\base, #(\off)]
    .else
    MOVQ    x16, \off
    ldr     \reg, [\base, x16]
    .endif
.endm

/* The u64 at base + off = reg, for any off. Uses x16 when off is too large to encode. */
.macro STQ reg, base, off
    .if ((\off) < 32768) && (((\off) & 7) == 0)
    str     \reg, [\base, #(\off)]
    .else
    MOVQ    x16, \off
    str     \reg, [\base, x16]
    .endif
.endm

/* dst = 32 bytes at src. Uses x16, x17. */
.macro COPY32 dst, src
    ldp     x16, x17, [\src]
    stp     x16, x17, [\dst]
    ldp     x16, x17, [\src, #16]
    stp     x16, x17, [\dst, #16]
.endm

/* The NODE_BID_BYTES (72) of a block's bid fields from src to dst; x16, x17. */
.macro COPY_BID dst, src
    COPY32  \dst, \src
    ldp     x16, x17, [\src, #32]
    stp     x16, x17, [\dst, #32]
    ldp     x16, x17, [\src, #48]
    stp     x16, x17, [\dst, #48]
    ldr     x16, [\src, #64]
    str     x16, [\dst, #64]
.endm

/*
 * A part of a value: base = value + its PartRef's offset, count = the PartRef's count.
 * ref is the offset of the PartRef in the value.
 */
.macro PART base, count, value, ref
    LDQ     \base, \value, (\ref)
    LDQ     \count, \value, (\ref) + 8
    add     \base, \value, \base
.endm

/* Scratch: give the bytes after the first used of scratch s to a callee, as a new Scratch at sub. Uses x16. */
.macro SCRATCH_REST sub, s, used
    ldr     x16, [\s]
    add     \sub, \s, \used
    sub     x16, x16, \used
    str     x16, [\sub]
.endm

/* Frame of a small non-leaf function: x29, x30, then locals at sp + 16. locals: a multiple of 16. */
.macro FRAME locals
    stp     x29, x30, [sp, #-(16 + \locals)]!
    UNWIND_SAVE_FPLR_X (16 + \locals)
    mov     x29, sp
    UNWIND_SET_FP
    UNWIND_END_PROLOGUE
.endm

.macro UNFRAME locals
    UNWIND_BEGIN_EPILOGUE
    ldp     x29, x30, [sp], #(16 + \locals)
    UNWIND_RESTORE_FPLR_X (16 + \locals)
    UNWIND_END_EPILOGUE
    ret
.endm

/* A leaf function needs no frame. */
.macro LEAF name
    FUNCTION \name
    UNWIND_END_PROLOGUE
.endm

/* Return LANTERN_OK from a leaf. */
.macro RETURN_OK
    mov     x0, #LANTERN_OK
    ret
.endm

/*
 * Scratch made of index lists. L(n) = 24 + 8 * n bytes is one IndexList of n
 * entries. A function that needs S(k) = LANTERN_SCRATCH_FIXED + k * L(n) bytes,
 * for the n validators of its state, keeps its own lists at the end of its
 * scratch and gives a callee the front part: the same buffer with a smaller
 * size field. A caller sets that size before each call that takes the scratch.
 */

/* Branch to fail when scratch s has fewer than S(k) bytes for the validators of state st. Uses x9, x10, x16. */
.macro NEED_SCRATCH s, st, k, fail
    LDQ     x9, \st, BeaconState_validators + 8
    lsl     x9, x9, #3
    add     x9, x9, #LIST_FIXED
    mov     x10, #\k
    mul     x9, x9, x10
    MOVQ    x10, LANTERN_SCRATCH_FIXED
    add     x9, x9, x10
    ldr     x10, [\s]
    cmp     x10, x9
    b.lo    \fail
.endm

/* dst = list i of scratch s, whose size is tot: s + tot - (i + 1) * L(n), with its size set. n in nreg. Uses x16, x17. */
.macro SCRATCH_LIST dst, s, tot, i, nreg
    lsl     x16, \nreg, #3
    add     x16, x16, #LIST_FIXED
    mov     x17, #(\i + 1)
    mul     x17, x16, x17
    sub     \dst, \tot, x17
    add     \dst, \s, \dst
    str     x16, [\dst]
.endm

/* dst = list number ireg (a register) of scratch s, whose size is tot, with its size set. Uses x16, x17. */
.macro SCRATCH_LIST_R dst, s, tot, ireg, nreg
    lsl     x16, \nreg, #3
    add     x16, x16, #LIST_FIXED
    add     x17, \ireg, #1
    mul     x17, x16, x17
    sub     \dst, \tot, x17
    add     \dst, \s, \dst
    str     x16, [\dst]
.endm

/* Give a callee scratch s without its last k lists: its size becomes tot - k * L(n). Uses x16, x17. */
.macro SCRATCH_GIVE s, tot, k, nreg
    lsl     x16, \nreg, #3
    add     x16, x16, #LIST_FIXED
    mov     x17, #\k
    mul     x16, x16, x17
    sub     x16, \tot, x16
    str     x16, [\s]
.endm

/* Whether entry v is in the ascending list walked by cursor cur with end end: sets Z when found. Uses x16. */
.macro IN_SORTED v, cur, end
95: cmp     \cur, \end
    b.hs    96f
    ldr     x16, [\cur]
    cmp     x16, \v
    b.hs    97f
    add     \cur, \cur, #8
    b       95b
96: cmp     \cur, xzr                       /* past the end: clear Z (cur is never 0) */
    b       98f
97: cmp     x16, \v                         /* Z when the entry equals v */
98:
.endm

/*
 * After a call to a function that changes no state, with its status in x0:
 * go on when 0; return x0 through fail when it is LANTERN_BUFFER_TOO_SMALL;
 * else write it to the result at register res and branch to done.
 */
.macro CHECK_STATUS res, fail, done
    cbz     x0, 99f
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    \fail
    str     x0, [\res]
    b       \done
99:
.endm

/* Branch to fail when scratch s has fewer than S(k) + extra bytes for the validators of state st. Uses x9, x10, x16. */
.macro NEED_SCRATCH_B s, st, k, extra, fail
    LDQ     x9, \st, BeaconState_validators + 8
    lsl     x9, x9, #3
    add     x9, x9, #LIST_FIXED
    mov     x10, #\k
    mul     x9, x9, x10
    MOVQ    x10, LANTERN_SCRATCH_FIXED + (\extra)
    add     x9, x9, x10
    ldr     x10, [\s]
    cmp     x10, x9
    b.lo    \fail
.endm

/* Branch to label when the 32 bytes at a and at b differ. Uses x10-x13. */
.macro NE32 a, b, label
    ldp     x10, x11, [\a]
    ldp     x12, x13, [\b]
    cmp     x10, x12
    ccmp    x11, x13, #0, eq
    b.ne    \label
    ldp     x10, x11, [\a, #16]
    ldp     x12, x13, [\b, #16]
    cmp     x10, x12
    ccmp    x11, x13, #0, eq
    b.ne    \label
.endm

/* Call lantern_<fork>_<name> for the fork in x15 (FORK_PHASE0 to FORK_GLOAS). */
.macro FORK_CALL name
    cmp     x15, #FORK_ALTAIR
    b.hs    81f
    CALL_GLOBAL lantern_phase0_\name
    b       89f
81: cmp     x15, #FORK_BELLATRIX
    b.hs    82f
    CALL_GLOBAL lantern_altair_\name
    b       89f
82: cmp     x15, #FORK_CAPELLA
    b.hs    83f
    CALL_GLOBAL lantern_bellatrix_\name
    b       89f
83: cmp     x15, #FORK_DENEB
    b.hs    84f
    CALL_GLOBAL lantern_capella_\name
    b       89f
84: cmp     x15, #FORK_ELECTRA
    b.hs    85f
    CALL_GLOBAL lantern_deneb_\name
    b       89f
85: cmp     x15, #FORK_FULU
    b.hs    86f
    CALL_GLOBAL lantern_electra_\name
    b       89f
86: cmp     x15, #FORK_GLOAS
    b.hs    87f
    CALL_GLOBAL lantern_fulu_\name
    b       89f
87: CALL_GLOBAL lantern_gloas_\name
89:
.endm

/* Call lantern_<fork>_<name> for the fork in x15, bellatrix to gloas. */
.macro FORK_CALL_BELLATRIX name
    cmp     x15, #FORK_CAPELLA
    b.hs    91f
    CALL_GLOBAL lantern_bellatrix_\name
    b       96f
91: cmp     x15, #FORK_DENEB
    b.hs    92f
    CALL_GLOBAL lantern_capella_\name
    b       96f
92: cmp     x15, #FORK_ELECTRA
    b.hs    93f
    CALL_GLOBAL lantern_deneb_\name
    b       96f
93: cmp     x15, #FORK_FULU
    b.hs    94f
    CALL_GLOBAL lantern_electra_\name
    b       96f
94: cmp     x15, #FORK_GLOAS
    b.hs    95f
    CALL_GLOBAL lantern_fulu_\name
    b       96f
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
    str     x1, [sp, #(\slot + 8)]
    str     x11, [sp, #(\slot + 16)]
    str     x12, [sp, #(\slot + 24)]
    str     x13, [sp, #(\slot + 32)]
    str     x14, [sp, #(\slot + 40)]
    add     x0, x0, #Store_time_ms
    add     x1, sp, #\slot
    bl      lantern_node_store_slot
    cbz     x0, 991f
    str     xzr, [sp, #\slot]
991:
    ldr     x0, [sp, #\slot]
    ldr     x1, [sp, #(\slot + 8)]
    ldr     x11, [sp, #(\slot + 16)]
    ldr     x12, [sp, #(\slot + 24)]
    ldr     x13, [sp, #(\slot + 32)]
    ldr     x14, [sp, #(\slot + 40)]
.endm

/* Separate words hold the slot, the fork output, and the saved x2. */
.set NODE_FORK_LOCALS, 32
.macro NODE_FORK off
    str     x0, [sp, #\off]
    str     x2, [sp, #(\off + 16)]
    add     x0, sp, #\off
    add     x2, sp, #(\off + 8)
    bl      lantern_node_fork
    cbz     x0, 992f
    str     xzr, [sp, #(\off + 8)]
992:
    ldr     x0, [sp, #(\off + 8)]
    ldr     x2, [sp, #(\off + 16)]
.endm

/* Search a table by its first 32 bytes. The query contains the root,
 * row count and byte stride. Write the first index or UINT64_MAX. */
.macro ROOT_LOOKUP
    mov     x9, #0
1:  ldr     x10, [x1, #32]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    eor     x10, x10, x11
    ldr     x11, [x0, #8]
    ldr     x12, [x1, #8]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #16]
    ldr     x12, [x1, #16]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #24]
    ldr     x12, [x1, #24]
    eor     x11, x11, x12
    orr     x10, x10, x11
    cmp     x10, xzr
    b.eq    3f
    ldr     x10, [x1, #40]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
.endm

/* The owner and key arrive in the first two argument registers. Reserve
 * 64 bytes at the caller's stack offset for query, index and saved base.
 * Convert the result index to a borrowed row address, or zero on a miss. */
.macro FIND_ROOT_ROW target, field, stride, at
    ldp     x9, x10, [x0, #\field]
    add     x0, x0, x9
    mov     x11, #\stride
    add     x2, sp, #\at
    stp     x10, x11, [x2, #32]
    str     x0, [x2, #56]
    ldp     x9, x10, [x1]
    stp     x9, x10, [x2]
    ldp     x9, x10, [x1, #16]
    stp     x9, x10, [x2, #16]
    mov     x1, x2
    add     x2, x2, #48
    bl      \target
    ldp     x9, x10, [sp, #(\at + 48)]
    mov     x11, #\stride
    cmn     x9, #1
    madd    x0, x9, x11, x10
    csel    x0, xzr, x0, eq
.endm

/* Search each row's leading 48-byte public key. The query ends with the
 * row count and byte stride. Return the first index or UINT64_MAX via out. */
.macro PUBKEY_LOOKUP
    mov     x9, #0
1:  ldr     x10, [x1, #48]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    eor     x10, x10, x11
    ldr     x11, [x0, #8]
    ldr     x12, [x1, #8]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #16]
    ldr     x12, [x1, #16]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #24]
    ldr     x12, [x1, #24]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #32]
    ldr     x12, [x1, #32]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #40]
    ldr     x12, [x1, #40]
    eor     x11, x11, x12
    orr     x10, x10, x11
    cmp     x10, xzr
    b.eq    3f
    ldr     x10, [x1, #56]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
.endm

/* The caller reserves 80 bytes for an aligned key copy, count, stride and
 * output index. Request keys may start four bytes past an aligned address. */
.macro FIND_PUBKEY_INDEX target, field, stride, at
    PART    x9, x10, x0, \field
    mov     x0, x9
    mov     x11, #\stride
    add     x2, sp, #\at
    stp     x10, x11, [x2, #48]
    .irp off, 0, 16, 32
    ldp     x9, x10, [x1, #\off]
    stp     x9, x10, [x2, #\off]
    .endr
    mov     x1, x2
    add     x2, x2, #64
    bl      \target
    ldr     x0, [sp, #(\at + 64)]
.endm

/* The caller constructs a private SeenRoot on its stack. Save its keep
 * and value fields while the query uses those words for count and stride.
 * Restore the fields before using the entry or appending the candidate. */
.macro FIND_SEEN_ROOT at
    ldp     x9, x10, [x0, #Seen_roots]
    add     x0, x0, x9
    add     x2, sp, #\at
    stp     x0, x1, [x2, #8]
    ldp     x11, x12, [x1, #88]
    stp     x11, x12, [x2, #24]
    mov     x11, #SeenRoot__mem
    stp     x10, x11, [x1, #88]
    bl      lantern_seen_find_root
    add     x2, sp, #\at
    ldp     x9, x10, [x2]
    ldr     x1, [x2, #16]
    ldp     x11, x12, [x2, #24]
    stp     x11, x12, [x1, #88]
    cmn     x9, #1
    add     x0, x10, x9, lsl #7
    csel    x0, xzr, x0, eq
.endm

/* Search table, query, second, out. Each stride is the signed byte
 * distance to the next row in its view. Return the combined index. */
.macro SEARCH_ROOT_VIEWS
    UNWIND_END_PROLOGUE
    mov     x9, #0
1:  ldr     x10, [x1, #32]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    eor     x10, x10, x11
    ldr     x11, [x0, #8]
    ldr     x12, [x1, #8]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #16]
    ldr     x12, [x1, #16]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #24]
    ldr     x12, [x1, #24]
    eor     x11, x11, x12
    orr     x10, x10, x11
    cmp     x10, xzr
    b.eq    3f
    add     x9, x9, #1
    ldr     x10, [x1, #48]
    cmp     x9, x10
    b.lo    4f
    b.eq    5f
    ldr     x10, [x1, #56]
    add     x0, x0, x10
    b       1b
4:  ldr     x10, [x1, #40]
    add     x0, x0, x10
    b       1b
5:  add     x0, x2, #0
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x3]
    mov     x0, #0
    ret
.endm

/* Store, Seen, root in the first three argument registers. q is an
 * 88-byte temporary at a fixed stack offset. Decode the index into
 * node, source, payload status and slot before reusing the temporary. */
.macro LOOKUP_BLOCK q
    add     x3, sp, #\q
    COPY32  x3, x2
    ldp     x8, x9, [x0, #Store_blocks]
    add     x0, x0, x8
    ldp     x10, x11, [x1, #Seen_blocks]
    add     x2, x1, x10
    stp     x0, x2, [x3, #72]
    add     x11, x9, x11
    mov     x12, #BlockNode__mem
    neg     x8, x12
    mov     x10, #SeenBlock__mem
    stp     x11, x8, [x3, #32]
    stp     x9, x10, [x3, #48]
    subs    x9, x9, #1
    madd    x0, x9, x12, x0
    csel    x0, x0, x2, hs
    mov     x1, x3
    add     x3, x3, #64
    bl      lantern_block_lookup
    add     x8, sp, #\q
    ldr     x0, [x8, #64]
    cmn     x0, #1
    b.eq    92f
    ldr     x9, [x8, #48]
    cmp     x0, x9
    b.hs    91f
    sub     x9, x9, #1
    sub     x0, x9, x0
    mov     x10, #BlockNode__mem
    ldr     x9, [x8, #72]
    madd    x9, x0, x10, x9
    ldr     x2, [x9, #BlockNode_payload_status]
    ldr     x3, [x9, #BlockNode_slot]
    mov     x1, #2
    b       93f
91: sub     x9, x0, x9
    mov     x10, #SeenBlock__mem
    ldr     x8, [x8, #80]
    madd    x9, x9, x10, x8
    ldp     x2, x3, [x9, #SeenBlock_payload_status]
    mov     x0, #-1
    mov     x1, #1
    b       93f
92: mov     x1, #0
    mov     x2, #PAYLOAD_STATUS_NOT_VALIDATED
    mov     x3, #0
93:
.endm

/* Hash a byte span with its separate length, header and digest pointers. */
.macro SHA256_AT_BODY hash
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
    CALL_GLOBAL \hash
    b       2f
1:  mov     x0, #LANTERN_INVALID_OVERFLOW
2:  UNFRAME 0
.endm
