/*
 * Shuffling, seeds and proposer selection, ARM64. Requirements: docs/reference/helpers.md.
 */

/* Hash the bytes at the first argument using the length at the second argument. */
LOCAL_FUNCTION lantern_sha256_short
    FRAME 128
    ldr     x1, [x1]
    add     x9, sp, #16                     /* a ByteList: size, offset 24, count, then the bytes */
    add     x10, x1, #24
    str     x10, [x9]
    mov     x10, #24
    str     x10, [x9, #8]
    str     x1, [x9, #16]
    add     x10, x9, #24
    cbz     x1, 2f
1:  ldrb    w11, [x0], #1
    strb    w11, [x10], #1
    subs    x1, x1, #1
    b.ne    1b
2:  add     x0, sp, #16
    mov     x1, x2
    CALL_GLOBAL crypto_sr_sha256
    mov     x0, #LANTERN_OK
    UNFRAME 128
END_FUNCTION lantern_sha256_short

/*
 * x19 index, x20 index count, x21 flip, x22 round, x23 out, x24 position.
 * Locals: L the message (seed, round, bucket), L+40 the digest, L+72 the hash length.
 */
SPEC_FUNCTION compute_shuffled_index
    ENTER 80
    ldr     x19, [x0]
    ldr     x20, [x1]
    mov     x23, x4
    cmp     x19, x20                        /* assert index < index_count */
    b.hs    8f
    sub     x9, x20, #1
    lsr     x9, x9, #40                     /* the bucket number must fit in four bytes */
    cbnz    x9, 8f
    add     x9, sp, #L                      /* the message starts with the seed */
    COPY32  x9, x2
    mov     x22, #0
1:  cmp     x22, #SHUFFLE_ROUND_COUNT
    b.hs    3f
    str     x22, [sp, #(L + 32)]            /* round_bytes */
    add     x0, sp, #L                      /* pivot = bytes_to_uint64(sha256(seed + round_bytes)[0:8]) % index_count */
    mov     x9, #33
    str     x9, [sp, #(L + 72)]
    add     x1, sp, #(L + 72)
    add     x2, sp, #(L + 40)
    bl      lantern_sha256_short
    ldr     x9, [sp, #(L + 40)]
    udiv    x10, x9, x20
    msub    x9, x10, x20, x9
    add     x21, x9, x20
    sub     x21, x21, x19                   /* flip = (pivot + index_count - index) % index_count */
    cmp     x21, x20
    b.lo    2f
    sub     x21, x21, x20
2:  cmp     x19, x21
    csel    x24, x19, x21, hi               /* position = max(index, flip) */
    and     x9, x24, #-256                  /* round followed by the little-endian bucket */
    orr     x9, x9, x22
    str     x9, [sp, #(L + 32)]
    add     x0, sp, #L                      /* source = sha256(seed + round_bytes + position_bytes) */
    mov     x9, #37
    str     x9, [sp, #(L + 72)]
    add     x1, sp, #(L + 72)
    add     x2, sp, #(L + 40)
    bl      lantern_sha256_short
    ubfx    x9, x24, #3, #5                 /* source[(position % 256) // 8] */
    add     x10, sp, #(L + 40)
    ldrb    w9, [x10, x9]
    and     x10, x24, #7
    lsr     w9, w9, w10
    tst     w9, #1
    csel    x19, x21, x19, ne               /* index = flip if bit else index */
    add     x22, x22, #1
    b       1b
3:  str     x19, [x23]
    mov     x0, #LANTERN_OK
    LEAVE 80
8:  mov     x0, #LANTERN_INVALID_SHUFFLED_INDEX
    LEAVE 80
SPEC_END compute_shuffled_index

/*
 * x19 index count, x20 seed, x21 scratch, x22 out, x23 entries, x24 round, x25 pivot,
 * x26 buckets, x27 bucket hashes. Locals: L the message (seed, round, bucket), L+40 the pivot digest, L+72 the hash length.
 */
SPEC_FUNCTION compute_shuffled_permutation
    ENTER 80
    ldr     x19, [x0]
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x9, #(1 << 40)                  /* bucket numbers fit in four bytes */
    cmp     x19, x9
    b.hi    8f
    add     x26, x19, #255
    lsr     x26, x26, #8                    /* buckets */
    lsl     x9, x26, #5
    add     x9, x9, #8
    ldr     x10, [x21]
    cmp     x10, x9
    b.lo    9f
    lsl     x9, x19, #3
    add     x9, x9, #LIST_FIXED
    ldr     x10, [x22, #LIST_SIZE]
    cmp     x10, x9
    b.lo    9f
    mov     x9, #LIST_FIXED
    str     x9, [x22, #LIST_OFFSET]
    str     x19, [x22, #LIST_COUNT]
    cbz     x19, 7f                         /* the empty permutation */
    add     x23, x22, #LIST_FIXED
    mov     x9, #0                          /* indices = [0, 1, ..., index_count - 1] */
1:  str     x9, [x23, x9, lsl #3]
    add     x9, x9, #1
    cmp     x9, x19
    b.lo    1b
    add     x27, x21, #8
    add     x9, sp, #L                      /* the message starts with the seed */
    COPY32  x9, x20
    mov     x24, #0
2:  cmp     x24, #SHUFFLE_ROUND_COUNT
    b.hs    7f
    str     x24, [sp, #(L + 32)]            /* round_bytes */
    add     x0, sp, #L                      /* pivot = bytes_to_uint64(sha256(seed + round_bytes)[0:8]) % index_count */
    mov     x9, #33
    str     x9, [sp, #(L + 72)]
    add     x1, sp, #(L + 72)
    add     x2, sp, #(L + 40)
    bl      lantern_sha256_short
    ldr     x9, [sp, #(L + 40)]
    udiv    x10, x9, x19
    msub    x25, x10, x19, x9
    mov     x28, #0                         /* the source of each bucket of positions */
3:  cmp     x28, x26
    b.hs    4f
    lsl     x9, x28, #8
    orr     x9, x9, x24
    str     x9, [sp, #(L + 32)]
    add     x0, sp, #L
    mov     x9, #37
    str     x9, [sp, #(L + 72)]
    add     x1, sp, #(L + 72)
    add     x2, x27, x28, lsl #5
    bl      lantern_sha256_short
    add     x28, x28, #1
    b       3b
4:  mov     x9, #0                          /* for i in range(index_count) */
5:  ldr     x10, [x23, x9, lsl #3]          /* indices[i] */
    add     x11, x25, x19
    sub     x11, x11, x10                   /* flip = (pivot + index_count - indices[i]) % index_count */
    cmp     x11, x19
    b.lo    6f
    sub     x11, x11, x19
6:  cmp     x10, x11
    csel    x12, x10, x11, hi               /* position = max(indices[i], flip) */
    lsr     x13, x12, #3                    /* source[(position % 256) // 8] of its bucket */
    ldrb    w13, [x27, x13]
    and     x12, x12, #7
    lsr     w13, w13, w12
    tst     w13, #1
    csel    x10, x11, x10, ne               /* indices[i] = flip if bit else indices[i] */
    str     x10, [x23, x9, lsl #3]
    add     x9, x9, #1
    cmp     x9, x19
    b.lo    5b
    add     x24, x24, #1
    b       2b
7:  mov     x0, #LANTERN_OK
    LEAVE 80
8:  mov     x0, #LANTERN_INVALID_SHUFFLED_INDEX
    LEAVE 80
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 80
SPEC_END compute_shuffled_permutation

/* docs/reference/block-processing.md
 * x19 indices, x20 seed, x21 i, x22 end, x23 scratch, x24 out entries.
 * Locals: L len(indices), L+8 i, L+16 shuffled.
 */
SPEC_FUNCTION compute_committee
    ENTER 32
    mov     x19, x0
    mov     x20, x1
    mov     x23, x4
    ldr     x9, [x19, #LIST_COUNT]          /* n */
    str     x9, [sp, #L]
    ldr     x10, [x2]                       /* index */
    ldr     x11, [x3]                       /* count */
    cbz     x11, 8f
    add     x10, x10, #1
    cbz     x10, 6f
    umulh   x13, x9, x10
    cbnz    x13, 6f
    mul     x12, x9, x10
    udiv    x22, x12, x11                   /* stop = n * (index + 1) // count */
    sub     x12, x12, x9
    udiv    x21, x12, x11                   /* start = n * index // count */
    cmp     x21, x22
    b.eq    3f
    cmp     x9, x22
    b.lo    8f
3:
    sub     x12, x22, x21
    lsl     x13, x12, #3
    add     x13, x13, #LIST_FIXED
    ldr     x14, [x5, #LIST_SIZE]
    cmp     x14, x13
    b.lo    9f
    mov     x13, #LIST_FIXED
    str     x13, [x5, #LIST_OFFSET]
    str     x12, [x5, #LIST_COUNT]
    add     x24, x5, #LIST_FIXED
1:  cmp     x21, x22
    b.hs    2f
    str     x21, [sp, #(L + 8)]
    add     x0, sp, #(L + 8)                /* indices[compute_shuffled_index(i, len(indices), seed)] */
    add     x1, sp, #L
    mov     x2, x20
    mov     x3, x23
    add     x4, sp, #(L + 16)
    bl      lantern_compute_shuffled_index
    cbnz    x0, 7f
    ldr     x9, [sp, #(L + 16)]
    add     x10, x19, #LIST_FIXED
    ldr     x9, [x10, x9, lsl #3]
    str     x9, [x24]
    add     x24, x24, #8
    add     x21, x21, #1
    b       1b
2:  mov     x0, #LANTERN_OK
7:  LEAVE 32
6:  mov     x0, #LANTERN_INVALID_OVERFLOW
    b       7b
8:  mov     x0, #LANTERN_INVALID_SHUFFLED_INDEX
    b       7b
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    b       7b
SPEC_END compute_committee

/* Locals: sp+20 the message (domain type 4, epoch 8, mix 32), sp+64 the mix epoch, sp+72 out. */
SPEC_FUNCTION get_seed
    FRAME 64
    ldr     x9, [x1]
    mov     x10, #EPOCHS_PER_HISTORICAL_VECTOR
    adds    x10, x9, x10                    /* Check epoch + EPOCHS_PER_HISTORICAL_VECTOR first. */
    b.cs    8f
    sub     x10, x10, #(MIN_SEED_LOOKAHEAD + 1)
    str     x10, [sp, #64]
    str     x3, [sp, #72]
    ldr     w10, [x2]
    str     w10, [sp, #20]                  /* domain_type */
    str     x9, [sp, #24]                   /* uint_to_bytes(epoch) */
    add     x1, sp, #64
    add     x2, sp, #32
    bl      lantern_get_randao_mix
    add     x0, sp, #20
    mov     x1, #44
    str     x1, [sp, #64]
    add     x1, sp, #64
    ldr     x2, [sp, #72]
    bl      lantern_sha256_short
    UNFRAME 64
8:  mov     x0, #LANTERN_INVALID_OVERFLOW
    UNFRAME 64
SPEC_END get_seed

.set PI_PIVOTS, 8 * SHUFFLE_ROUND_COUNT + 8 * (SHUFFLE_ROUND_COUNT & 1)   /* a multiple of 16 */
.set PI_L, PI_PIVOTS + L
.if FORK <= FORK_FULU
/*
 * x19 state, x20 indices, x21 seed, x22 scratch, x23 out, x24 i, x25 total, x26 scratch size,
 * x27 candidate, x28 round. At sp: the pivot of each round (PI_PIVOTS bytes). Locals: PI_L
 * i % total, PI_L+8 the position, PI_L+16 the flip, PI_L+24 message (seed, i // 16, or i // 32
 * before electra), PI_L+64 digest, PI_L+96 the shuffle's message (seed, round, position // 256),
 * PI_L+136 its digest. compute_shuffled_index
 * inline: the pivots of the seed once, then for each candidate one digest a round; the random
 * bytes once for each 16 candidates (32 before electra). The same values as the spec's steps.
 */
SPEC_FUNCTION compute_proposer_index
    ENTER_OUT 176, PI_PIVOTS
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    ldr     x25, [x20, #LIST_COUNT]
    cbz     x25, 8f                         /* assert len(indices) > 0 */
    str     x25, [sp, #(PI_L + 8)]
    ldr     x26, [x22]
    add     x9, sp, #(PI_L + 24)
    COPY32  x9, x21
    add     x9, sp, #(PI_L + 96)               /* the pivots: bytes_to_uint64(sha256(seed + round_bytes)[0:8]) % total */
    COPY32  x9, x21
    mov     x28, #0
0:  add     x11, sp, #(PI_L + 96)
    strb    w28, [x11, #32]
    add     x0, sp, #(PI_L + 96)
    ADDRESS x1, .Lsha256_length_33
    add     x2, sp, #(PI_L + 136)
    bl      lantern_sha256_short
    ldr     x9, [sp, #(PI_L + 136)]
    udiv    x10, x9, x25
    msub    x9, x10, x25, x9
    str     x9, [sp, x28, lsl #3]
    add     x28, x28, #1
    cmp     x28, #SHUFFLE_ROUND_COUNT
    b.lo    0b
    mov     x24, #0
1:  udiv    x27, x24, x25                   /* compute_shuffled_index(i % total, total, seed) */
    msub    x27, x27, x25, x24
    mov     x28, #0
11: ldr     x9, [sp, x28, lsl #3]           /* flip = (pivot + total - index) % total */
    add     x9, x9, x25
    sub     x9, x9, x27
    cmp     x9, x25
    b.lo    12f
    sub     x9, x9, x25
12: str     x9, [sp, #(PI_L + 16)]
    cmp     x27, x9
    csel    x9, x27, x9, hi                 /* position = max(index, flip) */
    str     x9, [sp, #(PI_L + 8)]           /* the position, kept below */
    add     x11, sp, #(PI_L + 96)
    strb    w28, [x11, #32]
    lsr     x10, x9, #8
    stur    w10, [x11, #33]                 /* uint_to_bytes(uint32(position // 256)) */
    add     x0, sp, #(PI_L + 96)               /* source = sha256(seed + round_bytes + position_bytes) */
    ADDRESS x1, .Lsha256_length_37
    add     x2, sp, #(PI_L + 136)
    bl      lantern_sha256_short
    ldr     x9, [sp, #(PI_L + 8)]
    ubfx    x10, x9, #3, #5                 /* source[(position % 256) // 8] */
    add     x11, sp, #(PI_L + 136)
    ldrb    w10, [x11, x10]
    and     x11, x9, #7
    lsr     w10, w10, w11
    ldr     x12, [sp, #(PI_L + 16)]
    tst     w10, #1
    csel    x27, x12, x27, ne               /* index = flip if bit else index */
    add     x28, x28, #1
    cmp     x28, #SHUFFLE_ROUND_COUNT
    b.lo    11b
    add     x10, x20, #LIST_FIXED
    ldr     x27, [x10, x27, lsl #3]         /* candidate_index */
.if FORK >= FORK_ELECTRA
    tst     x24, #15                        /* random_bytes = sha256(seed + uint_to_bytes(i // 16)), new each 16 */
    b.ne    13f
    lsr     x9, x24, #4
    str     x9, [sp, #(PI_L + 56)]
    add     x0, sp, #(PI_L + 24)
    ADDRESS x1, .Lsha256_length_40
    add     x2, sp, #(PI_L + 64)
    bl      lantern_sha256_short
13: and     x9, x24, #15
    lsl     x9, x9, #1
    add     x10, sp, #(PI_L + 64)
    ldrh    w9, [x10, x9]                   /* random_value */
    PART    x10, x11, x19, BeaconState_validators
    add     x10, x10, x27, lsl #7
    ldr     x10, [x10, #Validator_effective_balance]
    mov     x11, #0xffff
    umulh   x12, x10, x11
    cbnz    x12, 6f
    mul     x10, x10, x11                   /* effective_balance * MAX_RANDOM_VALUE */
    MOVQ    x11, MAX_EFFECTIVE_BALANCE_ELECTRA
    mul     x11, x11, x9                    /* MAX_EFFECTIVE_BALANCE_ELECTRA * random_value fits */
    cmp     x10, x11
    b.hs    2f
.else
    tst     x24, #31                        /* sha256(seed + uint_to_bytes(i // 32)), new each 32 */
    b.ne    14f
    lsr     x9, x24, #5
    str     x9, [sp, #(PI_L + 56)]
    add     x0, sp, #(PI_L + 24)
    ADDRESS x1, .Lsha256_length_40
    add     x2, sp, #(PI_L + 64)
    bl      lantern_sha256_short
14: and     x9, x24, #31
    add     x10, sp, #(PI_L + 64)
    ldrb    w9, [x10, x9]                   /* random_byte */
    PART    x10, x11, x19, BeaconState_validators
    add     x10, x10, x27, lsl #7
    ldr     x10, [x10, #Validator_effective_balance]
    mov     x11, #0xff
    umulh   x12, x10, x11
    cbnz    x12, 6f
    mul     x10, x10, x11                   /* effective_balance * MAX_RANDOM_BYTE */
    MOVQ    x11, MAX_EFFECTIVE_BALANCE
    mul     x11, x11, x9                    /* MAX_EFFECTIVE_BALANCE * random_byte fits */
    cmp     x10, x11
    b.hs    2f
.endif
    add     x24, x24, #1
    b       1b
2:  str     x27, [x23]
    mov     x0, #LANTERN_OK
7:  LEAVE_OUT 176, PI_PIVOTS
6:  mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE_OUT 176, PI_PIVOTS
8:  mov     x0, #LANTERN_INVALID_NO_INDICES
    LEAVE_OUT 176, PI_PIVOTS
SPEC_END compute_proposer_index
.else
/*
 * x19 state, x20 indices, x21 seed, x22 out, x23 size, x24 i, x25 total, x26 selected, x27 the
 * candidate's place, x28 round. At sp: the pivot of each round (PI_PIVOTS bytes), when shuffled.
 * Locals: PI_L shuffle_indices, PI_L+8 the position, PI_L+16 the flip, PI_L+24 message (seed,
 * i // 16), PI_L+64 digest, PI_L+96 the shuffle's message (seed, round, position // 256), PI_L+136
 * its digest. compute_shuffled_index inline, as lantern_compute_proposer_index does before gloas:
 * the pivots of the seed once, then for each candidate one digest a round; the random bytes once
 * for each 16 candidates. The same values as the spec's steps.
 */
SPEC_FUNCTION compute_balance_weighted_selection
    ENTER_OUT 176, PI_PIVOTS
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x23, [x3]
    ldr     x9, [x4]
    str     x9, [sp, #PI_L]
    mov     x22, x6
    ldr     x25, [x20, #LIST_COUNT]
    cbz     x25, 8f                         /* assert total > 0 */
    add     x9, sp, #(PI_L + 24)
    COPY32  x9, x21
    ldr     x9, [sp, #PI_L]
    cbz     x9, 3f
    add     x9, sp, #(PI_L + 96)            /* the pivots: bytes_to_uint64(sha256(seed + round_bytes)[0:8]) % total */
    COPY32  x9, x21
    mov     x28, #0
0:  add     x11, sp, #(PI_L + 96)
    strb    w28, [x11, #32]
    add     x0, sp, #(PI_L + 96)
    ADDRESS x1, .Lsha256_length_33
    add     x2, sp, #(PI_L + 136)
    bl      lantern_sha256_short
    ldr     x9, [sp, #(PI_L + 136)]
    udiv    x10, x9, x25
    msub    x9, x10, x25, x9
    str     x9, [sp, x28, lsl #3]
    add     x28, x28, #1
    cmp     x28, #SHUFFLE_ROUND_COUNT
    b.lo    0b
3:  mov     x24, #0
    mov     x26, #0
1:  cmp     x26, x23                        /* while len(selected) < size */
    b.hs    2f
    udiv    x27, x24, x25                   /* next_index = i % total */
    msub    x27, x27, x25, x24
    ldr     x9, [sp, #PI_L]
    cbz     x9, 13f
    mov     x28, #0                         /* compute_shuffled_index(next_index, total, seed) */
11: ldr     x9, [sp, x28, lsl #3]           /* flip = (pivot + total - index) % total */
    add     x9, x9, x25
    sub     x9, x9, x27
    cmp     x9, x25
    b.lo    12f
    sub     x9, x9, x25
12: str     x9, [sp, #(PI_L + 16)]
    cmp     x27, x9
    csel    x9, x27, x9, hi                 /* position = max(index, flip) */
    str     x9, [sp, #(PI_L + 8)]
    add     x11, sp, #(PI_L + 96)
    strb    w28, [x11, #32]
    lsr     x10, x9, #8
    stur    w10, [x11, #33]                 /* uint_to_bytes(uint32(position // 256)) */
    add     x0, sp, #(PI_L + 96)            /* source = sha256(seed + round_bytes + position_bytes) */
    ADDRESS x1, .Lsha256_length_37
    add     x2, sp, #(PI_L + 136)
    bl      lantern_sha256_short
    ldr     x9, [sp, #(PI_L + 8)]
    ubfx    x10, x9, #3, #5                 /* source[(position % 256) // 8] */
    add     x11, sp, #(PI_L + 136)
    ldrb    w10, [x11, x10]
    and     x11, x9, #7
    lsr     w10, w10, w11
    ldr     x12, [sp, #(PI_L + 16)]
    tst     w10, #1
    csel    x27, x12, x27, ne               /* index = flip if bit else index */
    add     x28, x28, #1
    cmp     x28, #SHUFFLE_ROUND_COUNT
    b.lo    11b
13: tst     x24, #15                        /* random_bytes = sha256(seed + uint_to_bytes(i // 16)), new each 16 */
    b.ne    14f
    lsr     x9, x24, #4
    str     x9, [sp, #(PI_L + 56)]
    add     x0, sp, #(PI_L + 24)
    ADDRESS x1, .Lsha256_length_40
    add     x2, sp, #(PI_L + 64)
    bl      lantern_sha256_short
14: and     x9, x24, #15
    lsl     x9, x9, #1
    add     x10, sp, #(PI_L + 64)
    ldrh    w9, [x10, x9]                   /* random_value */
    add     x10, x20, #LIST_FIXED
    ldr     x12, [x10, x27, lsl #3]         /* indices[next_index] */
    PART    x10, x11, x19, BeaconState_validators
    add     x10, x10, x12, lsl #7
    ldr     x10, [x10, #Validator_effective_balance]
    mov     x11, #0xffff
    umulh   x13, x10, x11
    cbnz    x13, 6f
    mul     x10, x10, x11                   /* weight = effective_balance * MAX_RANDOM_VALUE */
    MOVQ    x11, MAX_EFFECTIVE_BALANCE_ELECTRA
    mul     x11, x11, x9                    /* threshold = MAX_EFFECTIVE_BALANCE_ELECTRA * random_value fits */
    cmp     x10, x11
    b.lo    15f
    str     x12, [x22, x26, lsl #3]         /* selected.append(indices[next_index]) */
    add     x26, x26, #1
15: add     x24, x24, #1
    b       1b
2:  mov     x0, #LANTERN_OK
    LEAVE_OUT 176, PI_PIVOTS
6:  mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE_OUT 176, PI_PIVOTS
8:  mov     x0, #LANTERN_INVALID_NO_INDICES
    LEAVE_OUT 176, PI_PIVOTS
SPEC_END compute_balance_weighted_selection
.endif

/* Every fork: fulu's spec function, and lantern_node_proposers before fulu (node.md). */
/*
 * x19 state, x20 seed, x21 indices, x22 scratch, x23 out, x24 slot index, x25 start slot,
 * x26 scratch size. Locals: L start slot, L+8 the message (seed, slot), L+48 the slot seed,
 * L+80 gloas's size and shuffle_indices.
 */
SPEC_FUNCTION compute_proposer_indices
    ENTER 96
    mov     x19, x0
    mov     x20, x2
    mov     x21, x3
    mov     x22, x4
    mov     x23, x5
    mov     x0, x1
    add     x1, sp, #L
    bl      lantern_compute_start_slot_at_epoch
    cbnz    x0, 7f
    ldr     x25, [sp, #L]
    ldr     x26, [x22]
    add     x9, sp, #(L + 8)
    COPY32  x9, x20
    mov     x24, #0
1:  cmp     x24, #SLOTS_PER_EPOCH
    b.hs    2f
    adds    x9, x25, x24                    /* uint_to_bytes(start_slot + index) */
    b.cs    6f
    str     x9, [sp, #(L + 40)]
    add     x0, sp, #(L + 8)
    ADDRESS x1, .Lsha256_length_40
    add     x2, sp, #(L + 48)
    bl      lantern_sha256_short
    str     x26, [x22]
    mov     x0, x19
    mov     x1, x21
    add     x2, sp, #(L + 48)
.if FORK >= FORK_GLOAS
    mov     x9, #1                          /* compute_balance_weighted_selection(state, indices, seed, 1, True)[0] */
    stp     x9, x9, [sp, #(L + 80)]
    add     x3, sp, #(L + 80)
    add     x4, sp, #(L + 88)
    mov     x5, x22
    add     x6, x23, x24, lsl #3
    bl      lantern_compute_balance_weighted_selection
.else
    mov     x3, x22
    add     x4, x23, x24, lsl #3
    bl      lantern_compute_proposer_index
.endif
    cbnz    x0, 7f
    add     x24, x24, #1
    b       1b
2:  mov     x0, #LANTERN_OK
7:  LEAVE 96
6:  mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE 96
SPEC_END compute_proposer_indices

/* Every fork: fulu's spec function, and lantern_node_proposers before fulu (node.md). */
/*
 * x19 state, x20 epoch, x21 scratch, x22 out, x23 validator count, x24 scratch size, x25 active list.
 * Locals: L domain type, L+8 seed.
 */
SPEC_FUNCTION get_beacon_proposer_indices
    ENTER 48
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    NEED_SCRATCH x21, x19, 2, 9f
    LDQ     x23, x19, BeaconState_validators + 8
    ldr     x24, [x21]
    SCRATCH_LIST x25, x21, x24, 0, x23
    mov     x0, x19
    mov     x1, x20
    mov     x2, x25
    bl      lantern_get_active_validator_indices
    cbnz    x0, 7f
.if FORK >= FORK_GLOAS
    ldr     x9, [x25, #LIST_COUNT]          /* if not state.validators[index].slashed */
    add     x10, x25, #LIST_FIXED
    mov     x11, x10
    PART    x12, x13, x19, BeaconState_validators
1:  cbz     x9, 2f
    ldr     x13, [x10], #8
    add     x14, x12, x13, lsl #7
    ldrb    w14, [x14, #Validator_slashed]
    cbnz    w14, 11f
    str     x13, [x11], #8
11: sub     x9, x9, #1
    b       1b
2:  add     x10, x25, #LIST_FIXED
    sub     x11, x11, x10
    lsr     x11, x11, #3
    str     x11, [x25, #LIST_COUNT]
.endif
    mov     w9, #DOMAIN_BEACON_PROPOSER
    str     w9, [sp, #L]
    mov     x0, x19
    mov     x1, x20
    add     x2, sp, #L
    add     x3, sp, #(L + 8)
    bl      lantern_get_seed
    cbnz    x0, 7f
    SCRATCH_GIVE x21, x24, 1, x23
    mov     x0, x19
    mov     x1, x20
    add     x2, sp, #(L + 8)
    mov     x3, x25
    mov     x4, x21
    mov     x5, x22
    bl      lantern_compute_proposer_indices
7:  LEAVE 48
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 48
SPEC_END get_beacon_proposer_indices

/* ---------------------------------------------------------------- Domains and signing roots */

/* Locals: sp+16 the SigningData value (object_root, domain), sp+80 domain, sp+88 scratch, sp+96 out. */
SPEC_FUNCTION compute_signing_root
    FRAME 96
    str     x2, [sp, #80]
    stp     x3, x4, [sp, #88]
    mov     x2, x3
    add     x3, sp, #(16 + SigningData_object_root)
    CALL_GLOBAL ssz_hash_tree_root          /* hash_tree_root(ssz_object) */
    cbnz    x0, 1f
    ldr     x9, [sp, #80]
    add     x10, sp, #(16 + SigningData_domain)
    COPY32  x10, x9
    ADDRESS x0, lantern_type_SigningData
    add     x1, sp, #16
    ldp     x2, x3, [sp, #88]
    CALL_GLOBAL ssz_hash_tree_root
1:  UNFRAME 96
SPEC_END compute_signing_root

/* Length arguments shared by the SHA-256 callers in this fork object. */
    RODATA
    .p2align 3
.Lsha256_length_8:
    .quad 8
.Lsha256_length_16:
    .quad 16
.Lsha256_length_32:
    .quad 32
.Lsha256_length_33:
    .quad 33
.Lsha256_length_37:
    .quad 37
.Lsha256_length_40:
    .quad 40
.Lsha256_length_48:
    .quad 48
.Lsha256_length_64:
    .quad 64
.Lsha256_length_96:
    .quad 96
