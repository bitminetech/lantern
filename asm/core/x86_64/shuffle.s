/*
 * Shuffling, seeds and proposer selection, x86-64. Requirements: docs/reference/helpers.md.
 */

/* Hash the bytes at the first argument using the length at the second argument. */
LOCAL_FUNCTION lantern_sha256_short
    FRAME 128
    mov     (%rsi), %rsi
    lea     24(%rsi), %rax                  # a ByteList: size, offset 24, count, then the bytes
    mov     %rax, 0(%rsp)
    movq    $24, 8(%rsp)
    mov     %rsi, 16(%rsp)
    mov     %rdx, %r8
    mov     %rsi, %rcx
    mov     %rdi, %rsi
    lea     24(%rsp), %rdi
    rep movsb
    mov     %rsp, %rdi
    mov     %r8, %rsi
    CALL_GLOBAL crypto_sr_sha256
    xor     %eax, %eax
    UNFRAME 128
END_FUNCTION lantern_sha256_short

/*
 * rbx index, rbp index count, r12 round, r13 flip, r14 out, r15 position.
 * Locals: L the message (seed, round, bucket), L+40 the digest, L+72 the hash length.
 */
SPEC_FUNCTION compute_shuffled_index
    ENTER 80
    mov     (%rdi), %rbx
    mov     (%rsi), %rbp
    mov     %r8, %r14
    cmp     %rbp, %rbx                      # assert index < index_count
    jae     8f
    lea     -1(%rbp), %rax
    shr     $40, %rax                       # the bucket number must fit in four bytes
    jnz     8f
    # Copy the seed with four fixed-width loads and stores.
    mov     0(%rdx), %rax
    mov     %rax, (L + 0)(%rsp)
    mov     8(%rdx), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     16(%rdx), %rax
    mov     %rax, (L + 16)(%rsp)
    mov     24(%rdx), %rax
    mov     %rax, (L + 24)(%rsp)
    xor     %r12d, %r12d
1:  cmp     $SHUFFLE_ROUND_COUNT, %r12
    jae     3f
    mov     %r12, (L + 32)(%rsp)           # round_bytes
    lea     L(%rsp), %rdi                   # pivot = bytes_to_uint64(sha256(seed + round_bytes)[0:8]) % index_count
    movq    $33, (L + 72)(%rsp)
    lea     (L + 72)(%rsp), %rsi
    lea     (L + 40)(%rsp), %rdx
    call    lantern_sha256_short
    mov     (L + 40)(%rsp), %rax
    xor     %edx, %edx
    div     %rbp
    lea     (%rdx,%rbp), %r13
    sub     %rbx, %r13                      # flip = (pivot + index_count - index) % index_count
    mov     %r13, %rax
    sub     %rbp, %rax
    cmp     %rbp, %r13
    cmovae  %rax, %r13
    mov     %r13, %r15                      # position = max(index, flip)
    cmp     %r13, %rbx
    cmova   %rbx, %r15
    mov     %r15, %rax
    and     $-256, %rax                     # round followed by the little-endian bucket
    or      %r12, %rax
    mov     %rax, (L + 32)(%rsp)
    lea     L(%rsp), %rdi                   # source = sha256(seed + round_bytes + position_bytes)
    movq    $37, (L + 72)(%rsp)
    lea     (L + 72)(%rsp), %rsi
    lea     (L + 40)(%rsp), %rdx
    call    lantern_sha256_short
    mov     %r15, %rax                      # source[(position % 256) // 8]
    shr     $3, %rax
    and     $31, %eax
    movzbl  (L + 40)(%rsp,%rax), %eax
    mov     %r15, %rcx
    and     $7, %ecx
    shr     %cl, %eax
    test    $1, %al
    cmovnz  %r13, %rbx                      # index = flip if bit else index
    inc     %r12
    jmp     1b
3:  mov     %rbx, (%r14)
    xor     %eax, %eax
    LEAVE 80
8:  mov     $LANTERN_INVALID_SHUFFLED_INDEX, %eax
    LEAVE 80
SPEC_END compute_shuffled_index

/*
 * rbx index count, rbp seed, r12 bucket hashes, r13 entries, r14 round, r15 pivot,
 * S7 buckets, S8 bucket. Locals: L the message (seed, round, bucket), L+40 the pivot digest, L+72 the hash length.
 */
SPEC_FUNCTION compute_shuffled_permutation
    ENTER 80
    mov     (%rdi), %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     $1, %eax
    shl     $40, %rax                       # bucket numbers fit in four bytes
    cmp     %rax, %rbx
    ja      8f
    lea     255(%rbx), %rax
    shr     $8, %rax
    mov     %rax, S7(%rsp)                  # buckets
    shl     $5, %rax
    add     $8, %rax
    cmp     %rax, (%r12)
    jb      9f
    lea     LIST_FIXED(,%rbx,8), %rax
    cmp     %rax, LIST_SIZE(%r13)
    jb      9f
    movq    $LIST_FIXED, LIST_OFFSET(%r13)
    mov     %rbx, LIST_COUNT(%r13)
    test    %rbx, %rbx
    jz      7f                              # the empty permutation
    add     $LIST_FIXED, %r13
    xor     %eax, %eax                      # indices = [0, 1, ..., index_count - 1]
1:  mov     %rax, (%r13,%rax,8)
    inc     %rax
    cmp     %rbx, %rax
    jb      1b
    add     $8, %r12
    mov     0(%rbp), %rax
    mov     %rax, (L + 0)(%rsp)
    mov     8(%rbp), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     16(%rbp), %rax
    mov     %rax, (L + 16)(%rsp)
    mov     24(%rbp), %rax
    mov     %rax, (L + 24)(%rsp)
    xor     %r14d, %r14d
2:  cmp     $SHUFFLE_ROUND_COUNT, %r14
    jae     7f
    mov     %r14, (L + 32)(%rsp)           # round_bytes
    lea     L(%rsp), %rdi                   # pivot = bytes_to_uint64(sha256(seed + round_bytes)[0:8]) % index_count
    movq    $33, (L + 72)(%rsp)
    lea     (L + 72)(%rsp), %rsi
    lea     (L + 40)(%rsp), %rdx
    call    lantern_sha256_short
    mov     (L + 40)(%rsp), %rax
    xor     %edx, %edx
    div     %rbx
    mov     %rdx, %r15
    movq    $0, S8(%rsp)                    # the source of each bucket of positions
3:  mov     S8(%rsp), %rax
    cmp     S7(%rsp), %rax
    jae     4f
    mov     %rax, %rcx
    shl     $8, %rcx
    or      %r14, %rcx
    mov     %rcx, (L + 32)(%rsp)
    lea     L(%rsp), %rdi
    movq    $37, (L + 72)(%rsp)
    lea     (L + 72)(%rsp), %rsi
    shl     $5, %rax
    lea     (%r12,%rax), %rdx
    call    lantern_sha256_short
    incq    S8(%rsp)
    jmp     3b
4:  xor     %r8d, %r8d                      # for i in range(index_count)
5:  mov     (%r13,%r8,8), %rsi              # indices[i]
    lea     (%r15,%rbx), %rdi
    sub     %rsi, %rdi                      # flip = (pivot + index_count - indices[i]) % index_count
    mov     %rdi, %rax
    sub     %rbx, %rax
    cmp     %rbx, %rdi
    cmovae  %rax, %rdi
    mov     %rdi, %rax                      # position = max(indices[i], flip)
    cmp     %rdi, %rsi
    cmova   %rsi, %rax
    mov     %rax, %rcx                      # source[(position % 256) // 8] of its bucket
    shr     $3, %rax
    movzbl  (%r12,%rax), %eax
    and     $7, %ecx
    shr     %cl, %eax
    test    $1, %al
    cmovnz  %rdi, %rsi                      # indices[i] = flip if bit else indices[i]
    mov     %rsi, (%r13,%r8,8)
    inc     %r8
    cmp     %rbx, %r8
    jb      5b
    inc     %r14
    jmp     2b
7:  xor     %eax, %eax
    LEAVE 80
8:  mov     $LANTERN_INVALID_SHUFFLED_INDEX, %eax
    LEAVE 80
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 80
SPEC_END compute_shuffled_permutation

/* docs/reference/block-processing.md
 * rbx indices, rbp seed, r12 i, r13 end, r14 scratch, r15 out entries.
 * Locals: L len(indices), L+8 i, L+16 shuffled.
 */
SPEC_FUNCTION compute_committee
    ENTER 32
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %r8, %r14
    mov     LIST_COUNT(%rbx), %rax          # n
    mov     %rax, L(%rsp)
    mov     (%rdx), %rsi                    # index
    mov     (%rcx), %rcx                    # count
    test    %rcx, %rcx
    jz      8f
    mov     %rax, %r8
    add     $1, %rsi
    jz      6f
    mul     %rsi
    test    %rdx, %rdx
    jnz     6f
    mov     %rax, %rsi
    div     %rcx
    mov     %rax, %r13                      # stop = n * (index + 1) // count
    mov     %rsi, %rax
    sub     %r8, %rax
    xor     %edx, %edx
    div     %rcx
    mov     %rax, %r12                      # start = n * index // count
    cmp     %r13, %r12
    je      3f
    cmp     %r13, %r8
    jb      8f
3:
    mov     %r13, %rax
    sub     %r12, %rax
    lea     LIST_FIXED(,%rax,8), %rdx
    cmp     %rdx, LIST_SIZE(%r9)
    jb      9f
    movq    $LIST_FIXED, LIST_OFFSET(%r9)
    mov     %rax, LIST_COUNT(%r9)
    lea     LIST_FIXED(%r9), %r15
1:  cmp     %r13, %r12
    jae     2f
    mov     %r12, (L + 8)(%rsp)
    lea     (L + 8)(%rsp), %rdi             # indices[compute_shuffled_index(i, len(indices), seed)]
    lea     L(%rsp), %rsi
    mov     %rbp, %rdx
    mov     %r14, %rcx
    lea     (L + 16)(%rsp), %r8
    call    lantern_compute_shuffled_index
    test    %rax, %rax
    jnz     7f
    mov     (L + 16)(%rsp), %rax
    mov     LIST_FIXED(%rbx,%rax,8), %rax
    mov     %rax, (%r15)
    add     $8, %r15
    inc     %r12
    jmp     1b
2:  xor     %eax, %eax
7:  LEAVE 32
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    jmp     7b
8:  mov     $LANTERN_INVALID_SHUFFLED_INDEX, %eax
    jmp     7b
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    jmp     7b
SPEC_END compute_committee

/* Locals: rsp+4 the message (domain type 4, epoch 8, mix 32), rsp+48 the mix epoch, rsp+56 out. */
SPEC_FUNCTION get_seed
    FRAME 64
    mov     (%rsi), %rax
    MOVQ    %r8, EPOCHS_PER_HISTORICAL_VECTOR
    add     %rax, %r8                       # Check epoch + EPOCHS_PER_HISTORICAL_VECTOR first.
    jc      8f
    sub     $(MIN_SEED_LOOKAHEAD + 1), %r8
    mov     %r8, 48(%rsp)
    mov     %rcx, 56(%rsp)
    mov     (%rdx), %r9d
    mov     %r9d, 4(%rsp)                   # domain_type
    mov     %rax, 8(%rsp)                   # uint_to_bytes(epoch)
    lea     48(%rsp), %rsi
    lea     16(%rsp), %rdx
    call    lantern_get_randao_mix
    lea     4(%rsp), %rdi
    movq    $44, 48(%rsp)
    lea     48(%rsp), %rsi
    mov     56(%rsp), %rdx
    call    lantern_sha256_short
    UNFRAME 64
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    UNFRAME 64
SPEC_END get_seed

.if FORK <= FORK_FULU
/*
 * rbx state, rbp indices, r12 seed, r13 scratch, r14 out, r15 i, S7 the index, S8 scratch size,
 * S9 candidate, S10 the round. Locals: L the position, L+8 total, L+16 the flip, L+24 message
 * (seed, i // 16), L+64 digest, L+96 the shuffle's message (seed, round, position // 256), L+136
 * its digest, L+168 the pivot of each round. compute_shuffled_index inline: the pivots of the
 * seed once, then for each candidate one digest a round; the random bytes once for each 16
 * candidates (32 before electra). The same values as the spec's steps.
 */
SPEC_FUNCTION compute_proposer_index
    ENTER 896
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     LIST_COUNT(%rbp), %rax
    test    %rax, %rax                      # assert len(indices) > 0
    jz      8f
    mov     %rax, (L + 8)(%rsp)
    mov     (%r13), %rax
    mov     %rax, S8(%rsp)
    lea     (L + 24)(%rsp), %rax
    COPY32  %rax, %r12
    lea     (L + 96)(%rsp), %rax            # the pivots: bytes_to_uint64(sha256(seed + round_bytes)[0:8]) % total
    COPY32  %rax, %r12
    movq    $0, S10(%rsp)
0:  mov     S10(%rsp), %rax
    mov     %al, (L + 128)(%rsp)
    lea     (L + 96)(%rsp), %rdi
    ADDRESS %rsi, .Lsha256_length_33
    lea     (L + 136)(%rsp), %rdx
    call    lantern_sha256_short
    mov     (L + 136)(%rsp), %rax
    xor     %edx, %edx
    divq    (L + 8)(%rsp)
    mov     S10(%rsp), %rcx
    mov     %rdx, (L + 168)(%rsp,%rcx,8)
    inc     %rcx
    mov     %rcx, S10(%rsp)
    cmp     $SHUFFLE_ROUND_COUNT, %rcx
    jb      0b
    xor     %r15d, %r15d
1:  mov     %r15, %rax                      # compute_shuffled_index(i % total, total, seed)
    xor     %edx, %edx
    divq    (L + 8)(%rsp)
    mov     %rdx, S7(%rsp)
    movq    $0, S10(%rsp)
11: mov     S10(%rsp), %rcx
    mov     (L + 168)(%rsp,%rcx,8), %rax    # flip = (pivot + total - index) % total
    add     (L + 8)(%rsp), %rax
    sub     S7(%rsp), %rax
    cmp     (L + 8)(%rsp), %rax
    jb      12f
    sub     (L + 8)(%rsp), %rax
12: mov     %rax, (L + 16)(%rsp)
    mov     S7(%rsp), %rdx                  # position = max(index, flip)
    cmp     %rax, %rdx
    cmova   %rdx, %rax
    mov     %rax, L(%rsp)
    mov     %cl, (L + 128)(%rsp)
    mov     %rax, %rdx
    shr     $8, %rdx
    mov     %edx, (L + 129)(%rsp)           # uint_to_bytes(uint32(position // 256))
    lea     (L + 96)(%rsp), %rdi            # source = sha256(seed + round_bytes + position_bytes)
    ADDRESS %rsi, .Lsha256_length_37
    lea     (L + 136)(%rsp), %rdx
    call    lantern_sha256_short
    mov     L(%rsp), %rax
    mov     %rax, %rcx                      # source[(position % 256) // 8]
    shr     $3, %rcx
    and     $31, %ecx
    movzbl  (L + 136)(%rsp,%rcx), %edx
    mov     %eax, %ecx
    and     $7, %ecx
    shr     %cl, %edx
    test    $1, %dl
    jz      13f
    mov     (L + 16)(%rsp), %rax            # index = flip if bit else index
    mov     %rax, S7(%rsp)
13: mov     S10(%rsp), %rcx
    inc     %rcx
    mov     %rcx, S10(%rsp)
    cmp     $SHUFFLE_ROUND_COUNT, %rcx
    jb      11b
    mov     S7(%rsp), %rax
    mov     LIST_FIXED(%rbp,%rax,8), %rax   # candidate_index
    mov     %rax, S9(%rsp)
.if FORK >= FORK_ELECTRA
    test    $15, %r15                       # random_bytes = sha256(seed + uint_to_bytes(i // 16)), new each 16
    jnz     14f
    mov     %r15, %rax
    shr     $4, %rax
    mov     %rax, (L + 56)(%rsp)
    lea     (L + 24)(%rsp), %rdi
    ADDRESS %rsi, .Lsha256_length_40
    lea     (L + 64)(%rsp), %rdx
    call    lantern_sha256_short
14: mov     %r15, %rax
    and     $15, %eax
    movzwl  (L + 64)(%rsp,%rax,2), %ecx     # random_value
    mov     S9(%rsp), %rax
    mov     BeaconState_validators(%rbx), %rdx
    add     %rbx, %rdx
    shl     $7, %rax
    mov     Validator_effective_balance(%rdx,%rax), %rax
    mov     $0xffff, %edx
    mul     %rdx                            # effective_balance * MAX_RANDOM_VALUE
    test    %rdx, %rdx
    jnz     6f
    MOVQ    %rdx, MAX_EFFECTIVE_BALANCE_ELECTRA
    imul    %rcx, %rdx                      # MAX_EFFECTIVE_BALANCE_ELECTRA * random_value fits
.else
    test    $31, %r15                       # sha256(seed + uint_to_bytes(i // 32)), new each 32
    jnz     15f
    mov     %r15, %rax
    shr     $5, %rax
    mov     %rax, (L + 56)(%rsp)
    lea     (L + 24)(%rsp), %rdi
    ADDRESS %rsi, .Lsha256_length_40
    lea     (L + 64)(%rsp), %rdx
    call    lantern_sha256_short
15: mov     %r15, %rax
    and     $31, %eax
    movzbl  (L + 64)(%rsp,%rax), %ecx       # random_byte
    mov     S9(%rsp), %rax
    mov     BeaconState_validators(%rbx), %rdx
    add     %rbx, %rdx
    shl     $7, %rax
    mov     Validator_effective_balance(%rdx,%rax), %rax
    mov     $0xff, %edx
    mul     %rdx                            # effective_balance * MAX_RANDOM_BYTE
    test    %rdx, %rdx
    jnz     6f
    MOVQ    %rdx, MAX_EFFECTIVE_BALANCE
    imul    %rcx, %rdx                      # MAX_EFFECTIVE_BALANCE * random_byte fits
.endif
    cmp     %rdx, %rax
    jae     2f
    inc     %r15
    jmp     1b
2:  mov     S9(%rsp), %rax
    mov     %rax, (%r14)
    xor     %eax, %eax
7:  LEAVE 896
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 896
8:  mov     $LANTERN_INVALID_NO_INDICES, %eax
    LEAVE 896
SPEC_END compute_proposer_index
.else
/*
 * (state, indices, seed, size, shuffle_indices, scratch, out): out the seventh argument.
 * rbx state, rbp indices, r12 seed, r13 out, r14 size, r15 i, S7 the candidate's place, S8
 * selected, S9 total, S10 the round. Locals: L shuffle_indices, L+8 the position, L+16 the flip,
 * L+24 message (seed, i // 16), L+64 digest, L+96 the shuffle's message (seed, round, position //
 * 256), L+136 its digest, L+168 the pivot of each round, when shuffled. compute_shuffled_index
 * inline, as lantern_compute_proposer_index does before gloas: the pivots of the seed once, then
 * for each candidate one digest a round; the random bytes once for each 16 candidates. The same
 * values as the spec's steps.
 */
SPEC_FUNCTION compute_balance_weighted_selection
    ENTER 896
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     (%rcx), %r14
    mov     (%r8), %rax
    mov     %rax, L(%rsp)
    mov     (896 + 96)(%rsp), %r13          # out: the seventh argument
    mov     LIST_COUNT(%rbp), %rax
    test    %rax, %rax                      # assert total > 0
    jz      8f
    mov     %rax, S9(%rsp)
    lea     (L + 24)(%rsp), %rax
    COPY32  %rax, %r12
    cmpq    $0, L(%rsp)
    je      3f
    lea     (L + 96)(%rsp), %rax            # the pivots: bytes_to_uint64(sha256(seed + round_bytes)[0:8]) % total
    COPY32  %rax, %r12
    movq    $0, S10(%rsp)
0:  mov     S10(%rsp), %rax
    mov     %al, (L + 128)(%rsp)
    lea     (L + 96)(%rsp), %rdi
    ADDRESS %rsi, .Lsha256_length_33
    lea     (L + 136)(%rsp), %rdx
    call    lantern_sha256_short
    mov     (L + 136)(%rsp), %rax
    xor     %edx, %edx
    divq    S9(%rsp)
    mov     S10(%rsp), %rcx
    mov     %rdx, (L + 168)(%rsp,%rcx,8)
    inc     %rcx
    mov     %rcx, S10(%rsp)
    cmp     $SHUFFLE_ROUND_COUNT, %rcx
    jb      0b
3:  xor     %r15d, %r15d
    movq    $0, S8(%rsp)
1:  cmp     %r14, S8(%rsp)                  # while len(selected) < size
    jae     2f
    mov     %r15, %rax                      # next_index = i % total
    xor     %edx, %edx
    divq    S9(%rsp)
    mov     %rdx, S7(%rsp)
    cmpq    $0, L(%rsp)
    je      13f
    movq    $0, S10(%rsp)                   # compute_shuffled_index(next_index, total, seed)
11: mov     S10(%rsp), %rcx
    mov     (L + 168)(%rsp,%rcx,8), %rax    # flip = (pivot + total - index) % total
    add     S9(%rsp), %rax
    sub     S7(%rsp), %rax
    cmp     S9(%rsp), %rax
    jb      12f
    sub     S9(%rsp), %rax
12: mov     %rax, (L + 16)(%rsp)
    mov     S7(%rsp), %rdx                  # position = max(index, flip)
    cmp     %rax, %rdx
    cmova   %rdx, %rax
    mov     %rax, (L + 8)(%rsp)
    mov     %cl, (L + 128)(%rsp)
    mov     %rax, %rdx
    shr     $8, %rdx
    mov     %edx, (L + 129)(%rsp)           # uint_to_bytes(uint32(position // 256))
    lea     (L + 96)(%rsp), %rdi            # source = sha256(seed + round_bytes + position_bytes)
    ADDRESS %rsi, .Lsha256_length_37
    lea     (L + 136)(%rsp), %rdx
    call    lantern_sha256_short
    mov     (L + 8)(%rsp), %rax
    mov     %rax, %rcx                      # source[(position % 256) // 8]
    shr     $3, %rcx
    and     $31, %ecx
    movzbl  (L + 136)(%rsp,%rcx), %edx
    mov     %eax, %ecx
    and     $7, %ecx
    shr     %cl, %edx
    test    $1, %dl
    jz      10f
    mov     (L + 16)(%rsp), %rax            # index = flip if bit else index
    mov     %rax, S7(%rsp)
10: mov     S10(%rsp), %rcx
    inc     %rcx
    mov     %rcx, S10(%rsp)
    cmp     $SHUFFLE_ROUND_COUNT, %rcx
    jb      11b
13: test    $15, %r15                       # random_bytes = sha256(seed + uint_to_bytes(i // 16)), new each 16
    jnz     14f
    mov     %r15, %rax
    shr     $4, %rax
    mov     %rax, (L + 56)(%rsp)
    lea     (L + 24)(%rsp), %rdi
    ADDRESS %rsi, .Lsha256_length_40
    lea     (L + 64)(%rsp), %rdx
    call    lantern_sha256_short
14: mov     %r15, %rax
    and     $15, %eax
    movzwl  (L + 64)(%rsp,%rax,2), %ecx     # random_value
    mov     S7(%rsp), %rax
    mov     LIST_FIXED(%rbp,%rax,8), %r8    # indices[next_index]
    mov     BeaconState_validators(%rbx), %rdx
    add     %rbx, %rdx
    mov     %r8, %rax
    shl     $7, %rax
    mov     Validator_effective_balance(%rdx,%rax), %rax
    mov     $0xffff, %edx
    mul     %rdx                            # weight = effective_balance * MAX_RANDOM_VALUE
    test    %rdx, %rdx
    jnz     6f
    MOVQ    %rdx, MAX_EFFECTIVE_BALANCE_ELECTRA
    imul    %rcx, %rdx                      # threshold = MAX_EFFECTIVE_BALANCE_ELECTRA * random_value fits
    cmp     %rdx, %rax
    jb      15f
    mov     S8(%rsp), %rcx
    mov     %r8, (%r13,%rcx,8)              # selected.append(indices[next_index])
    inc     %rcx
    mov     %rcx, S8(%rsp)
15: inc     %r15
    jmp     1b
2:  xor     %eax, %eax
    LEAVE 896
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 896
8:  mov     $LANTERN_INVALID_NO_INDICES, %eax
    LEAVE 896
SPEC_END compute_balance_weighted_selection
.endif

/* Every fork: fulu's spec function, and lantern_node_proposers before fulu (node.md). */
/*
 * rbx state, rbp seed, r12 indices, r13 scratch, r14 out, r15 slot index, S7 the seventh argument
 * of gloas's call, S8 scratch size. Locals: L start slot, L+8 the message (seed, slot), L+48 the
 * slot seed, L+80 gloas's size and shuffle_indices.
 */
SPEC_FUNCTION compute_proposer_indices
    ENTER 96
    mov     %rdi, %rbx
    mov     %rdx, %rbp
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     %r9, %r14
    mov     %rsi, %rdi
    lea     L(%rsp), %rsi
    call    lantern_compute_start_slot_at_epoch
    test    %rax, %rax
    jnz     7f
    mov     (%r13), %rax
    mov     %rax, S8(%rsp)
    lea     (L + 8)(%rsp), %rax
    COPY32  %rax, %rbp
    xor     %r15d, %r15d
1:  cmp     $SLOTS_PER_EPOCH, %r15
    jae     2f
    mov     L(%rsp), %rax                   # uint_to_bytes(start_slot + index)
    add     %r15, %rax
    jc      6f
    mov     %rax, (L + 40)(%rsp)
    lea     (L + 8)(%rsp), %rdi
    ADDRESS %rsi, .Lsha256_length_40
    lea     (L + 48)(%rsp), %rdx
    call    lantern_sha256_short
    mov     S8(%rsp), %rax
    mov     %rax, (%r13)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    lea     (L + 48)(%rsp), %rdx
.if FORK >= FORK_GLOAS
    movq    $1, (L + 80)(%rsp)              # compute_balance_weighted_selection(state, indices, seed, 1, True)[0]
    movq    $1, (L + 88)(%rsp)
    lea     (L + 80)(%rsp), %rcx
    lea     (L + 88)(%rsp), %r8
    mov     %r13, %r9
    lea     (%r14,%r15,8), %rax
    mov     %rax, S7(%rsp)                  # out: the seventh argument, at the stack pointer
    call    lantern_compute_balance_weighted_selection
.else
    mov     %r13, %rcx
    lea     (%r14,%r15,8), %r8
    call    lantern_compute_proposer_index
.endif
    test    %rax, %rax
    jnz     7f
    inc     %r15
    jmp     1b
2:  xor     %eax, %eax
7:  LEAVE 96
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 96
SPEC_END compute_proposer_indices

/* Every fork: fulu's spec function, and lantern_node_proposers before fulu (node.md). */
/*
 * rbx state, rbp epoch, r12 scratch, r13 out, r14 validator count, r15 scratch size, S7 active list.
 * Locals: L domain type, L+8 seed.
 */
SPEC_FUNCTION get_beacon_proposer_indices
    ENTER 48
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    NEED_SCRATCH %r12, %rbx, 2, 9f
    mov     (BeaconState_validators + 8)(%rbx), %r14
    mov     (%r12), %r15
    SCRATCH_LIST %rax, %r12, %r15, 0, %r14
    mov     %rax, S7(%rsp)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %rax, %rdx
    call    lantern_get_active_validator_indices
    test    %rax, %rax
    jnz     7f
.if FORK >= FORK_GLOAS
    mov     S7(%rsp), %rax                  # if not state.validators[index].slashed
    mov     LIST_COUNT(%rax), %rcx
    lea     LIST_FIXED(%rax), %rsi
    mov     %rsi, %rdi
    mov     BeaconState_validators(%rbx), %rdx
    add     %rbx, %rdx
31: test    %rcx, %rcx
    jz      33f
    mov     (%rsi), %r8
    add     $8, %rsi
    mov     %r8, %r9
    shl     $7, %r9
    cmpb    $0, Validator_slashed(%rdx,%r9)
    jne     32f
    mov     %r8, (%rdi)
    add     $8, %rdi
32: dec     %rcx
    jmp     31b
33: lea     LIST_FIXED(%rax), %rsi
    sub     %rsi, %rdi
    shr     $3, %rdi
    mov     %rdi, LIST_COUNT(%rax)
.endif
    movl    $DOMAIN_BEACON_PROPOSER, L(%rsp)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    lea     L(%rsp), %rdx
    lea     (L + 8)(%rsp), %rcx
    call    lantern_get_seed
    test    %rax, %rax
    jnz     7f
    SCRATCH_GIVE %r12, %r15, 1, %r14
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     S7(%rsp), %rcx
    mov     %r12, %r8
    mov     %r13, %r9
    call    lantern_compute_proposer_indices
7:  LEAVE 48
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 48
SPEC_END get_beacon_proposer_indices

/* ---------------------------------------------------------------- Domains and signing roots */

/* Locals: rsp+0 the SigningData value (object_root, domain), rsp+64 domain, rsp+72 scratch, rsp+80 out. */
SPEC_FUNCTION compute_signing_root
    FRAME 96
    mov     %rdx, 64(%rsp)
    mov     %rcx, 72(%rsp)
    mov     %r8, 80(%rsp)
    mov     %rcx, %rdx
    lea     SigningData_object_root(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root          # hash_tree_root(ssz_object)
    test    %rax, %rax
    jnz     1f
    mov     64(%rsp), %rax
    lea     SigningData_domain(%rsp), %rcx
    COPY32  %rcx, %rax
    ADDRESS %rdi, lantern_type_SigningData
    mov     %rsp, %rsi
    mov     72(%rsp), %rdx
    mov     80(%rsp), %rcx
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
