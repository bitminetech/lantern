/*
 * Committees and attestations, x86-64. Requirements: docs/reference/block-processing.md.
 */

.set CIDX_BYTES, LIST_FIXED + 8 * MAX_COMMITTEES_PER_SLOT     /* an IndexList of committee indices */
.set FLAGS_BYTES, LIST_FIXED + 8 * 3                            /* an IndexList of participation flags */
.set ATTEST_EXTRA, 2 * CIDX_BYTES + IndexedAttestation__fixed + 8

/* ---------------------------------------------------------------- Sorting */

/* Sift the entry at root down the heap of entries below end, at rdi. Uses rax, rcx, rdx, r8. */
.macro SIFT root, end
97: lea     1(\root,\root), %rax            # child = 2 * root + 1
    cmp     \end, %rax
    jae     98f
    mov     (%rdi,%rax,8), %rcx
    lea     1(%rax), %rdx
    cmp     \end, %rdx
    jae     96f
    mov     (%rdi,%rdx,8), %r8
    cmp     %rcx, %r8                       # the larger child
    jbe     96f
    mov     %rdx, %rax
    mov     %r8, %rcx
96: mov     (%rdi,\root,8), %r8
    cmp     %rcx, %r8
    jae     98f
    mov     %rcx, (%rdi,\root,8)
    mov     %r8, (%rdi,%rax,8)
    mov     %rax, \root
    jmp     97b
98:
.endm

/* In-place heapsort of u64 entries. The second pointer names the count.
 * Build from the last internal node, then extract maxima into the tail. */
LOCAL_FUNCTION lantern_sort_u64
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    mov     %rsi, %r9
    shr     $1, %r9
1:  test    %r9, %r9
    jz      2f
    sub     $1, %r9
    mov     %r9, %r10
    jmp     3f
2:  cmp     $2, %rsi
    jb      9f
    sub     $1, %rsi
    mov     (%rdi), %rax
    mov     (%rdi,%rsi,8), %rcx
    mov     %rcx, (%rdi)
    mov     %rax, (%rdi,%rsi,8)
    xor     %r10d, %r10d
3:  SIFT    %r10, %rsi
    jmp     1b
9:  xor     %eax, %eax
    ret
END_FUNCTION lantern_sort_u64

/* ---------------------------------------------------------------- Committees */

.if FORK >= FORK_ELECTRA
SPEC_LEAF get_committee_indices
    movq    $LIST_FIXED, LIST_OFFSET(%rsi)
    lea     LIST_FIXED(%rsi), %rdx
    xor     %ecx, %ecx                      # bit
1:  cmp     $MAX_COMMITTEES_PER_SLOT, %rcx
    jae     2f
    bt      %rcx, (%rdi)
    jnc     3f
    mov     %rcx, (%rdx)
    add     $8, %rdx
3:  inc     %rcx
    jmp     1b
2:  lea     LIST_FIXED(%rsi), %rax
    sub     %rax, %rdx
    shr     $3, %rdx
    mov     %rdx, LIST_COUNT(%rsi)
    RETURN_OK
SPEC_END get_committee_indices
.endif

/* Complete the seeded committee key with decision and genesis roots.
 * Compare the epoch with the current slot before scaling it. Compare the
 * age with the circular history length without adding to a slot. */
LOCAL_FUNCTION lantern_committee_key
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     BeaconState_slot(%rdi), %rcx
    cmp     $5, %rax
    jb      1f
    sub     $4, %rax
    mov     %rcx, %rsi
    shr     $LOG2_SLOTS_PER_EPOCH, %rsi
    cmp     %rax, %rsi
    jb      3f
    shl     $LOG2_SLOTS_PER_EPOCH, %rax
    sub     $1, %rax
    jmp     2f
1:  xor     %eax, %eax
2:  cmp     %rax, %rcx
    jbe     3f
    sub     %rax, %rcx
    mov     $SLOTS_PER_HISTORICAL_ROOT, %esi
    cmp     %rcx, %rsi
    jb      3f
    sub     $1, %rsi
    and     %rsi, %rax
    shl     $5, %rax
    add     %rdi, %rax
    mov     BeaconState_block_roots(%rax), %r8
    mov     (BeaconState_block_roots + 8)(%rax), %r9
    mov     (BeaconState_block_roots + 16)(%rax), %r10
    mov     (BeaconState_block_roots + 24)(%rax), %r11
    jmp     4f
3:  xor     %r8d, %r8d
    xor     %r9d, %r9d
    xor     %r10d, %r10d
    xor     %r11d, %r11d
4:  mov     BeaconState_genesis_validators_root(%rdi), %rax
    mov     (BeaconState_genesis_validators_root + 8)(%rdi), %rcx
    mov     (BeaconState_genesis_validators_root + 16)(%rdi), %rsi
    mov     (BeaconState_genesis_validators_root + 24)(%rdi), %rdi
    mov     %r8, 32(%rdx)
    mov     %r9, 40(%rdx)
    mov     %r10, 48(%rdx)
    mov     %r11, 56(%rdx)
    mov     %rax, 64(%rdx)
    mov     %rcx, 72(%rdx)
    mov     %rsi, 80(%rdx)
    mov     %rdi, 88(%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_committee_key

/* Return the first row index matching valid, epoch and all three roots.
 * The count at offset 16 is query metadata, not part of the key. */
LOCAL_FUNCTION lantern_committee_find
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
1:  cmp     16(%rsi), %rax
    jae     2f
    mov     (%rdi), %rcx
    xor     (%rsi), %rcx
    mov     8(%rdi), %r8
    xor     8(%rsi), %r8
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
    mov     48(%rdi), %r8
    xor     48(%rsi), %r8
    or      %r8, %rcx
    mov     56(%rdi), %r8
    xor     56(%rsi), %r8
    or      %r8, %rcx
    mov     64(%rdi), %r8
    xor     64(%rsi), %r8
    or      %r8, %rcx
    mov     72(%rdi), %r8
    xor     72(%rsi), %r8
    or      %r8, %rcx
    mov     80(%rdi), %r8
    xor     80(%rsi), %r8
    or      %r8, %rcx
    mov     88(%rdi), %r8
    xor     88(%rsi), %r8
    or      %r8, %rcx
    mov     96(%rdi), %r8
    xor     96(%rsi), %r8
    or      %r8, %rcx
    mov     104(%rdi), %r8
    xor     104(%rsi), %r8
    or      %r8, %rcx
    mov     112(%rdi), %r8
    xor     112(%rsi), %r8
    or      %r8, %rcx
    je      3f
    add     120(%rsi), %rdi
    add     $(1), %rax
    jmp     1b
2:  mov     $-1, %rax
3:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_committee_find

/* Build a private query after the caller's locals. Translate a matching
 * index to its cache entry and UINT64_MAX to the null pointer. */
.macro FIND_COMMITTEE at
    lea     \at(%rsp), %rcx
    movq    $1, (%rcx)
    mov     %rsi, 8(%rcx)
    movq    $COMMITTEE_CACHE_ENTRIES, 16(%rcx)
.irp i, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88
    mov     \i(%rdx), %rax
    mov     %rax, (24 + \i)(%rcx)
.endr
    mov     CommitteeCache_validators(%rdi), %rax
    lea     (CommitteeEntry__mem + LIST_FIXED)(,%rax,8), %rax
    mov     %rax, 120(%rcx)
    add     $CommitteeCache_entries, %rdi
    mov     %rdi, 136(%rcx)
    mov     %rcx, %rsi
    lea     128(%rcx), %rdx
    call    lantern_committee_find
    lea     \at(%rsp), %rcx
    mov     128(%rcx), %rdx
    mov     %rdx, %rax
    imul    120(%rcx), %rax
    add     136(%rcx), %rax
    xor     %ecx, %ecx
    cmp     $-1, %rdx
    cmove   %rcx, %rax
.endm

/* The size is the preset-dependent base plus 32 bytes per validator.
 * Check floor((UINT64_MAX - base) / 32) before arithmetic or output stores.
 */
.set .Lcommittee_cache_base, COMMITTEE_CACHE_FIXED + COMMITTEE_CACHE_ENTRIES * (CommitteeEntry__mem + LIST_FIXED + KEYSUM_BLOCK_BYTES)
SPEC_FUNCTION committee_cache_size
    FRAME 16
    mov     (%rdi), %rcx
    movabs  $(0x07ffffffffffffff - (.Lcommittee_cache_base >> 5)), %rdx
    mov     $LANTERN_INVALID_OVERFLOW, %eax
    cmp     %rdx, %rcx
    ja      1f
    shl     $5, %rcx
    add     $.Lcommittee_cache_base, %rcx
    mov     %rcx, (%rsi)
    xor     %eax, %eax
1:  UNFRAME 16
SPEC_END committee_cache_size

SPEC_FUNCTION committee_cache_init
    FRAME 16
    mov     (%rdi), %rcx
    movabs  $(0x07ffffffffffffff - (.Lcommittee_cache_base >> 5)), %rdx
    mov     $LANTERN_INVALID_OVERFLOW, %eax
    cmp     %rdx, %rcx
    ja      9f
    mov     %rcx, %rdx
    shl     $5, %rdx
    add     $.Lcommittee_cache_base, %rdx
    mov     CommitteeCache_size(%rsi), %r8
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    cmp     %rdx, %r8
    jb      9f
    mov     %rcx, CommitteeCache_validators(%rsi)
    movq    $0, CommitteeCache_next(%rsi)
    lea     (CommitteeEntry__mem + LIST_FIXED)(,%rcx,8), %rdx
    lea     CommitteeCache_entries(%rsi), %rax
    mov     $COMMITTEE_CACHE_ENTRIES, %ecx
1:  movq    $0, CommitteeEntry_valid(%rax)
    add     %rdx, %rax
    dec     %rcx
    jnz     1b
    xor     %eax, %eax
9:  UNFRAME 16
SPEC_END committee_cache_init

SPEC_FUNCTION pubkey_cache_size
    FRAME 16
    mov     (%rdi), %rax
    movabs  $PUBKEY_MAX_VALIDATORS, %rcx
    cmp     %rcx, %rax
    ja      9f
    imul    $CRYPTO_BLS_ENTRY_BYTES, %rax, %rax
    add     $PUBKEY_ENTRIES, %rax       # and the SigTable and SyncIndices before the entries
    mov     %rax, (%rsi)
    xor     %eax, %eax
    UNFRAME 16
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    UNFRAME 16
SPEC_END pubkey_cache_size

# A BlsKeyCache of asm-crypto whose keys are those of a state's validators: key_stride Validator__mem.
SPEC_LEAF pubkey_cache_init
    mov     (%rdi), %rcx
    movabs  $PUBKEY_MAX_VALIDATORS, %rdx
    cmp     %rdx, %rcx
    ja      8f
    imul    $CRYPTO_BLS_ENTRY_BYTES, %rcx, %rax
    add     $PUBKEY_ENTRIES, %rax
    mov     (%rsi), %rdx
    cmp     %rax, %rdx
    jb      9f
    movq    $Validator__mem, CRYPTO_BLS_CACHE_KEY_STRIDE(%rsi)
    movq    $PUBKEY_ENTRIES, CRYPTO_BLS_CACHE_OFFSET(%rsi)
    mov     %rcx, CRYPTO_BLS_CACHE_COUNT(%rsi)
    movq    $0, (PUBKEY_SIGS + SigTable_used)(%rsi)
    movq    $(SIG_TABLE_BYTES - SigTable_entries), (PUBKEY_SIGS + SigTable_room)(%rsi)
    movq    $0, PUBKEY_SYNC(%rsi)
    lea     (PUBKEY_ENTRIES - CRYPTO_BLS_ENTRY_BYTES)(%rsi), %rdx
    test    %rcx, %rcx
    jz      2f
1:  add     $CRYPTO_BLS_ENTRY_BYTES, %rdx
    movq    $0, CRYPTO_BLS_ENTRY_STATUS(%rdx)
    sub     $1, %rcx
    jnz     1b
2:  xor     %eax, %eax
    ret
8:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
SPEC_END pubkey_cache_init

/* rbx state, rbp epoch pointer, r12 scratch, r13 out, r14 list, r15 cache. Locals: L the key (96). */
SPEC_FUNCTION get_committee_count_per_slot
    ENTER 240
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r15
    mov     %rcx, %r12
    mov     %r8, %r13
    NEED_SCRATCH %r12, %rbx, 1, 9f
    test    %r15, %r15
    jz      1f
    mov     %rbx, %rdi                      # an entry of the cache: its count
    mov     %rbp, %rsi
    lea     L(%rsp), %rdx
    movl    $DOMAIN_BEACON_ATTESTER, 32(%rdx)
    mov     %rdx, %rcx
    add     $32, %rdx
    call    lantern_get_seed
    test    %rax, %rax
    jnz     1f
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    lea     L(%rsp), %rdx
    call    lantern_committee_key
    test    %rax, %rax
    jnz     1f
    mov     %r15, %rdi
    mov     (%rbp), %rsi
    lea     L(%rsp), %rdx
    FIND_COMMITTEE (L + 96)
    test    %rax, %rax
    jz      1f
    mov     CommitteeEntry_count(%rax), %rax
    jmp     2f
1:  mov     (BeaconState_validators + 8)(%rbx), %rcx
    mov     (%r12), %rax
    SCRATCH_LIST %r14, %r12, %rax, 0, %rcx
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r14, %rdx
    call    lantern_get_active_validator_indices
    test    %rax, %rax
    jnz     7f
    mov     LIST_COUNT(%r14), %rax
2:  shr     $LOG2_SLOTS_PER_EPOCH, %rax
    xor     %edx, %edx
    mov     $TARGET_COMMITTEE_SIZE, %ecx
    div     %rcx
    mov     $MAX_COMMITTEES_PER_SLOT, %ecx
    cmp     %rcx, %rax
    cmovae  %rcx, %rax
    mov     $1, %ecx                        # max(1, ...)
    test    %rax, %rax
    cmovz   %rcx, %rax
    mov     %rax, (%r13)
    xor     %eax, %eax
7:  LEAVE 240
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 240
SPEC_END get_committee_count_per_slot

/*
 * rbx indices, rbp seed, r12 i, r13 end, r14 scratch, r15 out entries, S7 scratch size.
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
    mul     %rsi
    div     %rcx
    mov     %rax, %r12                      # start = len(indices) * index // count
    lea     1(%rsi), %rax
    mul     %r8
    div     %rcx
    mov     %rax, %r13                      # end = len(indices) * (index + 1) // count
    mov     %r13, %rax
    sub     %r12, %rax
    lea     LIST_FIXED(,%rax,8), %rdx
    cmp     %rdx, LIST_SIZE(%r9)
    jb      9f
    movq    $LIST_FIXED, LIST_OFFSET(%r9)
    mov     %rax, LIST_COUNT(%r9)
    lea     LIST_FIXED(%r9), %r15
    mov     (%r14), %rax
    mov     %rax, S7(%rsp)
1:  cmp     %r13, %r12
    jae     2f
    mov     %r12, (L + 8)(%rsp)
    mov     S7(%rsp), %rax
    mov     %rax, (%r14)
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
8:  mov     $LANTERN_INVALID_SHUFFLED_INDEX, %eax
    LEAVE 32
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 32
SPEC_END compute_committee

/*
 * rbx state, rbp slot, r12 index pointer, r13 scratch, r14 out, r15 scratch size, S7 n, S8 list,
 * S9 cache, S10 the entry. Locals: L epoch, L+8 committees per slot, L+16 domain type,
 * L+24 seed (32), L+56 index, L+64 count, L+72 the entry's key (96).
 */
SPEC_FUNCTION get_beacon_committee
    ENTER 320
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     %rdx, %r12
    mov     %rcx, S9(%rsp)
    mov     %r8, %r13
    mov     %r9, %r14
    NEED_SCRATCH %r13, %rbx, 2, 9f
    mov     (%r13), %r15
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    mov     %rcx, S7(%rsp)
    mov     %rbp, %rax                      # epoch = compute_epoch_at_slot(slot)
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, L(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    mov     S9(%rsp), %rdx
    mov     %r13, %rcx
    lea     (L + 8)(%rsp), %r8
    call    lantern_get_committee_count_per_slot
    test    %rax, %rax
    jnz     7f
    cmpq    $0, S9(%rsp)
    je      20f
    mov     %rbx, %rdi                      # the cache's entry of the epoch
    lea     L(%rsp), %rsi
    lea     (L + 72)(%rsp), %rdx
    movl    $DOMAIN_BEACON_ATTESTER, 32(%rdx)
    mov     %rdx, %rcx
    add     $32, %rdx
    call    lantern_get_seed
    test    %rax, %rax
    jnz     20f
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     (L + 72)(%rsp), %rdx
    call    lantern_committee_key
    test    %rax, %rax
    jnz     20f
    mov     S9(%rsp), %rdi
    mov     L(%rsp), %rsi
    lea     (L + 72)(%rsp), %rdx
    FIND_COMMITTEE (L + 176)
    mov     %rax, S10(%rsp)
    test    %rax, %rax
    jnz     30f
    mov     S7(%rsp), %rcx                  # a new entry: the active validators, shuffled
    SCRATCH_LIST %rax, %r13, %r15, 0, %rcx
    mov     %rax, S8(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    mov     %rax, %rdx
    call    lantern_get_active_validator_indices
    test    %rax, %rax
    jnz     7f
    mov     S8(%rsp), %rax
    mov     LIST_COUNT(%rax), %rcx
    mov     S9(%rsp), %rdi
    mov     CommitteeCache_validators(%rdi), %rdx
    cmp     %rdx, %rcx
    ja      21f
    lea     (CommitteeEntry__mem + LIST_FIXED)(,%rdx,8), %r8
    mov     CommitteeCache_next(%rdi), %rax
    lea     1(%rax), %r9
    imul    %r8, %rax
    lea     CommitteeCache_entries(%rdi,%rax), %rax
    mov     %rax, S10(%rsp)
    lea     -1(%r9), %r10                   # its block of key sums: each status 0
    imul    $KEYSUM_BLOCK_BYTES, %r10, %r10
    imul    $COMMITTEE_CACHE_ENTRIES, %r8, %r11
    add     %r11, %r10
    lea     CommitteeCache_entries(%rdi,%r10), %r10
    mov     $(SLOTS_PER_EPOCH * MAX_COMMITTEES_PER_SLOT), %r11d
13: movq    $0, KeySum_status(%r10)
    add     $KeySum__mem, %r10
    dec     %r11
    jnz     13b
    xor     %r10d, %r10d
    cmp     $COMMITTEE_CACHE_ENTRIES, %r9
    cmovae  %r10, %r9
    mov     %r9, CommitteeCache_next(%rdi)
    movq    $0, CommitteeEntry_valid(%rax)
    mov     %rcx, CommitteeEntry_count(%rax)
    lea     LIST_FIXED(,%rdx,8), %rdx
    mov     %rdx, (CommitteeEntry__mem + LIST_SIZE)(%rax)
    mov     S7(%rsp), %rcx
    SCRATCH_GIVE %r13, %r15, 1, %rcx
    mov     S10(%rsp), %rax
    lea     CommitteeEntry_count(%rax), %rdi
    lea     (L + 72)(%rsp), %rsi
    mov     %r13, %rdx
    lea     CommitteeEntry__mem(%rax), %rcx
    call    lantern_compute_shuffled_permutation
    test    %rax, %rax
    jnz     7f
    mov     S10(%rsp), %rax                 # entry i = indices[permutation[i]]
    lea     (CommitteeEntry__mem + LIST_FIXED)(%rax), %rdi
    mov     S8(%rsp), %rsi
    add     $LIST_FIXED, %rsi
    mov     CommitteeEntry_count(%rax), %rcx
    xor     %edx, %edx
11: cmp     %rcx, %rdx
    jae     12f
    mov     (%rdi,%rdx,8), %r8
    mov     (%rsi,%r8,8), %r8
    mov     %r8, (%rdi,%rdx,8)
    inc     %rdx
    jmp     11b
12: mov     L(%rsp), %rcx
    mov     %rcx, CommitteeEntry_epoch(%rax)
    lea     CommitteeEntry_seed(%rax), %rdi
    lea     (L + 72)(%rsp), %rsi
    COPY32  %rdi, %rsi
    add     $32, %rdi
    add     $32, %rsi
    COPY32  %rdi, %rsi
    add     $32, %rdi
    add     $32, %rsi
    COPY32  %rdi, %rsi
    movq    $1, CommitteeEntry_valid(%rax)
30: mov     (L + 8)(%rsp), %rcx             # the slice of the entry: index, count, start, end
    mov     %rbp, %rax
    and     $(SLOTS_PER_EPOCH - 1), %eax
    imul    %rcx, %rax
    add     (%r12), %rax
    jc      6f
    mov     %rax, %r8
    shl     $LOG2_SLOTS_PER_EPOCH, %rcx
    mov     %rcx, %r9
    mov     S10(%rsp), %rsi
    mov     CommitteeEntry_count(%rsi), %r10
    mov     %r10, %rax
    mul     %r8
    div     %r9
    mov     %rax, %rdi                      # start
    lea     1(%r8), %rax
    mul     %r10
    div     %r9
    mov     %rax, %rcx
    sub     %rdi, %rcx                      # the members
    jz      31f
    cmp     %r10, %rax                      # past the list: compute_shuffled_index raises
    ja      5f
31: lea     LIST_FIXED(,%rcx,8), %rax
    cmp     %rax, LIST_SIZE(%r14)
    jb      9f
    movq    $LIST_FIXED, LIST_OFFSET(%r14)
    mov     %rcx, LIST_COUNT(%r14)
    lea     (CommitteeEntry__mem + LIST_FIXED)(%rsi,%rdi,8), %rsi
    lea     LIST_FIXED(%r14), %rdi
    rep movsq
    xor     %eax, %eax
    LEAVE 320
20: mov     S7(%rsp), %rcx                  # no cache
    SCRATCH_LIST %rax, %r13, %r15, 0, %rcx
    mov     %rax, S8(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    mov     %rax, %rdx
    call    lantern_get_active_validator_indices
    test    %rax, %rax
    jnz     7f
21: movl    $DOMAIN_BEACON_ATTESTER, (L + 16)(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     (L + 16)(%rsp), %rdx
    lea     (L + 24)(%rsp), %rcx
    call    lantern_get_seed
    test    %rax, %rax
    jnz     7f
    mov     (L + 8)(%rsp), %rcx             # index = (slot % SLOTS_PER_EPOCH) * committees_per_slot + index
    mov     %rbp, %rax
    and     $(SLOTS_PER_EPOCH - 1), %eax
    imul    %rcx, %rax
    add     (%r12), %rax
    jc      6f
    mov     %rax, (L + 56)(%rsp)
    shl     $LOG2_SLOTS_PER_EPOCH, %rcx     # count = committees_per_slot * SLOTS_PER_EPOCH
    mov     %rcx, (L + 64)(%rsp)
    mov     S7(%rsp), %rcx
    SCRATCH_GIVE %r13, %r15, 1, %rcx
    mov     S8(%rsp), %rdi
    lea     (L + 24)(%rsp), %rsi
    lea     (L + 56)(%rsp), %rdx
    lea     (L + 64)(%rsp), %rcx
    mov     %r13, %r8
    mov     %r14, %r9
    call    lantern_compute_committee
7:  LEAVE 320
5:  mov     $LANTERN_INVALID_SHUFFLED_INDEX, %eax
    LEAVE 320
6:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    LEAVE 320
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 320
SPEC_END get_beacon_committee

.if FORK >= FORK_ELECTRA
/*
 * rbx state, rbp attestation, r12 scratch, r13 out, r14 committee offset, r15 committee index cursor,
 * S7 committee, S8 committee indices.
 * Locals: L committee index, L+8 the scratch size the callee gets, L+16 bits, L+24 bit count, L+32 cursor end.
 */
SPEC_FUNCTION get_attesting_indices
    ENTER 48
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, (L + 40)(%rsp)            # the committee cache
    mov     %rcx, %r12
    mov     %r8, %r13
    NEED_SCRATCH_B %r12, %rbx, 3, CIDX_BYTES, 9f
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    lea     LIST_FIXED(,%rcx,8), %rax       # out has room for every validator
    cmp     %rax, LIST_SIZE(%r13)
    jb      9f
    mov     (%r12), %rdx
    sub     $CIDX_BYTES, %rdx
    lea     (%r12,%rdx), %rsi               # committee indices: the last CIDX_BYTES
    movq    $CIDX_BYTES, (%rsi)
    mov     %rsi, S8(%rsp)
    sub     %rax, %rdx
    lea     (%r12,%rdx), %rsi               # the committee: the L(n) before
    mov     %rax, (%rsi)
    mov     %rsi, S7(%rsp)
    mov     %rdx, (L + 8)(%rsp)
    lea     Attestation_committee_bits(%rbp), %rdi
    mov     S8(%rsp), %rsi
    call    lantern_get_committee_indices
    PART    %rax, %rcx, %rbp, Attestation_aggregation_bits
    mov     %rax, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
    movq    $LIST_FIXED, LIST_OFFSET(%r13)
    movq    $0, LIST_COUNT(%r13)
    xor     %r14d, %r14d
    mov     S8(%rsp), %rax
    lea     LIST_FIXED(%rax), %r15
    mov     LIST_COUNT(%rax), %rcx
    lea     (%r15,%rcx,8), %rcx
    mov     %rcx, (L + 32)(%rsp)
1:  cmp     (L + 32)(%rsp), %r15
    jae     4f
    mov     (%r15), %rax
    add     $8, %r15
    mov     %rax, L(%rsp)
    mov     (L + 8)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi                      # committee = get_beacon_committee(state, data.slot, committee_index)
    lea     (Attestation_data + AttestationData_slot)(%rbp), %rsi
    lea     L(%rsp), %rdx
    mov     %r12, %r8
    mov     S7(%rsp), %r9
    mov     (L + 40)(%rsp), %rcx
    call    lantern_get_beacon_committee
    test    %rax, %rax
    jnz     7f
    mov     S7(%rsp), %rsi
    mov     LIST_COUNT(%rsi), %rcx          # members left
    add     $LIST_FIXED, %rsi
    mov     (L + 16)(%rsp), %rdi            # bits
    mov     (L + 24)(%rsp), %r8             # bit count
    mov     LIST_COUNT(%r13), %r9
    lea     LIST_FIXED(%r13,%r9,8), %rdx
2:  test    %rcx, %rcx
    jz      3f
    cmp     %r8, %r14                       # aggregation_bits[committee_offset + index]
    jae     8f
    mov     (%rsi), %rax
    add     $8, %rsi
    bt      %r14, (%rdi)
    jnc     25f
    mov     %rax, (%rdx)
    add     $8, %rdx
    inc     %r9
25: inc     %r14
    dec     %rcx
    jmp     2b
3:  mov     %r9, LIST_COUNT(%r13)
    jmp     1b
4:  lea     LIST_FIXED(%r13), %rdi          # a set: ascending
    lea     LIST_COUNT(%r13), %rsi
    call    lantern_sort_u64
    xor     %eax, %eax
7:  LEAVE 48
8:  mov     $LANTERN_INVALID_ATTESTATION, %eax
    LEAVE 48
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 48
SPEC_END get_attesting_indices
.else
/*
 * Before electra: the committee of data.index. A PendingAttestation of phase0 has the same
 * aggregation_bits and data, so the function also takes one.
 * rbx state, rbp attestation, r12 scratch, r13 out, r14 scratch size then i, r15 committee.
 */
.if FORK == FORK_PHASE0
.if (PendingAttestation_aggregation_bits != Attestation_aggregation_bits) || (PendingAttestation_data != Attestation_data)
.error "PendingAttestation does not start with the fields of Attestation"
.endif
.endif
SPEC_FUNCTION get_attesting_indices
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, L(%rsp)                   # the committee cache
    mov     %rcx, %r12
    mov     %r8, %r13
    NEED_SCRATCH %r12, %rbx, 3, 9f
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    lea     LIST_FIXED(,%rcx,8), %rax       # out has room for every validator
    cmp     %rax, LIST_SIZE(%r13)
    jb      9f
    mov     (%r12), %r14
    SCRATCH_LIST %r15, %r12, %r14, 0, %rcx  # the committee: the last list
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    SCRATCH_GIVE %r12, %r14, 1, %rcx
    mov     %rbx, %rdi                      # committee = get_beacon_committee(state, data.slot, data.index)
    lea     (Attestation_data + AttestationData_slot)(%rbp), %rsi
    lea     (Attestation_data + AttestationData_index)(%rbp), %rdx
    mov     %r12, %r8
    mov     %r15, %r9
    mov     L(%rsp), %rcx
    call    lantern_get_beacon_committee
    test    %rax, %rax
    jnz     7f
    PART    %rdi, %r8, %rbp, Attestation_aggregation_bits
    mov     LIST_COUNT(%r15), %rcx
    lea     LIST_FIXED(%r15), %rsi
    movq    $LIST_FIXED, LIST_OFFSET(%r13)
    xor     %r9d, %r9d                      # the count
    lea     LIST_FIXED(%r13), %rdx
    xor     %r14d, %r14d                    # i
2:  cmp     %rcx, %r14
    jae     3f
    cmp     %r8, %r14                       # aggregation_bits[i]
    jae     8f
    mov     (%rsi), %rax
    add     $8, %rsi
    bt      %r14, (%rdi)
    jnc     25f
    mov     %rax, (%rdx)
    add     $8, %rdx
    inc     %r9
25: inc     %r14
    jmp     2b
3:  mov     %r9, LIST_COUNT(%r13)
    lea     LIST_FIXED(%r13), %rdi          # a set: ascending
    lea     LIST_COUNT(%r13), %rsi
    call    lantern_sort_u64
    xor     %eax, %eax
7:  LEAVE 16
8:  mov     $LANTERN_INVALID_ATTESTATION, %eax
    LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END get_attesting_indices
.endif

/* rbx state, rbp attestation, r12 scratch, r13 out, r14 scratch size, r15 the attesting list. */
SPEC_FUNCTION get_indexed_attestation
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, L(%rsp)                   # the committee cache
    mov     %rcx, %r12
    mov     %r8, %r13
    NEED_SCRATCH_B %r12, %rbx, 4, CIDX_BYTES, 9f
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    mov     (%r12), %r14
    SCRATCH_LIST %r15, %r12, %r14, 0, %rcx
    SCRATCH_GIVE %r12, %r14, 1, %rcx
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     %r12, %rcx
    mov     %r15, %r8
    mov     L(%rsp), %rdx
    call    lantern_get_attesting_indices
    test    %rax, %rax
    jnz     7f
    mov     LIST_COUNT(%r15), %rcx          # out: attesting_indices, data, signature
    lea     IndexedAttestation__fixed(,%rcx,8), %rax
    cmp     %rax, (%r13)
    jb      9f
    movq    $IndexedAttestation__fixed, IndexedAttestation_attesting_indices(%r13)
    mov     %rcx, (IndexedAttestation_attesting_indices + 8)(%r13)
    lea     IndexedAttestation__fixed(%r13), %rdi
    lea     LIST_FIXED(%r15), %rsi
    lea     (,%rcx,8), %rdx
    call    lantern_copy
    lea     IndexedAttestation_data(%r13), %rdi
    lea     Attestation_data(%rbp), %rsi
    mov     $AttestationData__mem, %edx
    call    lantern_copy
    lea     IndexedAttestation_signature(%r13), %rdi
    lea     Attestation_signature(%rbp), %rsi
    mov     $96, %edx
    call    lantern_copy
    xor     %eax, %eax
7:  LEAVE 16
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END get_indexed_attestation

/*
 * rbx state, rbp indexed attestation, r12 scratch, r13 out, r14 indices, r15 count, S7 keys (a
 * BlsPublicKeyList), then the 7th argument of the cached check; S8 cache: 0 when it has no entry
 * of the largest index. Locals: L domain type, L+8 domain (32), L+40 message (24 + 32).
 */
.if IndexedAttestation_attesting_indices != CRYPTO_BLS_LIST_OFFSET
.error "an IndexedAttestation must read as a BlsIndexList of its attesting indices"
.endif
SPEC_LEAF is_valid_indexed_attestation
    xor     %r9d, %r9d
    xor     %r10d, %r10d
    jmp     lantern_indexed_attestation_valid
SPEC_END is_valid_indexed_attestation

/* SigTable, query (count, root, signature), indices, validators, answer.
 * After the fixed bytes match, compare the six words of each indexed key.
 * Return LANTERN_OK with the first known answer or UINT64_MAX on a miss. */
LOCAL_FUNCTION lantern_sig_find_indexed
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r9
    add     $16, %rdi
1:  test    %r9, %r9
    jz      9f
    mov     8(%rdi), %rax
    cmp     (%rsi), %rax
    jne     8f
    mov     (%rdi), %rax
    cmp     $1, %rax
    ja      8f
    xor     %r10d, %r10d
2:  mov     40(%rdi,%r10), %r11
    cmp     8(%rsi,%r10), %r11
    jne     8f
    add     $8, %r10
    cmp     $128, %r10
    jb      2b
    xor     %r10d, %r10d
3:  cmp     (%rsi), %r10
    jae     7f
    mov     (%rdx,%r10,8), %r11
    shl     $7, %r11
    add     %rcx, %r11
    .irp o, 0, 8, 16, 24, 32, 40
    imul    $48, %r10, %rax
    mov     (168 + \o)(%rdi,%rax), %rax
    cmp     \o(%r11), %rax
    jne     8f
    .endr
    add     $1, %r10
    jmp     3b
7:  mov     (%rdi), %rax
    mov     %rax, (%r8)
    xor     %eax, %eax
    ret
8:  mov     8(%rdi), %rax
    imul    $48, %rax, %rax
    add     $168, %rax
    add     %rax, %rdi
    sub     %rax, %r9
    jmp     1b
9:  mov     $-1, %rax
    mov     %rax, (%r8)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_sig_find_indexed

/*
 * is_valid_indexed_attestation with r9 the attestation that the indexed attestation rsi
 * is get_indexed_attestation of, with the CommitteeCache r10 (each 0 or not); with both and a
 * PubkeyCache, the keys' sum may come from the cache's key sums (block-processing.md).
 * Locals as is_valid_indexed_attestation's, then L+96 the attestation, L+104 the committee
 * cache, L+112 the keys' sum (G1Point), L+256 its compressed form (48).
 * Before computing the sum, reuse L+112 for the 136-byte SigTable query
 * and L+248 for the answer.
 */
LOCAL_FUNCTION lantern_indexed_attestation_valid
    ENTER 304
    mov     %r9, (L + 96)(%rsp)
    mov     %r10, (L + 104)(%rsp)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, S8(%rsp)
    mov     %rcx, %r12
    mov     %r8, %r13
    movq    $0, (%r13)
    PART    %r14, %r15, %rbp, IndexedAttestation_attesting_indices
    test    %r15, %r15                      # len(indices) == 0: False
    jz      8f
.if FORK >= FORK_GLOAS
    cmp     $(MAX_VALIDATORS_PER_COMMITTEE * MAX_COMMITTEES_PER_SLOT), %r15   # or len(indices) > MAX_VALIDATORS_PER_COMMITTEE * MAX_COMMITTEES_PER_SLOT
    ja      8f
.endif
    mov     $1, %eax                        # indices sorted and unique
1:  cmp     %r15, %rax
    jae     2f
    mov     -8(%r14,%rax,8), %rcx
    cmp     %rcx, (%r14,%rax,8)
    jbe     8f
    inc     %rax
    jmp     1b
2:  mov     -8(%r14,%r15,8), %rax           # the largest index names a validator
    cmp     (BeaconState_validators + 8)(%rbx), %rax
    jae     6f
    mov     S8(%rsp), %rcx                  # with a cache that has an entry of every index: no list of keys
    test    %rcx, %rcx
    jz      31f
    cmp     CRYPTO_BLS_CACHE_COUNT(%rcx), %rax
    jb      4f
    movq    $0, S8(%rsp)
31: imul    $48, %r15, %rax                 # pubkeys: a BlsPublicKeyList at the end of scratch
    add     $(24 + 7), %rax
    and     $-8, %rax
    mov     (%r12), %rcx
    MOVQ    %rdx, LANTERN_SCRATCH_FIXED
    add     %rax, %rdx
    cmp     %rdx, %rcx
    jb      9f
    sub     %rax, %rcx
    lea     (%r12,%rcx), %rdx
    mov     %rdx, S7(%rsp)
    mov     %rax, (%rdx)
    movq    $24, 8(%rdx)
    mov     %r15, 16(%rdx)
    mov     %rcx, (%r12)
    lea     24(%rdx), %rdi
    mov     BeaconState_validators(%rbx), %r8
    add     %rbx, %r8
    xor     %ecx, %ecx
3:  cmp     %r15, %rcx
    jae     4f
    mov     (%r14,%rcx,8), %rax
    shl     $7, %rax
    add     %r8, %rax
    movdqu  Validator_pubkey(%rax), %xmm0
    movdqu  (Validator_pubkey + 16)(%rax), %xmm1
    movdqu  (Validator_pubkey + 32)(%rax), %xmm2
    movdqu  %xmm0, (%rdi)
    movdqu  %xmm1, 16(%rdi)
    movdqu  %xmm2, 32(%rdi)
    add     $48, %rdi
    inc     %rcx
    jmp     3b
4:  movl    $DOMAIN_BEACON_ATTESTER, L(%rsp)    # domain = get_domain(state, DOMAIN_BEACON_ATTESTER, data.target.epoch)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     (IndexedAttestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rdx
    mov     %r12, %rcx
    lea     (L + 8)(%rsp), %r8
    call    lantern_get_domain
    test    %rax, %rax
    jnz     7f
    ADDRESS %rdi, lantern_type_AttestationData
    lea     IndexedAttestation_data(%rbp), %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 64)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     7f
    movq    $56, (L + 40)(%rsp)
    movq    $24, (L + 48)(%rsp)
    movq    $32, (L + 56)(%rsp)
    mov     S8(%rsp), %rdi                  # the SigTable's answer, when it holds the check
    test    %rdi, %rdi
    jz      42f
    add     $PUBKEY_SIGS, %rdi
    mov     %r15, (L + 112)(%rsp)
    .irp o, 0, 16
    movdqu  (L + 64 + \o)(%rsp), %xmm0
    movdqu  %xmm0, (L + 120 + \o)(%rsp)
    .endr
    .irp o, 0, 16, 32, 48, 64, 80
    movdqu  (IndexedAttestation_signature + \o)(%rbp), %xmm0
    movdqu  %xmm0, (L + 152 + \o)(%rsp)
    .endr
    lea     (L + 112)(%rsp), %rsi
    mov     %r14, %rdx
    mov     BeaconState_validators(%rbx), %rcx
    lea     Validator_pubkey(%rbx,%rcx), %rcx
    lea     (L + 248)(%rsp), %r8
    call    lantern_sig_find_indexed
    test    %rax, %rax
    jnz     7f
    mov     (L + 248)(%rsp), %rdx
    test    %rdx, %rdx
    js      42f
    mov     %rdx, (%r13)
    LEAVE 304
42: cmpq    $0, S8(%rsp)
    jne     40f
    mov     S7(%rsp), %rdi                  # bls.FastAggregateVerify(pubkeys, signing_root, signature)
    lea     (L + 40)(%rsp), %rsi
    lea     IndexedAttestation_signature(%rbp), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    CALL_GLOBAL crypto_bls_fast_aggregate_verify
7:  LEAVE 304
8:  xor     %eax, %eax
    LEAVE 304
6:  mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    LEAVE 304
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 304
40: mov     (L + 96)(%rsp), %rsi            # the keys' sum from the committees' key sums
    test    %rsi, %rsi
    jz      41f
    mov     (L + 104)(%rsp), %rdx
    test    %rdx, %rdx
    jz      41f
    mov     %rbx, %rdi
    mov     S8(%rsp), %rcx
    lea     (L + 112)(%rsp), %r8
    lea     (L + 40)(%rsp), %r9
    lea     IndexedAttestation_signature(%rbp), %r10
    mov     %r12, %r11
    call    lantern_attestation_key_sum
    test    %rax, %rax
    jz      41f
    lea     (L + 112)(%rsp), %rdi           # bls.FastAggregateVerify: CoreVerify of point_to_pubkey(sum)
    lea     (L + 256)(%rsp), %rsi
    CALL_GLOBAL crypto_bls_g1_compress
    lea     (L + 256)(%rsp), %rdi
    lea     (L + 40)(%rsp), %rsi
    lea     IndexedAttestation_signature(%rbp), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    CALL_GLOBAL crypto_bls_verify
    LEAVE 304
41: mov     BeaconState_validators(%rbx), %rdi  # the keys: the validators' pubkeys
    add     %rbx, %rdi
    add     $Validator_pubkey, %rdi
    mov     %rbp, %rsi                      # the indices: the indexed attestation, as a BlsIndexList
    mov     S8(%rsp), %rdx
    lea     (L + 40)(%rsp), %rcx
    lea     IndexedAttestation_signature(%rbp), %r8
    mov     %r12, %r9
    mov     %r13, S7(%rsp)                  # valid: the 7th argument, at the stack pointer
    CALL_GLOBAL crypto_bls_fast_aggregate_verify_cached
    LEAVE 304
END_FUNCTION lantern_indexed_attestation_valid

/* 1 in Montgomery form: 2^384 mod p of BLS12-381, the z of an affine point as a G1Point. */
    RODATA
    .p2align 3
keysum_one:
    .quad 0x760900000002fffd, 0xebf4000bc40c0002, 0x5f48985753c758ba
    .quad 0x77ce585370525745, 0x5c071a97a256ec6d, 0x15f65ec3fa80e493
    .text

/* The 144 bytes at soff(sbase) to doff(dbase). Uses xmm0. */
.macro COPY144 doff, dbase, soff, sbase
    .irp o, 0, 16, 32, 48, 64, 80, 96, 112, 128
    movdqu  (\soff + \o)(\sbase), %xmm0
    movdqu  %xmm0, (\doff + \o)(\dbase)
    .endr
.endm

/* The point of PubkeyCache entry e as a G1Point at doff(dbase): its affine x and y, and z = 1. Uses rdx, xmm0. */
.macro ENTRY_POINT doff, dbase, e
    .irp o, 0, 16, 32, 48, 64, 80
    movdqu  (CRYPTO_BLS_ENTRY_POINT + \o)(\e), %xmm0
    movdqu  %xmm0, (\doff + \o)(\dbase)
    .endr
    ADDRESS %rdx, keysum_one
    .irp o, 0, 16, 32
    movdqu  \o(%rdx), %xmm0
    movdqu  %xmm0, (\doff + 96 + \o)(\dbase)
    .endr
.endm

/* Cache status for this public key. The caller checks the member index
 * and skips uninitialized bytes of empty entries. */
LOCAL_FUNCTION lantern_key_sum_scan
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     CRYPTO_BLS_ENTRY_KEY(%rsi), %r9
    xor     %r9, %rax
    .irp o, 8, 16, 24, 32, 40
    mov     \o(%rdi), %rcx
    mov     (CRYPTO_BLS_ENTRY_KEY + \o)(%rsi), %r9
    xor     %r9, %rcx
    or      %rcx, %rax
    .endr
    mov     CRYPTO_BLS_ENTRY_STATUS(%rsi), %r8
    xor     %r9d, %r9d
    test    %rax, %rax
    cmovne  %r9, %r8
    mov     %r8, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_key_sum_scan

/* Use the future sum for cursor, miss count and effective status. */
.macro KEY_SUM_SCAN emit
    movq    $0, (L + 48)(%rsp)
    movq    $0, (L + 56)(%rsp)
901: mov    (L + 48)(%rsp), %rax
    cmp     %r12, %rax
    jae     905f
    mov     (%rbp,%rax,8), %rax
    cmp     CRYPTO_BLS_CACHE_COUNT(%r14), %rax
    jae     904f
    imul    $CRYPTO_BLS_ENTRY_BYTES, %rax, %rsi
    add     CRYPTO_BLS_CACHE_OFFSET(%r14), %rsi
    add     %r14, %rsi
    cmpq    $0, CRYPTO_BLS_ENTRY_STATUS(%rsi)
    je      902f
    shl     $7, %rax
    lea     Validator_pubkey(%r13,%rax), %rdi
    lea     (L + 64)(%rsp), %rdx
    call    lantern_key_sum_scan
    test    %rax, %rax
    jnz     904f
    mov     (L + 64)(%rsp), %rax
    cmp     $1, %rax
    je      903f
    test    %rax, %rax
    jnz     904f
902:
.if \emit
    mov     (L + 48)(%rsp), %rax
    mov     (%rbp,%rax,8), %rax
    mov     (L + 56)(%rsp), %rcx
    mov     %rax, LIST_FIXED(%r15,%rcx,8)
.endif
    incq    (L + 56)(%rsp)
903: incq   (L + 48)(%rsp)
    jmp     901b
904:
.if \emit
    mov     (L + 16)(%rsp), %rdi
    mov     (L + 24)(%rsp), %rcx
    mov     %rcx, (%rdi)
    jmp     8f
.else
    mov     $-1, %rax
    jmp     906f
.endif
905: mov    (L + 56)(%rsp), %rax
906:
.endm

/*
 * Makes the KeySum rdi of the rdx members at rsi (state validators at rcx, PubkeyCache r8).
 * Members whose entries do not hold their keys: crypto_bls_fast_aggregate_verify_cached of
 * them first, with message r9, signature r10 and scratch r11 (its last bytes take their list),
 * to fill their entries. rax = 1 when the KeySum has status 1, 2 when it has status 2, 0 when
 * a callee fails. rbx KeySum, rbp members, r12 count, r13 validators, r14 cache, r15 list, then i.
 * Locals: L message, L+8 signature, L+16 scratch, L+24 its size, L+32 valid, L+48 the sum,
 * L+192 the next, L+336 a key.
 */
LOCAL_FUNCTION lantern_key_sum_make
    ENTER 480
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    mov     %r9, L(%rsp)
    mov     %r10, (L + 8)(%rsp)
    mov     %r11, (L + 16)(%rsp)
    KEY_SUM_SCAN 0
    cmp     $-1, %rax
    je      8f
    test    %rax, %rax
    jz      3f
    mov     (L + 16)(%rsp), %rdi            # the list of those members at the end of scratch
    mov     (%rdi), %rcx
    mov     %rcx, (L + 24)(%rsp)
    lea     LIST_FIXED(,%rax,8), %rdx
    sub     %rdx, %rcx
    lea     (%rdi,%rcx), %r15
    mov     %rcx, (%rdi)
    mov     %rdx, LIST_SIZE(%r15)
    movq    $LIST_FIXED, LIST_OFFSET(%r15)
    mov     %rax, LIST_COUNT(%r15)
    KEY_SUM_SCAN 1
    lea     Validator_pubkey(%r13), %rdi
    mov     %r15, %rsi
    mov     %r14, %rdx
    mov     L(%rsp), %rcx
    mov     (L + 8)(%rsp), %r8
    mov     (L + 16)(%rsp), %r9
    lea     (L + 32)(%rsp), %rax
    mov     %rax, S7(%rsp)                  # valid: the 7th argument, at the stack pointer
    CALL_GLOBAL crypto_bls_fast_aggregate_verify_cached
    mov     (L + 16)(%rsp), %rdi
    mov     (L + 24)(%rsp), %rcx
    mov     %rcx, (%rdi)
    test    %rax, %rax
    jnz     9f
    KEY_SUM_SCAN 0
    test    %rax, %rax
    jnz     8f                              # an entry still without its key: never tried again
3:  pxor    %xmm0, %xmm0                    # the point at infinity
    .irp o, 0, 16, 32, 48, 64, 80, 96, 112, 128
    movdqu  %xmm0, (L + 48 + \o)(%rsp)
    .endr
    xor     %r15d, %r15d
4:  cmp     %r12, %r15
    jae     5f
    mov     (%rbp,%r15,8), %rax
    imul    $CRYPTO_BLS_ENTRY_BYTES, %rax, %rcx
    add     CRYPTO_BLS_CACHE_OFFSET(%r14), %rcx
    add     %r14, %rcx
    ENTRY_POINT (L + 336), %rsp, %rcx
    lea     (L + 48)(%rsp), %rdi
    lea     (L + 336)(%rsp), %rsi
    lea     (L + 192)(%rsp), %rdx
    CALL_GLOBAL crypto_bls_g1_add
    COPY144 (L + 48), %rsp, (L + 192), %rsp
    inc     %r15
    jmp     4b
5:  COPY144 KeySum_point, %rbx, (L + 48), %rsp
    movq    $1, KeySum_status(%rbx)
    mov     $1, %eax
    LEAVE 480
8:  movq    $2, KeySum_status(%rbx)
    mov     $2, %eax
    LEAVE 480
9:  xor     %eax, %eax
    LEAVE 480
END_FUNCTION lantern_key_sum_make
.purgem KEY_SUM_SCAN

/* Within lantern_attestation_key_sum: the key of member r15 at L+528 when its entry holds it, else to fail. */
.macro MEMBER_POINT fail
    mov     (L + 72)(%rsp), %rax
    mov     (%rax,%r15,8), %rax             # the validator index
    cmp     CRYPTO_BLS_CACHE_COUNT(%r12), %rax
    jae     \fail
    imul    $CRYPTO_BLS_ENTRY_BYTES, %rax, %rcx
    add     CRYPTO_BLS_CACHE_OFFSET(%r12), %rcx
    add     %r12, %rcx
    cmpq    $1, CRYPTO_BLS_ENTRY_STATUS(%rcx)
    jne     \fail
    shl     $7, %rax
    add     %r13, %rax
    .irp o, 0, 8, 16, 24, 32, 40
    mov     (CRYPTO_BLS_ENTRY_KEY + \o)(%rcx), %rdx
    cmp     (Validator_pubkey + \o)(%rax), %rdx
    jne     \fail
    .endr
    ENTRY_POINT (L + 528), %rsp, %rcx
.endm

/*
 * The sum of the keys of the attesting validators of attestation rsi (state rdi), from the
 * key sums of CommitteeCache rdx and the entries of PubkeyCache rcx, at r8 (G1Point); r9 the
 * message, r10 the signature, r11 the scratch, for lantern_key_sum_make. rax = 1 when r8 holds the sum,
 * else 0. rbx state, rbp attestation, r12 PubkeyCache, r13 validators, r14 bits, r15 member i.
 * Locals: L epoch, +8 committee index, +16 committee offset, +24 the block of key sums,
 * +32 committees per slot, +40 out, +48 message, +56 signature, +64 scratch, +72 members,
 * +80 member count, +88 bits set, +96 the KeySum, +104 committees of the epoch, +112 its active
 * validators, +120 bit count, +128 the entry, +136 the committee cache, +144 the entry's key (96),
 * +240 the sum, +384 the next, +528 a key, +672 its negation, +816 the pass: 0 counts the
 * additions the key sums save, 1 adds; +824 that count.
 */
LOCAL_FUNCTION lantern_attestation_key_sum
    ENTER 976
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, (L + 136)(%rsp)
    mov     %rcx, %r12
    mov     %r8, (L + 40)(%rsp)
    mov     %r9, (L + 48)(%rsp)
    mov     %r10, (L + 56)(%rsp)
    mov     %r11, (L + 64)(%rsp)
    mov     (Attestation_data + AttestationData_slot)(%rbp), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, L(%rsp)
    mov     %rbx, %rdi                      # the entry of the epoch
    lea     L(%rsp), %rsi
    lea     (L + 144)(%rsp), %rdx
    movl    $DOMAIN_BEACON_ATTESTER, 32(%rdx)
    mov     %rdx, %rcx
    add     $32, %rdx
    call    lantern_get_seed
    test    %rax, %rax
    jnz     90f
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     (L + 144)(%rsp), %rdx
    call    lantern_committee_key
    test    %rax, %rax
    jnz     90f
    mov     (L + 136)(%rsp), %rdi
    mov     L(%rsp), %rsi
    lea     (L + 144)(%rsp), %rdx
    FIND_COMMITTEE (L + 832)
    test    %rax, %rax
    jz      90f
    mov     %rax, (L + 128)(%rsp)
    mov     (L + 136)(%rsp), %rdi           # its block of key sums
    mov     CommitteeCache_validators(%rdi), %rcx
    lea     (CommitteeEntry__mem + LIST_FIXED)(,%rcx,8), %rcx
    lea     CommitteeCache_entries(%rdi), %rsi
    sub     %rsi, %rax
    xor     %edx, %edx
    div     %rcx
    imul    $KEYSUM_BLOCK_BYTES, %rax, %rax
    imul    $COMMITTEE_CACHE_ENTRIES, %rcx, %rcx
    add     %rcx, %rax
    add     %rsi, %rax
    mov     %rax, (L + 24)(%rsp)
    mov     (L + 128)(%rsp), %rax
    mov     CommitteeEntry_count(%rax), %rax
    mov     %rax, (L + 112)(%rsp)
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # get_committee_count_per_slot of the entry's count
    xor     %edx, %edx
    mov     $TARGET_COMMITTEE_SIZE, %ecx
    div     %rcx
    mov     $MAX_COMMITTEES_PER_SLOT, %ecx
    cmp     %rcx, %rax
    cmovae  %rcx, %rax
    mov     $1, %ecx
    cmp     %rcx, %rax
    cmovb   %rcx, %rax
    mov     %rax, (L + 32)(%rsp)
    shl     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (L + 104)(%rsp)
    PART    %r13, %rax, %rbx, BeaconState_validators
    PART    %r14, %rax, %rbp, Attestation_aggregation_bits
    mov     %rax, (L + 120)(%rsp)
    pxor    %xmm0, %xmm0                    # the point at infinity
    .irp o, 0, 16, 32, 48, 64, 80, 96, 112, 128
    movdqu  %xmm0, (L + 240 + \o)(%rsp)
    .endr
    movq    $0, (L + 816)(%rsp)
    movq    $0, (L + 824)(%rsp)
5:  movq    $0, (L + 16)(%rsp)
.if FORK >= FORK_ELECTRA
    movq    $0, (L + 8)(%rsp)               # each committee of committee_bits, in order
1:  mov     (L + 8)(%rsp), %rax
    cmp     $MAX_COMMITTEES_PER_SLOT, %rax
    jae     80f
    bt      %rax, Attestation_committee_bits(%rbp)
    jc      10f
2:  incq    (L + 8)(%rsp)
    jmp     1b
.else
    mov     (Attestation_data + AttestationData_index)(%rbp), %rax   # the committee of data.index
    mov     %rax, (L + 8)(%rsp)
.endif
10: mov     (L + 8)(%rsp), %rax             # the committee: its slice of the entry and its bits
    cmp     (L + 32)(%rsp), %rax
    jae     90f
    mov     (Attestation_data + AttestationData_slot)(%rbp), %rcx
    and     $(SLOTS_PER_EPOCH - 1), %ecx
    imul    (L + 32)(%rsp), %rcx
    add     %rax, %rcx                      # k
    imul    $KeySum__mem, %rcx, %rdx
    add     (L + 24)(%rsp), %rdx
    mov     %rdx, (L + 96)(%rsp)
    mov     (L + 112)(%rsp), %rax           # start
    imul    %rcx, %rax
    xor     %edx, %edx
    divq    (L + 104)(%rsp)
    mov     %rax, %rsi
    lea     1(%rcx), %rax                   # end
    imul    (L + 112)(%rsp), %rax
    xor     %edx, %edx
    divq    (L + 104)(%rsp)
    cmp     (L + 112)(%rsp), %rax
    ja      90f
    sub     %rsi, %rax
    mov     %rax, (L + 80)(%rsp)
    mov     (L + 128)(%rsp), %rdx
    lea     (CommitteeEntry__mem + LIST_FIXED)(%rdx,%rsi,8), %rdx
    mov     %rdx, (L + 72)(%rsp)
    mov     (L + 16)(%rsp), %rsi
    lea     (%rsi,%rax), %rdi
    cmp     (L + 120)(%rsp), %rdi
    ja      90f
    xor     %r8d, %r8d                      # members with the bit
11: cmp     %rdi, %rsi
    jae     12f
    bt      %rsi, (%r14)
    adc     $0, %r8
    inc     %rsi
    jmp     11b
12: mov     %r8, (L + 88)(%rsp)
    mov     (L + 80)(%rsp), %rax
    sub     %r8, %rax
    cmpq    $0, (L + 816)(%rsp)
    jne     13f
    cmp     %r8, %rax                       # pass 0: present - absent - 1 saved with the KeySum
    jae     40f
    mov     %r8, %rcx
    sub     %rax, %rcx
    dec     %rcx
    add     %rcx, (L + 824)(%rsp)
    jmp     40f
13: cmp     %r8, %rax
    jae     30f
    mov     (L + 96)(%rsp), %rdi            # fewer without the bit: the KeySum, less their keys
    mov     KeySum_status(%rdi), %rax
    cmp     $1, %rax
    je      20f
    test    %rax, %rax
    jnz     90f
    mov     (L + 72)(%rsp), %rsi
    mov     (L + 80)(%rsp), %rdx
    mov     %r13, %rcx
    mov     %r12, %r8
    mov     (L + 48)(%rsp), %r9
    mov     (L + 56)(%rsp), %r10
    mov     (L + 64)(%rsp), %r11
    call    lantern_key_sum_make
    cmp     $1, %rax
    jne     90f
20: lea     (L + 240)(%rsp), %rdi
    mov     (L + 96)(%rsp), %rsi
    add     $KeySum_point, %rsi
    lea     (L + 384)(%rsp), %rdx
    CALL_GLOBAL crypto_bls_g1_add
    COPY144 (L + 240), %rsp, (L + 384), %rsp
    xor     %r15d, %r15d
21: cmp     (L + 80)(%rsp), %r15
    jae     40f
    mov     (L + 16)(%rsp), %rax
    add     %r15, %rax
    bt      %rax, (%r14)
    jc      22f
    MEMBER_POINT 90f
    lea     (L + 528)(%rsp), %rdi
    lea     (L + 672)(%rsp), %rsi
    CALL_GLOBAL crypto_bls_g1_neg
    lea     (L + 240)(%rsp), %rdi
    lea     (L + 672)(%rsp), %rsi
    lea     (L + 384)(%rsp), %rdx
    CALL_GLOBAL crypto_bls_g1_add
    COPY144 (L + 240), %rsp, (L + 384), %rsp
22: inc     %r15
    jmp     21b
30: xor     %r15d, %r15d                    # else the keys of the members with the bit
31: cmp     (L + 80)(%rsp), %r15
    jae     40f
    mov     (L + 16)(%rsp), %rax
    add     %r15, %rax
    bt      %rax, (%r14)
    jnc     32f
    MEMBER_POINT 90f
    lea     (L + 240)(%rsp), %rdi
    lea     (L + 528)(%rsp), %rsi
    lea     (L + 384)(%rsp), %rdx
    CALL_GLOBAL crypto_bls_g1_add
    COPY144 (L + 240), %rsp, (L + 384), %rsp
32: inc     %r15
    jmp     31b
40: mov     (L + 80)(%rsp), %rax            # committee_offset += len(committee)
    add     %rax, (L + 16)(%rsp)
.if FORK >= FORK_ELECTRA
    jmp     2b
.endif
80: mov     (L + 16)(%rsp), %rax            # the bits: those of the committees, no more
    cmp     (L + 120)(%rsp), %rax
    jne     90f
    cmpq    $0, (L + 816)(%rsp)
    jne     81f
    cmpq    $KEYSUM_MIN_SAVED, (L + 824)(%rsp)  # pass 0 done: pass 1 when the key sums save enough
    jb      90f
    movq    $1, (L + 816)(%rsp)
    jmp     5b
81: mov     (L + 40)(%rsp), %rdi
    COPY144 0, %rdi, (L + 240), %rsp
    mov     $1, %eax
    LEAVE 976
90: xor     %eax, %eax
    LEAVE 976
END_FUNCTION lantern_attestation_key_sum

.if FORK >= FORK_GLOAS
/* Slot zero succeeds immediately. Otherwise the two checked root lookups
 * share a strict upper bound: state.slot < data.slot + history length.
 * Compare the four words of each root directly in the circular buffer. */
SPEC_LEAF is_attestation_same_slot
    mov     AttestationData_slot(%rsi), %r9
    mov     $1, %eax
    test    %r9, %r9
    jz      7f
    mov     BeaconState_slot(%rdi), %r8
    cmp     %r8, %r9
    jae     8f
    mov     %r9, %r10
    mov     $SLOTS_PER_HISTORICAL_ROOT, %ecx
    add     %rcx, %r10
    jc      9f
    cmp     %r8, %r10
    jbe     8f
    mov     %r9, %r10
    sub     $1, %r10
    mov     $(SLOTS_PER_HISTORICAL_ROOT - 1), %ecx
    and     %rcx, %r9
    and     %rcx, %r10
    shl     $5, %r9
    shl     $5, %r10
    add     %rdi, %r9
    add     %rdi, %r10
    xor     %eax, %eax
    xor     %r11d, %r11d
    mov     (BeaconState_block_roots + 0)(%r9), %rcx
    xor     (AttestationData_beacon_block_root + 0)(%rsi), %rcx
    mov     (BeaconState_block_roots + 8)(%r9), %rdi
    xor     (AttestationData_beacon_block_root + 8)(%rsi), %rdi
    or      %rdi, %rcx
    mov     (BeaconState_block_roots + 16)(%r9), %rdi
    xor     (AttestationData_beacon_block_root + 16)(%rsi), %rdi
    or      %rdi, %rcx
    mov     (BeaconState_block_roots + 24)(%r9), %rdi
    xor     (AttestationData_beacon_block_root + 24)(%rsi), %rdi
    or      %rdi, %rcx
    sete    %al
    mov     (BeaconState_block_roots + 0)(%r10), %rcx
    xor     (AttestationData_beacon_block_root + 0)(%rsi), %rcx
    mov     (BeaconState_block_roots + 8)(%r10), %rdi
    xor     (AttestationData_beacon_block_root + 8)(%rsi), %rdi
    or      %rdi, %rcx
    mov     (BeaconState_block_roots + 16)(%r10), %rdi
    xor     (AttestationData_beacon_block_root + 16)(%rsi), %rdi
    or      %rdi, %rcx
    mov     (BeaconState_block_roots + 24)(%r10), %rdi
    xor     (AttestationData_beacon_block_root + 24)(%rsi), %rdi
    or      %rdi, %rcx
    setne   %r11b
    and     %r11, %rax
7:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
8:  mov     $LANTERN_INVALID_BLOCK_ROOT_SLOT, %eax
    ret
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
SPEC_END is_attestation_same_slot
.endif

.if FORK >= FORK_ALTAIR
/*
 * rbx state, rbp data, r12 delay, r13 out, r14 matching source, r15 matching target, S7 matching head.
 * Locals: L current epoch, L+8 target root (32), L+40 head root (32), L+72 SLOTS_PER_EPOCH, L+80 its root,
 * L+88 gloas's available bit, L+96 gloas's parent_slot pointer, L+104 is_attestation_same_slot.
 */
.if FORK >= FORK_GLOAS
SPEC_LEAF get_attestation_participation_flag_indices
    xor     %r9d, %r9d                      # the parent's payload availability as the state holds it
    jmp     lantern_attestation_flags
SPEC_END get_attestation_participation_flag_indices

/*
 * (state, data, inclusion_delay, parent_slot, out, r9 available) -> status: gloas
 * get_attestation_participation_flag_indices with payload_index the OR of r9 (0 or 1) and the state's
 * execution_payload_availability bit of parent_slot (node.md, lantern_node_block_rewards: the bit
 * process_parent_execution_payload sets before the block's attestations).
 */
LOCAL_FUNCTION lantern_attestation_flags
.else
SPEC_FUNCTION get_attestation_participation_flag_indices
.endif
    ENTER 112
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     (%rdx), %r12
.if FORK >= FORK_GLOAS
    mov     %rcx, (L + 96)(%rsp)
    mov     %r8, %r13
    mov     %r9, (L + 88)(%rsp)
.else
    mov     %rcx, %r13
.endif
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     (AttestationData_target + Checkpoint_epoch)(%rbp), %rax
    lea     BeaconState_current_justified_checkpoint(%rbx), %rcx
    lea     BeaconState_previous_justified_checkpoint(%rbx), %rdx
    cmp     L(%rsp), %rax                   # justified_checkpoint
    cmovne  %rdx, %rcx
    xor     %r14d, %r14d                    # is_matching_source = data.source == justified_checkpoint
    mov     Checkpoint_epoch(%rcx), %rax
    cmp     (AttestationData_source + Checkpoint_epoch)(%rbp), %rax
    jne     1f
    lea     (AttestationData_source + Checkpoint_root)(%rbp), %rax
    add     $Checkpoint_root, %rcx
    NE32    %rax, %rcx, 1f
    mov     $1, %r14d
1:  mov     %rbx, %rdi                      # target_root = get_block_root(state, data.target.epoch)
    lea     (AttestationData_target + Checkpoint_epoch)(%rbp), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_get_block_root
    test    %rax, %rax
    jnz     7f
    xor     %r15d, %r15d
    lea     (AttestationData_target + Checkpoint_root)(%rbp), %rax
    lea     (L + 8)(%rsp), %rcx
    NE32    %rax, %rcx, 2f
    mov     %r14, %r15                      # is_matching_target = is_matching_source and target_root_matches
2:  mov     %rbx, %rdi                      # head_root = get_block_root_at_slot(state, data.slot)
    lea     AttestationData_slot(%rbp), %rsi
    lea     (L + 40)(%rsp), %rdx
    call    lantern_get_block_root_at_slot
    test    %rax, %rax
    jnz     7f
    movq    $0, S7(%rsp)
    lea     AttestationData_beacon_block_root(%rbp), %rax
    lea     (L + 40)(%rsp), %rcx
    NE32    %rax, %rcx, 3f
    mov     %r15, S7(%rsp)
3:
.if FORK >= FORK_GLOAS
    mov     %rbx, %rdi                      # is_attestation_same_slot(state, data)
    mov     %rbp, %rsi
    lea     (L + 104)(%rsp), %rdx
    call    lantern_is_attestation_same_slot
    test    %rax, %rax
    jnz     7f
    mov     AttestationData_index(%rbp), %rcx
    cmpq    $0, (L + 104)(%rsp)
    je      31f
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    test    %rcx, %rcx                      # assert data.index == 0; payload_matches = True
    jnz     7f
    jmp     32f
31: mov     (L + 96)(%rsp), %rax
    mov     (%rax), %rax
    and     $(SLOTS_PER_HISTORICAL_ROOT - 1), %eax  # slot_index = parent_slot % SLOTS_PER_HISTORICAL_ROOT
    mov     %rax, %rdx
    shr     $3, %rdx
    movzbl  BeaconState_execution_payload_availability(%rbx,%rdx), %edx
    mov     %rcx, %r8
    mov     %eax, %ecx
    and     $7, %ecx
    shr     %cl, %edx
    and     $1, %edx                        # payload_index
    or      (L + 88)(%rsp), %rdx
    cmp     %rdx, %r8
    je      32f
    movq    $0, S7(%rsp)                    # is_matching_head = ... and payload_matches
32:
.endif
    mov     $LANTERN_INVALID_SOURCE, %eax   # assert is_matching_source
    test    %r14, %r14
    jz      7f
    movq    $SLOTS_PER_EPOCH, (L + 72)(%rsp)
    lea     (L + 72)(%rsp), %rdi
    lea     (L + 80)(%rsp), %rsi
    call    lantern_integer_squareroot
    movq    $LIST_FIXED, LIST_OFFSET(%r13)
    lea     LIST_FIXED(%r13), %rcx
    cmp     (L + 80)(%rsp), %r12            # source within integer_squareroot(SLOTS_PER_EPOCH)
    ja      4f
    movq    $TIMELY_SOURCE_FLAG_INDEX, (%rcx)
    add     $8, %rcx
4:  test    %r15, %r15
    jz      5f
.if FORK < FORK_DENEB
    cmp     $SLOTS_PER_EPOCH, %r12          # and inclusion_delay <= SLOTS_PER_EPOCH
    ja      5f
.endif
    movq    $TIMELY_TARGET_FLAG_INDEX, (%rcx)
    add     $8, %rcx
5:  cmpq    $0, S7(%rsp)
    je      6f
    cmp     $MIN_ATTESTATION_INCLUSION_DELAY, %r12
    jne     6f
    movq    $TIMELY_HEAD_FLAG_INDEX, (%rcx)
    add     $8, %rcx
6:  lea     LIST_FIXED(%r13), %rax
    sub     %rax, %rcx
    shr     $3, %rcx
    mov     %rcx, LIST_COUNT(%r13)
    xor     %eax, %eax
7:  LEAVE 112
.if FORK >= FORK_GLOAS
END_FUNCTION lantern_attestation_flags
.else
SPEC_END get_attestation_participation_flag_indices
.endif
.endif

.if FORK == FORK_PHASE0
/*
 * rbx state, rbp attestation, r12 config, r13 scratch, r14 result, r15 scratch size,
 * S8 the PartRef offset of the list to append to, S9 the indexed attestation, S10 the committee.
 * Locals: L previous epoch, L+8 current epoch, L+16 committees per slot, L+24 valid,
 * L+32 proposer index, L+40 the scratch size callees get, L+48 the new value, L+56 its bit bytes.
 */
SPEC_FUNCTION process_attestation
    ENTER 64
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    NEED_SCRATCH_B %r13, %rbx, 10, ATTEST_EXTRA, 9f
    movq    $0, (%r14)
    mov     (%r13), %r15
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    lea     LIST_FIXED(,%rcx,8), %rcx       # own scratch at the end: the indexed attestation, the committee
    lea     (IndexedAttestation__fixed + 8)(%rcx), %rdx
    mov     %r15, %rax
    sub     %rdx, %rax
    lea     (%r13,%rax), %rsi
    mov     %rdx, (%rsi)
    mov     %rsi, S9(%rsp)
    sub     %rcx, %rax
    lea     (%r13,%rax), %rsi
    mov     %rcx, (%rsi)
    mov     %rsi, S10(%rsp)
    mov     %rax, (L + 40)(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_previous_epoch
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    mov     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rcx
    cmp     L(%rsp), %rcx                   # assert data.target.epoch in (previous, current)
    je      1f
    cmp     (L + 8)(%rsp), %rcx
    jne     6f
1:  mov     (Attestation_data + AttestationData_slot)(%rbp), %rdx
    mov     %rdx, %rsi                      # assert data.target.epoch == compute_epoch_at_slot(data.slot)
    shr     $LOG2_SLOTS_PER_EPOCH, %rsi
    cmp     %rsi, %rcx
    jne     6f
    mov     %rdx, %rsi                      # assert data.slot + MIN_ATTESTATION_INCLUSION_DELAY <= state.slot
    add     $MIN_ATTESTATION_INCLUSION_DELAY, %rsi
    jc      5f
    cmp     BeaconState_slot(%rbx), %rsi
    ja      6f
    mov     %rdx, %rsi                      # assert state.slot <= data.slot + SLOTS_PER_EPOCH
    add     $SLOTS_PER_EPOCH, %rsi
    jc      5f
    cmp     %rsi, BeaconState_slot(%rbx)
    ja      6f
    mov     (L + 40)(%rsp), %rax
    mov     %rax, (%r13)
    mov     %rbx, %rdi                      # assert data.index < get_committee_count_per_slot(state, data.target.epoch)
    lea     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rsi
    mov     %r13, %rcx
    lea     (L + 16)(%rsp), %r8
    mov     CONFIG_COMMITTEE_CACHE(%r12), %rdx
    call    lantern_get_committee_count_per_slot
    test    %rax, %rax
    jnz     7f
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    mov     (Attestation_data + AttestationData_index)(%rbp), %rcx
    cmp     (L + 16)(%rsp), %rcx
    jae     6f
    mov     (L + 40)(%rsp), %rax
    mov     %rax, (%r13)
    mov     %rbx, %rdi                      # committee = get_beacon_committee(state, data.slot, data.index)
    lea     (Attestation_data + AttestationData_slot)(%rbp), %rsi
    lea     (Attestation_data + AttestationData_index)(%rbp), %rdx
    mov     %r13, %r8
    mov     S10(%rsp), %r9
    mov     CONFIG_COMMITTEE_CACHE(%r12), %rcx
    call    lantern_get_beacon_committee
    CHECK_STATUS %r14, 7f, 8f
    mov     S10(%rsp), %rcx
    mov     LIST_COUNT(%rcx), %rcx
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    cmp     (Attestation_aggregation_bits + 8)(%rbp), %rcx  # assert len(attestation.aggregation_bits) == len(committee)
    jne     6f
    mov     (L + 40)(%rsp), %rax
    mov     %rax, (%r13)
    mov     %rbx, %rdi                      # proposer_index = get_beacon_proposer_index(state)
    mov     %r13, %rsi
    lea     (L + 32)(%rsp), %rdx
    call    lantern_get_beacon_proposer_index
    CHECK_STATUS %r14, 7f, 8f
    mov     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rcx
    cmp     (L + 8)(%rsp), %rcx
    jne     1f
    lea     BeaconState_current_justified_checkpoint(%rbx), %rsi
    movq    $BeaconState_current_epoch_attestations, S8(%rsp)
    jmp     2f
1:  lea     BeaconState_previous_justified_checkpoint(%rbx), %rsi
    movq    $BeaconState_previous_epoch_attestations, S8(%rsp)
2:  lea     (Attestation_data + AttestationData_source)(%rbp), %rdi
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    mov     Checkpoint_epoch(%rdi), %rcx    # assert data.source == the justified checkpoint of its epoch
    cmp     Checkpoint_epoch(%rsi), %rcx
    jne     6f
    add     $Checkpoint_root, %rdi
    add     $Checkpoint_root, %rsi
    NE32    %rdi, %rsi, 6f
    mov     (L + 40)(%rsp), %rax
    mov     %rax, (%r13)
    mov     %rbx, %rdi                      # assert is_valid_indexed_attestation(state, get_indexed_attestation(...))
    mov     %rbp, %rsi
    mov     %r13, %rcx
    mov     S9(%rsp), %r8
    mov     CONFIG_COMMITTEE_CACHE(%r12), %rdx
    call    lantern_get_indexed_attestation
    CHECK_STATUS %r14, 7f, 8f
    mov     (L + 40)(%rsp), %rax
    mov     %rax, (%r13)
    mov     %rbx, %rdi
    mov     S9(%rsp), %rsi
    mov     %r13, %rcx
    lea     (L + 24)(%rsp), %r8
    mov     CONFIG_PUBKEY_CACHE(%r12), %rdx
    call    lantern_is_valid_indexed_attestation
    CHECK_STATUS %r14, 7f, 8f
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    cmpq    $0, (L + 24)(%rsp)
    je      6f
    mov     S8(%rsp), %rcx                  # append the PendingAttestation: the end of the list's entries
    mov     (%rbx,%rcx), %rdx
    mov     8(%rbx,%rcx), %r8
    lea     (%rbx,%rdx), %rdi
3:  test    %r8, %r8
    jz      4f
    add     (%rdi), %rdi
    dec     %r8
    jmp     3b
4:  cmp     $BeaconState_previous_epoch_attestations, %rcx
    jne     41f
    mov     BeaconState_current_epoch_attestations(%rbx), %rsi  # the list ends where the next part starts
    jmp     42f
41: mov     (%rbx), %rsi                    # or at the end of the value
42: add     %rbx, %rsi
    mov     (Attestation_aggregation_bits + 8)(%rbp), %r9
    lea     7(%r9), %rdx
    shr     $3, %rdx                        # the bytes of aggregation_bits
    lea     (PendingAttestation__fixed + 7)(%rdx), %rax
    and     $-8, %rax                       # the PendingAttestation's size
    lea     (%rdi,%rax), %r8
    cmp     %rsi, %r8
    ja      9f                              # no room: the state is unchanged
    test    %rdx, %rdx
    jz      43f
    movq    $0, -8(%rdi,%rax)               # zero the padding after the bit bytes
43: mov     %rax, (%rdi)                    # size; aggregation_bits at the end of the fixed part
    movq    $PendingAttestation__fixed, PendingAttestation_aggregation_bits(%rdi)
    mov     %r9, (PendingAttestation_aggregation_bits + 8)(%rdi)
    mov     BeaconState_slot(%rbx), %r8     # inclusion_delay = state.slot - data.slot
    sub     (Attestation_data + AttestationData_slot)(%rbp), %r8
    mov     %r8, PendingAttestation_inclusion_delay(%rdi)
    mov     (L + 32)(%rsp), %r8
    mov     %r8, PendingAttestation_proposer_index(%rdi)
    mov     %rdi, (L + 48)(%rsp)
    mov     %rdx, (L + 56)(%rsp)
    lea     PendingAttestation_data(%rdi), %rdi
    lea     Attestation_data(%rbp), %rsi
    mov     $AttestationData__mem, %edx
    call    lantern_copy
    mov     (L + 48)(%rsp), %rdi
    add     $PendingAttestation__fixed, %rdi
    PART    %rsi, %rax, %rbp, Attestation_aggregation_bits
    mov     (L + 56)(%rsp), %rdx
    call    lantern_copy
    mov     S8(%rsp), %rcx                  # the count, last
    incq    8(%rbx,%rcx)
8:  xor     %eax, %eax
7:  LEAVE 64
5:  mov     $LANTERN_INVALID_OVERFLOW, %eax
6:  mov     %rax, (%r14)
    xor     %eax, %eax
    LEAVE 64
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 64
SPEC_END process_attestation
.else
/*
 * rbx state, rbp attestation, r12 scratch, r13 result, r14 committee offset then the flag index,
 * r15 committee then the attesting cursor, S7 committee indices.
 * Locals: L previous epoch, L+8 current epoch, L+16 committees per slot, L+24 committee index,
 * L+32 inclusion delay, L+40 valid, L+48 flags (FLAGS_BYTES), L+96 proposer, L+104 base reward,
 * L+112 index or cursor, L+120 proposer reward numerator, L+128 flag, L+136 cursor end, L+144 the indexed
 * attestation, L+152 the attesting list, L+160 the scratch size callees get, L+168 participation,
 * L+176 base reward per increment.
 */
/*
 * process_attestation of the spec: lantern_attestation_memo with a base reward factor of its own.
 * Gloas: (state, attestation, parent_slot, config, scratch, result).
 */
SPEC_FUNCTION process_attestation
    ENTER 16
    movq    $0, L(%rsp)
.if FORK >= FORK_GLOAS
    mov     %rdx, (L + 8)(%rsp)             # parent_slot: after the base reward factor
    mov     %rcx, %rdx
    mov     %r8, %rcx
    mov     %r9, %r8
.endif
    lea     L(%rsp), %r9
    call    lantern_attestation_memo
    LEAVE 16
SPEC_END process_attestation

/*
 * process_attestation, with r9 the address of the block's get_base_reward_per_increment(state):
 * 0 until an attestation finds it, which stores it there. The operations of one block change no
 * effective balance and no active validator of the current epoch, so its attestations share it.
 * L+192: that address. Gloas: the parent_slot pointer at r9 + 8, after the factor. Locals L+200 it,
 * L+208 the payment whose weight attesters add to (0: none adds), L+216 had_no_participation,
 * L+224 will_set_new_flag.
 */
.if FORK >= FORK_GLOAS
.set MEMO_LOCALS, 240
.else
.set MEMO_LOCALS, 208
.endif
LOCAL_FUNCTION lantern_attestation_memo
    ENTER MEMO_LOCALS
    mov     %r9, (L + 192)(%rsp)
.if FORK >= FORK_GLOAS
    mov     8(%r9), %rax                    # parent_slot
    mov     %rax, (L + 200)(%rsp)
.endif
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, (L + 184)(%rsp)           # config
    mov     %rcx, %r12
    mov     %r8, %r13
    NEED_SCRATCH_B %r12, %rbx, 10, ATTEST_EXTRA, 9f
    movq    $0, (%r13)
    mov     (%r12), %rdx                    # own scratch at the end: committee indices, committee, indexed attestation, attesting
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    sub     $CIDX_BYTES, %rdx
    lea     (%r12,%rdx), %rax
    movq    $CIDX_BYTES, (%rax)
    mov     %rax, S7(%rsp)
    lea     LIST_FIXED(,%rcx,8), %rsi       # L(n)
    sub     %rsi, %rdx
    lea     (%r12,%rdx), %r15
    mov     %rsi, (%r15)
    lea     (IndexedAttestation__fixed + 8)(%rsi), %rdi
    sub     %rdi, %rdx
    lea     (%r12,%rdx), %rax
    mov     %rdi, (%rax)
    mov     %rax, (L + 144)(%rsp)
    sub     %rsi, %rdx
    lea     (%r12,%rdx), %rax
    mov     %rsi, (%rax)
    mov     %rax, (L + 152)(%rsp)
    mov     %rdx, (L + 160)(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    call    lantern_get_previous_epoch
    mov     %rbx, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_get_current_epoch
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    mov     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rcx
    cmp     L(%rsp), %rcx                   # assert data.target.epoch in (previous, current)
    je      10f
    cmp     (L + 8)(%rsp), %rcx
    jne     6f
10: mov     (Attestation_data + AttestationData_slot)(%rbp), %rdx
    mov     %rdx, %rsi                      # assert data.target.epoch == compute_epoch_at_slot(data.slot)
    shr     $LOG2_SLOTS_PER_EPOCH, %rsi
    cmp     %rsi, %rcx
    jne     6f
    add     $MIN_ATTESTATION_INCLUSION_DELAY, %rdx  # assert data.slot + MIN_ATTESTATION_INCLUSION_DELAY <= state.slot
    jc      5f
    cmp     BeaconState_slot(%rbx), %rdx
    ja      6f
.if FORK < FORK_DENEB
    mov     (Attestation_data + AttestationData_slot)(%rbp), %rdx   # assert state.slot <= data.slot + SLOTS_PER_EPOCH
    add     $SLOTS_PER_EPOCH, %rdx
    jc      5f
    cmp     BeaconState_slot(%rbx), %rdx
    jb      6f
.endif
.if FORK >= FORK_ELECTRA
.if FORK >= FORK_GLOAS
    cmpq    $2, (Attestation_data + AttestationData_index)(%rbp)  # assert data.index < 2
    jae     6f
.else
    cmpq    $0, (Attestation_data + AttestationData_index)(%rbp)  # assert data.index == 0
    jne     6f
.endif
    lea     Attestation_committee_bits(%rbp), %rdi
    mov     S7(%rsp), %rsi
    call    lantern_get_committee_indices
    xor     %r14d, %r14d                    # committee_offset
    mov     S7(%rsp), %rax
    lea     LIST_FIXED(%rax), %rcx
    mov     LIST_COUNT(%rax), %rdx
    lea     (%rcx,%rdx,8), %rdx
    mov     %rdx, (L + 136)(%rsp)
    mov     %rcx, (L + 112)(%rsp)           # the cursor over committee indices
1:  mov     (L + 112)(%rsp), %rax
    cmp     (L + 136)(%rsp), %rax
    jae     3f
    mov     (%rax), %rcx
    add     $8, %rax
    mov     %rax, (L + 112)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
    mov     (L + 160)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi                      # assert committee_index < get_committee_count_per_slot(...)
    lea     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rsi
    mov     %r12, %rcx
    lea     (L + 16)(%rsp), %r8
    mov     (L + 184)(%rsp), %rdx
    mov     CONFIG_COMMITTEE_CACHE(%rdx), %rdx
    call    lantern_get_committee_count_per_slot
    test    %rax, %rax
    jnz     7f
    mov     (L + 24)(%rsp), %rcx
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    cmp     (L + 16)(%rsp), %rcx
    jae     6f
    mov     (L + 160)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi
    lea     (Attestation_data + AttestationData_slot)(%rbp), %rsi
    lea     (L + 24)(%rsp), %rdx
    mov     %r12, %r8
    mov     %r15, %r9
    mov     (L + 184)(%rsp), %rcx
    mov     CONFIG_COMMITTEE_CACHE(%rcx), %rcx
    call    lantern_get_beacon_committee
    CHECK_STATUS %r13, 7f, 8f
    PART    %rsi, %rdx, %rbp, Attestation_aggregation_bits
    mov     LIST_COUNT(%r15), %rcx
    xor     %r8d, %r8d                      # committee_attesters
2:  test    %rcx, %rcx
    jz      25f
    mov     $LANTERN_INVALID_ATTESTATION, %eax  # aggregation_bits[committee_offset + index]
    cmp     %rdx, %r14
    jae     6f
    bt      %r14, (%rsi)
    adc     $0, %r8
    inc     %r14
    dec     %rcx
    jmp     2b
25: mov     $LANTERN_INVALID_ATTESTATION, %eax
    test    %r8, %r8                        # assert len(committee_attesters) > 0
    jz      6f
    jmp     1b
3:  mov     $LANTERN_INVALID_ATTESTATION, %eax  # assert len(attestation.aggregation_bits) == committee_offset
    cmp     (Attestation_aggregation_bits + 8)(%rbp), %r14
    jne     6f
.else
    mov     (L + 160)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi                      # assert data.index < get_committee_count_per_slot(state, data.target.epoch)
    lea     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rsi
    mov     %r12, %rcx
    lea     (L + 16)(%rsp), %r8
    mov     (L + 184)(%rsp), %rdx
    mov     CONFIG_COMMITTEE_CACHE(%rdx), %rdx
    call    lantern_get_committee_count_per_slot
    test    %rax, %rax
    jnz     7f
    mov     (Attestation_data + AttestationData_index)(%rbp), %rcx
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    cmp     (L + 16)(%rsp), %rcx
    jae     6f
    mov     (L + 160)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi                      # committee = get_beacon_committee(state, data.slot, data.index)
    lea     (Attestation_data + AttestationData_slot)(%rbp), %rsi
    lea     (Attestation_data + AttestationData_index)(%rbp), %rdx
    mov     %r12, %r8
    mov     %r15, %r9
    mov     (L + 184)(%rsp), %rcx
    mov     CONFIG_COMMITTEE_CACHE(%rcx), %rcx
    call    lantern_get_beacon_committee
    CHECK_STATUS %r13, 7f, 8f
    mov     $LANTERN_INVALID_ATTESTATION, %eax  # assert len(attestation.aggregation_bits) == len(committee)
    mov     LIST_COUNT(%r15), %rcx
    cmp     (Attestation_aggregation_bits + 8)(%rbp), %rcx
    jne     6f
.endif
    mov     BeaconState_slot(%rbx), %rax
    sub     (Attestation_data + AttestationData_slot)(%rbp), %rax
    mov     %rax, (L + 32)(%rsp)
    movq    $FLAGS_BYTES, (L + 48)(%rsp)
    mov     %rbx, %rdi                      # participation_flag_indices
    lea     Attestation_data(%rbp), %rsi
    lea     (L + 32)(%rsp), %rdx
.if FORK >= FORK_GLOAS
    mov     (L + 200)(%rsp), %rcx
    lea     (L + 48)(%rsp), %r8
.else
    lea     (L + 48)(%rsp), %rcx
.endif
    call    lantern_get_attestation_participation_flag_indices
    CHECK_STATUS %r13, 7f, 8f
    mov     (L + 160)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi                      # assert is_valid_indexed_attestation(state, get_indexed_attestation(...))
    mov     %rbp, %rsi
    mov     %r12, %rcx
    mov     (L + 144)(%rsp), %r8
    mov     (L + 184)(%rsp), %rdx
    mov     CONFIG_COMMITTEE_CACHE(%rdx), %rdx
    call    lantern_get_indexed_attestation
    CHECK_STATUS %r13, 7f, 8f
    mov     (L + 160)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi
    mov     (L + 144)(%rsp), %rsi
    mov     %r12, %rcx
    lea     (L + 40)(%rsp), %r8
    mov     (L + 184)(%rsp), %rdx
    mov     CONFIG_COMMITTEE_CACHE(%rdx), %r10
    mov     CONFIG_PUBKEY_CACHE(%rdx), %rdx
    mov     %rbp, %r9
    call    lantern_indexed_attestation_valid
    CHECK_STATUS %r13, 7f, 8f
    mov     $LANTERN_INVALID_ATTESTATION, %eax
    cmpq    $0, (L + 40)(%rsp)
    je      6f
    mov     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rax
    cmp     (L + 8)(%rsp), %rax
    jne     31f
    PART    %rax, %rcx, %rbx, BeaconState_current_epoch_participation
    jmp     32f
31: PART    %rax, %rcx, %rbx, BeaconState_previous_epoch_participation
32: mov     %rax, (L + 168)(%rsp)
.if FORK >= FORK_GLOAS
    mov     (Attestation_data + AttestationData_slot)(%rbp), %rax
    and     $(SLOTS_PER_EPOCH - 1), %eax
    lea     SLOTS_PER_EPOCH(%rax), %rcx
    mov     (Attestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rdx
    cmp     (L + 8)(%rsp), %rdx             # payment: builder_pending_payments[SLOTS_PER_EPOCH + data.slot % SLOTS_PER_EPOCH]
    cmove   %rcx, %rax                      # when the target is the current epoch, else [data.slot % SLOTS_PER_EPOCH]
    imul    $BuilderPendingPayment__mem, %rax, %rax
    lea     BeaconState_builder_pending_payments(%rbx,%rax), %rax
    mov     %rax, (L + 208)(%rsp)
    cmpq    $0, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_amount)(%rax)
    jne     33f
    movq    $0, (L + 208)(%rsp)             # payment.withdrawal.amount > 0
    jmp     34f
33: mov     %rbx, %rdi                      # is_attestation_same_slot(state, data)
    lea     Attestation_data(%rbp), %rsi
    lea     (L + 216)(%rsp), %rdx
    call    lantern_is_attestation_same_slot
    CHECK_STATUS %r13, 7f, 8f
    cmpq    $0, (L + 216)(%rsp)
    jne     34f
    movq    $0, (L + 208)(%rsp)
34:
.endif
    mov     (L + 160)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi                      # for index in get_attesting_indices(state, attestation)
    mov     %rbp, %rsi
    mov     %r12, %rcx
    mov     (L + 152)(%rsp), %r8
    mov     (L + 184)(%rsp), %rdx
    mov     CONFIG_COMMITTEE_CACHE(%rdx), %rdx
    call    lantern_get_attesting_indices
    CHECK_STATUS %r13, 7f, 8f
    mov     (L + 160)(%rsp), %rax
    mov     %rax, (%r12)
    mov     (L + 192)(%rsp), %rax           # get_base_reward's factor: once for every attestation of the block
    mov     (%rax), %rax
    mov     %rax, (L + 176)(%rsp)
    test    %rax, %rax
    jnz     47f
    mov     %rbx, %rdi
    mov     %r12, %rsi
    lea     (L + 176)(%rsp), %rdx
    call    lantern_get_base_reward_per_increment
    test    %rax, %rax
    jnz     7f
    mov     (L + 192)(%rsp), %rax
    mov     (L + 176)(%rsp), %rcx
    mov     %rcx, (%rax)
47:
    movq    $0, (L + 120)(%rsp)
    mov     (L + 152)(%rsp), %rax           # the attesting list; the committee indices are done
    lea     LIST_FIXED(%rax), %r15
    mov     LIST_COUNT(%rax), %rcx
    lea     (%r15,%rcx,8), %rcx
    mov     %rcx, (L + 136)(%rsp)
4:  cmp     (L + 136)(%rsp), %r15
    jae     45f
    mov     (%r15), %rax
    add     $8, %r15
    mov     %rax, (L + 112)(%rsp)
.if FORK >= FORK_GLOAS
    mov     (L + 168)(%rsp), %rcx           # had_no_participation = epoch_participation[index] == 0
    xor     %edx, %edx
    cmpb    $0, (%rcx,%rax)
    sete    %dl
    mov     %rdx, (L + 216)(%rsp)
    movq    $0, (L + 224)(%rsp)             # will_set_new_flag = False
.endif
    xor     %r14d, %r14d                    # for flag_index, weight in enumerate(PARTICIPATION_FLAG_WEIGHTS)
41: cmp     $3, %r14
.if FORK >= FORK_GLOAS
    jae     46f
.else
    jae     4b
.endif
    mov     (L + 48 + LIST_COUNT)(%rsp), %rcx   # flag_index in participation_flag_indices
    lea     (L + 48 + LIST_FIXED)(%rsp), %rdx
42: test    %rcx, %rcx
    jz      44f
    cmp     (%rdx), %r14
    je      43f
    add     $8, %rdx
    dec     %rcx
    jmp     42b
43: mov     %r14, (L + 128)(%rsp)
    mov     (L + 168)(%rsp), %rdi           # and not has_flag(epoch_participation[index], flag_index)
    add     (L + 112)(%rsp), %rdi
    lea     (L + 128)(%rsp), %rsi
    lea     (L + 40)(%rsp), %rdx
    call    lantern_has_flag
    cmpq    $0, (L + 40)(%rsp)
    jne     44f
    mov     (L + 168)(%rsp), %rdi           # epoch_participation[index] = add_flag(...)
    add     (L + 112)(%rsp), %rdi
    lea     (L + 128)(%rsp), %rsi
    mov     %rdi, %rdx
    call    lantern_add_flag
    PART    %rcx, %rdx, %rbx, BeaconState_validators
    mov     (L + 112)(%rsp), %rax           # proposer_reward_numerator += get_base_reward(state, index) * weight
    shl     $7, %rax
    mov     Validator_effective_balance(%rcx,%rax), %rax
    xor     %edx, %edx
    mov     $EFFECTIVE_BALANCE_INCREMENT, %ecx
    div     %rcx                            # increments * base_reward_per_increment
    imul    (L + 176)(%rsp), %rax
    mov     %rax, (L + 104)(%rsp)
    mov     $TIMELY_SOURCE_WEIGHT, %eax     # the source and head weights are equal
    mov     $TIMELY_TARGET_WEIGHT, %ecx
    cmp     $TIMELY_TARGET_FLAG_INDEX, %r14
    cmove   %rcx, %rax
    imul    (L + 104)(%rsp), %rax
    add     %rax, (L + 120)(%rsp)
    jc      5f
.if FORK >= FORK_GLOAS
    movq    $1, (L + 224)(%rsp)             # will_set_new_flag = True
.endif
44: inc     %r14
    jmp     41b
.if FORK >= FORK_GLOAS
46: mov     (L + 216)(%rsp), %rax           # will_set_new_flag and had_no_participation
    and     (L + 224)(%rsp), %rax
    jz      4b
    mov     (L + 208)(%rsp), %rcx           # and is_attestation_same_slot and payment.withdrawal.amount > 0
    test    %rcx, %rcx
    jz      4b
    PART    %rdx, %rax, %rbx, BeaconState_validators   # payment.weight += state.validators[index].effective_balance
    mov     (L + 112)(%rsp), %rax
    shl     $7, %rax
    mov     Validator_effective_balance(%rdx,%rax), %rax
    mov     BuilderPendingPayment_weight(%rcx), %rdx
    add     %rax, %rdx
    jc      5f
    mov     %rdx, BuilderPendingPayment_weight(%rcx)
    jmp     4b
.endif
45: mov     (L + 120)(%rsp), %rax           # proposer_reward = numerator // proposer_reward_denominator
    mov     $((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT), %ecx
    xor     %edx, %edx
    div     %rcx
    mov     %rax, (L + 120)(%rsp)
.if FORK >= FORK_FULU
    mov     %rbx, %rdi
    lea     (L + 96)(%rsp), %rsi
    call    lantern_get_beacon_proposer_index
.else
    mov     (L + 160)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    lea     (L + 96)(%rsp), %rdx
    call    lantern_get_beacon_proposer_index
    test    %rax, %rax
    jnz     7f
.endif
    mov     %rbx, %rdi
    lea     (L + 96)(%rsp), %rsi
    lea     (L + 120)(%rsp), %rdx
    call    lantern_increase_balance
8:  xor     %eax, %eax
7:  LEAVE MEMO_LOCALS
5:  mov     $LANTERN_INVALID_OVERFLOW, %eax
6:  mov     %rax, (%r13)
    xor     %eax, %eax
    LEAVE MEMO_LOCALS
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE MEMO_LOCALS
END_FUNCTION lantern_attestation_memo
.endif

.if FORK >= FORK_GLOAS
/* ---------------------------------------------------------------- Payload timeliness committees */

/* An IndexedPayloadAttestation of PTC_SIZE indices; the BlsPublicKeyList of PTC_SIZE keys. */
.set PAYLOAD_INDEXED_BYTES, (IndexedPayloadAttestation__fixed + 8 * PTC_SIZE + 7) / 8 * 8
.set PAYLOAD_KEYS_BYTES, (24 + 48 * PTC_SIZE + 7) / 8 * 8

/*
 * rbx state, rbp slot, r12 cache, r13 scratch, r14 out, r15 scratch size, S7 the seventh argument
 * of the selection, S8 indices, S9 committee, S10 committee index. Locals: L epoch, L+8 domain type,
 * L+16 message (seed, slot), L+56 the seed (32), L+88 committees per slot, L+96 committee index,
 * L+104 slot, L+112 size, L+120 shuffle_indices.
 */
SPEC_FUNCTION compute_ptc
    ENTER 128
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    NEED_SCRATCH %r13, %rbx, 4, 9f
    mov     (%r13), %r15
    mov     (BeaconState_validators + 8)(%rbx), %rcx
    SCRATCH_LIST %rax, %r13, %r15, 0, %rcx  # indices: the committees of the slot, in order
    mov     %rax, S8(%rsp)
    SCRATCH_LIST %rax, %r13, %r15, 1, %rcx
    mov     %rax, S9(%rsp)
    mov     S8(%rsp), %rax
    movq    $LIST_FIXED, LIST_OFFSET(%rax)
    movq    $0, LIST_COUNT(%rax)
    mov     %rbp, (L + 104)(%rsp)
    mov     %rbp, %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax     # epoch = compute_epoch_at_slot(slot)
    mov     %rax, L(%rsp)
    movl    $DOMAIN_PTC_ATTESTER, (L + 8)(%rsp)
    mov     %rbx, %rdi                      # seed = sha256(get_seed(state, epoch, DOMAIN_PTC_ATTESTER) + uint_to_bytes(slot))
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    lea     (L + 16)(%rsp), %rcx
    call    lantern_get_seed
    test    %rax, %rax
    jnz     7f
    mov     %rbp, (L + 48)(%rsp)
    lea     (L + 16)(%rsp), %rdi
    ADDRESS %rsi, .Lsha256_length_40
    lea     (L + 56)(%rsp), %rdx
    call    lantern_sha256_short
    mov     (BeaconState_validators + 8)(%rbx), %rax
    SCRATCH_GIVE %r13, %r15, 2, %rax
    mov     %rbx, %rdi                      # committees_per_slot = get_committee_count_per_slot(state, epoch)
    lea     L(%rsp), %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    lea     (L + 88)(%rsp), %r8
    call    lantern_get_committee_count_per_slot
    test    %rax, %rax
    jnz     7f
    movq    $0, S10(%rsp)
1:  mov     S10(%rsp), %rax
    cmp     (L + 88)(%rsp), %rax
    jae     2f
    mov     %rax, (L + 96)(%rsp)
    mov     (BeaconState_validators + 8)(%rbx), %rax
    SCRATCH_GIVE %r13, %r15, 2, %rax
    mov     %rbx, %rdi                      # committee = get_beacon_committee(state, slot, CommitteeIndex(i))
    lea     (L + 104)(%rsp), %rsi
    lea     (L + 96)(%rsp), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    mov     S9(%rsp), %r9
    call    lantern_get_beacon_committee
    test    %rax, %rax
    jnz     7f
    mov     S8(%rsp), %rax                  # indices.extend(committee)
    mov     S9(%rsp), %rsi
    mov     LIST_COUNT(%rax), %rcx
    mov     LIST_COUNT(%rsi), %rdx
    lea     (%rcx,%rdx), %r8
    mov     %r8, LIST_COUNT(%rax)
    lea     LIST_FIXED(%rax,%rcx,8), %rdi
    add     LIST_OFFSET(%rsi), %rsi
    shl     $3, %rdx
    call    lantern_copy
    incq    S10(%rsp)
    jmp     1b
2:  mov     (BeaconState_validators + 8)(%rbx), %rax
    SCRATCH_GIVE %r13, %r15, 2, %rax
    movq    $PTC_SIZE, (L + 112)(%rsp)      # compute_balance_weighted_selection(state, indices, seed, PTC_SIZE, False)
    movq    $0, (L + 120)(%rsp)
    mov     %rbx, %rdi
    mov     S8(%rsp), %rsi
    lea     (L + 56)(%rsp), %rdx
    lea     (L + 112)(%rsp), %rcx
    lea     (L + 120)(%rsp), %r8
    mov     %r13, %r9
    mov     %r14, S7(%rsp)                  # out: the seventh argument, at the stack pointer
    call    lantern_compute_balance_weighted_selection
7:  mov     %r15, (%r13)
    LEAVE 128
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 128
SPEC_END compute_ptc

/*
 * Read the state slot, requested slot, Gloas epoch and log2 slots per epoch.
 * Write the window position and any protocol rejection. The caller owns the window.
 */
LOCAL_FUNCTION lantern_ptc_at
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r8
    mov     8(%rdi), %rdx
    mov     16(%rdi), %rax
    mov     24(%rdi), %rcx
    /* Slot minus the start of the current epoch, plus one epoch. */
    shr     %cl, %r8
    mov     %r8, %r10
    shl     %cl, %r8
    mov     %rdx, %r9
    sub     %r8, %rdx
    mov     $1, %r8d
    shl     %cl, %r8
    add     %r8, %rdx
    /* Check the unsigned Gloas fork epoch, including the high half of u64. */
    mov     %r9, %r8
    shr     %cl, %r8
    mov     %r8, %r9
    sub     %rax, %r9
    or      %rax, %r9
    /* The window spans epoch differences -1, 0 and 1. */
    add     $1, %r8
    sub     %r10, %r8
    or      %r8, %r9
    mov     $2, %r10d
    sub     %r8, %r10
    or      %r10, %r9
    shr     $63, %r9
    /* Return either the position or the rejection code, with the other word zero. */
    mov     $0, %eax
    sub     %r9, %rax
    mov     $1, %r10d
    sub     %r10, %r9
    and     %r9, %rdx
    mov     $71, %ecx
    and     %rcx, %rax
    mov     %rax, %r9
    mov     %rdx, (%rsi)
    mov     %r9, 8(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_ptc_at

/* Caller workspace: query (32), position and rejection (16), saved state (8).
 * Compute a committee address from the position. Only use it on acceptance. */
.macro PTC_ADDRESS base
    mov     %rdi, (\base + 48)(%rsp)
    mov     BeaconState_slot(%rdi), %rax
    mov     %rax, (\base)(%rsp)
    mov     %rsi, (\base + 8)(%rsp)
    mov     CONFIG_GLOAS_FORK_EPOCH(%rdx), %rax
    mov     %rax, (\base + 16)(%rsp)
    movq    $LOG2_SLOTS_PER_EPOCH, (\base + 24)(%rsp)
    lea     (\base)(%rsp), %rdi
    lea     (\base + 32)(%rsp), %rsi
    call    lantern_ptc_at
    mov     (\base + 48)(%rsp), %rdi
    mov     (\base + 32)(%rsp), %rsi
    mov     (\base + 40)(%rsp), %rax
    imul    $PayloadTimelinessCommittee__mem, %rsi, %rsi
    lea     BeaconState_ptc_window(%rdi,%rsi), %rsi
.endm

/* The unsigned epoch difference plus one selects one of three rows
 * of slots. An earlier epoch wraps above the upper bound. */
.if PTC_SIZE == 512
.set PTC_ROW_SHIFT, 12
.else
.set PTC_ROW_SHIFT, 7
.endif
.if PayloadTimelinessCommittee__mem != (1 << PTC_ROW_SHIFT) || MIN_SEED_LOOKAHEAD != 1
.error "unexpected PTC window geometry"
.endif
SPEC_LEAF get_ptc
    mov     (%rsi), %r8
    mov     BeaconState_slot(%rdi), %r9
    mov     CONFIG_GLOAS_FORK_EPOCH(%rdx), %r10
    mov     %r8, %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %r9
    cmp     %r10, %rax
    jb      9f
    add     $1, %rax
    sub     %r9, %rax
    cmp     $3, %rax
    jae     9f
    shl     $LOG2_SLOTS_PER_EPOCH, %rax
    and     $(SLOTS_PER_EPOCH - 1), %r8
    add     %r8, %rax
    shl     $PTC_ROW_SHIFT, %rax
    add     %rdi, %rax
    add     $BeaconState_ptc_window, %rax
    mov     %rax, %rsi
    mov     %rcx, %rdi
    mov     $PayloadTimelinessCommittee__mem, %ecx
    rep movsb
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_INVALID_PTC_SLOT, %eax
    ret
SPEC_END get_ptc

/* rbx payload attestation, rbp out, r12 the committee, r13 index, r14 the cursor of attesting_indices. */
SPEC_FUNCTION get_indexed_payload_attestation
    ENTER 80
    mov     %rsi, %rbx
    mov     %rcx, %rbp
    MOVQ    %rax, IndexedPayloadAttestation__fixed + 8 * PTC_SIZE
    cmp     %rax, (%rbp)
    jb      9f
    mov     (PayloadAttestation_data + PayloadAttestationData_slot)(%rbx), %rsi
    PTC_ADDRESS 48
    test    %rax, %rax
    jnz     7f
    mov     %rsi, %r12
    lea     IndexedPayloadAttestation__fixed(%rbp), %r14
    xor     %r13d, %r13d
1:  cmp     $PTC_SIZE, %r13                 # validator_index for index, validator_index in enumerate(ptc) if bits[index]
    jae     2f
    bt      %r13, PayloadAttestation_aggregation_bits(%rbx)
    jnc     11f
    mov     (%r12,%r13,8), %rax
    mov     %rax, (%r14)
    add     $8, %r14
11: inc     %r13
    jmp     1b
2:  lea     IndexedPayloadAttestation__fixed(%rbp), %rdi
    mov     %r14, %rsi
    sub     %rdi, %rsi
    shr     $3, %rsi
    movq    $IndexedPayloadAttestation__fixed, IndexedPayloadAttestation_attesting_indices(%rbp)
    mov     %rsi, (IndexedPayloadAttestation_attesting_indices + 8)(%rbp)
    lea     (IndexedPayloadAttestation_attesting_indices + 8)(%rbp), %rsi
    call    lantern_sort_u64                # sorted(attesting_indices)
    lea     IndexedPayloadAttestation_data(%rbp), %rdi
    lea     PayloadAttestation_data(%rbx), %rsi
    mov     $PayloadAttestationData__mem, %edx
    call    lantern_copy
    lea     IndexedPayloadAttestation_signature(%rbp), %rdi
    lea     PayloadAttestation_signature(%rbx), %rsi
    mov     $96, %edx
    call    lantern_copy
    xor     %eax, %eax
7:  LEAVE 80
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 80
SPEC_END get_indexed_payload_attestation

/*
 * rbx state, rbp indexed payload attestation, r12 scratch, r13 out, r14 indices, r15 count, S7 keys
 * (a BlsPublicKeyList) or the seventh argument of the cached check, S8 cache: 0 when it has no
 * entry of the largest index. Locals: L domain type, L+8 epoch, L+16 domain (32), L+48 message
 * (24 + 32, the signing root at L+72).
 */
.if IndexedPayloadAttestation_attesting_indices != CRYPTO_BLS_LIST_OFFSET
.error "an IndexedPayloadAttestation must read as a BlsIndexList of its attesting indices"
.endif
SPEC_FUNCTION is_valid_indexed_payload_attestation
    ENTER 112
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, S8(%rsp)
    mov     %rcx, %r12
    mov     %r8, %r13
    movq    $0, (%r13)
    PART    %r14, %r15, %rbp, IndexedPayloadAttestation_attesting_indices
    test    %r15, %r15                      # len(indices) == 0: False
    jz      8f
    mov     $1, %eax                        # list(indices) != sorted(indices): False
1:  cmp     %r15, %rax
    jae     2f
    mov     -8(%r14,%rax,8), %rcx
    cmp     %rcx, (%r14,%rax,8)
    jb      8f
    inc     %rax
    jmp     1b
2:  mov     -8(%r14,%r15,8), %rax           # the largest index names a validator
    cmp     (BeaconState_validators + 8)(%rbx), %rax
    jae     6f
    mov     S8(%rsp), %rcx                  # with a cache that has an entry of every index: no list of keys
    test    %rcx, %rcx
    jz      31f
    cmp     CRYPTO_BLS_CACHE_COUNT(%rcx), %rax
    jb      4f
    movq    $0, S8(%rsp)
31: imul    $48, %r15, %rax                 # pubkeys: a BlsPublicKeyList at the end of scratch
    add     $(24 + 7), %rax
    and     $-8, %rax
    mov     (%r12), %rcx
    MOVQ    %rdx, LANTERN_SCRATCH_FIXED
    add     %rax, %rdx
    cmp     %rdx, %rcx
    jb      9f
    sub     %rax, %rcx
    lea     (%r12,%rcx), %rdx
    mov     %rdx, S7(%rsp)
    mov     %rax, (%rdx)
    movq    $24, 8(%rdx)
    mov     %r15, 16(%rdx)
    mov     %rcx, (%r12)
    lea     24(%rdx), %rdi
    mov     BeaconState_validators(%rbx), %r8
    add     %rbx, %r8
    xor     %ecx, %ecx
3:  cmp     %r15, %rcx
    jae     4f
    mov     (%r14,%rcx,8), %rax
    shl     $7, %rax
    add     %r8, %rax
    movdqu  Validator_pubkey(%rax), %xmm0
    movdqu  (Validator_pubkey + 16)(%rax), %xmm1
    movdqu  (Validator_pubkey + 32)(%rax), %xmm2
    movdqu  %xmm0, (%rdi)
    movdqu  %xmm1, 16(%rdi)
    movdqu  %xmm2, 32(%rdi)
    add     $48, %rdi
    inc     %rcx
    jmp     3b
4:  movl    $DOMAIN_PTC_ATTESTER, L(%rsp)   # domain = get_domain(state, DOMAIN_PTC_ATTESTER, compute_epoch_at_slot(data.slot))
    mov     (IndexedPayloadAttestation_data + PayloadAttestationData_slot)(%rbp), %rax
    shr     $LOG2_SLOTS_PER_EPOCH, %rax
    mov     %rax, (L + 8)(%rsp)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 16)(%rsp), %r8
    call    lantern_get_domain
    test    %rax, %rax
    jnz     7f
    ADDRESS %rdi, lantern_type_PayloadAttestationData
    lea     IndexedPayloadAttestation_data(%rbp), %rsi
    lea     (L + 16)(%rsp), %rdx
    mov     %r12, %rcx
    lea     (L + 72)(%rsp), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     7f
    movq    $56, (L + 48)(%rsp)
    movq    $24, (L + 56)(%rsp)
    movq    $32, (L + 64)(%rsp)
    cmpq    $0, S8(%rsp)
    jne     40f
    mov     S7(%rsp), %rdi                  # bls.FastAggregateVerify(pubkeys, signing_root, signature)
    lea     (L + 48)(%rsp), %rsi
    lea     IndexedPayloadAttestation_signature(%rbp), %rdx
    mov     %r12, %rcx
    mov     %r13, %r8
    CALL_GLOBAL crypto_bls_fast_aggregate_verify
7:  LEAVE 112
8:  xor     %eax, %eax
    LEAVE 112
6:  mov     $LANTERN_INVALID_VALIDATOR_INDEX, %eax
    LEAVE 112
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 112
40: mov     BeaconState_validators(%rbx), %rdi  # the keys: the validators' pubkeys
    add     %rbx, %rdi
    add     $Validator_pubkey, %rdi
    mov     %rbp, %rsi                      # the indices: the indexed payload attestation, as a BlsIndexList
    mov     S8(%rsp), %rdx
    lea     (L + 48)(%rsp), %rcx
    lea     IndexedPayloadAttestation_signature(%rbp), %r8
    mov     %r12, %r9
    mov     %r13, S7(%rsp)                  # valid: the 7th argument, at the stack pointer
    CALL_GLOBAL crypto_bls_fast_aggregate_verify_cached
    LEAVE 112
SPEC_END is_valid_indexed_payload_attestation

/*
 * rbx state, rbp payload attestation, r12 config, r13 scratch, r14 result, r15 scratch size,
 * S7 the indexed payload attestation. Locals: L valid.
 */
SPEC_FUNCTION process_payload_attestation
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     %r8, %r14
    NEED_SCRATCH_B %r13, %rbx, 0, PAYLOAD_INDEXED_BYTES + PAYLOAD_KEYS_BYTES, 9f
    movq    $0, (%r14)
    mov     (%r13), %r15
    mov     $LANTERN_INVALID_PAYLOAD_ATTESTATION, %eax
    lea     (PayloadAttestation_data + PayloadAttestationData_beacon_block_root)(%rbp), %rcx
    lea     (BeaconState_latest_block_header + BeaconBlockHeader_parent_root)(%rbx), %rdx
    NE32    %rcx, %rdx, 6f                  # assert data.beacon_block_root == state.latest_block_header.parent_root
    mov     (PayloadAttestation_data + PayloadAttestationData_slot)(%rbp), %rcx
    add     $1, %rcx
    jc      6f
    cmp     BeaconState_slot(%rbx), %rcx    # assert data.slot + 1 == state.slot
    jne     6f
    MOVQ    %rcx, PAYLOAD_INDEXED_BYTES     # the indexed payload attestation: at the end of scratch
    mov     %r15, %rdx
    sub     %rcx, %rdx
    lea     (%r13,%rdx), %rax
    mov     %rax, S7(%rsp)
    mov     %rcx, (%rax)
    mov     %rdx, (%r13)
    mov     %rbx, %rdi                      # indexed_payload_attestation = get_indexed_payload_attestation(state, payload_attestation)
    mov     %rbp, %rsi
    mov     %r12, %rdx
    mov     S7(%rsp), %rcx
    call    lantern_get_indexed_payload_attestation
    CHECK_STATUS %r14, 7f, 8f
    mov     %rbx, %rdi                      # assert is_valid_indexed_payload_attestation(state, indexed_payload_attestation)
    mov     S7(%rsp), %rsi
    mov     CONFIG_PUBKEY_CACHE(%r12), %rdx
    mov     %r13, %rcx
    lea     L(%rsp), %r8
    call    lantern_is_valid_indexed_payload_attestation
    CHECK_STATUS %r14, 7f, 8f
    mov     $LANTERN_INVALID_PAYLOAD_ATTESTATION, %eax
    cmpq    $0, L(%rsp)
    je      6f
8:  xor     %eax, %eax
7:  mov     %r15, (%r13)
    LEAVE 16
6:  mov     %rax, (%r14)
    jmp     8b
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
SPEC_END process_payload_attestation
.endif

.if TIMELY_SOURCE_WEIGHT != TIMELY_HEAD_WEIGHT
.error "lantern_process_attestation takes the source weight for the head flag"
.endif

/*
 * (state, block, config, scratch) -> rax = LANTERN_OK: block-processing.md. The SigTable entry of each of the
 * block's attestations, then their checks at once on the pool. rbx state, rbp an attestation, r12 scratch,
 * r13 the SigTable, r14 the PubkeyCache, r15 the BlockSigs record. Locals: L config, L+24 the attestations
 * left, L+32 the entries, L+40 the pool, L+48 the front's size, L+56 the next IndexedAttestation, L+64 the
 * jobs, L+72 the scratch's size, L+80 the ShellJob.
 */
LOCAL_FUNCTION lantern_block_sigs
    ENTER 112
    mov     %rdi, %rbx
    PART    %rbp, %rax, %rsi, BeaconBlock_body
    mov     %rdx, L(%rsp)
    mov     %rcx, %r12
    mov     (%r12), %rax
    mov     %rax, (L + 72)(%rsp)
    mov     CONFIG_PUBKEY_CACHE(%rdx), %r14 # a PubkeyCache, and a pool with workers
    test    %r14, %r14
    jz      99f
    mov     CONFIG_STATE_CACHE(%rdx), %rax
    test    %rax, %rax
    jz      99f
    mov     StateCache_pool(%rax), %rax
    test    %rax, %rax
    jz      99f
    mov     %rax, (L + 40)(%rsp)
    mov     ShellPool_workers(%rax), %rcx
    test    %rcx, %rcx
    jz      99f
    lea     PUBKEY_SIGS(%r14), %r13
    PART    %rax, %rdx, %rbp, BeaconBlockBody_attestations
    mov     %rax, %rbp
    mov     %rdx, (L + 24)(%rsp)
    cmp     $2, %rdx
    jb      99f
    inc     %rcx                            # the jobs: of the workers + 1, the attestations, BLOCK_SIG_JOBS, the fewest
    cmp     %rdx, %rcx
    cmova   %rdx, %rcx
    mov     $BLOCK_SIG_JOBS, %eax
    cmp     %rax, %rcx
    cmova   %rax, %rcx
    mov     %rcx, (L + 64)(%rsp)
    imul    $BLOCK_SIG_SCRATCH, %rcx, %r8   # the region: the record and scratches, the pairs, an IndexedAttestation of each
    add     $BlockSigs_scratch, %r8
    mov     %rdx, %rax
    shl     $4, %rax
    add     %rax, %r8
    mov     %rbp, %r9
    mov     %rdx, %r10
1:  test    %r10, %r10
    jz      2f
    mov     (Attestation_aggregation_bits + 8)(%r9), %rax
    lea     (IndexedAttestation__fixed + 7)(,%rax,8), %rax
    and     $-8, %rax
    add     %rax, %r8
    add     (%r9), %r9
    dec     %r10
    jmp     1b
2:  mov     (L + 72)(%rsp), %rax            # the front keeps LANTERN_SCRATCH_FIXED bytes at least
    and     $-8, %rax
    MOVQ    %rcx, LANTERN_SCRATCH_FIXED
    add     %r8, %rcx
    cmp     %rcx, %rax
    jb      99f
    sub     %r8, %rax
    mov     %rax, (L + 48)(%rsp)
    lea     (%r12,%rax), %r15
    mov     %r13, BlockSigs_table(%r15)
    mov     (L + 64)(%rsp), %rcx
    mov     %rcx, BlockSigs_jobs(%r15)
    mov     BeaconState_validators(%rbx), %rax
    lea     Validator_pubkey(%rbx,%rax), %rax
    mov     %rax, BlockSigs_keys(%r15)
    mov     %r14, BlockSigs_cache(%r15)
    imul    $BLOCK_SIG_SCRATCH, %rcx, %rax
    lea     BlockSigs_scratch(%r15,%rax), %rax
    mov     %rax, BlockSigs_pairs(%r15)
    mov     (L + 24)(%rsp), %rcx
    shl     $4, %rcx
    add     %rcx, %rax
    mov     %rax, (L + 56)(%rsp)
    movq    $0, (L + 32)(%rsp)
3:  cmpq    $0, (L + 24)(%rsp)              # each attestation: its IndexedAttestation, sized by its bits
    je      6f
    mov     (L + 56)(%rsp), %r8
    mov     (Attestation_aggregation_bits + 8)(%rbp), %rax
    lea     (IndexedAttestation__fixed + 7)(,%rax,8), %rax
    and     $-8, %rax
    mov     %rax, (%r8)
    mov     (L + 48)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi
    mov     %rbp, %rsi
    mov     L(%rsp), %rdx
    mov     CONFIG_COMMITTEE_CACHE(%rdx), %rdx
    mov     %r12, %rcx
    call    lantern_get_indexed_attestation
    test    %rax, %rax
    jnz     5f
    mov     (L + 56)(%rsp), %r9             # its indices: some, each below the cache's count and the validators
    mov     IndexedAttestation_attesting_indices(%r9), %rsi
    add     %r9, %rsi
    mov     (IndexedAttestation_attesting_indices + 8)(%r9), %rdx
    test    %rdx, %rdx
    jz      5f
    mov     CRYPTO_BLS_CACHE_COUNT(%r14), %r10
    mov     (BeaconState_validators + 8)(%rbx), %rax
    cmp     %rax, %r10
    cmova   %rax, %r10
    xor     %ecx, %ecx
31: cmp     %rdx, %rcx
    jae     32f
    cmp     %r10, (%rsi,%rcx,8)
    jae     5f
    inc     %rcx
    jmp     31b
32: imul    $48, %rdx, %rax                 # room for its entry: else no entry of it
    add     $SigEntry_key, %rax
    add     SigTable_used(%r13), %rax
    cmp     SigTable_room(%r13), %rax
    ja      5f
    mov     BlockSigs_keys(%r15), %rdi      # each key's cache entry holding it: the jobs only read the cache
    mov     %r14, %rcx
    call    lantern_block_sig_keys
    test    %rax, %rax
    jnz     5f
    mov     (L + 48)(%rsp), %rax
    mov     %rax, (%r12)
    mov     %rbx, %rdi                      # its entry, after the others
    mov     (L + 56)(%rsp), %rsi
    mov     SigTable_used(%r13), %rdx
    lea     SigTable_entries(%r13,%rdx), %rdx
    mov     %r12, %rcx
    call    lantern_block_sig_entry
    test    %rax, %rax
    jnz     5f
    mov     SigTable_used(%r13), %rax
    lea     SigTable_entries(%r13,%rax), %rdx
    mov     (L + 56)(%rsp), %rsi
    mov     (L + 32)(%rsp), %rcx
    shl     $4, %rcx
    add     BlockSigs_pairs(%r15), %rcx
    mov     %rdx, (%rcx)
    mov     %rsi, 8(%rcx)
    imul    $48, SigEntry_keys(%rdx), %rcx
    add     $SigEntry_key, %rcx
    add     %rcx, SigTable_used(%r13)
    mov     (%rsi), %rax
    add     %rax, (L + 56)(%rsp)
    incq    (L + 32)(%rsp)
5:  add     (%rbp), %rbp
    decq    (L + 24)(%rsp)
    jmp     3b
6:  mov     (L + 32)(%rsp), %rax            # two or more entries: the jobs
    cmp     $2, %rax
    jb      99f
    mov     %rax, BlockSigs_count(%r15)
    movq    $0, BlockSigs_next(%r15)
    mov     BlockSigs_pairs(%r15), %r8      # the pairs, most keys first: an insertion sort
    mov     $1, %r9d
61: cmp     %rax, %r9
    jae     64f
    mov     %r9, %r10
    shl     $4, %r10
    add     %r8, %r10
    mov     (%r10), %rsi
    mov     8(%r10), %rdi
    mov     SigEntry_keys(%rsi), %r11
62: cmp     %r8, %r10
    jbe     63f
    mov     -16(%r10), %rcx
    cmp     %r11, SigEntry_keys(%rcx)
    jae     63f
    mov     %rcx, (%r10)
    mov     -8(%r10), %rcx
    mov     %rcx, 8(%r10)
    sub     $16, %r10
    jmp     62b
63: mov     %rsi, (%r10)
    mov     %rdi, 8(%r10)
    inc     %r9
    jmp     61b
64:
    mov     BlockSigs_jobs(%r15), %rcx
    cmp     %rax, %rcx
    cmova   %rax, %rcx
    mov     %rcx, BlockSigs_jobs(%r15)
    ADDRESS %rax, lantern_block_sig_job
    mov     %rax, (L + 80)(%rsp)
    mov     %r15, (L + 88)(%rsp)
    mov     %rcx, (L + 96)(%rsp)
    mov     (L + 40)(%rsp), %rdi
    lea     (L + 80)(%rsp), %rsi
    CALL_GLOBAL lantern_shell_pool_run
99: mov     (L + 72)(%rsp), %rax
    mov     %rax, (%r12)
    xor     %eax, %eax
    LEAVE 112
END_FUNCTION lantern_block_sigs

/*
 * rax = 0 when the PubkeyCache rcx entry of each of the rdx indices at rsi holds its key (key i at rdi + 128 i),
 * after crypto_bls_key_cache_fill of those that did not; else its status. rbx keys, rbp the next index,
 * r12 those left, r13 the cache, r14 an index, r15 its entry.
 */
LOCAL_FUNCTION lantern_block_sig_keys
    ENTER 0
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
1:  test    %r12, %r12
    jz      8f
    mov     (%rbp), %r14
    add     $8, %rbp
    imul    $CRYPTO_BLS_ENTRY_BYTES, %r14, %r15
    add     CRYPTO_BLS_CACHE_OFFSET(%r13), %r15
    add     %r13, %r15
    mov     %r14, %rax
    shl     $7, %rax
    add     %rbx, %rax
    cmpq    $0, CRYPTO_BLS_ENTRY_STATUS(%r15)
    je      2f
    .irp o, 0, 8, 16, 24, 32, 40
    mov     \o(%rax), %rcx
    cmp     (CRYPTO_BLS_ENTRY_KEY + \o)(%r15), %rcx
    jne     2f
    .endr
    jmp     3f
2:  mov     %rbx, %rdi
    mov     %r14, %rsi
    mov     $1, %edx
    mov     %r13, %rcx
    CALL_GLOBAL crypto_bls_key_cache_fill
    test    %rax, %rax
    jnz     9f
3:  dec     %r12
    jmp     1b
8:  xor     %eax, %eax
9:  LEAVE 0
END_FUNCTION lantern_block_sig_keys

/*
 * (state rdi, IndexedAttestation rsi, entry rdx, scratch rcx) -> rax status: the SigEntry of the check of
 * is_valid_indexed_attestation: its keys, its signing root, its signature, valid SIG_UNKNOWN. rbx state,
 * rbp the indexed attestation, r12 the entry, r13 scratch, r14 the keys left, r15 the next index.
 * Locals: L domain type, L+8 domain (32).
 */
LOCAL_FUNCTION lantern_block_sig_entry
    ENTER 48
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    movl    $DOMAIN_BEACON_ATTESTER, L(%rsp)    # domain = get_domain(state, DOMAIN_BEACON_ATTESTER, data.target.epoch)
    mov     %rbx, %rdi
    lea     L(%rsp), %rsi
    lea     (IndexedAttestation_data + AttestationData_target + Checkpoint_epoch)(%rbp), %rdx
    mov     %r13, %rcx
    lea     (L + 8)(%rsp), %r8
    call    lantern_get_domain
    test    %rax, %rax
    jnz     9f
    ADDRESS %rdi, lantern_type_AttestationData  # the signing root
    lea     IndexedAttestation_data(%rbp), %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     %r13, %rcx
    lea     (SigEntry_message + 24)(%r12), %r8
    call    lantern_compute_signing_root
    test    %rax, %rax
    jnz     9f
    movq    $SIG_UNKNOWN, SigEntry_valid(%r12)
    mov     (IndexedAttestation_attesting_indices + 8)(%rbp), %r14
    mov     %r14, SigEntry_keys(%r12)
    movq    $56, SigEntry_message(%r12)
    movq    $24, (SigEntry_message + 8)(%r12)
    movq    $32, (SigEntry_message + 16)(%r12)
    lea     SigEntry_signature(%r12), %rdi
    lea     IndexedAttestation_signature(%rbp), %rsi
    mov     $96, %edx
    call    lantern_copy
    mov     IndexedAttestation_attesting_indices(%rbp), %r15
    add     %rbp, %r15
    mov     BeaconState_validators(%rbx), %r8
    lea     Validator_pubkey(%rbx,%r8), %r8
    lea     SigEntry_key(%r12), %rdi
1:  test    %r14, %r14
    jz      8f
    mov     (%r15), %rax
    add     $8, %r15
    shl     $7, %rax
    add     %r8, %rax
    movdqu  (%rax), %xmm0
    movdqu  16(%rax), %xmm1
    movdqu  32(%rax), %xmm2
    movdqu  %xmm0, (%rdi)
    movdqu  %xmm1, 16(%rdi)
    movdqu  %xmm2, 32(%rdi)
    add     $48, %rdi
    dec     %r14
    jmp     1b
8:  xor     %eax, %eax
9:  LEAVE 48
END_FUNCTION lantern_block_sig_entry

/*
 * A job of lantern_block_sigs (rdi the BlockSigs record, rsi the job k): while the counter `next` gives a
 * pair j below the count: crypto_bls_fast_aggregate_verify_cached of its IndexedAttestation's keys, the
 * entry's message and signature, into the entry's valid. rbx the record, rbp j, r12 the scratch of job k,
 * r13 the entry.
 */
LOCAL_FUNCTION lantern_block_sig_job
    ENTER 0
    mov     %rdi, %rbx
    imul    $BLOCK_SIG_SCRATCH, %rsi, %r12
    lea     BlockSigs_scratch(%rbx,%r12), %r12
1:  mov     $1, %ebp                        # j = next, next + 1: one pair to one job
    lock xadd %rbp, BlockSigs_next(%rbx)
    cmp     BlockSigs_count(%rbx), %rbp
    jae     9f
    movq    $BLOCK_SIG_SCRATCH, (%r12)
    mov     %rbp, %rax
    shl     $4, %rax
    add     BlockSigs_pairs(%rbx), %rax
    mov     (%rax), %r13
    mov     8(%rax), %rsi
    mov     BlockSigs_keys(%rbx), %rdi
    mov     BlockSigs_cache(%rbx), %rdx
    lea     SigEntry_message(%r13), %rcx
    lea     SigEntry_signature(%r13), %r8
    mov     %r12, %r9
    lea     SigEntry_valid(%r13), %rax
    mov     %rax, S7(%rsp)                  # valid: the 7th argument, at the stack pointer
    CALL_GLOBAL crypto_bls_fast_aggregate_verify_cached
    jmp     1b
9:  xor     %eax, %eax
    LEAVE 0
END_FUNCTION lantern_block_sig_job
