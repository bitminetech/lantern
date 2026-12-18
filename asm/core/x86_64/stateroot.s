/*
 * The hash tree root of a state from a StateCache, x86-64. Requirements: docs/reference/state.md.
 */

/* The area at the end of scratch that lantern_state_root keeps for itself. */
.set STATE_ROOT_ZEROS, 0                            /* the zero hash of each depth, 0 to 40 */
.set STATE_ROOT_LEAVES, 41 * 32                     /* the root of each field, then zeros to the width */
.set STATE_ROOT_HASH, STATE_ROOT_LEAVES + 64 * 32   /* a ByteList followed by a separate length word */
.set STATE_ROOT_CHUNK, STATE_ROOT_HASH + 24 + 64 + 8 /* a last chunk, padded, or a length */
.set STATE_ROOT_SUB, STATE_ROOT_CHUNK + 32          /* the root of one level of a spine */
.set STATE_ROOT_AREA, 4096

/* The trees of the StateCache table: gloas has a spine of SR_SPINE_LEVELS trees for each progressive list. */
.set SR_SPINE_LEVELS, 14
.if FORK >= FORK_GLOAS
.set STATE_CACHE_TREES, 10 + 11 * SR_SPINE_LEVELS
.else
.set STATE_CACHE_TREES, 16
.endif
.set STATE_CACHE_FIXED, StateCache_trees + CacheTree__mem * STATE_CACHE_TREES

# SrCtx: the work of lantern_sr_tree on one tree, or of one job on a range of its leaves.
.set SrCtx_tree, 0                                  # the CacheTree
.set SrCtx_data, 8
.set SrCtx_count, 16                                # elements
.set SrCtx_elem, 24                                 # bytes of a basic element, or 0
.set SrCtx_desc, 32
.set SrCtx_depth, 40                                # the limit's depth
.set SrCtx_list, 48
.set SrCtx_out, 56
.set SrCtx_front, 64                                # the scratch size its ssz calls get
.set SrCtx_bytes, 72                                # count * elem
.set SrCtx_leaves, 80
.set SrCtx_cache, 88
.set SrCtx_scratch, 96
.set SrCtx_area, 104
.set SrCtx_status, 112                              # a job's status
.set SrCtx_lo, 120                                  # the leaves of its range
.set SrCtx_hi, 128
.set SrCtx_levels, 136                              # the levels it hashes
.set SrCtx_pool, 144                                # a ShellPool, or 0
.set SrCtx_old, 152                                 # the tree's count before
.set SrCtx__mem, 160
.set SR_JOB_BYTES, 12288                            # a job's region: its SrCtx, its area, its scratch
.set SR_JOB_AREA, 256
.set SR_JOB_SCRATCH, SR_JOB_AREA + STATE_ROOT_AREA
.set SR_JOB_MIN, 4096                               # a job's leaves at least: 64 words of dirty bits
.set SR_JOBS_MAX, 64
.set SR_JOBS_SHIFT, 6

/* Field kinds of the table. */
.set SR_LEAF, 1                                     /* inline, its bytes padded: a = the bytes */
.set SR_TYPE, 2                                     /* inline, ssz_hash_tree_root: a = the descriptor */
.set SR_NESTED, 3                                   /* the nested value of its part: a = the descriptor */
.set SR_PVEC, 4                                     /* inline vector of basic values: a = the bytes */
.set SR_PLIST, 5                                    /* list of basic values: a = an element's bytes */
.set SR_CLIST, 6                                    /* list of containers: a = the element's descriptor */
.set SR_CVEC, 7                                     /* inline vector of n containers: a = the element's descriptor */
.set SR_PSPINE, 8                                   /* progressive list of basic values: a = an element's bytes */
.set SR_CSPINE, 9                                   /* progressive list of containers: a = the element's descriptor */

SSZ_DEPTH SR_D_HROOT, SLOTS_PER_HISTORICAL_ROOT
SSZ_DEPTH SR_D_MIXES, EPOCHS_PER_HISTORICAL_VECTOR
SSZ_DEPTH SR_D_SLASH, EPOCHS_PER_SLASHINGS_VECTOR / 4
SSZ_DEPTH SR_D_HISTORICAL, HISTORICAL_ROOTS_LIMIT
SSZ_DEPTH SR_D_VOTES, EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH
SSZ_DEPTH SR_D_VALIDATORS, VALIDATOR_REGISTRY_LIMIT
SSZ_DEPTH SR_D_BALANCES, VALIDATOR_REGISTRY_LIMIT / 4
SSZ_DEPTH SR_D_FLAGS, VALIDATOR_REGISTRY_LIMIT / 32
SSZ_DEPTH SR_D_DEPOSITS, PENDING_DEPOSITS_LIMIT
SSZ_DEPTH SR_D_WITHDRAWALS, PENDING_PARTIAL_WITHDRAWALS_LIMIT
SSZ_DEPTH SR_D_CONSOLIDATIONS, PENDING_CONSOLIDATIONS_LIMIT
SSZ_DEPTH SR_D_LOOKAHEAD, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH / 4
.if FORK >= FORK_GLOAS
SSZ_DEPTH SR_D_PAYMENTS, 2 * SLOTS_PER_EPOCH
SSZ_DEPTH SR_D_PTC, (MIN_SEED_LOOKAHEAD + 2) * SLOTS_PER_EPOCH
.endif

    RODATA
    .p2align 3
/*
 * Parallel to the CacheTree headers, with the same offsets and stride.
 * Each row holds divisor minus one, shift, fixed capacity (or zero),
 * copy width, earlier spine leaves and the limit of this level.
 */
.set SC_COUNT, 0
.macro SC_ROW div, const, copy, prior, limit
    .if \div == 0
    .quad 0, 0
    .elseif \div == 1
    .quad 0, 0
    .elseif \div == 4
    .quad 3, 2
    .elseif \div == 32
    .quad 31, 5
    .else
    .error "unsupported StateCache divisor"
    .endif
    .quad \const, \copy, \prior, \limit
.endm
.macro SC_TREE div, const, copy
    SC_ROW \div, \const, \copy, 0, (1 << 40)
    .set SC_COUNT, SC_COUNT + 1
.endm
.macro SC_SPINE div, const, copy
    .irp k, 0,1,2,3,4,5,6,7,8,9,10,11,12,13
    SC_ROW \div, \const, \copy, (((1 << (2 * \k)) - 1) / 3), (1 << (2 * \k))
    .endr
    .set SC_COUNT, SC_COUNT + SR_SPINE_LEVELS
.endm
.if SR_SPINE_LEVELS != 14
.error "SC_SPINE: its levels are not SR_SPINE_LEVELS"
.endif
state_cache_trees:
    .quad STATE_CACHE_FIXED, 0, 0
.if FORK <= FORK_FULU
    SC_TREE 1, 0, STATE_CACHE_COPY_Validator
    SC_TREE 4, 0, 0
    SC_TREE 4, 0, 0
    SC_TREE 32, 0, 0
    SC_TREE 32, 0, 0
    SC_TREE 0, SLOTS_PER_HISTORICAL_ROOT, 0
    SC_TREE 0, SLOTS_PER_HISTORICAL_ROOT, 0
    SC_TREE 0, EPOCHS_PER_HISTORICAL_VECTOR, 0
    SC_TREE 0, EPOCHS_PER_SLASHINGS_VECTOR / 4, 0
    SC_TREE 0, STATE_CACHE_HISTORICAL_ROOTS, 0
    SC_TREE 0, EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH, STATE_CACHE_COPY_Eth1Data
    SC_TREE 0, STATE_CACHE_LIST, STATE_CACHE_COPY_HistoricalSummary
    SC_TREE 0, STATE_CACHE_PENDING_DEPOSITS, STATE_CACHE_COPY_PendingDeposit
    SC_TREE 0, STATE_CACHE_LIST, STATE_CACHE_COPY_PendingPartialWithdrawal
    SC_TREE 0, STATE_CACHE_LIST, STATE_CACHE_COPY_PendingConsolidation
    SC_TREE 0, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH / 4, 0
.else
    SC_TREE 0, SLOTS_PER_HISTORICAL_ROOT, 0
    SC_TREE 0, SLOTS_PER_HISTORICAL_ROOT, 0
    SC_TREE 0, EPOCHS_PER_HISTORICAL_VECTOR, 0
    SC_TREE 0, EPOCHS_PER_SLASHINGS_VECTOR / 4, 0
    SC_TREE 0, STATE_CACHE_HISTORICAL_ROOTS, 0
    SC_TREE 0, EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH, STATE_CACHE_COPY_Eth1Data
    SC_TREE 0, STATE_CACHE_LIST, STATE_CACHE_COPY_HistoricalSummary
    SC_TREE 0, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH / 4, 0
    SC_TREE 0, 2 * SLOTS_PER_EPOCH, BuilderPendingPayment__mem
    SC_TREE 0, (MIN_SEED_LOOKAHEAD + 2) * SLOTS_PER_EPOCH, PayloadTimelinessCommittee__mem
    SC_SPINE 1, 0, STATE_CACHE_COPY_Validator
    SC_SPINE 4, 0, 0
    SC_SPINE 4, 0, 0
    SC_SPINE 32, 0, 0
    SC_SPINE 32, 0, 0
    SC_SPINE 0, STATE_CACHE_PENDING_DEPOSITS, STATE_CACHE_COPY_PendingDeposit
    SC_SPINE 0, STATE_CACHE_LIST, STATE_CACHE_COPY_PendingPartialWithdrawal
    SC_SPINE 0, STATE_CACHE_LIST, STATE_CACHE_COPY_PendingConsolidation
    SC_SPINE 0, STATE_CACHE_LIST, Builder__mem
    SC_SPINE 0, STATE_CACHE_LIST, BuilderPendingWithdrawal__mem
    SC_SPINE 0, MAX_WITHDRAWALS_PER_PAYLOAD, Withdrawal__mem
/* The first tree of each spine. */
.set SR_T_VALIDATORS, 10
.set SR_T_BALANCES, SR_T_VALIDATORS + SR_SPINE_LEVELS
.set SR_T_INACTIVITY, SR_T_BALANCES + SR_SPINE_LEVELS
.set SR_T_PREVIOUS, SR_T_INACTIVITY + SR_SPINE_LEVELS
.set SR_T_CURRENT, SR_T_PREVIOUS + SR_SPINE_LEVELS
.set SR_T_DEPOSITS, SR_T_CURRENT + SR_SPINE_LEVELS
.set SR_T_WITHDRAWALS, SR_T_DEPOSITS + SR_SPINE_LEVELS
.set SR_T_CONSOLIDATIONS, SR_T_WITHDRAWALS + SR_SPINE_LEVELS
.set SR_T_BUILDERS, SR_T_CONSOLIDATIONS + SR_SPINE_LEVELS
.set SR_T_BUILDER_WITHDRAWALS, SR_T_BUILDERS + SR_SPINE_LEVELS
.set SR_T_EXPECTED, SR_T_BUILDER_WITHDRAWALS + SR_SPINE_LEVELS
.endif
.if SC_COUNT != STATE_CACHE_TREES
.error "state_cache_trees: not STATE_CACHE_TREES trees"
.endif
.include "zero_hashes.inc"

.if FORK > FORK_PHASE0
/* The fields of the fork's BeaconState, in order: kind, offset, tree, a, the limit's depth, n. */
.set SR_COUNT, 0
.macro SR_FIELD kind, field, tree, a, depth
    .quad \kind, BeaconState_\field, \tree, \a, \depth, 0
    .set SR_COUNT, SR_COUNT + 1
.endm
.macro SR_TYPED kind, field, T
    .quad \kind, BeaconState_\field, 0, lantern_type_\T - state_root_fields, 0, 0
    .set SR_COUNT, SR_COUNT + 1
.endm
.macro SR_LIST field, tree, T, depth
    .if \T\()__mem != STATE_CACHE_COPY_\T
    .error "SR_LIST: the tree's copy is not the element's __mem"
    .endif
    .quad SR_CLIST, BeaconState_\field, \tree, lantern_type_\T - state_root_fields, \depth, 0
    .set SR_COUNT, SR_COUNT + 1
.endm
/* An inline vector of n containers T, of a tree whose copy is T__mem. */
.macro SR_VECTOR field, tree, T, n, depth
    .if \T\()__mem & 7
    .error "SR_VECTOR: the element's __mem is not a multiple of 8"
    .endif
    .quad SR_CVEC, BeaconState_\field, \tree, lantern_type_\T - state_root_fields, \depth, \n
    .set SR_COUNT, SR_COUNT + 1
.endm
/* A progressive list of basic values of bytes each, or of containers T, from the spine at tree. */
.macro SR_SPINE field, tree, bytes
    .quad SR_PSPINE, BeaconState_\field, \tree, \bytes, 0, 0
    .set SR_COUNT, SR_COUNT + 1
.endm
.macro SR_SPINE_LIST field, tree, T
    .if \T\()__mem & 7
    .error "SR_SPINE_LIST: the element's __mem is not a multiple of 8"
    .endif
    .quad SR_CSPINE, BeaconState_\field, \tree, lantern_type_\T - state_root_fields, 0, 0
    .set SR_COUNT, SR_COUNT + 1
.endm

state_root_fields:
.if FORK >= FORK_GLOAS
    SR_FIELD SR_LEAF, genesis_time, 0, 8, 0
    SR_FIELD SR_LEAF, genesis_validators_root, 0, 32, 0
    SR_FIELD SR_LEAF, slot, 0, 8, 0
    SR_TYPED SR_TYPE, fork, Fork
    SR_TYPED SR_TYPE, latest_block_header, BeaconBlockHeader
    SR_FIELD SR_PVEC, block_roots, 0, SLOTS_PER_HISTORICAL_ROOT * 32, SR_D_HROOT
    SR_FIELD SR_PVEC, state_roots, 1, SLOTS_PER_HISTORICAL_ROOT * 32, SR_D_HROOT
    SR_FIELD SR_PLIST, historical_roots, 4, 32, SR_D_HISTORICAL
    SR_TYPED SR_TYPE, eth1_data, Eth1Data
    SR_LIST eth1_data_votes, 5, Eth1Data, SR_D_VOTES
    SR_FIELD SR_LEAF, eth1_deposit_index, 0, 8, 0
    SR_SPINE_LIST validators, SR_T_VALIDATORS, Validator
    SR_SPINE balances, SR_T_BALANCES, 8
    SR_FIELD SR_PVEC, randao_mixes, 2, EPOCHS_PER_HISTORICAL_VECTOR * 32, SR_D_MIXES
    SR_FIELD SR_PVEC, slashings, 3, EPOCHS_PER_SLASHINGS_VECTOR * 8, SR_D_SLASH
    SR_SPINE previous_epoch_participation, SR_T_PREVIOUS, 1
    SR_SPINE current_epoch_participation, SR_T_CURRENT, 1
    SR_FIELD SR_LEAF, justification_bits, 0, 1, 0
    SR_TYPED SR_TYPE, previous_justified_checkpoint, Checkpoint
    SR_TYPED SR_TYPE, current_justified_checkpoint, Checkpoint
    SR_TYPED SR_TYPE, finalized_checkpoint, Checkpoint
    SR_SPINE inactivity_scores, SR_T_INACTIVITY, 8
    SR_TYPED SR_TYPE, current_sync_committee, SyncCommittee
    SR_TYPED SR_TYPE, next_sync_committee, SyncCommittee
    SR_FIELD SR_LEAF, latest_block_hash, 0, 32, 0
    SR_FIELD SR_LEAF, next_withdrawal_index, 0, 8, 0
    SR_FIELD SR_LEAF, next_withdrawal_validator_index, 0, 8, 0
    SR_LIST historical_summaries, 6, HistoricalSummary, SR_D_HISTORICAL
    SR_FIELD SR_LEAF, deposit_requests_start_index, 0, 8, 0
    SR_FIELD SR_LEAF, deposit_balance_to_consume, 0, 8, 0
    SR_FIELD SR_LEAF, exit_balance_to_consume, 0, 8, 0
    SR_FIELD SR_LEAF, earliest_exit_epoch, 0, 8, 0
    SR_FIELD SR_LEAF, consolidation_balance_to_consume, 0, 8, 0
    SR_FIELD SR_LEAF, earliest_consolidation_epoch, 0, 8, 0
    SR_SPINE_LIST pending_deposits, SR_T_DEPOSITS, PendingDeposit
    SR_SPINE_LIST pending_partial_withdrawals, SR_T_WITHDRAWALS, PendingPartialWithdrawal
    SR_SPINE_LIST pending_consolidations, SR_T_CONSOLIDATIONS, PendingConsolidation
    SR_FIELD SR_PVEC, proposer_lookahead, 7, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH * 8, SR_D_LOOKAHEAD
    SR_SPINE_LIST builders, SR_T_BUILDERS, Builder
    SR_FIELD SR_LEAF, next_withdrawal_builder_index, 0, 8, 0
    SR_TYPED SR_TYPE, execution_payload_availability, ExecutionPayloadAvailability
    SR_VECTOR builder_pending_payments, 8, BuilderPendingPayment, 2 * SLOTS_PER_EPOCH, SR_D_PAYMENTS
    SR_SPINE_LIST builder_pending_withdrawals, SR_T_BUILDER_WITHDRAWALS, BuilderPendingWithdrawal
    SR_TYPED SR_NESTED, latest_execution_payload_bid, ExecutionPayloadBid
    SR_SPINE_LIST payload_expected_withdrawals, SR_T_EXPECTED, Withdrawal
    SR_VECTOR ptc_window, 9, PayloadTimelinessCommittee, (MIN_SEED_LOOKAHEAD + 2) * SLOTS_PER_EPOCH, SR_D_PTC
.if SR_COUNT > 64
.error "state_root_fields: more fields than the area's leaves"
.endif
.else
    SR_FIELD SR_LEAF, genesis_time, 0, 8, 0
    SR_FIELD SR_LEAF, genesis_validators_root, 0, 32, 0
    SR_FIELD SR_LEAF, slot, 0, 8, 0
    SR_TYPED SR_TYPE, fork, Fork
    SR_TYPED SR_TYPE, latest_block_header, BeaconBlockHeader
    SR_FIELD SR_PVEC, block_roots, 5, SLOTS_PER_HISTORICAL_ROOT * 32, SR_D_HROOT
    SR_FIELD SR_PVEC, state_roots, 6, SLOTS_PER_HISTORICAL_ROOT * 32, SR_D_HROOT
    SR_FIELD SR_PLIST, historical_roots, 9, 32, SR_D_HISTORICAL
    SR_TYPED SR_TYPE, eth1_data, Eth1Data
    SR_LIST eth1_data_votes, 10, Eth1Data, SR_D_VOTES
    SR_FIELD SR_LEAF, eth1_deposit_index, 0, 8, 0
    SR_LIST validators, 0, Validator, SR_D_VALIDATORS
    SR_FIELD SR_PLIST, balances, 1, 8, SR_D_BALANCES
    SR_FIELD SR_PVEC, randao_mixes, 7, EPOCHS_PER_HISTORICAL_VECTOR * 32, SR_D_MIXES
    SR_FIELD SR_PVEC, slashings, 8, EPOCHS_PER_SLASHINGS_VECTOR * 8, SR_D_SLASH
    SR_FIELD SR_PLIST, previous_epoch_participation, 3, 1, SR_D_FLAGS
    SR_FIELD SR_PLIST, current_epoch_participation, 4, 1, SR_D_FLAGS
    SR_FIELD SR_LEAF, justification_bits, 0, 1, 0
    SR_TYPED SR_TYPE, previous_justified_checkpoint, Checkpoint
    SR_TYPED SR_TYPE, current_justified_checkpoint, Checkpoint
    SR_TYPED SR_TYPE, finalized_checkpoint, Checkpoint
    SR_FIELD SR_PLIST, inactivity_scores, 2, 8, SR_D_BALANCES
    SR_TYPED SR_TYPE, current_sync_committee, SyncCommittee
    SR_TYPED SR_TYPE, next_sync_committee, SyncCommittee
.if FORK >= FORK_BELLATRIX
    SR_TYPED SR_NESTED, latest_execution_payload_header, ExecutionPayloadHeader
.endif
.if FORK >= FORK_CAPELLA
    SR_FIELD SR_LEAF, next_withdrawal_index, 0, 8, 0
    SR_FIELD SR_LEAF, next_withdrawal_validator_index, 0, 8, 0
    SR_LIST historical_summaries, 11, HistoricalSummary, SR_D_HISTORICAL
.endif
.if FORK >= FORK_ELECTRA
    SR_FIELD SR_LEAF, deposit_requests_start_index, 0, 8, 0
    SR_FIELD SR_LEAF, deposit_balance_to_consume, 0, 8, 0
    SR_FIELD SR_LEAF, exit_balance_to_consume, 0, 8, 0
    SR_FIELD SR_LEAF, earliest_exit_epoch, 0, 8, 0
    SR_FIELD SR_LEAF, consolidation_balance_to_consume, 0, 8, 0
    SR_FIELD SR_LEAF, earliest_consolidation_epoch, 0, 8, 0
    SR_LIST pending_deposits, 12, PendingDeposit, SR_D_DEPOSITS
    SR_LIST pending_partial_withdrawals, 13, PendingPartialWithdrawal, SR_D_WITHDRAWALS
    SR_LIST pending_consolidations, 14, PendingConsolidation, SR_D_CONSOLIDATIONS
.endif
.if FORK >= FORK_FULU
    SR_FIELD SR_PVEC, proposer_lookahead, 15, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH * 8, SR_D_LOOKAHEAD
.endif
.if SR_COUNT > 32
.set STATE_ROOT_WIDTH, 64
.else
.set STATE_ROOT_WIDTH, 32
.endif
.endif
.endif

    .text

/* Four pointers: validator count, descriptors, size word, optional tree storage.
 * The cache prefix is not part of the tree output. Offsets include its 24 bytes.
 */
LOCAL_FUNCTION lantern_sr_layout
    ENTER 0
    mov     (%rdi), %rbx
    mov     %rcx, %rbp
    mov     %rdx, %r15
    mov     (%rsi), %r13
    lea     (%rsi,%r13), %r14
    lea     24(%rsi), %r12
    lea     -24(%rcx), %r9
1:  mov     16(%r12), %rdi
    test    %rdi, %rdi
    jnz     2f
    mov     (%r12), %rdi
    add     %rbx, %rdi
    mov     8(%r12), %rcx
    shr     %cl, %rdi
2:  mov     32(%r12), %rcx
    xor     %eax, %eax
    sub     %rcx, %rdi
    cmovb   %rax, %rdi
    mov     40(%r12), %rcx
    cmp     %rcx, %rdi
    cmova   %rcx, %rdi
    mov     24(%r12), %rsi
    mov     %rdi, %rcx
    xor     %edx, %edx
    xor     %r8d, %r8d
3:  add     %rcx, %rdx
    lea     63(%rcx), %rax
    shr     $6, %rax
    add     %rax, %r8
    cmp     $1, %rcx
    jbe     4f
    add     $1, %rcx
    shr     $1, %rcx
    jmp     3b
4:  mov     %r13, %rcx
    shl     $5, %rdx
    add     %r13, %rdx
    lea     (%rdx,%r8,8), %r13
    xor     %eax, %eax
    test    %rsi, %rsi
    jz      5f
    mov     %r13, %rax
    mov     %rdi, %r10
    imul    %rsi, %r10
    add     %r10, %r13
5:  test    %rbp, %rbp
    jz      8f
    mov     %rdi, 0(%rbp)
    movq    $0, 8(%rbp)
    mov     %rcx, 16(%rbp)
    mov     %rdx, 24(%rbp)
    mov     %rax, 32(%rbp)
    mov     %rsi, 40(%rbp)
    add     $48, %rbp
    lea     (%r9,%rdx), %rax
6:  test    %r8, %r8
    jz      8f
    movq    $0, (%rax)
    add     $8, %rax
    sub     $1, %r8
    jmp     6b
8:  add     $48, %r12
    cmp     %r14, %r12
    jne     1b
    mov     %r13, (%r15)
    xor     %eax, %eax
    LEAVE 0
END_FUNCTION lantern_sr_layout

SPEC_FUNCTION state_cache_size
    FRAME 16
    mov     %rsi, %rdx
    ADDRESS %rsi, state_cache_trees
    xor     %ecx, %ecx
    call    lantern_sr_layout
    UNFRAME 16
SPEC_END state_cache_size

/* Locals: rsp+0 validator pointer, rsp+8 cache, rsp+16 size. */
SPEC_FUNCTION state_cache_init
    FRAME 32
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    ADDRESS %rsi, state_cache_trees
    lea     16(%rsp), %rdx
    xor     %ecx, %ecx
    call    lantern_sr_layout
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    mov     16(%rsp), %rax
    cmp     %rax, StateCache_size(%rsi)
    jb      9f
    mov     (%rdi), %rax
    mov     %rax, StateCache_validators(%rsi)
    movq    $0, StateCache_pool(%rsi)
    lea     StateCache_trees(%rsi), %rcx
    ADDRESS %rsi, state_cache_trees
    lea     16(%rsp), %rdx
    call    lantern_sr_layout
    UNFRAME 32
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    UNFRAME 32
SPEC_END state_cache_init

/* Stage the pair before writing its root, even if the tree reuses a child slot. */
.macro SR_HASH_PAIR
    mov     %rdx, %rcx
    lea     (STATE_ROOT_HASH + 24)(%r14), %rax
    COPY32  %rax, %rdi
    add     $(32), %rax
    COPY32  %rax, %rsi
    lea     STATE_ROOT_HASH(%r14), %rdx
    lea     24(%rdx), %rdi
    lea     88(%rdx), %rsi
    call    lantern_sr_hash
.endm

/* (pair, length, header, out) with length 64 and a separate output. */
LOCAL_FUNCTION lantern_sr_hash
    SHA256_AT_BODY crypto_sr_sha256
END_FUNCTION lantern_sr_hash

/* The two SSZ chunks of ForkData. Leave the capacity word unchanged.
 * Bytes 8..31 hold the ByteList header and 96..103 hold its count.
 * The tail transfer shares the caller's return address. */
SPEC_LEAF compute_fork_data_root
    cmpq    $LANTERN_SCRATCH_FIXED, (%rdx)
    jb      1f
    mov     (%rdi), %eax
    mov     %rax, 32(%rdx)
    xor     %eax, %eax
    mov     %rax, 40(%rdx)
    mov     %rax, 48(%rdx)
    mov     %rax, 56(%rdx)
    .irp n, 0, 8, 16, 24
    mov     \n(%rsi), %rax
    mov     %rax, (64 + \n)(%rdx)
    .endr
    movq    $64, 96(%rdx)
    lea     32(%rdx), %rdi
    lea     96(%rdx), %rsi
    add     $8, %rdx
    jmp     lantern_sr_hash
1:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
SPEC_END compute_fork_data_root

/* Locals: rsp+0 domain type pointer, rsp+8 out, rsp+16 the fork data root. */
SPEC_FUNCTION compute_domain
    FRAME 48
    mov     %rdi, 0(%rsp)
    mov     %r8, 8(%rsp)
    mov     %rsi, %rdi
    mov     %rdx, %rsi
    mov     %rcx, %rdx
    lea     16(%rsp), %rcx
    call    lantern_compute_fork_data_root
    test    %rax, %rax
    jnz     1f
    mov     0(%rsp), %rax
    mov     8(%rsp), %rcx
    mov     (%rax), %eax
    mov     %eax, (%rcx)                    # domain_type + fork_data_root[:28]
    mov     16(%rsp), %rax
    mov     %rax, 4(%rcx)
    mov     24(%rsp), %rax
    mov     %rax, 12(%rcx)
    mov     32(%rsp), %rax
    mov     %rax, 20(%rcx)
    mov     40(%rsp), %eax
    mov     %eax, 28(%rcx)
    xor     %eax, %eax
1:  UNFRAME 48
SPEC_END compute_domain

SPEC_LEAF get_domain
    mov     (%rdx), %rax
    lea     (BeaconState_fork + Fork_previous_version)(%rdi), %r9
    lea     (BeaconState_fork + Fork_current_version)(%rdi), %r10
    mov     (BeaconState_fork + Fork_epoch)(%rdi), %r11
    cmp     %r11, %rax
    cmovae  %r10, %r9                       # previous_version before the fork epoch
    lea     BeaconState_genesis_validators_root(%rdi), %rdx
    mov     %rsi, %rdi
    mov     %r9, %rsi
    jmp     lantern_compute_domain
SPEC_END get_domain

/* Climb from the leaf, consuming one low index bit per sibling.
 * The local ByteList holds a 24-byte header and the ordered pair.
 * Its length at L+88 and the digest at L+96 are separate buffers.
 */
SPEC_FUNCTION is_valid_merkle_branch
    ENTER 128
    mov     %rsi, %rbx
    mov     (%rdx), %rbp
    mov     (%rcx), %r12
    mov     %r8, %r13
    mov     %r9, %r14
    mov     %rdi, %r15
1:  test    %rbp, %rbp
    jz      3f
    mov     %r15, %rdi
    mov     %rbx, %rsi
    test    $1, %r12
    jz      2f
    mov     %rbx, %rdi
    mov     %r15, %rsi
2:  .irp off, 0, 8, 16, 24
    mov     \off(%rdi), %rax
    mov     %rax, (L + 24 + \off)(%rsp)
    mov     \off(%rsi), %rax
    mov     %rax, (L + 56 + \off)(%rsp)
    .endr
    movq    $64, (L + 88)(%rsp)
    lea     (L + 24)(%rsp), %rdi
    lea     (L + 88)(%rsp), %rsi
    lea     L(%rsp), %rdx
    lea     (L + 96)(%rsp), %rcx
    call    lantern_sr_hash
    lea     (L + 96)(%rsp), %r15
    add     $32, %rbx
    shr     $1, %r12
    dec     %rbp
    jmp     1b
3:  xor     %eax, %eax
    .irp off, 0, 8, 16, 24
    mov     \off(%r15), %rdx
    mov     \off(%r13), %rcx
    xor     %rcx, %rdx
    or      %rdx, %rax
    .endr
    mov     $0, %ecx
    mov     $1, %edx
    cmovz   %rdx, %rcx
    mov     %rcx, (%r14)
    xor     %eax, %eax
    LEAVE 128
SPEC_END is_valid_merkle_branch

.if FORK == FORK_PHASE0
/* Deposit and validator frontiers. Start with zeroNode(0). At level i
 * use branch[i] on the left for a set count bit, zeros[i] on the right
 * otherwise. The last round mixes in the little-endian count at L+128. */
LOCAL_FUNCTION lantern_merkle_root
    ENTER 160
    lea     8(%rdi), %rbx
    mov     (%rdx), %rbp
    mov     (%rdi), %r12
    mov     %rsi, %r13
    mov     %rcx, %r14
    mov     %rsi, %r15
    mov     %r12, (L + 128)(%rsp)
    movq    $0, (L + 136)(%rsp)
    movq    $0, (L + 144)(%rsp)
    movq    $0, (L + 152)(%rsp)
1:  mov     %r15, %rdi
    lea     (L + 128)(%rsp), %rsi
    test    %rbp, %rbp
    jz      2f
    mov     %r13, %rsi
    test    $1, %r12
    jz      2f
    mov     %rbx, %rdi
    mov     %r15, %rsi
2:  .irp off, 0, 8, 16, 24
    mov     \off(%rdi), %rax
    mov     %rax, (L + 24 + \off)(%rsp)
    mov     \off(%rsi), %rax
    mov     %rax, (L + 56 + \off)(%rsp)
    .endr
    movq    $64, (L + 88)(%rsp)
    lea     (L + 24)(%rsp), %rdi
    lea     (L + 88)(%rsp), %rsi
    lea     L(%rsp), %rdx
    lea     (L + 96)(%rsp), %rcx
    call    lantern_sr_hash
    lea     (L + 96)(%rsp), %r15
    test    %rbp, %rbp
    jz      3f
    add     $32, %rbx
    add     $32, %r13
    shr     $1, %r12
    dec     %rbp
    jmp     1b
3:  .irp off, 0, 8, 16, 24
    mov     \off(%r15), %rdx
    mov     %rdx, \off(%r14)
    .endr
    xor     %eax, %eax
    LEAVE 160
END_FUNCTION lantern_merkle_root
.endif

.if FORK > FORK_PHASE0

/* Copy the 41 zero roots from the first pointer to the work area at the second. */
LOCAL_FUNCTION lantern_sr_zeros
    UNWIND_END_PROLOGUE
    mov     %rdi, %rax
    mov     %rsi, %rdi
    mov     %rax, %rsi
    mov     $(41 * 32 / 8), %ecx
    rep movsq
    RETURN_OK
END_FUNCTION lantern_sr_zeros

/*
 * The root of a field from tree rdi (a CacheTree): data rsi, count rdx elements, rcx the bytes
 * of an element of a basic type, or the descriptor of a container type (an address above 4095),
 * r8 the limit's depth + 256 for a list (mixed with the count), the root to r9, rax a ShellPool
 * or 0. rax = 0, 1 when the leaves pass the capacity, or a status of ssz_hash_tree_root. rbp the
 * cache, r12 scratch with its front's size set, r14 the area. With a pool and at least two jobs of
 * leaves, jobs of lantern_sr_job hash ranges of the leaves and their lower levels at once, each in
 * a region of SR_JOB_BYTES at the end of the front; a failed job makes the tree's work start again
 * alone. rbx the SrCtx, r13 a job's SrCtx, r15 the leaves, S7 the jobs' leaves, S8 the jobs, S9
 * the first region, S10 a job. Locals: L the SrCtx, L+SrCtx__mem a ShellJob.
 */
LOCAL_FUNCTION lantern_sr_tree
    ENTER (SrCtx__mem + 32)
    mov     %rax, (L + SrCtx_pool)(%rsp)
    lea     L(%rsp), %rbx
    mov     %rdi, SrCtx_tree(%rbx)
    mov     %rsi, SrCtx_data(%rbx)
    mov     %rdx, SrCtx_count(%rbx)
    xor     %eax, %eax
    cmp     $4096, %rcx
    jae     1f
    mov     %rcx, %rax
    xor     %ecx, %ecx
1:  mov     %rax, SrCtx_elem(%rbx)
    mov     %rcx, SrCtx_desc(%rbx)
    movzbl  %r8b, %eax
    mov     %rax, SrCtx_depth(%rbx)
    shr     $8, %r8
    mov     %r8, SrCtx_list(%rbx)
    mov     %r9, SrCtx_out(%rbx)
    mov     (%r12), %rax
    mov     %rax, SrCtx_front(%rbx)
    mov     %rdx, %rax
    imulq   SrCtx_elem(%rbx), %rax
    mov     %rax, SrCtx_bytes(%rbx)
    mov     %rdx, %r15                      # the leaves: elements, or chunks
    cmpq    $0, SrCtx_elem(%rbx)
    je      2f
    lea     31(%rax), %r15
    shr     $5, %r15
2:  mov     %r15, SrCtx_leaves(%rbx)
    mov     %rbp, SrCtx_cache(%rbx)
    mov     %r12, SrCtx_scratch(%rbx)
    mov     %r14, SrCtx_area(%rbx)
    movq    $0, SrCtx_status(%rbx)
    movq    $0, SrCtx_lo(%rbx)
    mov     %r15, SrCtx_hi(%rbx)
    movq    $64, SrCtx_levels(%rbx)
    cmp     CacheTree_capacity(%rdi), %r15
    jbe     3f
    mov     $1, %eax
    LEAVE (SrCtx__mem + 32)
3:  mov     CacheTree_count(%rdi), %rax
    mov     %rax, SrCtx_old(%rbx)
    cmp     %rax, %r15                      # fewer leaves than the last root: the last one is dirty
    jae     4f
    test    %r15, %r15
    jz      4f
    mov     CacheTree_dirty(%rdi), %rax
    add     %rbp, %rax
    lea     -1(%r15), %rcx
    mov     %rcx, %rdx
    shr     $6, %rdx
    mov     (%rax,%rdx,8), %r8
    bts     %rcx, %r8
    mov     %r8, (%rax,%rdx,8)
4:  cmpq    $0, SrCtx_pool(%rbx)            # the jobs: 2 to SR_JOBS_MAX of a power of two of leaves
    je      50f
    lea     (SR_JOBS_MAX - 1)(%r15), %rax
    shr     $SR_JOBS_SHIFT, %rax
    mov     $SR_JOB_MIN, %ecx
    cmp     %rcx, %rax
    jbe     5f
    dec     %rax
    bsr     %rax, %rcx
    inc     %ecx
    mov     $1, %eax
    shl     %cl, %rax
    mov     %rax, %rcx
5:  mov     %rcx, S7(%rsp)
    lea     -1(%r15,%rcx), %rax
    xor     %edx, %edx
    div     %rcx
    mov     %rax, S8(%rsp)
    cmp     $2, %rax
    jb      50f
    imul    $SR_JOB_BYTES, %rax, %rax       # their regions at the end of the front
    mov     SrCtx_front(%rbx), %rcx
    cmp     %rcx, %rax
    ja      50f
    sub     %rax, %rcx
    add     %r12, %rcx
    mov     %rcx, S9(%rsp)
    movq    $0, S10(%rsp)
6:  mov     S10(%rsp), %rax
    cmp     S8(%rsp), %rax
    jae     7f
    imul    $SR_JOB_BYTES, %rax, %r13
    add     S9(%rsp), %r13
    mov     %r13, %rdi
    mov     %rbx, %rsi
    mov     $SrCtx__mem, %edx
    call    lantern_copy
    mov     S10(%rsp), %rax                 # its range of leaves and its levels
    imul    S7(%rsp), %rax
    mov     %rax, SrCtx_lo(%r13)
    add     S7(%rsp), %rax
    cmp     %r15, %rax
    cmova   %r15, %rax
    mov     %rax, SrCtx_hi(%r13)
    bsr     S7(%rsp), %rax
    sub     $6, %rax
    mov     %rax, SrCtx_levels(%r13)
    lea     SR_JOB_AREA(%r13), %rdi         # its area: the zero hashes and a hash input
    mov     %rdi, SrCtx_area(%r13)
    mov     %r14, %rsi
    mov     $(41 * 32), %edx
    call    lantern_copy
    movq    $64, (SR_JOB_AREA + STATE_ROOT_HASH + 88)(%r13)
    lea     SR_JOB_SCRATCH(%r13), %rax      # its scratch
    movq    $(SR_JOB_BYTES - SR_JOB_SCRATCH), (%rax)
    mov     %rax, SrCtx_scratch(%r13)
    movq    $(SR_JOB_BYTES - SR_JOB_SCRATCH), SrCtx_front(%r13)
    incq    S10(%rsp)
    jmp     6b
7:  lea     (L + SrCtx__mem)(%rsp), %rsi    # the run
    lea     lantern_sr_job(%rip), %rax
    mov     %rax, ShellJob_function(%rsi)
    mov     S9(%rsp), %rax
    mov     %rax, ShellJob_context(%rsi)
    mov     S8(%rsp), %rax
    mov     %rax, ShellJob_count(%rsi)
    mov     SrCtx_pool(%rbx), %rdi
    CALL_GLOBAL lantern_shell_pool_run
    movq    $0, S10(%rsp)
71: mov     S10(%rsp), %rax
    cmp     S8(%rsp), %rax
    jae     8f
    imul    $SR_JOB_BYTES, %rax, %r13
    add     S9(%rsp), %r13
    cmpq    $0, SrCtx_status(%r13)
    jne     72f
    incq    S10(%rsp)
    jmp     71b
72: mov     SrCtx_tree(%rbx), %rdi
    lea     CacheTree_count(%rdi), %rsi
    lea     SrCtx_old(%rbx), %rdx
    mov     CacheTree_dirty(%rdi), %rcx
    add     SrCtx_cache(%rbx), %rcx
    call    lantern_sr_clean
    mov     SrCtx_front(%rbx), %rax
    mov     %rax, (%r12)
    jmp     50f
8:  mov     %rbx, %rdi                      # then the upper levels
    mov     S9(%rsp), %rax
    mov     SrCtx_levels(%rax), %rsi
    call    lantern_sr_levels
    mov     SrCtx_front(%rbx), %rax
    mov     %rax, (%r12)
    jmp     60f
50: mov     %rbx, %rdi                      # alone: the leaves, then every level
    call    lantern_sr_leaves
    test    %rax, %rax
    jz      51f
    mov     %rax, SrCtx_status(%rbx)        # a failure: the tree holds nothing
    mov     SrCtx_tree(%rbx), %rdi
    lea     CacheTree_count(%rdi), %rsi
    lea     SrCtx_old(%rbx), %rdx
    mov     CacheTree_dirty(%rdi), %rcx
    add     SrCtx_cache(%rbx), %rcx
    call    lantern_sr_clean
    mov     SrCtx_status(%rbx), %rax
    LEAVE (SrCtx__mem + 32)
51: mov     %rbx, %rdi
    xor     %esi, %esi
    call    lantern_sr_levels
60: mov     %rbx, %rdi
    call    lantern_sr_post
    xor     %eax, %eax
    LEAVE (SrCtx__mem + 32)
END_FUNCTION lantern_sr_tree

# A job of lantern_sr_tree: the SrCtx of job rsi of the regions at rdi, its leaves then its levels; its status in it. rbx the SrCtx.
LOCAL_FUNCTION lantern_sr_job
    ENTER 0
    imul    $SR_JOB_BYTES, %rsi, %rbx
    add     %rdi, %rbx
    mov     %rbx, %rdi
    call    lantern_sr_leaves
    mov     %rax, SrCtx_status(%rbx)
    test    %rax, %rax
    jnz     9f
    mov     %rbx, %rdi
    xor     %esi, %esi
    call    lantern_sr_levels
9:  xor     %eax, %eax
    LEAVE 0
END_FUNCTION lantern_sr_job

/*
 * The leaves lo to hi of the SrCtx rdi: a chunk, or an element's root, that differs from the last
 * root's is written and made dirty. rax = 0, or a status of ssz_hash_tree_root. rbx the SrCtx, rbp
 * the cache, r12 scratch, r13 data, r14 the area, r15 hi, S7 a leaf, S8 the level's nodes, S9 its
 * dirty bits, S10 the old count. Locals: L the tree.
 */
LOCAL_FUNCTION lantern_sr_leaves
    ENTER 16
    mov     %rdi, %rbx
    mov     SrCtx_tree(%rbx), %rax
    mov     %rax, L(%rsp)
    mov     SrCtx_cache(%rbx), %rbp
    mov     SrCtx_scratch(%rbx), %r12
    mov     SrCtx_area(%rbx), %r14
    mov     SrCtx_data(%rbx), %r13
    mov     SrCtx_hi(%rbx), %r15
    mov     SrCtx_lo(%rbx), %rcx
    mov     %rcx, S7(%rsp)
    mov     SrCtx_old(%rbx), %rcx
    mov     %rcx, S10(%rsp)
    mov     CacheTree_nodes(%rax), %rcx
    add     %rbp, %rcx
    mov     %rcx, S8(%rsp)
    mov     CacheTree_dirty(%rax), %rcx
    add     %rbp, %rcx
    mov     %rcx, S9(%rsp)
4:  mov     S7(%rsp), %rcx
    cmp     %r15, %rcx
    jae     20f
    mov     %rcx, %rdi                      # the leaf
    shl     $5, %rdi
    add     S8(%rsp), %rdi
    cmpq    $0, SrCtx_elem(%rbx)
    je      10f
    mov     %rcx, %rsi                      # the chunk; the last one padded
    shl     $5, %rsi
    add     %r13, %rsi
    lea     1(%rcx), %rax
    cmp     SrCtx_leaves(%rbx), %rax
    jne     6f
    mov     SrCtx_bytes(%rbx), %rax
    and     $31, %eax
    jz      6f
    lea     STATE_ROOT_CHUNK(%r14), %rdx
    pxor    %xmm0, %xmm0
    movdqu  %xmm0, (%rdx)
    movdqu  %xmm0, 16(%rdx)
    xor     %r8d, %r8d
5:  movzbl  (%rsi,%r8), %r9d
    mov     %r9b, (%rdx,%r8)
    inc     %r8
    cmp     %rax, %r8
    jb      5b
    mov     %rdx, %rsi
6:  cmp     S10(%rsp), %rcx                 # a leaf of the last root stays when the chunk does
    jae     7f
    NE32    %rsi, %rdi, 7f
    jmp     19f
7:  COPY32  %rdi, %rsi
    jmp     18f
10: mov     L(%rsp), %rax                   # an element and its copy
    mov     CacheTree_copy(%rax), %r8
    mov     CacheTree_copies(%rax), %rdx
    mov     %rcx, %rax
    imul    %r8, %rax
    lea     (%r13,%rax), %rsi
    add     %rbp, %rdx
    add     %rax, %rdx
    cmp     S10(%rsp), %rcx
    jae     12f
    xor     %eax, %eax
11: mov     (%rsi,%rax), %r9
    cmp     (%rdx,%rax), %r9
    jne     12f
    add     $8, %rax
    cmp     %r8, %rax
    jb      11b
    jmp     19f
12: xor     %eax, %eax                      # the copy takes the element, the leaf its root
13: mov     (%rsi,%rax), %r9
    mov     %r9, (%rdx,%rax)
    add     $8, %rax
    cmp     %r8, %rax
    jb      13b
    mov     SrCtx_front(%rbx), %rax
    mov     %rax, (%r12)
    mov     %rdi, %rcx
    mov     SrCtx_desc(%rbx), %rdi
    mov     %r12, %rdx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jz      18f
    LEAVE 16
18: mov     S7(%rsp), %rcx                  # the leaf is dirty
    mov     S9(%rsp), %rax
    mov     %rcx, %rdx
    shr     $6, %rdx
    mov     (%rax,%rdx,8), %r8
    bts     %rcx, %r8
    mov     %r8, (%rax,%rdx,8)
19: incq    S7(%rsp)
    jmp     4b
20: xor     %eax, %eax
    LEAVE 16
END_FUNCTION lantern_sr_leaves

# The level of an SrCtx: S8 its nodes, S9 its dirty bits, S10 its capacity, r15 its nodes in use, r13 it, to the next.
.macro SR_UP
    mov     S10(%rsp), %rax
    shl     $(5), %rax
    add     %rax, S8(%rsp)
    mov     S10(%rsp), %rax
    add     $(63), %rax
    shr     $(6), %rax
    shl     $(3), %rax
    add     %rax, S9(%rsp)
    mov     S10(%rsp), %rax
    inc     %rax
    shr     $(1), %rax
    mov     %rax, S10(%rsp)
    inc     %r15
    shr     $(1), %r15
    inc     %r13
.endm

/*
 * From level rsi of the SrCtx rdi, level by level up to its `levels`, the parents of dirty nodes
 * of its range lo to hi. rbx the SrCtx, rbp the cache, r12 the last level, r13 the level, r14 the
 * area, r15 the level's nodes in use, S7 a word, S8 the level's nodes, S9 its dirty bits, S10 its
 * capacity. Locals: L the next level's nodes, L+8 its dirty bits, L+16 a word, L+24 a parent,
 * L+32 lo, L+40 hi, L+48 the words' end, L+56 the first level.
 */
LOCAL_FUNCTION lantern_sr_levels
    ENTER 64
    mov     %rdi, %rbx
    mov     %rsi, (L + 56)(%rsp)
    mov     SrCtx_tree(%rbx), %rax
    mov     SrCtx_cache(%rbx), %rbp
    mov     SrCtx_area(%rbx), %r14
    mov     SrCtx_levels(%rbx), %r12
    mov     CacheTree_nodes(%rax), %rcx
    add     %rbp, %rcx
    mov     %rcx, S8(%rsp)
    mov     CacheTree_dirty(%rax), %rcx
    add     %rbp, %rcx
    mov     %rcx, S9(%rsp)
    mov     CacheTree_capacity(%rax), %rcx
    mov     %rcx, S10(%rsp)
    mov     SrCtx_leaves(%rbx), %r15
    mov     SrCtx_lo(%rbx), %rax
    mov     %rax, (L + 32)(%rsp)
    mov     SrCtx_hi(%rbx), %rax
    mov     %rax, (L + 40)(%rsp)
    xor     %r13d, %r13d
1:  cmp     (L + 56)(%rsp), %r13            # up to the first level
    jae     22f
    SR_UP
    shrq    (L + 32)(%rsp)
    incq    (L + 40)(%rsp)
    shrq    (L + 40)(%rsp)
    jmp     1b
22: cmp     $1, %r15
    jbe     30f
    cmp     %r12, %r13
    jae     30f
    mov     S10(%rsp), %rax
    shl     $5, %rax
    add     S8(%rsp), %rax
    mov     %rax, L(%rsp)
    mov     S10(%rsp), %rax
    add     $63, %rax
    shr     $6, %rax
    shl     $3, %rax
    add     S9(%rsp), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     (L + 32)(%rsp), %rax            # the words of the range
    shr     $6, %rax
    mov     %rax, S7(%rsp)
    mov     (L + 40)(%rsp), %rax
    add     $63, %rax
    shr     $6, %rax
    lea     63(%r15), %rcx
    shr     $6, %rcx
    cmp     %rcx, %rax
    cmova   %rcx, %rax
    mov     %rax, (L + 48)(%rsp)
23: mov     S7(%rsp), %rcx
    cmp     (L + 48)(%rsp), %rcx
    jae     29f
    mov     S9(%rsp), %rax
    mov     (%rax,%rcx,8), %rdx
    test    %rdx, %rdx
    jz      28f
    movq    $0, (%rax,%rcx,8)
24: test    %rdx, %rdx
    jz      28f
    bsf     %rdx, %rcx                      # the lowest dirty bit
    btr     %rcx, %rdx
    test    $1, %cl
    jnz     25f
    lea     1(%rcx), %rax                   # an even node covers its sibling
    btr     %rax, %rdx
25: mov     S7(%rsp), %rax
    shl     $6, %rax
    add     %rax, %rcx
    shr     $1, %rcx                        # the parent
    mov     %rdx, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
    mov     %rcx, %rdi                      # the left child
    shl     $6, %rdi
    add     S8(%rsp), %rdi
    lea     1(%rcx,%rcx), %rax
    mov     %rax, %rsi                      # the right child, or the zero hash past the level
    shl     $5, %rsi
    add     S8(%rsp), %rsi
    cmp     %r15, %rax
    jb      26f
    mov     %r13, %rsi
    shl     $5, %rsi
    add     %r14, %rsi
26: mov     %rcx, %rdx
    shl     $5, %rdx
    add     L(%rsp), %rdx
    SR_HASH_PAIR
    mov     (L + 24)(%rsp), %rcx            # the parent is dirty
    mov     (L + 8)(%rsp), %rax
    mov     %rcx, %rdx
    shr     $6, %rdx
    mov     (%rax,%rdx,8), %r8
    bts     %rcx, %r8
    mov     %r8, (%rax,%rdx,8)
    mov     (L + 16)(%rsp), %rdx
    jmp     24b
28: incq    S7(%rsp)
    jmp     23b
29: SR_UP
    shrq    (L + 32)(%rsp)
    incq    (L + 40)(%rsp)
    shrq    (L + 40)(%rsp)
    jmp     22b
30: LEAVE 64
END_FUNCTION lantern_sr_levels

/*
 * The root of the SrCtx rdi from its top: up to the limit's depth with zero hashes, the length mixed
 * in for a list, to out; the tree's count becomes its leaves. rbx the SrCtx, rbp the cache, r13 the
 * level, r14 the area, r15 the nodes in use, S8 the level's nodes, S9 its dirty bits, S10 its capacity.
 */
LOCAL_FUNCTION lantern_sr_post
    ENTER 0
    mov     %rdi, %rbx
    mov     SrCtx_tree(%rbx), %rax
    mov     SrCtx_cache(%rbx), %rbp
    mov     SrCtx_area(%rbx), %r14
    mov     CacheTree_nodes(%rax), %rcx
    add     %rbp, %rcx
    mov     %rcx, S8(%rsp)
    mov     CacheTree_dirty(%rax), %rcx
    add     %rbp, %rcx
    mov     %rcx, S9(%rsp)
    mov     CacheTree_capacity(%rax), %rcx
    mov     %rcx, S10(%rsp)
    mov     SrCtx_leaves(%rbx), %r15
    xor     %r13d, %r13d
1:  cmp     $1, %r15                        # the top
    jbe     2f
    SR_UP
    jmp     1b
2:  mov     S9(%rsp), %rax                  # the top's bit
    movq    $0, (%rax)
    mov     SrCtx_out(%rbx), %rdi
    test    %r15, %r15
    jnz     31f
    mov     SrCtx_depth(%rbx), %rax         # no leaves: the zero hash of the limit's depth
    shl     $5, %rax
    add     %r14, %rax
    COPY32  %rdi, %rax
    jmp     33f
31: mov     S8(%rsp), %rax
    COPY32  %rdi, %rax
32: cmp     SrCtx_depth(%rbx), %r13         # up to the limit's depth
    jae     33f
    mov     SrCtx_out(%rbx), %rdi
    mov     %r13, %rsi
    shl     $5, %rsi
    add     %r14, %rsi
    mov     %rdi, %rdx
    SR_HASH_PAIR
    inc     %r13
    jmp     32b
33: cmpq    $0, SrCtx_list(%rbx)            # a list: mix_in_length
    je      34f
    lea     STATE_ROOT_CHUNK(%r14), %rsi
    mov     SrCtx_count(%rbx), %rax
    mov     %rax, (%rsi)
    movq    $0, 8(%rsi)
    movq    $0, 16(%rsi)
    movq    $0, 24(%rsi)
    mov     SrCtx_out(%rbx), %rdi
    mov     %rdi, %rdx
    SR_HASH_PAIR
34: mov     SrCtx_leaves(%rbx), %rax
    mov     SrCtx_tree(%rbx), %rcx
    mov     %rax, CacheTree_count(%rcx)
    LEAVE 0
END_FUNCTION lantern_sr_post

/* Reset after a failure. Pointers to capacity, count, old and the dirty words.
 * Sum all rounded level spans before clearing the contiguous bitmaps. */
LOCAL_FUNCTION lantern_sr_clean
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r8
    xor     %eax, %eax
1:  cmp     $1, %r8
    jbe     2f
    lea     63(%r8), %r9
    shr     $6, %r9
    add     %r9, %rax
    add     $1, %r8
    shr     $1, %r8
    jmp     1b
2:  add     %r8, %rax
    movq    $0, (%rsi)
    movq    $0, (%rdx)
3:  test    %rax, %rax
    jz      4f
    movq    $0, (%rcx)
    add     $8, %rcx
    sub     $1, %rax
    jmp     3b
4:  ret
END_FUNCTION lantern_sr_clean
.endif

.if FORK >= FORK_GLOAS
/* rax = 4^k and rdx = (4^k - 1) / 3, the leaves of the levels before level k of a spine, for k in register k. Uses rcx. */
.macro SPINE_LEVEL k
    mov     \k, %rcx
    add     %rcx, %rcx
    mov     $1, %eax
    shl     %cl, %rax
    lea     -1(%rax), %rdx
    movabs  $0x5555555555555555, %rcx
    and     %rcx, %rdx                      # k pairs of bits 01
.endm

/*
 * The root of a progressive list from its spine of trees at rdi, tree k for level k of 4^k
 * leaves: data rsi, count rdx elements, rcx the bytes of a basic element or the descriptor of a
 * container type (an address above 4095), the root to r9, rax a ShellPool or 0. From the last
 * level that holds leaves down to level 0, the level's root from lantern_sr_tree at depth 2k is
 * hashed on the left of the spine after it, which starts as 32 zero bytes; then the count is
 * mixed in. rax = 0, 1 when the leaves pass a tree's capacity or need more than SR_SPINE_LEVELS
 * levels, or a status of ssz_hash_tree_root. rbp the cache, r12 scratch with its front's size
 * set, r14 the area. rbx the first tree, r13 data, r15 count, S7 the element bytes or 0, S8 rcx,
 * S9 the level, S10 out. Locals: L the pool, L+8 the leaves.
 */
LOCAL_FUNCTION lantern_sr_spine
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %r13
    mov     %rdx, %r15
    mov     %rcx, S8(%rsp)
    mov     %r9, S10(%rsp)
    mov     %rax, L(%rsp)
    xor     %eax, %eax
    cmp     $4096, %rcx
    jae     1f
    mov     %rcx, %rax
1:  mov     %rax, S7(%rsp)
    pxor    %xmm0, %xmm0                    # the end of the spine
    movdqu  %xmm0, (%r9)
    movdqu  %xmm0, 16(%r9)
    mov     %r15, %rax                      # the leaves: elements, or chunks
    cmpq    $0, S7(%rsp)
    je      2f
    imulq   S7(%rsp), %rax
    add     $31, %rax
    shr     $5, %rax
2:  mov     %rax, (L + 8)(%rsp)
    movq    $0, S9(%rsp)                    # the levels that hold leaves: (4^k - 1) / 3 below the leaves
3:  mov     S9(%rsp), %r8
    SPINE_LEVEL %r8
    cmp     (L + 8)(%rsp), %rdx
    jae     4f
    incq    S9(%rsp)
    cmpq    $SR_SPINE_LEVELS, S9(%rsp)
    jbe     3b
    mov     $1, %eax
    LEAVE 16
4:  cmpq    $0, S9(%rsp)                    # each level, the last first
    je      8f
    decq    S9(%rsp)
    mov     S9(%rsp), %r8
    SPINE_LEVEL %r8                         # rax its 4^k leaves, rdx its first leaf
    imul    $CacheTree__mem, %r8, %rdi
    add     %rbx, %rdi                      # its tree
    mov     S7(%rsp), %rcx
    test    %rcx, %rcx
    jz      5f
    shl     $5, %rdx                        # basic: its first element and its elements
    lea     (%r13,%rdx), %rsi
    mov     %rax, %r9
    shl     $5, %r9
    mov     %rdx, %rax
    xor     %edx, %edx
    div     %rcx
    mov     %rax, %r10
    mov     %r9, %rax
    xor     %edx, %edx
    div     %rcx
    mov     %rax, %r9
    jmp     6f
5:  mov     %rdx, %r10                      # containers: an element is a leaf
    mov     %rax, %r9
    mov     CacheTree_copy(%rdi), %rsi
    imul    %rdx, %rsi
    add     %r13, %rsi
6:  mov     %r15, %rdx                      # its elements: those from its first, at most a level's
    sub     %r10, %rdx
    cmp     %r9, %rdx
    cmova   %r9, %rdx
    mov     S8(%rsp), %rcx
    mov     S9(%rsp), %r8
    add     %r8, %r8                        # depth 2k, no length
    lea     STATE_ROOT_SUB(%r14), %r9
    mov     L(%rsp), %rax
    call    lantern_sr_tree
    test    %rax, %rax
    jnz     9f
    lea     STATE_ROOT_SUB(%r14), %rdi
    mov     S10(%rsp), %rsi
    mov     %rsi, %rdx
    SR_HASH_PAIR
    jmp     4b
8:  lea     STATE_ROOT_CHUNK(%r14), %rsi    # mix_in_length
    mov     %r15, (%rsi)
    movq    $0, 8(%rsi)
    movq    $0, 16(%rsi)
    movq    $0, 24(%rsi)
    mov     S10(%rsp), %rdi
    mov     %rdi, %rdx
    SR_HASH_PAIR
    xor     %eax, %eax
9:  LEAVE 16
END_FUNCTION lantern_sr_spine

/*
 * Level rdi (k) of the state's spine: its 4^k leaves from leaf (4^k - 1) / 3 of the area r14, a
 * leaf past the fields the zero hash, hashed in place up to depth 2k, so its root is at its first
 * leaf; with rsi the index in the level of one of its leaves (else all ones), the sibling of each
 * node on that leaf's path, from the leaf up, to rdx on. rax = rdx after them, rdx = the level's
 * root. rbx the leaf, rbp the cursor, r12 the first leaf's address, r13 the level's nodes, r15 a
 * pair, S7 the depth of its nodes, S8 the nodes of the depth above, S9 2k.
 */
LOCAL_FUNCTION lantern_sr_level
    ENTER 0
    mov     %rsi, %rbx
    mov     %rdx, %rbp
    lea     (%rdi,%rdi), %rax
    mov     %rax, S9(%rsp)
    SPINE_LEVEL %rdi                        # rax its 4^k leaves, rdx its first
    mov     %rdx, %rcx
    shl     $5, %rcx
    lea     STATE_ROOT_LEAVES(%r14,%rcx), %r12
    mov     $SR_COUNT, %r13d                # its fields
    sub     %rdx, %r13
    cmp     %rax, %r13
    cmova   %rax, %r13
    movq    $0, S7(%rsp)
1:  mov     S7(%rsp), %rax                  # up to depth 2k
    cmp     S9(%rsp), %rax
    jae     7f
    cmp     $-1, %rbx                       # the sibling on the path: a node, or the zero hash of the depth
    je      3f
    mov     %rbx, %rax
    xor     $1, %rax
    mov     %rax, %rsi
    shl     $5, %rsi
    add     %r12, %rsi
    cmp     %r13, %rax
    jb      2f
    mov     S7(%rsp), %rsi
    shl     $5, %rsi
    add     %r14, %rsi
2:  COPY32  %rbp, %rsi
    add     $32, %rbp
    shr     $1, %rbx
3:  lea     1(%r13), %rax
    shr     $1, %rax
    mov     %rax, S8(%rsp)
    xor     %r15d, %r15d
4:  cmp     S8(%rsp), %r15
    jae     6f
    mov     %r15, %rdi
    shl     $6, %rdi
    add     %r12, %rdi
    lea     32(%rdi), %rsi
    lea     1(%r15,%r15), %rax
    cmp     %r13, %rax
    jb      5f
    mov     S7(%rsp), %rsi                  # the zero hash of the depth
    shl     $5, %rsi
    add     %r14, %rsi
5:  mov     %r15, %rdx
    shl     $5, %rdx
    add     %r12, %rdx
    SR_HASH_PAIR
    inc     %r15
    jmp     4b
6:  mov     S8(%rsp), %r13
    incq    S7(%rsp)
    jmp     1b
7:  mov     %rbp, %rax
    mov     %r12, %rdx
    LEAVE 0
END_FUNCTION lantern_sr_level

/* Four progressive windows cover fields 0 through 84. The first three cover 0 through 20. */
.if SR_COUNT != 46
.error "recheck Gloas progressive windows against the field table"
.endif
.set SR_USED_LEVELS, 4
LOCAL_FUNCTION lantern_sr_levels_used
    UNWIND_END_PROLOGUE
    mov     $SR_USED_LEVELS, %eax
    mov     %rax, (%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_sr_levels_used

/*
 * The root of the BeaconState, a progressive container whose SR_COUNT fields are all active, from
 * the roots of its fields in the leaves of the area r14, to rdi. From the last level of the spine
 * that holds fields down to level 0, the level is hashed in place (lantern_sr_level) and its root
 * hashed on the left of the spine after it, which starts as 32 zero bytes; then the active fields
 * word, bit i of field i, is mixed in. rbx out, rbp the level k.
 */
LOCAL_FUNCTION lantern_sr_top
    ENTER 0
    mov     %rdi, %rbx
    call    lantern_sr_levels_used
    mov     (%rbx), %rbp
    pxor    %xmm0, %xmm0
    movdqu  %xmm0, (%rbx)
    movdqu  %xmm0, 16(%rbx)
1:  test    %rbp, %rbp                      # each level, the last first
    jz      8f
    dec     %rbp
    mov     %rbp, %rdi
    mov     $-1, %rsi
    xor     %edx, %edx
    call    lantern_sr_level
    mov     %rdx, %rdi
    mov     %rbx, %rsi
    mov     %rbx, %rdx
    SR_HASH_PAIR
    jmp     1b
8:  lea     STATE_ROOT_CHUNK(%r14), %rsi    # mix in the active fields word
    MOVQ    %rax, (1 << SR_COUNT) - 1
    mov     %rax, (%rsi)
    movq    $0, 8(%rsi)
    movq    $0, 16(%rsi)
    movq    $0, 24(%rsi)
    mov     %rbx, %rdi
    mov     %rbx, %rdx
    SR_HASH_PAIR
    LEAVE 0
END_FUNCTION lantern_sr_top
.endif

# The root of each field of the state into the leaves of the area, in field order: rbx state, rbp cache,
# r12 scratch, r14 the area, S10 the size of the front; r15, S7 and S8 are its own. To 90f for a tree past
# its capacity, 98f for a refusal of ssz.
.macro SR_FIELD_ROOTS pool
    ADDRESS %r15, state_root_fields
    movq    $SR_COUNT, S7(%rsp)
    lea     STATE_ROOT_LEAVES(%r14), %rax
    mov     %rax, S8(%rsp)
1:  cmpq    $(0), S7(%rsp)
    je      49f
    mov     S10(%rsp), %rax
    mov     %rax, (%r12)
    mov     (%r15), %rax                    # kind
    mov     8(%r15), %rsi
    add     %rbx, %rsi                      # the field
    cmp     $SR_LEAF, %rax
    jne     3f
    mov     S8(%rsp), %rdi
    pxor    %xmm0, %xmm0
    movdqu  %xmm0, (%rdi)
    movdqu  %xmm0, 16(%rdi)
    mov     24(%r15), %rcx
    rep movsb
    jmp     40f
3:  cmp     $SR_TYPE, %rax
    je      4f
    cmp     $SR_NESTED, %rax
    jne     5f
    mov     (%rsi), %rsi                    # the nested value of the part
    add     %rbx, %rsi
4:  ADDRESS %rdi, state_root_fields
    add     24(%r15), %rdi
    mov     %r12, %rdx
    mov     S8(%rsp), %rcx
    CALL_GLOBAL ssz_hash_tree_root
    test    %rax, %rax
    jnz     98f
    jmp     40f
5:  cmp     $SR_PVEC, %rax
    jne     41f
    mov     24(%r15), %rdx                  # the bytes, as elements of 1 byte; no length
    mov     $(1), %ecx
    mov     32(%r15), %r8
    jmp     8f
41: cmp     $SR_CVEC, %rax
    jne     42f
    mov     40(%r15), %rdx                  # n containers in place; no length
    ADDRESS %rcx, state_root_fields
    add     24(%r15), %rcx
    mov     32(%r15), %r8
    jmp     8f
.if FORK >= FORK_GLOAS
42: cmp     $SR_PSPINE, %rax
    jb      6f
    mov     8(%rsi), %rdx                   # a progressive list: its part, and its spine
    mov     (%rsi), %rsi
    add     %rbx, %rsi
    mov     24(%r15), %rcx
    cmp     $SR_PSPINE, %rax
    je      43f
    ADDRESS %rcx, state_root_fields
    add     24(%r15), %rcx
43: mov     16(%r15), %rdi
    imul    $CacheTree__mem, %rdi, %rdi
    lea     StateCache_trees(%rbp,%rdi), %rdi
    mov     S8(%rsp), %r9
.ifc \pool, none
    xor     %eax, %eax
.else
    mov     \pool(%rsp), %rax
.endif
    call    lantern_sr_spine
    jmp     44f
.else
42:
.endif
6:  mov     8(%rsi), %rdx                   # a list: its part
    mov     (%rsi), %rsi
    add     %rbx, %rsi
    mov     32(%r15), %r8
    or      $(256), %r8
    cmp     $SR_PLIST, %rax
    jne     7f
    mov     24(%r15), %rcx
    jmp     8f
7:  ADDRESS %rcx, state_root_fields         # containers of a descriptor
    add     24(%r15), %rcx
8:  mov     16(%r15), %rdi                  # its tree
    imul    $CacheTree__mem, %rdi, %rdi
    lea     StateCache_trees(%rbp,%rdi), %rdi
    mov     S8(%rsp), %r9
.ifc \pool, none
    xor     %eax, %eax
.else
    mov     \pool(%rsp), %rax
.endif
    call    lantern_sr_tree
44: cmp     $(1), %rax
    je      90f
    test    %rax, %rax
    jnz     98f
40: add     $(48), %r15
    addq    $(32), S8(%rsp)
    decq    S7(%rsp)
    jmp     1b
49:
.endm

/*
 * rbx state, rbp cache, r12 scratch, r13 out, r14 the area at the end of scratch, r15 the field
 * record, S7 the fields left, S8 the field's root, S9 the scratch size on entry, S10 the size of
 * the front, which callees get.
 */
SPEC_LEAF state_root
    xor     %r8d, %r8d                      # the cache's pool, or none
    test    %rsi, %rsi
    jz      1f
    mov     StateCache_pool(%rsi), %r8
1:  jmp     lantern_sr_root
SPEC_END state_root

# (state, cache, scratch, out, pool): state.md. As lantern_state_root, with the jobs of lantern_sr_tree on pool.
SPEC_LEAF state_root_pool
    jmp     lantern_sr_root
SPEC_END state_root_pool

/*
 * lantern_state_root with pool r8, or 0. rbx state, rbp cache, r12 scratch, r13 out, r14 the area at
 * the end of scratch, r15 the field record, S7 the fields left, S8 the field's root, S9 the scratch size
 * on entry, S10 the size of the front, which callees get. Locals: L the pool.
 */
LOCAL_FUNCTION lantern_sr_root
    ENTER 16
    mov     %r8, L(%rsp)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rcx, %r13
    mov     (%r12), %rax
    mov     %rax, S9(%rsp)
.if FORK > FORK_PHASE0
    test    %rbp, %rbp
    jz      90f
    cmp     $LANTERN_SCRATCH_FIXED, %rax
    jb      99f
    sub     $STATE_ROOT_AREA, %rax
    mov     %rax, S10(%rsp)
    lea     (%r12,%rax), %r14
    movq    $64, (STATE_ROOT_HASH + 88)(%r14)
    mov     %r14, %rsi
    ADDRESS %rdi, sr_zero_hashes
    call    lantern_sr_zeros
    SR_FIELD_ROOTS L
.if FORK >= FORK_GLOAS
    mov     %r13, %rdi
    call    lantern_sr_top
.else
50: lea     STATE_ROOT_LEAVES(%r14), %rdi   # zeros to the width, then merkleize
    pxor    %xmm0, %xmm0
    mov     $SR_COUNT, %ecx
51: cmp     $STATE_ROOT_WIDTH, %rcx
    jae     52f
    mov     %rcx, %rax
    shl     $5, %rax
    movdqu  %xmm0, (%rdi,%rax)
    movdqu  %xmm0, 16(%rdi,%rax)
    inc     %rcx
    jmp     51b
52: mov     $STATE_ROOT_WIDTH, %r15d
53: cmp     $1, %r15
    jbe     55f
    shr     $1, %r15
    movq    $0, S7(%rsp)
54: mov     S7(%rsp), %rax
    lea     STATE_ROOT_LEAVES(%r14), %rdx
    mov     %rax, %rdi
    shl     $6, %rdi
    add     %rdx, %rdi
    lea     32(%rdi), %rsi
    shl     $5, %rax
    add     %rax, %rdx
    SR_HASH_PAIR
    incq    S7(%rsp)
    cmp     %r15, S7(%rsp)
    jb      54b
    jmp     53b
55: lea     STATE_ROOT_LEAVES(%r14), %rax
    COPY32  %r13, %rax
.endif
    mov     S9(%rsp), %rax
    mov     %rax, (%r12)
    xor     %eax, %eax
    LEAVE 16
98: mov     S9(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 16
99: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
.endif
90: mov     S9(%rsp), %rax                  # ssz_hash_tree_root of the state
    mov     %rax, (%r12)
    ADDRESS %rdi, lantern_type_BeaconState
    mov     %rbx, %rsi
    mov     %r12, %rdx
    mov     %r13, %rcx
    CALL_GLOBAL ssz_hash_tree_root
    LEAVE 16
END_FUNCTION lantern_sr_root

/* A Branch for lantern_state_branch: the most roots of a field's, from gloas 11. */
.if FORK >= FORK_GLOAS
.set SR_BRANCH_ROOM, 24 + 11 * 32
.else
.set SR_BRANCH_ROOM, 24 + 8 * 32
.endif

/*
 * rbx state, rbp cache, then the nodes of a level or a level, r12 scratch, r13 out, r14 the area at
 * the end of scratch, r15 the leaf's index, S7 a node, from gloas the field's level k, S8 the next
 * root of out, S9 the scratch size on entry, S10 the size of the front, which callees get. Locals:
 * L the field, L+8 the generalized index.
 */
SPEC_FUNCTION state_branch
    ENTER 16
.if FORK == FORK_PHASE0
    mov     $LANTERN_NO_STATE_ANSWER, %eax
    LEAVE 16
.else
    cmp     $LC_BRANCH_FINALIZED_ROOT, %rsi
    ja      97f
    mov     %rdi, %rbx
    mov     %rsi, L(%rsp)
    mov     %rdx, %rbp
    mov     %rcx, %r12
    mov     %r8, %r13
    mov     (%r12), %rax
    mov     %rax, S9(%rsp)
.if FORK >= FORK_GLOAS
    lea     CURRENT_SYNC_COMMITTEE_GINDEX_GLOAS(%rsi), %rcx   # the generalized index: next_sync_committee's the one after
    cmp     $LC_BRANCH_FINALIZED_ROOT, %rsi
    jne     1f
    mov     $FINALIZED_ROOT_GINDEX_GLOAS, %ecx
.else
    lea     (STATE_ROOT_WIDTH + 22)(%rsi), %rcx # the generalized index: current_sync_committee is field 22, next 23
    cmp     $LC_BRANCH_FINALIZED_ROOT, %rsi
    jne     1f
    mov     $((STATE_ROOT_WIDTH + 20) * 2 + 1), %ecx    # finalized_checkpoint (field 20), then its root
.endif
1:  mov     %rcx, (L + 8)(%rsp)
    test    %rbp, %rbp
    jz      90f
    cmp     $LANTERN_SCRATCH_FIXED, %rax
    jb      99f
    sub     $STATE_ROOT_AREA, %rax
    mov     %rax, S10(%rsp)
    lea     (%r12,%rax), %r14
    movq    $64, (STATE_ROOT_HASH + 88)(%r14)
    mov     %r14, %rsi
    ADDRESS %rdi, sr_zero_hashes
    call    lantern_sr_zeros
    SR_FIELD_ROOTS none
.if FORK >= FORK_GLOAS
    mov     %r13, S8(%rsp)                  # the branch; for the finalized root, the epoch's leaf first
    mov     L(%rsp), %rax
    lea     22(%rax), %r15                  # the field: current_sync_committee 22, next 23, finalized_checkpoint 20
    cmp     $LC_BRANCH_FINALIZED_ROOT, %rax
    jne     2f
    mov     $20, %r15d
    mov     (BeaconState_finalized_checkpoint + Checkpoint_epoch)(%rbx), %rax
    mov     %rax, (%r13)
    movq    $0, 8(%r13)
    movq    $0, 16(%r13)
    movq    $0, 24(%r13)
    addq    $32, S8(%rsp)
2:  xor     %ebp, %ebp                      # its level k (S7): the last whose first leaf is at most the field
3:  lea     1(%rbp), %rdi
    SPINE_LEVEL %rdi
    cmp     %rdx, %r15
    jb      4f
    inc     %rbp
    jmp     3b
4:  mov     %rbp, S7(%rsp)
    lea     L(%rsp), %rdi
    call    lantern_sr_levels_used
    mov     L(%rsp), %rbp
5:  test    %rbp, %rbp
    jz      6f
    dec     %rbp
    mov     $-1, %rsi
    cmp     S7(%rsp), %rbp
    jne     51f
    SPINE_LEVEL %rbp
    mov     %r15, %rsi
    sub     %rdx, %rsi
51: mov     %rbp, %rdi
    mov     S8(%rsp), %rdx
    call    lantern_sr_level
    mov     %rax, S8(%rsp)
    jmp     5b
6:  mov     S8(%rsp), %rdi                  # the rest of the spine after level k, from the last level down
    pxor    %xmm0, %xmm0
    movdqu  %xmm0, (%rdi)
    movdqu  %xmm0, 16(%rdi)
    lea     L(%rsp), %rdi
    call    lantern_sr_levels_used
    mov     L(%rsp), %rbp
61: dec     %rbp
    cmp     S7(%rsp), %rbp
    jbe     62f
    SPINE_LEVEL %rbp
    shl     $5, %rdx
    lea     STATE_ROOT_LEAVES(%r14,%rdx), %rdi
    mov     S8(%rsp), %rsi
    mov     %rsi, %rdx
    SR_HASH_PAIR
    jmp     61b
62: addq    $32, S8(%rsp)
    mov     S7(%rsp), %rbp                  # the roots of the levels before k, from level k - 1 down
63: test    %rbp, %rbp
    jz      64f
    dec     %rbp
    SPINE_LEVEL %rbp
    shl     $5, %rdx
    lea     STATE_ROOT_LEAVES(%r14,%rdx), %rsi
    mov     S8(%rsp), %rdi
    COPY32  %rdi, %rsi
    addq    $32, S8(%rsp)
    jmp     63b
64: mov     S8(%rsp), %rdi                  # the active fields word
    MOVQ    %rax, (1 << SR_COUNT) - 1
    mov     %rax, (%rdi)
    movq    $0, 8(%rdi)
    movq    $0, 16(%rdi)
    movq    $0, 24(%rdi)
.else
    lea     STATE_ROOT_LEAVES(%r14), %rdi   # zeros to the width
    pxor    %xmm0, %xmm0
    mov     $SR_COUNT, %ecx
2:  cmp     $STATE_ROOT_WIDTH, %rcx
    jae     3f
    mov     %rcx, %rax
    shl     $5, %rax
    movdqu  %xmm0, (%rdi,%rax)
    movdqu  %xmm0, 16(%rdi,%rax)
    inc     %rcx
    jmp     2b
3:  mov     %r13, S8(%rsp)                  # the branch; for the finalized root, the epoch's leaf first
    mov     L(%rsp), %rax
    lea     22(%rax), %r15
    cmp     $LC_BRANCH_FINALIZED_ROOT, %rax
    jne     4f
    mov     $20, %r15d
    mov     (BeaconState_finalized_checkpoint + Checkpoint_epoch)(%rbx), %rax
    mov     %rax, (%r13)
    movq    $0, 8(%r13)
    movq    $0, 16(%r13)
    movq    $0, 24(%r13)
    addq    $32, S8(%rsp)
4:  mov     $STATE_ROOT_WIDTH, %ebp
5:  cmp     $1, %rbp                        # each level: the sibling, then the level above
    jbe     7f
    mov     %r15, %rax
    xor     $1, %rax
    shl     $5, %rax
    lea     STATE_ROOT_LEAVES(%r14,%rax), %rsi
    mov     S8(%rsp), %rdi
    COPY32  %rdi, %rsi
    addq    $32, S8(%rsp)
    shr     $1, %rbp
    movq    $0, S7(%rsp)
6:  mov     S7(%rsp), %rax
    lea     STATE_ROOT_LEAVES(%r14), %rdx
    mov     %rax, %rdi
    shl     $6, %rdi
    add     %rdx, %rdi
    lea     32(%rdi), %rsi
    shl     $5, %rax
    add     %rax, %rdx
    SR_HASH_PAIR
    incq    S7(%rsp)
    cmp     %rbp, S7(%rsp)
    jb      6b
    shr     $1, %r15
    jmp     5b
.endif
7:  mov     S9(%rsp), %rax
    mov     %rax, (%r12)
    xor     %eax, %eax
    LEAVE 16
98: mov     S9(%rsp), %rcx
    mov     %rcx, (%r12)
    LEAVE 16
99: mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
97: mov     $LANTERN_INVALID_EVENT, %eax
    LEAVE 16
90: mov     S9(%rsp), %rax                  # ssz_build_proof of the state, into a Branch at the end of scratch
    mov     %rax, (%r12)
    sub     $SR_BRANCH_ROOM, %rax
    jb      99b
    mov     %rax, (%r12)
    lea     (%r12,%rax), %r15
    movq    $SR_BRANCH_ROOM, (%r15)
    movq    $24, 8(%r15)
    movq    $0, 16(%r15)
    ADDRESS %rdi, lantern_type_BeaconState
    mov     %rbx, %rsi
    lea     (L + 8)(%rsp), %rdx
    mov     %r12, %rcx
    mov     %r15, %r8
    CALL_GLOBAL ssz_build_proof
    mov     S9(%rsp), %rcx
    mov     %rcx, (%r12)
    test    %rax, %rax
    jnz     91f
    mov     16(%r15), %rdx
    shl     $5, %rdx
    lea     24(%r15), %rsi
    mov     %r13, %rdi
    call    lantern_copy
    xor     %eax, %eax
91: LEAVE 16
.endif
SPEC_END state_branch
