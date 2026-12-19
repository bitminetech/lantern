/*
 * Deposits and the validator registry, ARM64. Requirements: docs/reference/block-processing.md
 * and docs/reference/epoch-processing.md.
 */

.if FORK >= FORK_ELECTRA
.if (PendingDeposit_pubkey != DepositData_pubkey) || (PendingDeposit_withdrawal_credentials != DepositData_withdrawal_credentials) || (PendingDeposit_amount != DepositData_amount) || (PendingDeposit_signature != DepositData_signature)
.error "PendingDeposit does not start with the DepositData layout"
.endif
.endif
.if (DepositMessage_pubkey != DepositData_pubkey) || (DepositMessage_withdrawal_credentials != DepositData_withdrawal_credentials) || (DepositMessage_amount != DepositData_amount)
.error "DepositData does not start with the DepositMessage layout"
.endif

/*
 * The lists that grow with each validator, as PartSpecs: PartRef, next PartRef (0: the
 * part ends at the end of the value), stride.
 */
.if FORK >= FORK_GLOAS
.set INACTIVITY_SCORES_NEXT, BeaconState_historical_summaries
.elseif FORK >= FORK_BELLATRIX
.set INACTIVITY_SCORES_NEXT, BeaconState_latest_execution_payload_header
.else
.set INACTIVITY_SCORES_NEXT, 0
.endif
.macro VALIDATOR_LISTS m
    \m part_validators, BeaconState_validators, BeaconState_balances, Validator__mem
.if FORK == FORK_PHASE0
    \m part_balances, BeaconState_balances, BeaconState_previous_epoch_attestations, 8
.else
    \m part_balances, BeaconState_balances, BeaconState_previous_epoch_participation, 8
    \m part_previous_epoch_participation, BeaconState_previous_epoch_participation, BeaconState_current_epoch_participation, 1
    \m part_current_epoch_participation, BeaconState_current_epoch_participation, BeaconState_inactivity_scores, 1
    \m part_inactivity_scores, BeaconState_inactivity_scores, INACTIVITY_SCORES_NEXT, 8
.endif
.endm

.macro PART_SPEC label, ref, next, stride
\label:
    .quad \ref, \next, \stride
.endm

    RODATA
    .p2align 3
VALIDATOR_LISTS PART_SPEC

/* x9 = min(x9, free entries of one list of state x0). Uses x10-x13, x16. */
.macro LIST_ROOM label, ref, next, stride
    LDQ     x10, x0, \ref
    LDQ     x11, x0, (\ref) + 8
    .if \next
    LDQ     x12, x0, \next
    .else
    ldr     x12, [x0]                       /* the last part ends at the end of the value */
    .endif
    sub     x12, x12, x10
    .if \stride > 1
    mov     x13, #\stride
    udiv    x12, x12, x13
    .endif
    sub     x12, x12, x11
    cmp     x12, x9
    csel    x9, x12, x9, lo
.endm

/*
 * Minimum number of free entries. The running minimum is below 2^57.
 * Subtract the difference only if neither the candidate nor the difference
 * has bit 63 set. This also handles participation spans above 2^63.
 */
LOCAL_FUNCTION lantern_validator_room
    UNWIND_END_PROLOGUE
    /* Validators. */
    ldr     x13, [x0]
    ldr     x12, [x0, #16]
    sub     x12, x12, x13
    lsr     x12, x12, #7
    ldr     x13, [x0, #8]
    sub     x12, x12, x13
    mov     x10, x12
    /* Balances. */
    ldr     x13, [x0, #24]
    ldr     x12, [x0, #40]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x13, [x0, #32]
    sub     x12, x12, x13
    mov     x13, x10
    sub     x13, x13, x12
    orr     x12, x12, x13
    lsr     x12, x12, #63
    sub     x12, x12, #1
    and     x13, x13, x12
    sub     x10, x10, x13
    /* Previous participation. */
    ldr     x13, [x0, #48]
    ldr     x12, [x0, #64]
    sub     x12, x12, x13
    ldr     x13, [x0, #56]
    sub     x12, x12, x13
    mov     x13, x10
    sub     x13, x13, x12
    orr     x12, x12, x13
    lsr     x12, x12, #63
    sub     x12, x12, #1
    and     x13, x13, x12
    sub     x10, x10, x13
    /* Current participation. */
    ldr     x13, [x0, #72]
    ldr     x12, [x0, #88]
    sub     x12, x12, x13
    ldr     x13, [x0, #80]
    sub     x12, x12, x13
    mov     x13, x10
    sub     x13, x13, x12
    orr     x12, x12, x13
    lsr     x12, x12, #63
    sub     x12, x12, #1
    and     x13, x13, x12
    sub     x10, x10, x13
    /* Inactivity scores. */
    ldr     x13, [x0, #96]
    ldr     x12, [x0, #112]
    sub     x12, x12, x13
    lsr     x12, x12, #3
    ldr     x13, [x0, #104]
    sub     x12, x12, x13
    mov     x13, x10
    sub     x13, x13, x12
    orr     x12, x12, x13
    lsr     x12, x12, #63
    sub     x12, x12, #1
    and     x13, x13, x12
    sub     x10, x10, x13
    str     x10, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_validator_room

.if Validator__mem != 128
.error "unexpected Validator stride"
.endif

/* Five (offset, count, end) triples and one output word. In Phase 0 the
 * repeated validator span at smaller strides cannot lower the minimum. */
.macro VALIDATOR_CAPACITY base
    LDQ     x9, x0, BeaconState_validators
    str     x9, [sp, #(\base + 0)]
    LDQ     x9, x0, BeaconState_validators + 8
    str     x9, [sp, #(\base + 8)]
    LDQ     x9, x0, BeaconState_balances
    str     x9, [sp, #(\base + 16)]
.if FORK == FORK_PHASE0
    LDQ     x9, x0, BeaconState_balances
    str     x9, [sp, #(\base + 24)]
    LDQ     x9, x0, BeaconState_balances + 8
    str     x9, [sp, #(\base + 32)]
    LDQ     x9, x0, BeaconState_previous_epoch_attestations
    str     x9, [sp, #(\base + 40)]
    LDQ     x9, x0, BeaconState_validators
    str     x9, [sp, #(\base + 48)]
    LDQ     x9, x0, BeaconState_validators + 8
    str     x9, [sp, #(\base + 56)]
    LDQ     x9, x0, BeaconState_balances
    str     x9, [sp, #(\base + 64)]
    LDQ     x9, x0, BeaconState_validators
    str     x9, [sp, #(\base + 72)]
    LDQ     x9, x0, BeaconState_validators + 8
    str     x9, [sp, #(\base + 80)]
    LDQ     x9, x0, BeaconState_balances
    str     x9, [sp, #(\base + 88)]
    LDQ     x9, x0, BeaconState_validators
    str     x9, [sp, #(\base + 96)]
    LDQ     x9, x0, BeaconState_validators + 8
    str     x9, [sp, #(\base + 104)]
    LDQ     x9, x0, BeaconState_balances
    str     x9, [sp, #(\base + 112)]
.else
    LDQ     x9, x0, BeaconState_balances
    str     x9, [sp, #(\base + 24)]
    LDQ     x9, x0, BeaconState_balances + 8
    str     x9, [sp, #(\base + 32)]
    LDQ     x9, x0, BeaconState_previous_epoch_participation
    str     x9, [sp, #(\base + 40)]
    LDQ     x9, x0, BeaconState_previous_epoch_participation
    str     x9, [sp, #(\base + 48)]
    LDQ     x9, x0, BeaconState_previous_epoch_participation + 8
    str     x9, [sp, #(\base + 56)]
    LDQ     x9, x0, BeaconState_current_epoch_participation
    str     x9, [sp, #(\base + 64)]
    LDQ     x9, x0, BeaconState_current_epoch_participation
    str     x9, [sp, #(\base + 72)]
    LDQ     x9, x0, BeaconState_current_epoch_participation + 8
    str     x9, [sp, #(\base + 80)]
    LDQ     x9, x0, BeaconState_inactivity_scores
    str     x9, [sp, #(\base + 88)]
    LDQ     x9, x0, BeaconState_inactivity_scores
    str     x9, [sp, #(\base + 96)]
    LDQ     x9, x0, BeaconState_inactivity_scores + 8
    str     x9, [sp, #(\base + 104)]
    LDQ     x9, x0, INACTIVITY_SCORES_NEXT
    str     x9, [sp, #(\base + 112)]
.endif
    add     x0, sp, #(\base)
    add     x1, sp, #(\base + 120)
    bl      lantern_validator_room
    ldr     x0, [sp, #(\base + 120)]
.endm

/* Public-key rows, aligned query and output index. */
LOCAL_FUNCTION lantern_find_pubkey
    UNWIND_END_PROLOGUE
    PUBKEY_LOOKUP
END_FUNCTION lantern_find_pubkey

/*
 * x19 deposit, x20 config, x21 scratch, x22 out. Locals: L domain type, L+8 zero root,
 * L+40 domain, L+72 the signing root as a ByteList (header 24, then 32 bytes).
 */
SPEC_FUNCTION_FROM FORK_ELECTRA, is_valid_deposit_signature
    ENTER 128
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     w9, #DOMAIN_DEPOSIT
    str     w9, [sp, #L]
    stp     xzr, xzr, [sp, #(L + 8)]
    stp     xzr, xzr, [sp, #(L + 24)]
    add     x0, sp, #L                      /* domain = compute_domain(DOMAIN_DEPOSIT) */
    add     x1, x20, #CONFIG_GENESIS_FORK_VERSION
    add     x2, sp, #(L + 8)
    mov     x3, x21
    add     x4, sp, #(L + 40)
    bl      lantern_compute_domain
    cbnz    x0, 7f
    ADDRESS x0, lantern_type_DepositMessage /* signing_root = compute_signing_root(deposit_message, domain) */
    mov     x1, x19
    add     x2, sp, #(L + 40)
    mov     x3, x21
    add     x4, sp, #(L + 96)
    bl      lantern_compute_signing_root
    cbnz    x0, 7f
    mov     x9, #56
    str     x9, [sp, #(L + 72)]
    mov     x9, #24
    str     x9, [sp, #(L + 80)]
    mov     x9, #32
    str     x9, [sp, #(L + 88)]
    add     x0, x19, #DepositData_pubkey    /* bls.Verify(pubkey, signing_root, signature) */
    add     x1, sp, #(L + 72)
    add     x2, x19, #DepositData_signature
    mov     x3, x21
    mov     x4, x22
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 128
SPEC_END_FROM FORK_ELECTRA, is_valid_deposit_signature

/* Compute the cap in whole increments before multiplying back to Gwei. */
.set VD_DEFAULT, MAX_EFFECTIVE_BALANCE / EFFECTIVE_BALANCE_INCREMENT
.if FORK >= FORK_ELECTRA
.set VD_COMPOUNDING, MAX_EFFECTIVE_BALANCE_ELECTRA / EFFECTIVE_BALANCE_INCREMENT
.else
.set VD_COMPOUNDING, VD_DEFAULT
.endif
.if VD_DEFAULT != 32 || EFFECTIVE_BALANCE_INCREMENT != 1000000000
.error "unexpected effective balance units"
.endif
.if FORK >= FORK_ELECTRA
.if VD_COMPOUNDING != 2048 || COMPOUNDING_WITHDRAWAL_PREFIX != 2 || MIN_ACTIVATION_BALANCE != MAX_EFFECTIVE_BALANCE
.error "unexpected compounding cap or credential"
.endif
.endif
.macro DEPOSIT_VALIDATOR_BODY
    ldr     x4, [x2]
    movz    x5, #(EFFECTIVE_BALANCE_INCREMENT & 65535)
    movk    x5, #(EFFECTIVE_BALANCE_INCREMENT >> 16), lsl #16
    udiv    x4, x4, x5
    ldrb    w6, [x1]
    movz    x7, #VD_DEFAULT
    movz    x8, #VD_COMPOUNDING
    cmp     x6, #2
    csel    x7, x8, x7, eq
    cmp     x4, x7
    csel    x4, x4, x7, lo
    mul     x4, x4, x5
    .irp k, 0, 8, 16, 24, 32, 40
    ldr     x6, [x0, #\k]
    str     x6, [x3, #(Validator_pubkey + \k)]
    .endr
    .irp k, 0, 8, 16, 24
    ldr     x6, [x1, #\k]
    str     x6, [x3, #(Validator_withdrawal_credentials + \k)]
    .endr
    str     x4, [x3, #Validator_effective_balance]
    str     xzr, [x3, #Validator_slashed]
    movn    x6, #0
    .irp k, 0, 8, 16, 24
    str     x6, [x3, #(Validator_activation_eligibility_epoch + \k)]
    .endr
    movz    x0, #0
    ret
.endm

SPEC_LEAF get_validator_from_deposit
    DEPOSIT_VALIDATOR_BODY
SPEC_END get_validator_from_deposit

.if Validator_slashed != 88 || Validator_activation_eligibility_epoch != 96
.error "lantern_get_validator_from_deposit zeroes slashed and its padding with one 8-byte store"
.endif

SPEC_LEAF_FROM FORK_ALTAIR, get_index_for_new_validator
    LDQ     x2, x0, BeaconState_validators + 8
    str     x2, [x1]
    RETURN_OK
SPEC_END_FROM FORK_ALTAIR, get_index_for_new_validator

/* PartSpec.next = 0 selects the size field. Subtract the occupied offset before
 * comparing free bytes so that an attempted append cannot wrap the end offset.
 * The pre-Gloas lists all have VALIDATOR_REGISTRY_LIMIT entries. */
SPEC_LEAF_FROM FORK_ALTAIR, set_or_append_list
    ldr     x2, [x2]
    ldr     x4, [x1]
    add     x4, x0, x4
    ldr     x5, [x4]
    ldr     x6, [x4, #8]
    ldr     x7, [x1, #16]
    mul     x8, x2, x7
    add     x5, x5, x8
    cmp     x2, x6
    b.ne    1f
.if FORK < FORK_GLOAS
    mov     x8, #VALIDATOR_REGISTRY_LIMIT
.else
    mov     x8, #-1
.endif
    cmp     x2, x8
    b.hs    9f
    ldr     x8, [x1, #8]
    add     x8, x0, x8
    ldr     x8, [x8]
    sub     x8, x8, x5
    cmp     x8, x7
    b.lo    9f
    add     x2, x2, #1
    str     x2, [x4, #8]
1:  add     x5, x0, x5
    cmp     x7, #1
    b.eq    3f
2:  ldr     x8, [x3]
    str     x8, [x5]
    add     x3, x3, #8
    add     x5, x5, #8
    subs    x7, x7, #8
    b.ne    2b
    mov     x0, #LANTERN_OK
    ret
3:  ldrb    w8, [x3]
    strb    w8, [x5]
    mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
SPEC_END_FROM FORK_ALTAIR, set_or_append_list

/* Every active list has the registry count. Check the SSZ bound and
 * every physical capacity before modifying any list. After Gloas the
 * byte extent alone bounds the count below 2^63 (128-byte records). */
.if VALIDATOR_REGISTRY_LIMIT != (1 << 40) || Validator__mem != 128 || BeaconState_balances != BeaconState_validators + 16
.error "unexpected validator registry layout"
.endif
.if FORK >= FORK_GLOAS
.set AV_SHIFT, 63
.else
.set AV_SHIFT, 40
.endif
.if FORK == FORK_PHASE0
.set AV_FLAGS, 0
.set AV_PREV, BeaconState_previous_epoch_attestations
.else
.set AV_FLAGS, 1
.set AV_PREV, BeaconState_previous_epoch_participation
.if BeaconState_current_epoch_participation != AV_PREV + 16 || BeaconState_inactivity_scores != AV_PREV + 160
.error "unexpected participation layout"
.endif
.endif

SPEC_LEAF add_validator_to_registry
    movz    x4, #(BeaconState_validators & 65535)
    movk    x4, #(BeaconState_validators >> 16), lsl #16
    add     x4, x0, x4
    ldr     x5, [x4, #8]
    lsr     x6, x5, #AV_SHIFT
    cbnz    x6, 9f
    ldr     x7, [x4]
    ldr     x8, [x4, #16]
    sub     x6, x8, x7
    lsr     x6, x6, #7
    cmp     x5, x6
    b.hs    9f
    movz    x9, #(AV_PREV & 65535)
    movk    x9, #(AV_PREV >> 16), lsl #16
    add     x9, x0, x9
    ldr     x10, [x9]
    sub     x6, x10, x8
    lsr     x6, x6, #3
    cmp     x5, x6
    b.hs    9f
    add     x11, x5, #1
    movz    x6, #AV_FLAGS
    cbz     x6, 8f
    ldr     x12, [x9, #16]
    sub     x6, x12, x10
    cmp     x5, x6
    b.hs    9f
    ldr     x13, [x9, #160]
    sub     x6, x13, x12
    cmp     x5, x6
    b.hs    9f
    movz    x6, #(INACTIVITY_SCORES_NEXT & 65535)
    movk    x6, #(INACTIVITY_SCORES_NEXT >> 16), lsl #16
    add     x6, x0, x6
    ldr     x6, [x6]
    sub     x6, x6, x13
    lsr     x6, x6, #3
    cmp     x5, x6
    b.hs    9f
    add     x10, x0, x10
    add     x10, x10, x5
    strb    wzr, [x10]
    str     x11, [x9, #8]
    add     x12, x0, x12
    add     x12, x12, x5
    strb    wzr, [x12]
    str     x11, [x9, #24]
    lsl     x6, x5, #3
    add     x13, x0, x13
    add     x13, x13, x6
    str     xzr, [x13]
    str     x11, [x9, #168]
8:  lsl     x6, x5, #3
    add     x8, x0, x8
    add     x8, x8, x6
    ldr     x6, [x3]
    str     x6, [x8]
    str     x11, [x4, #24]
    lsl     x6, x5, #7
    add     x7, x0, x7
    add     x7, x7, x6
    str     x11, [x4, #8]
    mov     x0, x1
    mov     x1, x2
    mov     x2, x3
    mov     x3, x7
    DEPOSIT_VALIDATOR_BODY
9:  movz    x0, #LANTERN_BUFFER_TOO_SMALL
    ret
SPEC_END add_validator_to_registry

.if FORK <= FORK_ELECTRA
.if FORK == FORK_ELECTRA
/*
 * The deposit's (pubkey, withdrawal_credentials, amount, signature) are the fields of the
 * DepositData at x1. x19 state, x20 data, x21 config, x22 scratch.
 * Locals: L zero amount, L+8 valid, L+16 the PendingDeposit.
 */
SPEC_FUNCTION apply_deposit
    ENTER 288
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    LDQ     x10, x19, BeaconState_pending_deposits      /* room for the PendingDeposit, before any change */
    LDQ     x11, x19, BeaconState_pending_deposits + 8
    LDQ     x12, x19, BeaconState_pending_partial_withdrawals
    sub     x12, x12, x10
    mov     x14, #PENDING_DEPOSITS_LIMIT
    cmp     x11, x14
    b.hs    9f
    mov     x14, #PendingDeposit__mem
    mul     x11, x11, x14
    sub     x12, x12, x11
    cmp     x12, #PendingDeposit__mem
    b.lo    9f
    mov     x0, x19                         /* if pubkey not in validator_pubkeys */
    add     x1, x20, #DepositData_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 208)
    cmn     x0, #1
    b.ne    5f
    mov     x0, x19                         /* room for the validator, before any change */
    VALIDATOR_CAPACITY (L + 0)
    cbz     x0, 9f
    mov     x0, x20
    mov     x1, x21
    mov     x2, x22
    add     x3, sp, #(L + 8)
    bl      lantern_is_valid_deposit_signature
    cbnz    x0, 7f
    ldr     x9, [sp, #(L + 8)]
    cbz     x9, 8f                          /* an invalid signature: the deposit is skipped */
    str     xzr, [sp, #L]
    mov     x0, x19                         /* add_validator_to_registry(state, pubkey, withdrawal_credentials, Gwei(0)) */
    add     x1, x20, #DepositData_pubkey
    add     x2, x20, #DepositData_withdrawal_credentials
    add     x3, sp, #L
    bl      lantern_add_validator_to_registry
    cbnz    x0, 7f
5:  add     x0, sp, #(L + 16)               /* state.pending_deposits.append(PendingDeposit(..., slot=GENESIS_SLOT)) */
    mov     x1, x20
    mov     x2, #DepositData__mem
    bl      lantern_copy
    str     xzr, [sp, #(L + 16 + PendingDeposit_slot)]
    mov     x0, x19
    add     x1, sp, #(L + 16)
    bl      lantern_append_pending_deposit
    b       7f
8:  mov     x0, #LANTERN_OK
7:  LEAVE 288
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 288
SPEC_END apply_deposit
.if (PendingDeposit_slot != DepositData__mem) || (PendingDeposit__mem > 192)
.error "apply_deposit copies a DepositData into the first fields of a PendingDeposit"
.endif
.else
/*
 * The deposit's (pubkey, withdrawal_credentials, amount, signature) are the fields of the
 * DepositData at x1. x19 state, x20 data, x21 config, x22 scratch, x23 scratch size.
 * Locals: L index, L+8 valid.
 */
SPEC_FUNCTION apply_deposit
    ENTER 128
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    ldr     x23, [x22]
    mov     x0, x19                         /* if pubkey not in validator_pubkeys */
    add     x1, x20, #DepositData_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 16)
    cmn     x0, #1
    b.ne    5f
    mov     x0, x19                         /* room for the validator, before any change */
    VALIDATOR_CAPACITY (L + 0)
    cbz     x0, 9f
    mov     x0, x20
    mov     x1, x21
    mov     x2, x22
    add     x3, sp, #(L + 8)
    bl      lantern_is_valid_deposit_signature
    cbnz    x0, 7f
    ldr     x9, [sp, #(L + 8)]
    cbz     x9, 8f                          /* an invalid signature: the deposit is skipped */
    mov     x0, x19
    add     x1, x20, #DepositData_pubkey
    add     x2, x20, #DepositData_withdrawal_credentials
    add     x3, x20, #DepositData_amount
    bl      lantern_add_validator_to_registry
    b       7f
5:  str     x0, [sp, #L]                    /* else increase_balance(state, index, amount) */
    mov     x0, x19
    add     x1, sp, #L
    add     x2, x20, #DepositData_amount
    bl      lantern_increase_balance
8:  mov     x0, #LANTERN_OK
7:  LEAVE 128
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 128
SPEC_END apply_deposit
.endif

/*
 * x19 state, x20 deposit, x21 config, x22 scratch, x23 result, x24 scratch size.
 * Locals: L leaf (32), L+32 depth, L+40 index, L+48 valid.
 */
SPEC_FUNCTION process_deposit
    ENTER 128
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    str     xzr, [x23]
    ldr     x24, [x22]
    mov     x0, x19                         /* room for a new validator, before any change */
    VALIDATOR_CAPACITY (L + 0)
    cbz     x0, 9f
    ADDRESS x0, lantern_type_DepositData    /* leaf = hash_tree_root(deposit.data) */
    add     x1, x20, #Deposit_data
    mov     x2, x22
    add     x3, sp, #L
    CALL_GLOBAL ssz_hash_tree_root
    cbnz    x0, 7f
    mov     x9, #(DEPOSIT_CONTRACT_TREE_DEPTH + 1)
    str     x9, [sp, #(L + 32)]
    LDQ     x9, x19, BeaconState_eth1_deposit_index
    str     x9, [sp, #(L + 40)]
    add     x0, sp, #L                      /* assert is_valid_merkle_branch(...) */
    add     x1, x20, #Deposit_proof
    add     x2, sp, #(L + 32)
    add     x3, sp, #(L + 40)
    ADDQ    x4, x19, BeaconState_eth1_data + Eth1Data_deposit_root
    add     x5, sp, #(L + 48)
    bl      lantern_is_valid_merkle_branch
    cbnz    x0, 7f
    ldr     x9, [sp, #(L + 48)]
    mov     x10, #LANTERN_INVALID_DEPOSIT
    cbz     x9, 6f
    LDQ     x9, x19, BeaconState_eth1_deposit_index     /* state.eth1_deposit_index += 1 */
    adds    x9, x9, #1
    mov     x10, #LANTERN_INVALID_OVERFLOW
    b.cs    6f
    STQ     x9, x19, BeaconState_eth1_deposit_index
    str     x24, [x22]
    mov     x0, x19
    add     x1, x20, #Deposit_data
    mov     x2, x21
    mov     x3, x22
    bl      lantern_apply_deposit
7:  LEAVE 128
6:  str     x10, [x23]
    mov     x0, #LANTERN_OK
    LEAVE 128
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 128
SPEC_END process_deposit
.endif

.if FORK >= FORK_ELECTRA
/* x19 state, x20 deposit, x21 config, x22 scratch. Locals: L valid, L+8 index. */
SPEC_FUNCTION apply_pending_deposit
    ENTER 96
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x0, x19
    add     x1, x20, #PendingDeposit_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 16)
    cmn     x0, #1
    b.ne    1f
    mov     x0, x20                         /* a new public key: a validator when the signature is valid */
    mov     x1, x21
    mov     x2, x22
    add     x3, sp, #L
    bl      lantern_is_valid_deposit_signature
    cbnz    x0, 7f
    ldr     x9, [sp, #L]
    cbz     x9, 8f
    mov     x0, x19
    add     x1, x20, #PendingDeposit_pubkey
    add     x2, x20, #PendingDeposit_withdrawal_credentials
    add     x3, x20, #PendingDeposit_amount
    bl      lantern_add_validator_to_registry
    b       7f
1:  str     x0, [sp, #(L + 8)]              /* increase_balance(state, validator_index, deposit.amount) */
    mov     x0, x19
    add     x1, sp, #(L + 8)
    add     x2, x20, #PendingDeposit_amount
    bl      lantern_increase_balance
8:  mov     x0, #LANTERN_OK
7:  LEAVE 96
SPEC_END apply_pending_deposit
.endif

.if FORK >= FORK_ELECTRA
.set POSTPONE_BYTES, MAX_PENDING_DEPOSITS_PER_EPOCH * PendingDeposit__mem
.endif

.if FORK >= FORK_ELECTRA
/*
 * x19 state, x20 config, x21 scratch, x22 result, x23 scratch size, x24 postponed,
 * x25 available, x26 processed, x27 next deposit index, x28 postponed count.
 * Locals: L current epoch, L+8 next epoch, L+16 churn, L+24 reached, L+32 finalized slot,
 * L+40 the deposit (PendingDeposit__mem bytes).
 */
SPEC_FUNCTION process_pending_deposits
    ENTER 320
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    NEED_SCRATCH_B x21, x19, 1, POSTPONE_BYTES, 9f
    mov     x0, x19
    VALIDATOR_CAPACITY (L + 0)
    cmp     x0, #MAX_PENDING_DEPOSITS_PER_EPOCH
    b.lo    9f
    str     xzr, [x22]
    ldr     x23, [x21]
    MOVQ    x9, POSTPONE_BYTES
    sub     x9, x23, x9
    add     x24, x21, x9                    /* deposits_to_postpone: at the end of scratch */
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    ldr     x9, [sp, #L]
    add     x9, x9, #1
    str     x9, [sp, #(L + 8)]
    MOVQ    x9, POSTPONE_BYTES              /* available_for_processing */
    sub     x9, x23, x9
    str     x9, [x21]
    mov     x0, x19
    mov     x1, x20
    mov     x2, x21
    add     x3, sp, #(L + 16)
.if FORK >= FORK_GLOAS
    bl      lantern_get_activation_churn_limit
.else
    bl      lantern_get_activation_exit_churn_limit
.endif
    cbnz    x0, 7f
    LDQ     x9, x19, BeaconState_deposit_balance_to_consume
    ldr     x10, [sp, #(L + 16)]
    adds    x25, x9, x10
    b.cs    6f
    mov     x26, #0
    mov     x27, #0
    mov     x28, #0
    str     xzr, [sp, #(L + 24)]
    ADDQ    x0, x19, BeaconState_finalized_checkpoint + Checkpoint_epoch
    add     x1, sp, #(L + 32)
    bl      lantern_compute_start_slot_at_epoch
    cbnz    x0, 5f
1:  PART    x9, x10, x19, BeaconState_pending_deposits
    cmp     x27, x10                        /* for deposit in state.pending_deposits */
    b.hs    4f
    mov     x11, #PendingDeposit__mem
    madd    x9, x27, x11, x9
    ldr     x10, [x9, #PendingDeposit_slot]
.if FORK == FORK_ELECTRA
    cbz     x10, 11f                        /* a deposit request (slot > GENESIS_SLOT) */
    LDQ     x11, x19, BeaconState_eth1_deposit_index
    LDQ     x12, x19, BeaconState_deposit_requests_start_index
    cmp     x11, x12                        /* while Eth1 bridge deposits are pending */
    b.lo    4f
11:
.endif
    ldr     x11, [sp, #(L + 32)]
    cmp     x10, x11                        /* a deposit not yet finalized */
    b.hi    4f
    cmp     x27, #MAX_PENDING_DEPOSITS_PER_EPOCH
    b.hs    4f
    add     x0, sp, #(L + 40)               /* a copy of the deposit, apart from the state */
    mov     x1, x9
    mov     x2, #PendingDeposit__mem
    bl      lantern_copy
    mov     x0, x19
    add     x1, sp, #(L + 40 + PendingDeposit_pubkey)
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 240)
    cmn     x0, #1
    b.eq    3f                              /* not exited, not withdrawn */
    PART    x9, x10, x19, BeaconState_validators
    add     x9, x9, x0, lsl #7
    ldr     x10, [x9, #Validator_withdrawable_epoch]
    ldr     x11, [sp, #(L + 8)]
    cmp     x10, x11
    b.lo    2f                              /* withdrawn: apply */
    ldr     x10, [x9, #Validator_exit_epoch]
    cmn     x10, #1
    b.eq    3f
    mov     x9, #PendingDeposit__mem        /* exited: postpone */
    madd    x0, x28, x9, x24
    add     x1, sp, #(L + 40)
    mov     x2, #PendingDeposit__mem
    bl      lantern_copy
    add     x28, x28, #1
    b       25f
3:  ldr     x9, [sp, #(L + 40 + PendingDeposit_amount)]
    adds    x9, x26, x9                     /* is_churn_limit_reached = processed_amount + deposit.amount > available */
    b.cs    6f
    cmp     x9, x25
    b.hi    35f
    mov     x26, x9
2:  MOVQ    x9, POSTPONE_BYTES
    sub     x9, x23, x9
    str     x9, [x21]
    mov     x0, x19
    add     x1, sp, #(L + 40)
    mov     x2, x20
    mov     x3, x21
    bl      lantern_apply_pending_deposit
    cbnz    x0, 7f
25: add     x27, x27, #1
    b       1b
35: mov     x9, #1
    str     x9, [sp, #(L + 24)]
4:  PART    x0, x10, x19, BeaconState_pending_deposits  /* pending_deposits[next_deposit_index:] + deposits_to_postpone */
    sub     x9, x10, x27
    str     x9, [sp, #(L + 232)]            /* the entries kept */
    mov     x11, #PendingDeposit__mem
    mul     x2, x9, x11
    madd    x1, x27, x11, x0
    bl      lantern_copy
    PART    x0, x10, x19, BeaconState_pending_deposits
    ldr     x9, [sp, #(L + 232)]
    mov     x11, #PendingDeposit__mem
    madd    x0, x9, x11, x0
    mov     x1, x24
    mul     x2, x28, x11
    bl      lantern_copy
    ldr     x9, [sp, #(L + 232)]
    add     x9, x9, x28
    STQ     x9, x19, BeaconState_pending_deposits + 8
    ldr     x9, [sp, #(L + 24)]             /* deposit_balance_to_consume */
    mov     x10, #0
    cbz     x9, 45f
    sub     x10, x25, x26                   /* available_for_processing - processed_amount */
45: STQ     x10, x19, BeaconState_deposit_balance_to_consume
    b       8f
5:  mov     x0, #LANTERN_OK                 /* the finalized slot leaves the Uint64 range */
6:  mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [x22]
8:  mov     x0, #LANTERN_OK
7:  LEAVE 320
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 320
SPEC_END process_pending_deposits
.endif
