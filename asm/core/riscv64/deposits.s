/*
 * Deposits and the validator registry, RISC-V. Requirements: docs/reference/block-processing.md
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

/* t0 = min(t0, free entries of one list of state a0). A next of 0 reads the value's size, where the last part ends. Uses t1-t4, a7. */
.macro LIST_ROOM label, ref, next, stride
    LDQ     t1, a0, \ref
    LDQ     t2, a0, (\ref) + 8
    LDQ     t3, a0, \next
    sub     t3, t3, t1
    .if \stride == 128
    srli    t3, t3, 7
    .elseif \stride == 8
    srli    t3, t3, 3
    .elseif \stride > 1
    li      t4, \stride
    divu    t3, t3, t4
    .endif
    sub     t3, t3, t2
    bgeu    t3, t0, 1f
    mv      t0, t3
1:
.endm

/*
 * Minimum number of free entries. The running minimum is below 2^57.
 * Subtract the difference only if neither the candidate nor the difference
 * has bit 63 set. This also handles participation spans above 2^63.
 */
LOCAL_FUNCTION lantern_validator_room
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    /* Validators. */
    ld      t4, 0(a0)
    ld      t3, 16(a0)
    sub     t3, t3, t4
    srli    t3, t3, 7
    ld      t4, 8(a0)
    sub     t3, t3, t4
    mv      t1, t3
    /* Balances. */
    ld      t4, 24(a0)
    ld      t3, 40(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t4, 32(a0)
    sub     t3, t3, t4
    mv      t4, t1
    sub     t4, t4, t3
    or      t3, t3, t4
    srli    t3, t3, 63
    addi    t3, t3, -1
    and     t4, t4, t3
    sub     t1, t1, t4
    /* Previous participation. */
    ld      t4, 48(a0)
    ld      t3, 64(a0)
    sub     t3, t3, t4
    ld      t4, 56(a0)
    sub     t3, t3, t4
    mv      t4, t1
    sub     t4, t4, t3
    or      t3, t3, t4
    srli    t3, t3, 63
    addi    t3, t3, -1
    and     t4, t4, t3
    sub     t1, t1, t4
    /* Current participation. */
    ld      t4, 72(a0)
    ld      t3, 88(a0)
    sub     t3, t3, t4
    ld      t4, 80(a0)
    sub     t3, t3, t4
    mv      t4, t1
    sub     t4, t4, t3
    or      t3, t3, t4
    srli    t3, t3, 63
    addi    t3, t3, -1
    and     t4, t4, t3
    sub     t1, t1, t4
    /* Inactivity scores. */
    ld      t4, 96(a0)
    ld      t3, 112(a0)
    sub     t3, t3, t4
    srli    t3, t3, 3
    ld      t4, 104(a0)
    sub     t3, t3, t4
    mv      t4, t1
    sub     t4, t4, t3
    or      t3, t3, t4
    srli    t3, t3, 63
    addi    t3, t3, -1
    and     t4, t4, t3
    sub     t1, t1, t4
    sd      t1, 0(a1)
    li      a0, 0
    ret
    .option pop
END_FUNCTION lantern_validator_room

.if Validator__mem != 128
.error "unexpected Validator stride"
.endif

/* Five (offset, count, end) triples and one output word. In Phase 0 the
 * repeated validator span at smaller strides cannot lower the minimum. */
.macro VALIDATOR_CAPACITY base
    LDQ     t0, a0, BeaconState_validators
    sd      t0, (\base + 0)(sp)
    LDQ     t0, a0, BeaconState_validators + 8
    sd      t0, (\base + 8)(sp)
    LDQ     t0, a0, BeaconState_balances
    sd      t0, (\base + 16)(sp)
.if FORK == FORK_PHASE0
    LDQ     t0, a0, BeaconState_balances
    sd      t0, (\base + 24)(sp)
    LDQ     t0, a0, BeaconState_balances + 8
    sd      t0, (\base + 32)(sp)
    LDQ     t0, a0, BeaconState_previous_epoch_attestations
    sd      t0, (\base + 40)(sp)
    LDQ     t0, a0, BeaconState_validators
    sd      t0, (\base + 48)(sp)
    LDQ     t0, a0, BeaconState_validators + 8
    sd      t0, (\base + 56)(sp)
    LDQ     t0, a0, BeaconState_balances
    sd      t0, (\base + 64)(sp)
    LDQ     t0, a0, BeaconState_validators
    sd      t0, (\base + 72)(sp)
    LDQ     t0, a0, BeaconState_validators + 8
    sd      t0, (\base + 80)(sp)
    LDQ     t0, a0, BeaconState_balances
    sd      t0, (\base + 88)(sp)
    LDQ     t0, a0, BeaconState_validators
    sd      t0, (\base + 96)(sp)
    LDQ     t0, a0, BeaconState_validators + 8
    sd      t0, (\base + 104)(sp)
    LDQ     t0, a0, BeaconState_balances
    sd      t0, (\base + 112)(sp)
.else
    LDQ     t0, a0, BeaconState_balances
    sd      t0, (\base + 24)(sp)
    LDQ     t0, a0, BeaconState_balances + 8
    sd      t0, (\base + 32)(sp)
    LDQ     t0, a0, BeaconState_previous_epoch_participation
    sd      t0, (\base + 40)(sp)
    LDQ     t0, a0, BeaconState_previous_epoch_participation
    sd      t0, (\base + 48)(sp)
    LDQ     t0, a0, BeaconState_previous_epoch_participation + 8
    sd      t0, (\base + 56)(sp)
    LDQ     t0, a0, BeaconState_current_epoch_participation
    sd      t0, (\base + 64)(sp)
    LDQ     t0, a0, BeaconState_current_epoch_participation
    sd      t0, (\base + 72)(sp)
    LDQ     t0, a0, BeaconState_current_epoch_participation + 8
    sd      t0, (\base + 80)(sp)
    LDQ     t0, a0, BeaconState_inactivity_scores
    sd      t0, (\base + 88)(sp)
    LDQ     t0, a0, BeaconState_inactivity_scores
    sd      t0, (\base + 96)(sp)
    LDQ     t0, a0, BeaconState_inactivity_scores + 8
    sd      t0, (\base + 104)(sp)
    LDQ     t0, a0, INACTIVITY_SCORES_NEXT
    sd      t0, (\base + 112)(sp)
.endif
    addi    a0, sp, (\base)
    addi    a1, sp, (\base + 120)
    call    lantern_validator_room
    ld      a0, (\base + 120)(sp)
.endm

/* Public-key rows, aligned query and output index. */
LOCAL_FUNCTION lantern_find_pubkey
    UNWIND_END_PROLOGUE
    PUBKEY_LOOKUP
END_FUNCTION lantern_find_pubkey

/*
 * s1 deposit, s2 config, s3 scratch, s4 out. Locals: L domain type, L+8 zero root,
 * L+40 domain, L+72 the signing root as a ByteList (header 24, then 32 bytes).
 */
SPEC_FUNCTION_FROM FORK_ELECTRA, is_valid_deposit_signature
    ENTER 128
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    li      t0, DOMAIN_DEPOSIT
    sw      t0, L(sp)
    sd      zero, (L + 8)(sp)
    sd      zero, (L + 16)(sp)
    sd      zero, (L + 24)(sp)
    sd      zero, (L + 32)(sp)
    addi    a0, sp, L                       # domain = compute_domain(DOMAIN_DEPOSIT)
    addi    a1, s2, CONFIG_GENESIS_FORK_VERSION
    addi    a2, sp, (L + 8)
    mv      a3, s3
    addi    a4, sp, (L + 40)
    call    lantern_compute_domain
    bnez    a0, 7f
    ADDRESS a0, lantern_type_DepositMessage # signing_root = compute_signing_root(deposit_message, domain)
    mv      a1, s1
    addi    a2, sp, (L + 40)
    mv      a3, s3
    addi    a4, sp, (L + 96)
    call    lantern_compute_signing_root
    bnez    a0, 7f
    li      t0, 56
    sd      t0, (L + 72)(sp)
    li      t0, 24
    sd      t0, (L + 80)(sp)
    li      t0, 32
    sd      t0, (L + 88)(sp)
    addi    a0, s1, DepositData_pubkey      # bls.Verify(pubkey, signing_root, signature)
    addi    a1, sp, (L + 72)
    addi    a2, s1, DepositData_signature
    mv      a3, s3
    mv      a4, s4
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
    .option push
    .option norvc
    ld      t0, 0(a2)
    lui     t1, ((EFFECTIVE_BALANCE_INCREMENT + 2048) >> 12)
    addi    t1, t1, (((EFFECTIVE_BALANCE_INCREMENT + 2048) & 4095) - 2048)
    divu    t0, t0, t1
    ld      a4, 0(a1)
    andi    a4, a4, 255
    addi    a5, zero, 2
    addi    t2, zero, VD_DEFAULT
    bne     a4, a5, 1f
    addi    t2, zero, 1
.if FORK >= FORK_ELECTRA
    slli    t2, t2, 11
.else
    slli    t2, t2, 5
.endif
1:  bltu    t0, t2, 2f
    addi    t0, t2, 0
2:  mul     t0, t0, t1
    .irp k, 0, 8, 16, 24, 32, 40
    ld      t2, \k(a0)
    sd      t2, (Validator_pubkey + \k)(a3)
    .endr
    .irp k, 0, 8, 16, 24
    ld      t2, \k(a1)
    sd      t2, (Validator_withdrawal_credentials + \k)(a3)
    .endr
    sd      t0, Validator_effective_balance(a3)
    sd      zero, Validator_slashed(a3)
    addi    t2, zero, -1
    .irp k, 0, 8, 16, 24
    sd      t2, (Validator_activation_eligibility_epoch + \k)(a3)
    .endr
    addi    a0, zero, 0
    ret
    .option pop
.endm

SPEC_LEAF get_validator_from_deposit
    DEPOSIT_VALIDATOR_BODY
SPEC_END get_validator_from_deposit

.if Validator_slashed != 88 || Validator_activation_eligibility_epoch != 96
.error "lantern_get_validator_from_deposit zeroes slashed and its padding with one 8-byte store"
.endif

SPEC_LEAF_FROM FORK_ALTAIR, get_index_for_new_validator
    LDQ     a2, a0, BeaconState_validators + 8
    sd      a2, 0(a1)
    RETURN_OK
SPEC_END_FROM FORK_ALTAIR, get_index_for_new_validator

/* PartSpec.next = 0 selects the size field. Subtract the occupied offset before
 * comparing free bytes so that an attempted append cannot wrap the end offset.
 * The pre-Gloas lists all have VALIDATOR_REGISTRY_LIMIT entries. */
SPEC_LEAF_FROM FORK_ALTAIR, set_or_append_list
    .option push
    .option norvc
    ld      a2, 0(a2)
    ld      a4, 0(a1)
    add     a4, a0, a4
    ld      a5, 0(a4)
    ld      a6, 8(a4)
    ld      a7, 16(a1)
    mul     t0, a2, a7
    add     a5, a5, t0
    bne     a2, a6, 1f
.if FORK < FORK_GLOAS
    addi    t0, zero, 1
    slli    t0, t0, 40
.else
    addi    t0, zero, -1
    slli    t0, t0, 0
.endif
    bgeu    a2, t0, 9f
    ld      t0, 8(a1)
    add     t0, a0, t0
    ld      t0, 0(t0)
    sub     t0, t0, a5
    bltu    t0, a7, 9f
    addi    a2, a2, 1
    sd      a2, 8(a4)
1:  add     a5, a0, a5
    addi    t0, zero, 1
    beq     a7, t0, 3f
2:  ld      t0, 0(a3)
    sd      t0, 0(a5)
    addi    a3, a3, 8
    addi    a5, a5, 8
    addi    a7, a7, -8
    bne     a7, zero, 2b
    addi    a0, zero, LANTERN_OK
    ret
3:  lbu     t0, 0(a3)
    sb      t0, 0(a5)
    addi    a0, zero, LANTERN_OK
    ret
9:  addi    a0, zero, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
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
    .option push
    .option norvc
    lui     a4, ((BeaconState_validators + 2048) >> 12)
    addi    a4, a4, (((BeaconState_validators + 2048) & 4095) - 2048)
    add     a4, a0, a4
    ld      a5, 8(a4)
    srli    a6, a5, AV_SHIFT
    bne     a6, zero, 9f
    ld      a7, 0(a4)
    ld      t0, 16(a4)
    sub     a6, t0, a7
    srli    a6, a6, 7
    bgeu    a5, a6, 9f
    lui     t1, ((AV_PREV + 2048) >> 12)
    addi    t1, t1, (((AV_PREV + 2048) & 4095) - 2048)
    add     t1, a0, t1
    ld      t2, 0(t1)
    sub     a6, t2, t0
    srli    a6, a6, 3
    bgeu    a5, a6, 9f
    addi    t3, a5, 1
    addi    a6, zero, AV_FLAGS
    beq     a6, zero, 8f
    ld      t4, 16(t1)
    sub     a6, t4, t2
    bgeu    a5, a6, 9f
    ld      t5, 160(t1)
    sub     a6, t5, t4
    bgeu    a5, a6, 9f
    lui     a6, ((INACTIVITY_SCORES_NEXT + 2048) >> 12)
    addi    a6, a6, (((INACTIVITY_SCORES_NEXT + 2048) & 4095) - 2048)
    add     a6, a0, a6
    ld      a6, 0(a6)
    sub     a6, a6, t5
    srli    a6, a6, 3
    bgeu    a5, a6, 9f
    add     t2, a0, t2
    add     t2, t2, a5
    sb      zero, 0(t2)
    sd      t3, 8(t1)
    add     t4, a0, t4
    add     t4, t4, a5
    sb      zero, 0(t4)
    sd      t3, 24(t1)
    slli    a6, a5, 3
    add     t5, a0, t5
    add     t5, t5, a6
    sd      zero, 0(t5)
    sd      t3, 168(t1)
8:  slli    a6, a5, 3
    add     t0, a0, t0
    add     t0, t0, a6
    ld      a6, 0(a3)
    sd      a6, 0(t0)
    sd      t3, 24(a4)
    slli    a6, a5, 7
    add     a7, a0, a7
    add     a7, a7, a6
    sd      t3, 8(a4)
    addi    a0, a1, 0
    addi    a1, a2, 0
    addi    a2, a3, 0
    addi    a3, a7, 0
    DEPOSIT_VALIDATOR_BODY
9:  addi    a0, zero, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
SPEC_END add_validator_to_registry

.if FORK <= FORK_ELECTRA
.if FORK == FORK_ELECTRA
/*
 * The deposit's (pubkey, withdrawal_credentials, amount, signature) are the fields of the
 * DepositData at a1. s1 state, s2 data, s3 config, s4 scratch.
 * Locals: L zero amount, L+8 valid, L+16 the PendingDeposit.
 */
SPEC_FUNCTION apply_deposit
    ENTER 288
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    LDQ     t1, s1, BeaconState_pending_deposits    # room for the PendingDeposit, before any change
    LDQ     t2, s1, BeaconState_pending_deposits + 8
    LDQ     t3, s1, BeaconState_pending_partial_withdrawals
    sub     t3, t3, t1
    li      t4, PENDING_DEPOSITS_LIMIT
    bgeu    t2, t4, 9f
    li      t4, PendingDeposit__mem
    mul     t2, t2, t4
    sub     t3, t3, t2
    bltu    t3, t4, 9f
    mv      a0, s1
    addi    a1, s2, DepositData_pubkey      # if pubkey not in validator_pubkeys
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 208)
    li      t0, -1
    bne     a0, t0, 5f
    mv      a0, s1                          # room for the validator, before any change
    VALIDATOR_CAPACITY (L + 0)
    beqz    a0, 9f
    mv      a0, s2
    mv      a1, s3
    mv      a2, s4
    addi    a3, sp, (L + 8)
    call    lantern_is_valid_deposit_signature
    bnez    a0, 7f
    ld      t0, (L + 8)(sp)
    beqz    t0, 8f                          # an invalid signature: the deposit is skipped
    sd      zero, L(sp)
    mv      a0, s1                          # add_validator_to_registry(state, pubkey, withdrawal_credentials, Gwei(0))
    addi    a1, s2, DepositData_pubkey
    addi    a2, s2, DepositData_withdrawal_credentials
    addi    a3, sp, L
    call    lantern_add_validator_to_registry
    bnez    a0, 7f
5:  addi    a0, sp, (L + 16)                # state.pending_deposits.append(PendingDeposit(..., slot=GENESIS_SLOT))
    mv      a1, s2
    li      a2, DepositData__mem
    call    lantern_copy
    sd      zero, (L + 16 + PendingDeposit_slot)(sp)
    mv      a0, s1
    addi    a1, sp, (L + 16)
    call    lantern_append_pending_deposit
    j       7f
8:  li      a0, LANTERN_OK
7:  LEAVE 288
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 288
SPEC_END apply_deposit
.if (PendingDeposit_slot != DepositData__mem) || (PendingDeposit__mem > 192)
.error "apply_deposit copies a DepositData into the first fields of a PendingDeposit"
.endif
.else
/*
 * The deposit's (pubkey, withdrawal_credentials, amount, signature) are the fields of the
 * DepositData at a1. s1 state, s2 data, s3 config, s4 scratch. Locals: L index, L+8 valid.
 */
SPEC_FUNCTION apply_deposit
    ENTER 128
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    addi    a1, s2, DepositData_pubkey      # if pubkey not in validator_pubkeys
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 16)
    li      t0, -1
    bne     a0, t0, 5f
    mv      a0, s1                          # room for the validator, before any change
    VALIDATOR_CAPACITY (L + 0)
    beqz    a0, 9f
    mv      a0, s2
    mv      a1, s3
    mv      a2, s4
    addi    a3, sp, (L + 8)
    call    lantern_is_valid_deposit_signature
    bnez    a0, 7f
    ld      t0, (L + 8)(sp)
    beqz    t0, 8f                          # an invalid signature: the deposit is skipped
    mv      a0, s1
    addi    a1, s2, DepositData_pubkey
    addi    a2, s2, DepositData_withdrawal_credentials
    addi    a3, s2, DepositData_amount
    call    lantern_add_validator_to_registry
    j       7f
5:  sd      a0, L(sp)                       # else increase_balance(state, index, amount)
    mv      a0, s1
    addi    a1, sp, L
    addi    a2, s2, DepositData_amount
    call    lantern_increase_balance
8:  li      a0, LANTERN_OK
7:  LEAVE 128
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 128
SPEC_END apply_deposit
.endif

/*
 * s1 state, s2 deposit, s3 config, s4 scratch, s5 result, s6 scratch size.
 * Locals: L leaf (32), L+32 depth, L+40 index, L+48 valid.
 */
SPEC_FUNCTION process_deposit
    ENTER 128
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    sd      zero, 0(s5)
    ld      s6, 0(s4)
    mv      a0, s1                          # room for a new validator, before any change
    VALIDATOR_CAPACITY (L + 0)
    beqz    a0, 9f
    ADDRESS a0, lantern_type_DepositData    # leaf = hash_tree_root(deposit.data)
    ADDQ    a1, s2, Deposit_data
    mv      a2, s4
    addi    a3, sp, L
    CALL_GLOBAL ssz_hash_tree_root
    bnez    a0, 7f
    li      t0, DEPOSIT_CONTRACT_TREE_DEPTH + 1
    sd      t0, (L + 32)(sp)
    LDQ     t0, s1, BeaconState_eth1_deposit_index
    sd      t0, (L + 40)(sp)
    addi    a0, sp, L                       # assert is_valid_merkle_branch(...)
    addi    a1, s2, Deposit_proof
    addi    a2, sp, (L + 32)
    addi    a3, sp, (L + 40)
    ADDQ    a4, s1, BeaconState_eth1_data + Eth1Data_deposit_root
    addi    a5, sp, (L + 48)
    call    lantern_is_valid_merkle_branch
    bnez    a0, 7f
    ld      t0, (L + 48)(sp)
    li      a0, LANTERN_INVALID_DEPOSIT
    beqz    t0, 6f
    LDQ     t0, s1, BeaconState_eth1_deposit_index      # state.eth1_deposit_index += 1
    addi    t1, t0, 1
    li      a0, LANTERN_INVALID_OVERFLOW
    bltu    t1, t0, 6f
    STQ     t1, s1, BeaconState_eth1_deposit_index
    sd      s6, 0(s4)
    mv      a0, s1
    ADDQ    a1, s2, Deposit_data
    mv      a2, s3
    mv      a3, s4
    call    lantern_apply_deposit
7:  LEAVE 128
6:  sd      a0, 0(s5)
    li      a0, LANTERN_OK
    LEAVE 128
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 128
SPEC_END process_deposit
.endif

.if FORK >= FORK_ELECTRA
/* s1 state, s2 deposit, s3 config, s4 scratch. Locals: L valid, L+8 index. */
SPEC_FUNCTION apply_pending_deposit
    ENTER 96
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      a0, s1
    addi    a1, s2, PendingDeposit_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 16)
    li      t0, -1
    bne     a0, t0, 1f
    mv      a0, s2                          # a new public key: a validator when the signature is valid
    mv      a1, s3
    mv      a2, s4
    addi    a3, sp, L
    call    lantern_is_valid_deposit_signature
    bnez    a0, 7f
    ld      t0, L(sp)
    beqz    t0, 8f
    mv      a0, s1
    addi    a1, s2, PendingDeposit_pubkey
    addi    a2, s2, PendingDeposit_withdrawal_credentials
    addi    a3, s2, PendingDeposit_amount
    call    lantern_add_validator_to_registry
    j       7f
1:  sd      a0, (L + 8)(sp)                 # increase_balance(state, validator_index, deposit.amount)
    mv      a0, s1
    addi    a1, sp, (L + 8)
    addi    a2, s2, PendingDeposit_amount
    call    lantern_increase_balance
8:  li      a0, LANTERN_OK
7:  LEAVE 96
SPEC_END apply_pending_deposit
.endif

.if FORK >= FORK_ELECTRA
.set POSTPONE_BYTES, MAX_PENDING_DEPOSITS_PER_EPOCH * PendingDeposit__mem
.endif

.if FORK >= FORK_ELECTRA
/*
 * s1 state, s2 config, s3 scratch, s4 result, s5 scratch size, s6 postponed,
 * s7 available, s8 processed, s9 next deposit index, s10 postponed count.
 * Locals: L current epoch, L+8 next epoch, L+16 churn, L+24 reached, L+32 finalized slot,
 * L+40 the deposit (PendingDeposit__mem bytes), L+232 the entries kept.
 */
SPEC_FUNCTION process_pending_deposits
    ENTER 320
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    NEED_SCRATCH_B s3, s1, 1, POSTPONE_BYTES, 9f
    mv      a0, s1
    VALIDATOR_CAPACITY (L + 0)
    li      t0, MAX_PENDING_DEPOSITS_PER_EPOCH
    bltu    a0, t0, 9f
    sd      zero, 0(s4)
    ld      s5, 0(s3)
    li      t0, POSTPONE_BYTES
    sub     t0, s5, t0
    add     s6, s3, t0                      # deposits_to_postpone: at the end of scratch
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    ld      t0, L(sp)
    addi    t0, t0, 1
    sd      t0, (L + 8)(sp)
    li      t0, POSTPONE_BYTES              # available_for_processing
    sub     t0, s5, t0
    sd      t0, 0(s3)
    mv      a0, s1
    mv      a1, s2
    mv      a2, s3
    addi    a3, sp, (L + 16)
.if FORK >= FORK_GLOAS
    call    lantern_get_activation_churn_limit
.else
    call    lantern_get_activation_exit_churn_limit
.endif
    bnez    a0, 7f
    LDQ     t0, s1, BeaconState_deposit_balance_to_consume
    ld      t1, (L + 16)(sp)
    add     s7, t0, t1
    bltu    s7, t0, 6f
    li      s8, 0
    li      s9, 0
    li      s10, 0
    sd      zero, (L + 24)(sp)
    ADDQ    a0, s1, BeaconState_finalized_checkpoint + Checkpoint_epoch
    addi    a1, sp, (L + 32)
    call    lantern_compute_start_slot_at_epoch
    bnez    a0, 6f                          # the finalized slot leaves the Uint64 range
1:  PART    t0, t1, s1, BeaconState_pending_deposits
    bgeu    s9, t1, 4f                      # for deposit in state.pending_deposits
    li      t2, PendingDeposit__mem
    mul     t2, s9, t2
    add     t0, t0, t2
    ld      t1, PendingDeposit_slot(t0)
.if FORK == FORK_ELECTRA
    beqz    t1, 11f                         # a deposit request (slot > GENESIS_SLOT)
    LDQ     t2, s1, BeaconState_eth1_deposit_index
    LDQ     t3, s1, BeaconState_deposit_requests_start_index
    bltu    t2, t3, 4f                      # while Eth1 bridge deposits are pending
11:
.endif
    ld      t2, (L + 32)(sp)
    bgtu    t1, t2, 4f                      # a deposit not yet finalized
    li      t1, MAX_PENDING_DEPOSITS_PER_EPOCH
    bgeu    s9, t1, 4f
    addi    a0, sp, (L + 40)                # a copy of the deposit, apart from the state
    mv      a1, t0
    li      a2, PendingDeposit__mem
    call    lantern_copy
    mv      a0, s1
    addi    a1, sp, (L + 40 + PendingDeposit_pubkey)
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 240)
    li      t0, -1
    beq     a0, t0, 3f                      # not exited, not withdrawn
    PART    t0, t1, s1, BeaconState_validators
    slli    t1, a0, 7
    add     t0, t0, t1
    ld      t1, Validator_withdrawable_epoch(t0)
    ld      t2, (L + 8)(sp)
    bltu    t1, t2, 2f                      # withdrawn: apply
    ld      t1, Validator_exit_epoch(t0)
    li      t2, -1
    beq     t1, t2, 3f
    li      t0, PendingDeposit__mem         # exited: postpone
    mul     a0, s10, t0
    add     a0, s6, a0
    addi    a1, sp, (L + 40)
    li      a2, PendingDeposit__mem
    call    lantern_copy
    addi    s10, s10, 1
    j       25f
3:  ld      t0, (L + 40 + PendingDeposit_amount)(sp)
    add     t0, s8, t0                      # is_churn_limit_reached = processed_amount + deposit.amount > available
    bltu    t0, s8, 6f
    bgtu    t0, s7, 35f
    mv      s8, t0
2:  li      t0, POSTPONE_BYTES
    sub     t0, s5, t0
    sd      t0, 0(s3)
    mv      a0, s1
    addi    a1, sp, (L + 40)
    mv      a2, s2
    mv      a3, s3
    call    lantern_apply_pending_deposit
    bnez    a0, 7f
25: addi    s9, s9, 1
    j       1b
35: li      t0, 1
    sd      t0, (L + 24)(sp)
4:  PART    a0, t1, s1, BeaconState_pending_deposits    # pending_deposits[next_deposit_index:] + deposits_to_postpone
    sub     t0, t1, s9
    sd      t0, (L + 232)(sp)               # the entries kept
    li      t2, PendingDeposit__mem
    mul     a2, t0, t2
    mul     a1, s9, t2
    add     a1, a0, a1
    call    lantern_copy
    PART    a0, t1, s1, BeaconState_pending_deposits
    ld      t0, (L + 232)(sp)
    li      t2, PendingDeposit__mem
    mul     t0, t0, t2
    add     a0, a0, t0
    mv      a1, s6
    mul     a2, s10, t2
    call    lantern_copy
    ld      t0, (L + 232)(sp)
    add     t0, t0, s10
    STQ     t0, s1, BeaconState_pending_deposits + 8
    ld      t0, (L + 24)(sp)                # deposit_balance_to_consume
    li      t1, 0
    beqz    t0, 45f
    sub     t1, s7, s8                      # available_for_processing - processed_amount
45: STQ     t1, s1, BeaconState_deposit_balance_to_consume
    j       8f
6:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(s4)
8:  li      a0, LANTERN_OK
7:  LEAVE 320
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 320
SPEC_END process_pending_deposits
.endif
