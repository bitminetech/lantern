/*
 * Exits, credential changes and execution layer requests, ARM64.
 * Requirements: docs/reference/block-processing.md.
 */

.if FORK >= FORK_ELECTRA
/* The live entries fit on entry. Subtract the occupied bytes before testing for a
 * complete free slot so the size of a hypothetical larger list cannot wrap. */
.if (PendingDeposit__mem != 192) || (BeaconState_pending_partial_withdrawals != BeaconState_pending_deposits + 16)
.error "pending deposit layout"
.endif
LOCAL_FUNCTION lantern_append_pending_deposit
    movz    x9, #(BeaconState_pending_deposits & 0xffff)
    movk    x9, #(BeaconState_pending_deposits >> 16), lsl #16
    add     x9, x0, x9
    ldr     x10, [x9]
    ldr     x11, [x9, #8]
    ldr     x12, [x9, #16]
.if FORK < FORK_GLOAS
    mov     x13, #PENDING_DEPOSITS_LIMIT
    cmp     x11, x13
    b.hs    9f
.endif
    mov     x14, #PendingDeposit__mem
    madd    x10, x11, x14, x10
    sub     x12, x12, x10
    cmp     x12, #PendingDeposit__mem
    b.lo    9f
    add     x11, x11, #1
    str     x11, [x9, #8]
    add     x10, x0, x10
1:  ldr     x13, [x1], #8
    str     x13, [x10], #8
    subs    x14, x14, #8
    b.ne    1b
    mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
END_FUNCTION lantern_append_pending_deposit
.endif

/* ---------------------------------------------------------------- Voluntary exits and credential changes */

/*
 * x19 state, x20 signed exit, x21 config, x22 scratch, x23 result, x24 validator.
 * Locals: L epoch, L+8 predicate, L+16 domain type, L+24 domain (32), L+56 signing root as a ByteList (24 + 32), L+112 pending.
 */
SPEC_FUNCTION process_voluntary_exit
    ENTER 128
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    NEED_SCRATCH x22, x19, 1, 9f
    ldr     x9, [x20, #(SignedVoluntaryExit_message + VoluntaryExit_validator_index)]
    PART    x24, x10, x19, BeaconState_validators
    cmp     x9, x10                         /* state.validators[voluntary_exit.validator_index] */
    mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    b.hs    6f
    add     x24, x24, x9, lsl #7
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    mov     x0, x24                         /* assert is_active_validator(validator, current epoch) */
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    bl      lantern_is_active_validator
    ldr     x9, [sp, #(L + 8)]
    mov     x0, #LANTERN_INVALID_VOLUNTARY_EXIT
    cbz     x9, 6f
    ldr     x9, [x24, #Validator_exit_epoch]    /* assert validator.exit_epoch == FAR_FUTURE_EPOCH */
    cmn     x9, #1
    b.ne    6f
    ldr     x9, [sp, #L]                    /* assert current epoch >= voluntary_exit.epoch */
    ldr     x10, [x20, #(SignedVoluntaryExit_message + VoluntaryExit_epoch)]
    cmp     x9, x10
    b.lo    6f
    ldr     x10, [x24, #Validator_activation_epoch]  /* assert current epoch >= activation_epoch + SHARD_COMMITTEE_PERIOD */
    ldr     x11, [x21, #CONFIG_SHARD_COMMITTEE_PERIOD]
    adds    x10, x10, x11
    b.cs    5f
    cmp     x9, x10
    b.lo    6f
.if FORK >= FORK_ELECTRA
    mov     x0, x19                         /* assert get_pending_balance_to_withdraw(state, index) == 0 */
    add     x1, x20, #(SignedVoluntaryExit_message + VoluntaryExit_validator_index)
    add     x2, sp, #(L + 112)
    bl      lantern_get_pending_balance_to_withdraw
    CHECK_STATUS x23, 7f, 8f
    ldr     x9, [sp, #(L + 112)]
    mov     x0, #LANTERN_INVALID_VOLUNTARY_EXIT
    cbnz    x9, 6f
.endif
    mov     w9, #DOMAIN_VOLUNTARY_EXIT
    str     w9, [sp, #(L + 16)]
.if FORK >= FORK_DENEB
    add     x0, sp, #(L + 16)               /* domain = compute_domain(DOMAIN_VOLUNTARY_EXIT, CAPELLA_FORK_VERSION, gvr) */
    add     x1, x21, #CONFIG_CAPELLA_FORK_VERSION
    ADDQ    x2, x19, BeaconState_genesis_validators_root
    mov     x3, x22
    add     x4, sp, #(L + 24)
    bl      lantern_compute_domain
.else
    mov     x0, x19                         /* domain = get_domain(state, DOMAIN_VOLUNTARY_EXIT, voluntary_exit.epoch) */
    add     x1, sp, #(L + 16)
    add     x2, x20, #(SignedVoluntaryExit_message + VoluntaryExit_epoch)
    mov     x3, x22
    add     x4, sp, #(L + 24)
    bl      lantern_get_domain
.endif
    cbnz    x0, 7f
    ADDRESS x0, lantern_type_VoluntaryExit
    add     x1, x20, #SignedVoluntaryExit_message
    add     x2, sp, #(L + 24)
    mov     x3, x22
    add     x4, sp, #(L + 80)
    bl      lantern_compute_signing_root
    cbnz    x0, 7f
    add     x0, x24, #Validator_pubkey
    add     x1, x20, #SignedVoluntaryExit_signature
    add     x2, sp, #(L + 56)
    mov     x3, x22
    bl      lantern_verify_root_signature           /* bls.Verify(validator.pubkey, signing_root, signature) */
    cbnz    x0, 7f
    mov     x0, #LANTERN_INVALID_VOLUNTARY_EXIT
    cbz     x1, 6f
    mov     x0, x19                         /* initiate_validator_exit(state, voluntary_exit.validator_index) */
    add     x1, x20, #(SignedVoluntaryExit_message + VoluntaryExit_validator_index)
    mov     x2, x21
    mov     x3, x22
    mov     x4, x23
    bl      lantern_initiate_validator_exit
    b       7f
8:  mov     x0, #LANTERN_OK
7:  LEAVE 128
5:  mov     x0, #LANTERN_INVALID_OVERFLOW
6:  str     x0, [x23]
    mov     x0, #LANTERN_OK
    LEAVE 128
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 128
SPEC_END process_voluntary_exit

/*
 * Verify a BLS signature over a signing root. x0 public key, x1 signature,
 * x2 a 56-byte buffer whose last 32 bytes hold the root (its first 24 become a
 * ByteList header), x3 scratch. Returns x0 status, x1 valid.
 */
LOCAL_FUNCTION lantern_verify_root_signature
    FRAME 16
    mov     x11, #56
    str     x11, [x2]
    mov     x11, #24
    str     x11, [x2, #8]
    mov     x11, #32
    str     x11, [x2, #16]
    mov     x9, x1
    mov     x1, x2
    mov     x2, x9
    add     x4, sp, #16
    CALL_GLOBAL crypto_bls_verify           /* bls.Verify(public_key, signing_root, signature) */
    ldr     x1, [sp, #16]
    UNFRAME 16
END_FUNCTION lantern_verify_root_signature

.if FORK >= FORK_CAPELLA
/*
 * x19 state, x20 signed change, x21 config, x22 scratch, x23 result, x24 validator.
 * Locals: L digest (32), L+32 zero root, L+56 ByteList header (24), L+80 signing root (32),
 * L+112 domain type, L+120 domain... domain at L+128 (32).
 */
SPEC_FUNCTION process_bls_to_execution_change
    ENTER 176
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    NEED_SCRATCH x22, x19, 0, 9f
    ldr     x9, [x20, #(SignedBLSToExecutionChange_message + BLSToExecutionChange_validator_index)]
    PART    x24, x10, x19, BeaconState_validators
    cmp     x9, x10                         /* assert address_change.validator_index < len(state.validators) */
    mov     x0, #LANTERN_INVALID_BLS_CHANGE
    b.hs    6f
    add     x24, x24, x9, lsl #7
    ldrb    w9, [x24, #Validator_withdrawal_credentials]   /* assert prefix == BLS_WITHDRAWAL_PREFIX */
    cmp     w9, #BLS_WITHDRAWAL_PREFIX
    b.ne    6f
    add     x0, x20, #(SignedBLSToExecutionChange_message + BLSToExecutionChange_from_bls_pubkey)
    ADDRESS x1, .Lsha256_length_48
    add     x2, sp, #L
    bl      lantern_sha256_short                    /* assert withdrawal_credentials[1:] == sha256(from_bls_pubkey)[1:] */
    mov     w9, #BLS_WITHDRAWAL_PREFIX      /* the digest with its first byte set to the prefix just checked */
    strb    w9, [sp, #L]
    add     x14, x24, #Validator_withdrawal_credentials
    add     x15, sp, #L
    mov     x0, #LANTERN_INVALID_BLS_CHANGE
    NE32    x14, x15, 6f
    mov     w9, #DOMAIN_BLS_TO_EXECUTION_CHANGE  /* compute_domain(DOMAIN_BLS_TO_EXECUTION_CHANGE, GENESIS_FORK_VERSION, gvr) */
    str     w9, [sp, #(L + 112)]
    add     x0, sp, #(L + 112)
    add     x1, x21, #CONFIG_GENESIS_FORK_VERSION
    ADDQ    x2, x19, BeaconState_genesis_validators_root
    mov     x3, x22
    add     x4, sp, #(L + 128)
    bl      lantern_compute_domain
    cbnz    x0, 7f
    ADDRESS x0, lantern_type_BLSToExecutionChange
    add     x1, x20, #SignedBLSToExecutionChange_message
    add     x2, sp, #(L + 128)
    mov     x3, x22
    add     x4, sp, #(L + 80)
    bl      lantern_compute_signing_root
    cbnz    x0, 7f
    add     x0, x20, #(SignedBLSToExecutionChange_message + BLSToExecutionChange_from_bls_pubkey)
    add     x1, x20, #SignedBLSToExecutionChange_signature
    add     x2, sp, #(L + 56)
    mov     x3, x22
    bl      lantern_verify_root_signature
    cbnz    x0, 7f
    mov     x0, #LANTERN_INVALID_BLS_CHANGE
    cbz     x1, 6f
    add     x9, x24, #Validator_withdrawal_credentials     /* 0x01, 11 zero bytes, to_execution_address */
    mov     w10, #ETH1_ADDRESS_WITHDRAWAL_PREFIX
    str     x10, [x9]
    str     wzr, [x9, #8]
    add     x10, x20, #(SignedBLSToExecutionChange_message + BLSToExecutionChange_to_execution_address)
    ldr     w11, [x10]
    str     w11, [x9, #12]
    ldr     x11, [x10, #4]
    str     x11, [x9, #16]
    ldr     x11, [x10, #12]
    str     x11, [x9, #24]
    str     xzr, [x23]
    mov     x0, #LANTERN_OK
7:  LEAVE 176
6:  str     x0, [x23]
    mov     x0, #LANTERN_OK
    LEAVE 176
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 176
SPEC_END process_bls_to_execution_change
.endif

/* ---------------------------------------------------------------- Execution layer requests */

.if FORK >= FORK_ELECTRA
/* x19 state, x20 request, x21 result. Locals: L the PendingDeposit. */
/* One destination pass. The live list fits on entry, so even a progressive
 * list cannot have bit 63 set in the count. Check both limits before writing. */
.if (PENDING_DEPOSITS_LIMIT != (1 << 27)) || (BeaconState_pending_deposits - BeaconState_deposit_requests_start_index != 48) || (DepositRequest_index != 184)
.error "deposit request layout"
.endif
.if FORK < FORK_GLOAS
    .set DR_SHIFT, 27
.else
    .set DR_SHIFT, 63
.endif
SPEC_LEAF process_deposit_request
    add     x14, x0, #(BeaconState_pending_deposits >> 12), lsl #12
    ldr     x5, [x14, #(BeaconState_pending_deposits & 4095)]
    ldr     x9, [x14, #((BeaconState_pending_deposits+8) & 4095)]
    ldr     x6, [x14, #(BeaconState_pending_partial_withdrawals & 4095)]
    lsr     x7, x9, #DR_SHIFT
    cbnz    x7, 9f
    mov     x7, #PendingDeposit__mem
    madd    x5, x9, x7, x5
    sub     x6, x6, x5
    cmp     x6, x7
    b.hs    1f
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
1:  add     x9, x9, #1
    str     x9, [x14, #((BeaconState_pending_deposits+8) & 4095)]
    add     x5, x0, x5
    add     x8, x1, #0
    mov     x7, #(PendingDeposit_slot / 8)
2:  ldr     x10, [x8]
    str     x10, [x5]
    add     x5, x5, #8
    add     x8, x8, #8
    sub     x7, x7, #1
    cbnz    x7, 2b
    ldr     x10, [x0, #BeaconState_slot]
    str     x10, [x5]
.if FORK == FORK_ELECTRA
    ldr     x10, [x14, #(BeaconState_deposit_requests_start_index & 4095)]
    add     x10, x10, #1
    cbnz    x10, 3f
    ldr     x10, [x8]
    str     x10, [x14, #(BeaconState_deposit_requests_start_index & 4095)]
.endif
3:  str     xzr, [x4]
    mov     x0, #LANTERN_OK
    ret
SPEC_END process_deposit_request
.endif

.if FORK >= FORK_ELECTRA
.if (DepositRequest_pubkey != PendingDeposit_pubkey) || (DepositRequest_withdrawal_credentials != PendingDeposit_withdrawal_credentials) || (DepositRequest_amount != PendingDeposit_amount) || (DepositRequest_signature != PendingDeposit_signature) || (PendingDeposit_slot != DepositRequest_signature + 96) || (PendingDeposit__mem > 192)
.error "process_deposit_request copies a DepositRequest's first fields into a PendingDeposit"
.endif
.endif

/* Whether the 20 bytes at x0 equal credentials[12:] of validator x1: Z set when equal. Uses x9-x12. */
.macro SAME_ADDRESS addr, validator
    ldr     x9, [\addr]
    ldr     x10, [\validator, #(Validator_withdrawal_credentials + 12)]
    ldr     x11, [\addr, #8]
    ldr     x12, [\validator, #(Validator_withdrawal_credentials + 20)]
    cmp     x9, x10
    ccmp    x11, x12, #0, eq
    ldr     w9, [\addr, #16]
    ldr     w10, [\validator, #(Validator_withdrawal_credentials + 28)]
    ccmp    w9, w10, #0, eq
.endm

.if FORK >= FORK_ELECTRA
/*
 * x19 state, x20 request, x21 config, x22 scratch, x23 result, x24 validator, x25 index,
 * x26 amount, x27 pending balance. Locals: L epoch, L+8 predicate, L+16 index, L+24 pending,
 * L+32 to_withdraw, L+40 exit queue epoch, L+48 the PendingPartialWithdrawal (24).
 */
SPEC_FUNCTION process_withdrawal_request
    ENTER 160
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    NEED_SCRATCH x22, x19, 1, 9f
    LDQ     x9, x19, BeaconState_pending_partial_withdrawals      /* room for one pending partial withdrawal */
    LDQ     x10, x19, BeaconState_pending_partial_withdrawals + 8
    LDQ     x11, x19, BeaconState_pending_consolidations
    sub     x11, x11, x9
    add     x10, x10, #1
    mov     x12, #PendingPartialWithdrawal__mem
    mul     x10, x10, x12
    cmp     x10, x11
    b.hi    9f
    str     xzr, [x23]
    ldr     x26, [x20, #WithdrawalRequest_amount]
    LDQ     x9, x19, BeaconState_pending_partial_withdrawals + 8
    MOVQ    x10, PENDING_PARTIAL_WITHDRAWALS_LIMIT
    cmp     x9, x10                         /* queue full, and not a full exit */
    ccmp    x26, #FULL_EXIT_REQUEST_AMOUNT, #4, eq
    b.ne    8f
    mov     x0, x19
    add     x1, x20, #WithdrawalRequest_validator_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 80)
    cmn     x0, #1
    b.eq    8f
    mov     x25, x0
    str     x25, [sp, #(L + 16)]
    PART    x24, x9, x19, BeaconState_validators
    add     x24, x24, x25, lsl #7
    mov     x0, x24
    add     x1, sp, #(L + 8)
    bl      lantern_has_execution_withdrawal_credential
    ldr     x9, [sp, #(L + 8)]
    cbz     x9, 8f
    add     x14, x20, #WithdrawalRequest_source_address
    SAME_ADDRESS x14, x24
    b.ne    8f
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    mov     x0, x24
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    bl      lantern_is_active_validator
    ldr     x9, [sp, #(L + 8)]
    cbz     x9, 8f
    ldr     x9, [x24, #Validator_exit_epoch]
    cmn     x9, #1
    b.ne    8f
    ldr     x9, [x24, #Validator_activation_epoch]
    ldr     x10, [x21, #CONFIG_SHARD_COMMITTEE_PERIOD]
    adds    x9, x9, x10
    b.cs    5f
    ldr     x10, [sp, #L]
    cmp     x10, x9
    b.lo    8f
    mov     x0, x19
    add     x1, sp, #(L + 16)
    add     x2, sp, #(L + 24)
    bl      lantern_get_pending_balance_to_withdraw
    CHECK_STATUS x23, 7f, 8f
    ldr     x27, [sp, #(L + 24)]
    cbnz    x26, 1f
    cbnz    x27, 8f                         /* a full exit, when nothing is pending */
    mov     x0, x19
    add     x1, sp, #(L + 16)
    mov     x2, x21
    mov     x3, x22
    mov     x4, x23
    bl      lantern_initiate_validator_exit
    b       7f
1:  mov     x0, x24
    add     x1, sp, #(L + 8)
    bl      lantern_has_compounding_withdrawal_credential
    ldr     x9, [sp, #(L + 8)]
    cbz     x9, 8f
    ldr     x9, [x24, #Validator_effective_balance]
    MOVQ    x10, MIN_ACTIVATION_BALANCE
    cmp     x9, x10                         /* has_sufficient_effective_balance */
    b.lo    8f
    PART    x11, x12, x19, BeaconState_balances
    ldr     x11, [x11, x25, lsl #3]
    adds    x12, x10, x27                   /* has_excess_balance: balance > MIN_ACTIVATION_BALANCE + pending */
    b.cs    5f
    cmp     x11, x12
    b.ls    8f
    sub     x11, x11, x12                   /* to_withdraw = min(balance - MIN_ACTIVATION_BALANCE - pending, amount) */
    cmp     x11, x26
    csel    x11, x11, x26, lo
    str     x11, [sp, #(L + 32)]
    mov     x0, x19
    add     x1, sp, #(L + 32)
    mov     x2, x21
    mov     x3, x22
    add     x4, sp, #(L + 40)
    mov     x5, x23
    bl      lantern_compute_exit_epoch_and_update_churn
    cbnz    x0, 7f
    ldr     x9, [x23]
    cbnz    x9, 8f
    ldr     x9, [sp, #(L + 40)]             /* withdrawable_epoch = exit_queue_epoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY */
    ldr     x10, [x21, #CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY]
    adds    x9, x9, x10
    b.cs    5f
    PART    x10, x11, x19, BeaconState_pending_partial_withdrawals
    mov     x12, #PendingPartialWithdrawal__mem
    madd    x10, x11, x12, x10
    str     x25, [x10, #PendingPartialWithdrawal_validator_index]
    ldr     x12, [sp, #(L + 32)]
    str     x12, [x10, #PendingPartialWithdrawal_amount]
    str     x9, [x10, #PendingPartialWithdrawal_withdrawable_epoch]
    add     x11, x11, #1
    STQ     x11, x19, BeaconState_pending_partial_withdrawals + 8
8:  mov     x0, #LANTERN_OK
7:  LEAVE 160
5:  mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [x23]
    mov     x0, #LANTERN_OK
    LEAVE 160
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 160
SPEC_END process_withdrawal_request
.endif

.if FORK >= FORK_ELECTRA
/* Compare both keys, then stop at the first validator with that key.
 * Only a matching address, ETH1 prefix, active epoch and no exit qualify. */
.if (ConsolidationRequest__mem != 116) || (ConsolidationRequest_source_pubkey != 20) || (ConsolidationRequest_target_pubkey != 68)
.error "unexpected consolidation request layout"
.endif
.if (Validator__mem != 128) || (Validator_withdrawal_credentials != 48) || (Validator_activation_epoch != 104) || (Validator_exit_epoch != 112)
.error "unexpected validator layout"
.endif
SPEC_LEAF is_valid_switch_to_compounding_request
    .irp k,0,4,8,12,16,20,24,28,32,36,40,44
    ldr     w6, [x1, #(20+\k)]
    ldr     w7, [x1, #(68+\k)]
    cmp     x6, x7
    b.ne    8f
    .endr
    mov     x3, #(BeaconState_validators & 0xffff)
    movk    x3, #(BeaconState_validators >> 16), lsl #16
    add     x3, x0, x3
    ldr     x4, [x3]
    add     x4, x0, x4
    ldr     x5, [x3, #8]
    mov     x9, #0
1:  cmp     x9, x5
    b.hs    8f
    .irp k,0,4,8,12,16,20,24,28,32,36,40,44
    ldr     w6, [x1, #(20+\k)]
    ldr     w7, [x4, #\k]
    cmp     x6, x7
    b.ne    2f
    .endr
    ldr     x6, [x4, #Validator_withdrawal_credentials]
    and     x6, x6, #255
    mov     x7, #1
    cmp     x6, x7
    b.ne    8f
    .irp k,0,4,8,12,16
    ldr     w6, [x1, #\k]
    ldr     w7, [x4, #(60+\k)]
    cmp     x6, x7
    b.ne    8f
    .endr
    ldr     x6, [x0, #BeaconState_slot]
    lsr     x6, x6, #LOG2_SLOTS_PER_EPOCH
    ldr     x7, [x4, #Validator_activation_epoch]
    cmp     x6, x7
    b.lo    8f
    ldr     x6, [x4, #Validator_exit_epoch]
    mov     x7, #-1
    cmp     x6, x7
    b.ne    8f
    mov     x6, #1
    str     x6, [x2]
    RETURN_OK
2:  add     x4, x4, #128
    add     x9, x9, #1
    b       1b
8:  mov     x6, #0
    str     x6, [x2]
    RETURN_OK
SPEC_END is_valid_switch_to_compounding_request
.endif

.if FORK >= FORK_ELECTRA
/* Check both deposit limits before the first write, then construct the
 * PendingDeposit in its final slot. The signature is c0 followed by zeros. */
.if (Validator__mem != 128) || (Validator_pubkey != 0) || (PendingDeposit_pubkey != 0) || (PendingDeposit_amount != 80) || (PendingDeposit_signature != 88) || (PendingDeposit_slot != 184) || (PendingDeposit__mem != 192) || (GENESIS_SLOT != 0)
.error "excess deposit layout"
.endif
.macro QE_FINISH reg
    add     x5, x0, x5
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72
    ldr     x10, [\reg, #\k]
    str     x10, [x5, #\k]
    .endr
    str     x11, [x5, #PendingDeposit_amount]
    mov     x10, #0xc0
    str     x10, [x5, #PendingDeposit_signature]
    .irp k, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184
    str     xzr, [x5, #\k]
    .endr
    mov     x0, #LANTERN_OK
    ret
.endm
SPEC_LEAF queue_excess_active_balance
    ldr     x1, [x1]
    add     x13, x0, #(BeaconState_balances >> 12), lsl #12
    ldr     x8, [x13, #(BeaconState_balances & 4095)]
    add     x8, x0, x8
    add     x8, x8, x1, lsl #3
    ldr     x11, [x8]
    MOVQ    x12, MIN_ACTIVATION_BALANCE
    cmp     x11, x12
    b.hi    3f
    mov     x0, #LANTERN_OK
    ret
3:  add     x14, x0, #(BeaconState_pending_deposits >> 12), lsl #12
    ldr     x5, [x14, #(BeaconState_pending_deposits & 4095)]
    ldr     x9, [x14, #((BeaconState_pending_deposits+8) & 4095)]
    ldr     x6, [x14, #(BeaconState_pending_partial_withdrawals & 4095)]
    lsr     x7, x9, #DR_SHIFT
    cbnz    x7, 9f
    mov     x7, #PendingDeposit__mem
    madd    x5, x9, x7, x5
    sub     x6, x6, x5
    cmp     x6, x7
    b.hs    1f
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
1:  add     x9, x9, #1
    str     x9, [x14, #((BeaconState_pending_deposits+8) & 4095)]
    str     x12, [x8]
    sub     x11, x11, x12
    ldr     x8, [x13, #(BeaconState_validators & 4095)]
    add     x8, x0, x8
    add     x8, x8, x1, lsl #7
    QE_FINISH x8
SPEC_END queue_excess_active_balance
.endif

.if FORK >= FORK_ELECTRA
.if (Validator_withdrawal_credentials != Validator_pubkey + 48) || (PendingDeposit_withdrawal_credentials != PendingDeposit_pubkey + 48)
.error "lantern_queue_excess_active_balance copies pubkey and credentials together"
.endif
.endif

.if FORK >= FORK_ELECTRA
/* Reserve space even if there is no excess. Only after both checks may
 * we set the prefix, so a failure always leaves the validator unchanged. */
.if (Validator_withdrawal_credentials != 48) || (COMPOUNDING_WITHDRAWAL_PREFIX != 2)
.error "compounding credential layout"
.endif
SPEC_LEAF switch_to_compounding_validator
    ldr     x1, [x1]
    add     x13, x0, #(BeaconState_balances >> 12), lsl #12
    ldr     x8, [x13, #(BeaconState_balances & 4095)]
    add     x8, x0, x8
    add     x8, x8, x1, lsl #3
    ldr     x11, [x8]
    MOVQ    x12, MIN_ACTIVATION_BALANCE
    add     x14, x0, #(BeaconState_pending_deposits >> 12), lsl #12
    ldr     x5, [x14, #(BeaconState_pending_deposits & 4095)]
    ldr     x9, [x14, #((BeaconState_pending_deposits+8) & 4095)]
    ldr     x6, [x14, #(BeaconState_pending_partial_withdrawals & 4095)]
    lsr     x7, x9, #DR_SHIFT
    cbnz    x7, 9f
    mov     x7, #PendingDeposit__mem
    madd    x5, x9, x7, x5
    sub     x6, x6, x5
    cmp     x6, x7
    b.hs    1f
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
1:  ldr     x2, [x13, #(BeaconState_validators & 4095)]
    add     x2, x0, x2
    add     x2, x2, x1, lsl #7
    mov     x10, #COMPOUNDING_WITHDRAWAL_PREFIX
    strb    w10, [x2, #Validator_withdrawal_credentials]
    cmp     x11, x12
    b.hi    3f
    mov     x0, #LANTERN_OK
    ret
3:  add     x9, x9, #1
    str     x9, [x14, #((BeaconState_pending_deposits+8) & 4095)]
    str     x12, [x8]
    sub     x11, x11, x12
    QE_FINISH x2
SPEC_END switch_to_compounding_validator
.endif

.if FORK >= FORK_ELECTRA
/*
 * x19 state, x20 balance, x21 config, x22 scratch, x23 out, x24 earliest, x25 churn,
 * x26 to consume, x27 result. Locals: L current epoch, L+8 activation exit epoch, L+16 churn.
 */
SPEC_FUNCTION compute_consolidation_epoch_and_update_churn
    ENTER 32
    mov     x19, x0
    ldr     x20, [x1]
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x27, x5
    NEED_SCRATCH x22, x19, 1, 9f
    str     xzr, [x27]
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_get_current_epoch
    add     x0, sp, #L
    add     x1, sp, #(L + 8)
    bl      lantern_compute_activation_exit_epoch
    LDQ     x9, x19, BeaconState_earliest_consolidation_epoch
    ldr     x10, [sp, #(L + 8)]
    cmp     x9, x10
    csel    x24, x9, x10, hi
    mov     x0, x19
    mov     x1, x21
    mov     x2, x22
    add     x3, sp, #(L + 16)
    bl      lantern_get_consolidation_churn_limit
    cbnz    x0, 7f
    ldr     x25, [sp, #(L + 16)]
    LDQ     x9, x19, BeaconState_earliest_consolidation_epoch
    LDQ     x26, x19, BeaconState_consolidation_balance_to_consume
    cmp     x9, x24
    csel    x26, x25, x26, lo
    cmp     x20, x26
    b.ls    1f
    cbz     x25, 6f                         /* the spec divides by the churn */
    sub     x9, x20, x26
    sub     x9, x9, #1
    udiv    x9, x9, x25
    add     x9, x9, #1
    adds    x24, x24, x9
    b.cs    6f
    mul     x10, x9, x25
    umulh   x11, x9, x25
    cbnz    x11, 6f
    adds    x26, x26, x10
    b.cs    6f
1:  sub     x26, x26, x20
    STQ     x26, x19, BeaconState_consolidation_balance_to_consume
    STQ     x24, x19, BeaconState_earliest_consolidation_epoch
    str     x24, [x23]
    mov     x0, #LANTERN_OK
7:  LEAVE 32
6:  mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [x27]
    mov     x0, #LANTERN_OK
    LEAVE 32
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 32
SPEC_END compute_consolidation_epoch_and_update_churn
.endif

.if FORK >= FORK_ELECTRA
/*
 * x19 state, x20 request, x21 config, x22 scratch, x23 result, x24 source, x25 target,
 * x26 source index, x27 target index. Locals: L predicate, L+8 epoch, L+16 churn, L+24 pending,
 * L+32 index, L+40 exit epoch.
 */
SPEC_FUNCTION process_consolidation_request
    ENTER 128
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    NEED_SCRATCH x22, x19, 1, 9f
    LDQ     x9, x19, BeaconState_pending_deposits       /* room: one pending deposit or one pending consolidation */
    LDQ     x10, x19, BeaconState_pending_deposits + 8
    LDQ     x11, x19, BeaconState_pending_partial_withdrawals
    sub     x11, x11, x9
    add     x10, x10, #1
    mov     x12, #PendingDeposit__mem
    mul     x10, x10, x12
    cmp     x10, x11
    b.hi    9f
    LDQ     x9, x19, BeaconState_pending_consolidations
    LDQ     x10, x19, BeaconState_pending_consolidations + 8
    ldr     x11, [x19]
    sub     x11, x11, x9
    add     x10, x10, #1
    lsl     x10, x10, #4
    cmp     x10, x11
    b.hi    9f
    str     xzr, [x23]
    mov     x0, x19
    mov     x1, x20
    add     x2, sp, #L
    bl      lantern_is_valid_switch_to_compounding_request
    ldr     x9, [sp, #L]
    cbz     x9, 1f
    mov     x0, x19                         /* switch_to_compounding_validator(state, source_index) */
    add     x1, x20, #ConsolidationRequest_source_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 48)
    str     x0, [sp, #(L + 32)]
    mov     x0, x19
    add     x1, sp, #(L + 32)
    bl      lantern_switch_to_compounding_validator
    b       7f
1:  add     x14, x20, #ConsolidationRequest_source_pubkey   /* source_pubkey == target_pubkey: return */
    add     x15, x20, #ConsolidationRequest_target_pubkey
    ldp     x9, x10, [x14]
    ldp     x11, x12, [x15]
    cmp     x9, x11
    ccmp    x10, x12, #0, eq
    b.ne    2f
    ldp     x9, x10, [x14, #16]
    ldp     x11, x12, [x15, #16]
    cmp     x9, x11
    ccmp    x10, x12, #0, eq
    b.ne    2f
    ldp     x9, x10, [x14, #32]
    ldp     x11, x12, [x15, #32]
    cmp     x9, x11
    ccmp    x10, x12, #0, eq
    b.eq    8f
2:  LDQ     x9, x19, BeaconState_pending_consolidations + 8
    MOVQ    x10, PENDING_CONSOLIDATIONS_LIMIT
    cmp     x9, x10
    b.eq    8f
    mov     x0, x19                         /* get_consolidation_churn_limit(state) <= MIN_ACTIVATION_BALANCE: return */
    mov     x1, x21
    mov     x2, x22
    add     x3, sp, #(L + 16)
    bl      lantern_get_consolidation_churn_limit
    cbnz    x0, 7f
    ldr     x9, [sp, #(L + 16)]
    MOVQ    x10, MIN_ACTIVATION_BALANCE
    cmp     x9, x10
    b.ls    8f
    mov     x0, x19
    add     x1, x20, #ConsolidationRequest_source_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 48)
    cmn     x0, #1
    b.eq    8f
    mov     x26, x0
    mov     x0, x19
    add     x1, x20, #ConsolidationRequest_target_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 48)
    cmn     x0, #1
    b.eq    8f
    mov     x27, x0
    PART    x24, x9, x19, BeaconState_validators
    add     x25, x24, x27, lsl #7
    add     x24, x24, x26, lsl #7
    mov     x0, x24
    add     x1, sp, #L
    bl      lantern_has_execution_withdrawal_credential
    ldr     x9, [sp, #L]
    cbz     x9, 8f
    add     x14, x20, #ConsolidationRequest_source_address
    SAME_ADDRESS x14, x24
    b.ne    8f
    mov     x0, x25
    add     x1, sp, #L
    bl      lantern_has_compounding_withdrawal_credential
    ldr     x9, [sp, #L]
    cbz     x9, 8f
    mov     x0, x19
    add     x1, sp, #(L + 8)
    bl      lantern_get_current_epoch
    mov     x0, x24
    add     x1, sp, #(L + 8)
    add     x2, sp, #L
    bl      lantern_is_active_validator
    ldr     x9, [sp, #L]
    cbz     x9, 8f
    mov     x0, x25
    add     x1, sp, #(L + 8)
    add     x2, sp, #L
    bl      lantern_is_active_validator
    ldr     x9, [sp, #L]
    cbz     x9, 8f
    ldr     x9, [x24, #Validator_exit_epoch]
    cmn     x9, #1
    b.ne    8f
    ldr     x9, [x25, #Validator_exit_epoch]
    cmn     x9, #1
    b.ne    8f
    ldr     x9, [x24, #Validator_activation_epoch]
    ldr     x10, [x21, #CONFIG_SHARD_COMMITTEE_PERIOD]
    adds    x9, x9, x10
    b.cs    5f
    ldr     x10, [sp, #(L + 8)]
    cmp     x10, x9
    b.lo    8f
    str     x26, [sp, #(L + 32)]
    mov     x0, x19
    add     x1, sp, #(L + 32)
    add     x2, sp, #(L + 24)
    bl      lantern_get_pending_balance_to_withdraw
    CHECK_STATUS x23, 7f, 8f
    ldr     x9, [sp, #(L + 24)]
    cbnz    x9, 8f
    mov     x0, x19                         /* source.exit_epoch = compute_consolidation_epoch_and_update_churn(...) */
    add     x1, x24, #Validator_effective_balance
    mov     x2, x21
    mov     x3, x22
    add     x4, sp, #(L + 40)
    mov     x5, x23
    bl      lantern_compute_consolidation_epoch_and_update_churn
    cbnz    x0, 7f
    ldr     x9, [x23]
    cbnz    x9, 8f
    ldr     x9, [sp, #(L + 40)]
    str     x9, [x24, #Validator_exit_epoch]
    ldr     x10, [x21, #CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY]
    adds    x9, x9, x10
    b.cs    5f
    str     x9, [x24, #Validator_withdrawable_epoch]
    PART    x9, x10, x19, BeaconState_pending_consolidations
    add     x9, x9, x10, lsl #4
    str     x26, [x9, #PendingConsolidation_source_index]
    str     x27, [x9, #PendingConsolidation_target_index]
    add     x10, x10, #1
    STQ     x10, x19, BeaconState_pending_consolidations + 8
8:  mov     x0, #LANTERN_OK
7:  LEAVE 128
5:  mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [x23]
    mov     x0, #LANTERN_OK
    LEAVE 128
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 128
SPEC_END process_consolidation_request
.endif

/* ---------------------------------------------------------------- get_execution_requests_list */

/* The SSZ bytes of one request of each kind. */
.set DEPOSIT_REQUEST_SSZ, 48 + 32 + 8 + 96 + 8
.set WITHDRAWAL_REQUEST_SSZ, 20 + 48 + 8
.set CONSOLIDATION_REQUEST_SSZ, 20 + 48 + 48
.set BUILDER_DEPOSIT_REQUEST_SSZ, 48 + 32 + 8 + 96
.set BUILDER_EXIT_REQUEST_SSZ, 20 + 48

.if FORK >= FORK_ELECTRA
.if DepositRequest_pubkey != 0 || DepositRequest_withdrawal_credentials != 48 || DepositRequest_amount != 80 || DepositRequest_signature != 88 || DepositRequest_index != 184 || DepositRequest__mem != DEPOSIT_REQUEST_SSZ
.error "a DepositRequest value is its SSZ bytes"
.endif
.if ConsolidationRequest_source_address != 0 || ConsolidationRequest_source_pubkey != 20 || ConsolidationRequest_target_pubkey != 68 || ConsolidationRequest__mem != CONSOLIDATION_REQUEST_SSZ
.error "a ConsolidationRequest value is its SSZ bytes"
.endif
.if WithdrawalRequest_source_address != 0 || WithdrawalRequest_validator_pubkey != 20
.error "a WithdrawalRequest value starts with its first 68 SSZ bytes"
.endif
.if DEPOSIT_REQUEST_TYPE != 0 || WITHDRAWAL_REQUEST_TYPE != 1 || CONSOLIDATION_REQUEST_TYPE != 2
.error "get_execution_requests_list writes the kind's position as its type"
.endif
.if FORK >= FORK_GLOAS
.if BuilderDepositRequest_pubkey != 0 || BuilderDepositRequest_withdrawal_credentials != 48 || BuilderDepositRequest_amount != 80 || BuilderDepositRequest_signature != 88 || BuilderDepositRequest__mem != BUILDER_DEPOSIT_REQUEST_SSZ
.error "a BuilderDepositRequest value is its SSZ bytes"
.endif
.if BuilderExitRequest_source_address != 0 || BuilderExitRequest_pubkey != 20
.error "a BuilderExitRequest value starts with its 68 SSZ bytes"
.endif
.if BUILDER_DEPOSIT_REQUEST_TYPE != 3 || BUILDER_EXIT_REQUEST_TYPE != 4
.error "get_execution_requests_list writes the kind's position as its type"
.endif
.set REQUEST_KINDS, 5
.else
.set REQUEST_KINDS, 3
.endif

/*
 * (execution_requests, out): x19 the requests, x20 out, x21 the write position, x22 the type,
 * x23 the entries, x24 their count, x25 the SSZ bytes of one, x26 the bytes of its value, x27 the bytes
 * of the value that are SSZ bytes.
 */
SPEC_FUNCTION get_execution_requests_list
    ENTER 0
    mov     x19, x0
    mov     x20, x1
    add     x21, x20, #24
    mov     x22, #0
1:  cmp     x22, #REQUEST_KINDS             /* each kind, in type order */
    b.hs    9f
    cbz     x22, 10f
    cmp     x22, #2
    b.lo    11f
    b.eq    12f
.if FORK >= FORK_GLOAS
    cmp     x22, #3
    b.eq    13f
    PART    x23, x24, x19, ExecutionRequests_builder_exits
    mov     x25, #BUILDER_EXIT_REQUEST_SSZ
    mov     x26, #BuilderExitRequest__mem
    mov     x27, #BUILDER_EXIT_REQUEST_SSZ
    b       4f
13: PART    x23, x24, x19, ExecutionRequests_builder_deposits
    mov     x25, #BUILDER_DEPOSIT_REQUEST_SSZ
    mov     x26, #BuilderDepositRequest__mem
    mov     x27, #BUILDER_DEPOSIT_REQUEST_SSZ
    b       4f
.endif
10: PART    x23, x24, x19, ExecutionRequests_deposits
    mov     x25, #DEPOSIT_REQUEST_SSZ
    mov     x26, #DepositRequest__mem
    mov     x27, #DEPOSIT_REQUEST_SSZ
    b       4f
11: PART    x23, x24, x19, ExecutionRequests_withdrawals
    mov     x25, #WITHDRAWAL_REQUEST_SSZ
    mov     x26, #WithdrawalRequest__mem
    mov     x27, #(20 + 48)
    b       4f
12: PART    x23, x24, x19, ExecutionRequests_consolidations
    mov     x25, #CONSOLIDATION_REQUEST_SSZ
    mov     x26, #ConsolidationRequest__mem
    mov     x27, #CONSOLIDATION_REQUEST_SSZ
4:  cbz     x24, 8f                         /* an empty list: no element */
    mul     x9, x25, x24                    /* the element: its length, the type, the requests */
    add     x9, x9, #1
    ldr     x10, [x20]                      /* room: 8 + the element */
    add     x11, x20, x10
    sub     x11, x11, x21
    add     x12, x9, #8
    cmp     x11, x12
    b.lo    7f
    str     x9, [x21], #8
    strb    w22, [x21], #1
5:  mov     x0, x21                         /* each request's SSZ bytes */
    mov     x1, x23
    mov     x2, x27
    bl      lantern_copy
    cmp     x22, #1                         /* a withdrawal request: its amount after a pad of its value */
    b.ne    6f
    ldr     x9, [x23, #WithdrawalRequest_amount]
    str     x9, [x21, #(20 + 48)]
6:  add     x21, x21, x25
    add     x23, x23, x26
    subs    x24, x24, #1
    b.ne    5b
8:  add     x22, x22, #1
    b       1b
9:  add     x9, x20, #24
    sub     x9, x21, x9
    mov     x10, #24
    stp     x10, x9, [x20, #8]
    mov     x0, #LANTERN_OK
    LEAVE 0
7:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 0
SPEC_END get_execution_requests_list
.endif
