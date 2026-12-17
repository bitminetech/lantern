/*
 * Exits, credential changes and execution layer requests, RISC-V.
 * Requirements: docs/reference/block-processing.md.
 * Request public keys and addresses can be 4-aligned only: they are compared a word at a time.
 */

.if FORK >= FORK_ELECTRA
/* The live entries fit on entry. Subtract the occupied bytes before testing for a
 * complete free slot so the size of a hypothetical larger list cannot wrap. */
.if (PendingDeposit__mem != 192) || (BeaconState_pending_partial_withdrawals != BeaconState_pending_deposits + 16)
.error "pending deposit layout"
.endif
LOCAL_FUNCTION lantern_append_pending_deposit
    li      t0, BeaconState_pending_deposits
    add     t0, a0, t0
    ld      t1, 0(t0)
    ld      t2, 8(t0)
    ld      t3, 16(t0)
.if FORK < FORK_GLOAS
    li      t4, PENDING_DEPOSITS_LIMIT
    bgeu    t2, t4, 9f
.endif
    li      t5, PendingDeposit__mem
    mul     t4, t2, t5
    add     t1, t1, t4
    sub     t3, t3, t1
    bltu    t3, t5, 9f
    addi    t2, t2, 1
    sd      t2, 8(t0)
    add     t1, a0, t1
1:  ld      t4, 0(a1)
    sd      t4, 0(t1)
    addi    a1, a1, 8
    addi    t1, t1, 8
    addi    t5, t5, -8
    bnez    t5, 1b
    li      a0, LANTERN_OK
    ret
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
END_FUNCTION lantern_append_pending_deposit
.endif

/* ---------------------------------------------------------------- Voluntary exits and credential changes */

/*
 * s1 state, s2 signed exit, s3 config, s4 scratch, s5 result, s6 validator.
 * Locals: L epoch, L+8 predicate, L+16 domain type, L+24 domain (32), L+56 signing root as a ByteList (24 + 32), L+112 pending.
 */
SPEC_FUNCTION process_voluntary_exit
    ENTER 128
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    NEED_SCRATCH s4, s1, 1, 9f
    ld      t0, (SignedVoluntaryExit_message + VoluntaryExit_validator_index)(s2)
    PART    s6, t1, s1, BeaconState_validators
    li      a0, LANTERN_INVALID_VALIDATOR_INDEX # state.validators[voluntary_exit.validator_index]
    bgeu    t0, t1, 6f
    slli    t0, t0, 7
    add     s6, s6, t0
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    mv      a0, s6                          # assert is_active_validator(validator, current epoch)
    addi    a1, sp, L
    addi    a2, sp, (L + 8)
    call    lantern_is_active_validator
    ld      t0, (L + 8)(sp)
    li      a0, LANTERN_INVALID_VOLUNTARY_EXIT
    beqz    t0, 6f
    ld      t0, Validator_exit_epoch(s6)    # assert validator.exit_epoch == FAR_FUTURE_EPOCH
    li      t1, -1
    bne     t0, t1, 6f
    ld      t0, L(sp)                       # assert current epoch >= voluntary_exit.epoch
    ld      t1, (SignedVoluntaryExit_message + VoluntaryExit_epoch)(s2)
    bltu    t0, t1, 6f
    ld      t1, Validator_activation_epoch(s6)  # assert current epoch >= activation_epoch + SHARD_COMMITTEE_PERIOD
    ld      t2, CONFIG_SHARD_COMMITTEE_PERIOD(s3)
    add     t2, t1, t2
    bltu    t2, t1, 5f
    bltu    t0, t2, 6f
.if FORK >= FORK_ELECTRA
    mv      a0, s1                          # assert get_pending_balance_to_withdraw(state, index) == 0
    addi    a1, s2, (SignedVoluntaryExit_message + VoluntaryExit_validator_index)
    addi    a2, sp, (L + 112)
    call    lantern_get_pending_balance_to_withdraw
    CHECK_STATUS s5, 7f, 8f
    ld      t0, (L + 112)(sp)
    li      a0, LANTERN_INVALID_VOLUNTARY_EXIT
    bnez    t0, 6f
.endif
    li      t0, DOMAIN_VOLUNTARY_EXIT
    sw      t0, (L + 16)(sp)
.if FORK >= FORK_DENEB
    addi    a0, sp, (L + 16)                # domain = compute_domain(DOMAIN_VOLUNTARY_EXIT, CAPELLA_FORK_VERSION, gvr)
    addi    a1, s3, CONFIG_CAPELLA_FORK_VERSION
    ADDQ    a2, s1, BeaconState_genesis_validators_root
    mv      a3, s4
    addi    a4, sp, (L + 24)
    call    lantern_compute_domain
.else
    mv      a0, s1                          # domain = get_domain(state, DOMAIN_VOLUNTARY_EXIT, voluntary_exit.epoch)
    addi    a1, sp, (L + 16)
    addi    a2, s2, (SignedVoluntaryExit_message + VoluntaryExit_epoch)
    mv      a3, s4
    addi    a4, sp, (L + 24)
    call    lantern_get_domain
.endif
    bnez    a0, 7f
    ADDRESS a0, lantern_type_VoluntaryExit
    addi    a1, s2, SignedVoluntaryExit_message
    addi    a2, sp, (L + 24)
    mv      a3, s4
    addi    a4, sp, (L + 80)
    call    lantern_compute_signing_root
    bnez    a0, 7f
    addi    a0, s6, Validator_pubkey        # bls.Verify(validator.pubkey, signing_root, signature)
    addi    a1, s2, SignedVoluntaryExit_signature
    addi    a2, sp, (L + 56)
    mv      a3, s4
    call    lantern_verify_root_signature
    bnez    a0, 7f
    li      a0, LANTERN_INVALID_VOLUNTARY_EXIT
    beqz    a1, 6f
    mv      a0, s1                          # initiate_validator_exit(state, voluntary_exit.validator_index)
    addi    a1, s2, (SignedVoluntaryExit_message + VoluntaryExit_validator_index)
    mv      a2, s3
    mv      a3, s4
    mv      a4, s5
    call    lantern_initiate_validator_exit
    j       7f
8:  li      a0, LANTERN_OK
7:  LEAVE 128
5:  li      a0, LANTERN_INVALID_OVERFLOW
6:  sd      a0, 0(s5)
    li      a0, LANTERN_OK
    LEAVE 128
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 128
SPEC_END process_voluntary_exit

/*
 * Verify a BLS signature over a signing root. a0 public key, a1 signature,
 * a2 an 8-aligned 56-byte buffer whose last 32 bytes hold the root (its first 24 become a
 * ByteList header), a3 scratch. Returns a0 status, a1 valid. Locals: sp+0 valid.
 */
LOCAL_FUNCTION lantern_verify_root_signature
    FRAME 16
    li      t0, 56
    sd      t0, 0(a2)
    li      t0, 24
    sd      t0, 8(a2)
    li      t0, 32
    sd      t0, 16(a2)
    mv      t0, a1
    mv      a1, a2
    mv      a2, t0
    mv      a4, sp
    CALL_GLOBAL crypto_bls_verify           # bls.Verify(public_key, signing_root, signature)
    ld      a1, 0(sp)
    UNFRAME 16
END_FUNCTION lantern_verify_root_signature

.if FORK >= FORK_CAPELLA
/*
 * s1 state, s2 signed change, s3 config, s4 scratch, s5 result, s6 validator.
 * Locals: L digest (32), L+56 ByteList header (24), L+80 signing root (32),
 * L+112 domain type, L+128 domain (32).
 */
SPEC_FUNCTION process_bls_to_execution_change
    ENTER 176
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    NEED_SCRATCH s4, s1, 0, 9f
    ld      t0, (SignedBLSToExecutionChange_message + BLSToExecutionChange_validator_index)(s2)
    PART    s6, t1, s1, BeaconState_validators
    li      a0, LANTERN_INVALID_BLS_CHANGE  # assert address_change.validator_index < len(state.validators)
    bgeu    t0, t1, 6f
    slli    t0, t0, 7
    add     s6, s6, t0
    lbu     t0, Validator_withdrawal_credentials(s6)   # assert prefix == BLS_WITHDRAWAL_PREFIX
    li      t1, BLS_WITHDRAWAL_PREFIX
    bne     t0, t1, 6f
    addi    a0, s2, (SignedBLSToExecutionChange_message + BLSToExecutionChange_from_bls_pubkey)
    ADDRESS a1, .Lsha256_length_48
    addi    a2, sp, L
    call    lantern_sha256_short                    # assert withdrawal_credentials[1:] == sha256(from_bls_pubkey)[1:]
    li      t0, BLS_WITHDRAWAL_PREFIX       # the digest with its first byte set to the prefix just checked
    sb      t0, L(sp)
    addi    t0, s6, Validator_withdrawal_credentials
    addi    t1, sp, L
    li      a0, LANTERN_INVALID_BLS_CHANGE
    NE32    t0, t1, 6f
    li      t0, DOMAIN_BLS_TO_EXECUTION_CHANGE  # compute_domain(DOMAIN_BLS_TO_EXECUTION_CHANGE, GENESIS_FORK_VERSION, gvr)
    sw      t0, (L + 112)(sp)
    addi    a0, sp, (L + 112)
    addi    a1, s3, CONFIG_GENESIS_FORK_VERSION
    ADDQ    a2, s1, BeaconState_genesis_validators_root
    mv      a3, s4
    addi    a4, sp, (L + 128)
    call    lantern_compute_domain
    bnez    a0, 7f
    ADDRESS a0, lantern_type_BLSToExecutionChange
    addi    a1, s2, SignedBLSToExecutionChange_message
    addi    a2, sp, (L + 128)
    mv      a3, s4
    addi    a4, sp, (L + 80)
    call    lantern_compute_signing_root
    bnez    a0, 7f
    addi    a0, s2, (SignedBLSToExecutionChange_message + BLSToExecutionChange_from_bls_pubkey)
    addi    a1, s2, SignedBLSToExecutionChange_signature
    addi    a2, sp, (L + 56)
    mv      a3, s4
    call    lantern_verify_root_signature
    bnez    a0, 7f
    li      a0, LANTERN_INVALID_BLS_CHANGE
    beqz    a1, 6f
    addi    t0, s6, Validator_withdrawal_credentials   # 0x01, 11 zero bytes, to_execution_address
    li      t1, ETH1_ADDRESS_WITHDRAWAL_PREFIX
    sd      t1, 0(t0)
    sw      zero, 8(t0)
    addi    t1, s2, (SignedBLSToExecutionChange_message + BLSToExecutionChange_to_execution_address)
    .irp k, 0, 4, 8, 12, 16
    lw      t2, \k(t1)
    sw      t2, (12 + \k)(t0)
    .endr
    sd      zero, 0(s5)
    li      a0, LANTERN_OK
7:  LEAVE 176
6:  sd      a0, 0(s5)
    li      a0, LANTERN_OK
    LEAVE 176
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 176
SPEC_END process_bls_to_execution_change
.endif

/* ---------------------------------------------------------------- Execution layer requests */

.if FORK >= FORK_ELECTRA
/* s1 state, s2 request, s3 result. Locals: L the PendingDeposit. */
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
    .option push
    .option norvc
    .set DR_PART, ((BeaconState_pending_deposits + 2048) & 4095) - 2048
    lui     t3, ((BeaconState_pending_deposits + 2048) >> 12)
    add     t3, a0, t3
    ld      a5, DR_PART(t3)
    ld      t1, DR_PART+8(t3)
    ld      a6, DR_PART+16(t3)
    srli    t0, t1, DR_SHIFT
    bnez    t0, 9f
    li      a7, PendingDeposit__mem
    mul     t0, t1, a7
    add     a5, a5, t0
    sub     a6, a6, a5
    bgeu    a6, a7, 1f
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
1:  addi    t1, t1, 1
    sd      t1, DR_PART+8(t3)
    add     a5, a0, a5
    addi    t0, a1, 0
    li      a7, PendingDeposit_slot / 8
2:  ld      t2, 0(t0)
    sd      t2, 0(a5)
    addi    a5, a5, 8
    addi    t0, t0, 8
    addi    a7, a7, -1
    bnez    a7, 2b
    ld      t2, BeaconState_slot(a0)
    sd      t2, 0(a5)
.if FORK == FORK_ELECTRA
    ld      t2, DR_PART-48(t3)
    addi    t2, t2, 1
    bnez    t2, 3f
    ld      t2, 0(t0)
    sd      t2, DR_PART-48(t3)
.endif
3:  sd      zero, 0(a4)
    li      a0, LANTERN_OK
    ret
    .option pop
SPEC_END process_deposit_request
.endif

.if FORK >= FORK_ELECTRA
.if (DepositRequest_pubkey != PendingDeposit_pubkey) || (DepositRequest_withdrawal_credentials != PendingDeposit_withdrawal_credentials) || (DepositRequest_amount != PendingDeposit_amount) || (DepositRequest_signature != PendingDeposit_signature) || (PendingDeposit_slot != DepositRequest_signature + 96) || (PendingDeposit__mem > 192)
.error "process_deposit_request copies a DepositRequest's first fields into a PendingDeposit"
.endif
.endif

/* Branch to label when the 20 bytes at addr differ from credentials[12:] of validator. Uses a6, a7. */
.macro DIFF_ADDRESS addr, validator, label
    lw      a6, 0(\addr)
    lw      a7, (Validator_withdrawal_credentials + 12)(\validator)
    bne     a6, a7, \label
    lw      a6, 4(\addr)
    lw      a7, (Validator_withdrawal_credentials + 16)(\validator)
    bne     a6, a7, \label
    lw      a6, 8(\addr)
    lw      a7, (Validator_withdrawal_credentials + 20)(\validator)
    bne     a6, a7, \label
    lw      a6, 12(\addr)
    lw      a7, (Validator_withdrawal_credentials + 24)(\validator)
    bne     a6, a7, \label
    lw      a6, 16(\addr)
    lw      a7, (Validator_withdrawal_credentials + 28)(\validator)
    bne     a6, a7, \label
.endm

.if FORK >= FORK_ELECTRA
/*
 * s1 state, s2 request, s3 config, s4 scratch, s5 result, s6 validator, s7 index,
 * s8 amount, s9 pending balance. Locals: L epoch, L+8 predicate, L+16 index, L+24 pending,
 * L+32 to_withdraw, L+40 exit queue epoch.
 */
SPEC_FUNCTION process_withdrawal_request
    ENTER 160
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    NEED_SCRATCH s4, s1, 1, 9f
    LDQ     t0, s1, BeaconState_pending_partial_withdrawals   # room for one pending partial withdrawal
    LDQ     t1, s1, BeaconState_pending_partial_withdrawals + 8
    LDQ     t2, s1, BeaconState_pending_consolidations
    sub     t2, t2, t0
    addi    t1, t1, 1
    li      t3, PendingPartialWithdrawal__mem
    mul     t1, t1, t3
    bgtu    t1, t2, 9f
    sd      zero, 0(s5)
    ld      s8, WithdrawalRequest_amount(s2)
    LDQ     t0, s1, BeaconState_pending_partial_withdrawals + 8
    li      t1, PENDING_PARTIAL_WITHDRAWALS_LIMIT
    bne     t0, t1, 1f                      # queue full, and not a full exit
    li      t1, FULL_EXIT_REQUEST_AMOUNT
    bne     s8, t1, 8f
1:  mv      a0, s1
    addi    a1, s2, WithdrawalRequest_validator_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 80)
    li      t0, -1
    beq     a0, t0, 8f
    mv      s7, a0
    sd      s7, (L + 16)(sp)
    PART    s6, t0, s1, BeaconState_validators
    slli    t0, s7, 7
    add     s6, s6, t0
    mv      a0, s6
    addi    a1, sp, (L + 8)
    call    lantern_has_execution_withdrawal_credential
    ld      t0, (L + 8)(sp)
    beqz    t0, 8f
    addi    t0, s2, WithdrawalRequest_source_address
    DIFF_ADDRESS t0, s6, 8f
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    mv      a0, s6
    addi    a1, sp, L
    addi    a2, sp, (L + 8)
    call    lantern_is_active_validator
    ld      t0, (L + 8)(sp)
    beqz    t0, 8f
    ld      t0, Validator_exit_epoch(s6)
    li      t1, -1
    bne     t0, t1, 8f
    ld      t0, Validator_activation_epoch(s6)
    ld      t1, CONFIG_SHARD_COMMITTEE_PERIOD(s3)
    add     t1, t0, t1
    bltu    t1, t0, 5f
    ld      t0, L(sp)
    bltu    t0, t1, 8f
    mv      a0, s1
    addi    a1, sp, (L + 16)
    addi    a2, sp, (L + 24)
    call    lantern_get_pending_balance_to_withdraw
    CHECK_STATUS s5, 7f, 8f
    ld      s9, (L + 24)(sp)
    bnez    s8, 2f
    bnez    s9, 8f                          # a full exit, when nothing is pending
    mv      a0, s1
    addi    a1, sp, (L + 16)
    mv      a2, s3
    mv      a3, s4
    mv      a4, s5
    call    lantern_initiate_validator_exit
    j       7f
2:  mv      a0, s6
    addi    a1, sp, (L + 8)
    call    lantern_has_compounding_withdrawal_credential
    ld      t0, (L + 8)(sp)
    beqz    t0, 8f
    ld      t0, Validator_effective_balance(s6)
    li      t1, MIN_ACTIVATION_BALANCE
    bltu    t0, t1, 8f                      # has_sufficient_effective_balance
    PART    t2, t3, s1, BeaconState_balances
    slli    t3, s7, 3
    add     t2, t2, t3
    ld      t2, 0(t2)
    add     t3, t1, s9                      # has_excess_balance: balance > MIN_ACTIVATION_BALANCE + pending
    bltu    t3, t1, 5f
    bleu    t2, t3, 8f
    sub     t2, t2, t3                      # to_withdraw = min(balance - MIN_ACTIVATION_BALANCE - pending, amount)
    bltu    t2, s8, 3f
    mv      t2, s8
3:  sd      t2, (L + 32)(sp)
    mv      a0, s1
    addi    a1, sp, (L + 32)
    mv      a2, s3
    mv      a3, s4
    addi    a4, sp, (L + 40)
    mv      a5, s5
    call    lantern_compute_exit_epoch_and_update_churn
    bnez    a0, 7f
    ld      t0, 0(s5)
    bnez    t0, 8f
    ld      t0, (L + 40)(sp)                # withdrawable_epoch = exit_queue_epoch + MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    ld      t1, CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY(s3)
    add     t1, t0, t1
    bltu    t1, t0, 5f
    PART    t2, t3, s1, BeaconState_pending_partial_withdrawals
    li      t4, PendingPartialWithdrawal__mem
    mul     t4, t3, t4
    add     t2, t2, t4
    sd      s7, PendingPartialWithdrawal_validator_index(t2)
    ld      t4, (L + 32)(sp)
    sd      t4, PendingPartialWithdrawal_amount(t2)
    sd      t1, PendingPartialWithdrawal_withdrawable_epoch(t2)
    addi    t3, t3, 1
    STQ     t3, s1, BeaconState_pending_partial_withdrawals + 8
8:  li      a0, LANTERN_OK
7:  LEAVE 160
5:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(s5)
    li      a0, LANTERN_OK
    LEAVE 160
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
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
    .option push
    .option norvc
    .irp k,0,4,8,12,16,20,24,28,32,36,40,44
    lwu     t1, (20+\k)(a1)
    lwu     t2, (68+\k)(a1)
    bne     t1, t2, 8f
    .endr
    .set VS_HIGH, ((BeaconState_validators+2048) >> 12)
    lui     a3, VS_HIGH
    addi    a3, a3, (BeaconState_validators - (VS_HIGH << 12))
    add     a3, a0, a3
    ld      a4, 0(a3)
    add     a4, a0, a4
    ld      a5, 8(a3)
    li      a6, 0
1:  bgeu    a6, a5, 8f
    .irp k,0,4,8,12,16,20,24,28,32,36,40,44
    lwu     t1, (20+\k)(a1)
    lwu     t2, \k(a4)
    bne     t1, t2, 2f
    .endr
    ld      t1, Validator_withdrawal_credentials(a4)
    slli    t1, t1, 56
    srli    t1, t1, 56
    li      t2, 1
    bne     t1, t2, 8f
    .irp k,0,4,8,12,16
    lwu     t1, \k(a1)
    lwu     t2, (60+\k)(a4)
    bne     t1, t2, 8f
    .endr
    ld      t1, BeaconState_slot(a0)
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH
    ld      t2, Validator_activation_epoch(a4)
    bltu    t1, t2, 8f
    ld      t1, Validator_exit_epoch(a4)
    li      t2, -1
    bne     t1, t2, 8f
    li      t1, 1
    sd      t1, 0(a2)
    RETURN_OK
2:  addi    a4, a4, 128
    addi    a6, a6, 1
    bgeu    zero, zero, 1b
8:  li      t1, 0
    sd      t1, 0(a2)
    RETURN_OK
    .option pop
SPEC_END is_valid_switch_to_compounding_request
.endif

.if FORK >= FORK_ELECTRA
/* Check both deposit limits before the first write, then construct the
 * PendingDeposit in its final slot. The signature is c0 followed by zeros. */
.if (Validator__mem != 128) || (Validator_pubkey != 0) || (PendingDeposit_pubkey != 0) || (PendingDeposit_amount != 80) || (PendingDeposit_signature != 88) || (PendingDeposit_slot != 184) || (PendingDeposit__mem != 192) || (GENESIS_SLOT != 0)
.error "excess deposit layout"
.endif
.macro QE_FINISH
    add     a5, a0, a5
    .irp k, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72
    ld      t2, \k(t0)
    sd      t2, \k(a5)
    .endr
    sd      a3, PendingDeposit_amount(a5)
    li      t2, 0xc0
    sd      t2, PendingDeposit_signature(a5)
    .irp k, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184
    sd      zero, \k(a5)
    .endr
    li      a0, LANTERN_OK
    ret
    .option pop
.endm
SPEC_LEAF queue_excess_active_balance
    .option push
    .option norvc
    .set QE_BAL, ((BeaconState_balances + 2048) & 4095) - 2048
    ld      a1, 0(a1)
    lui     t4, ((BeaconState_balances + 2048) >> 12)
    add     t4, a0, t4
    ld      a2, QE_BAL(t4)
    add     a2, a0, a2
    slli    t0, a1, 3
    add     a2, a2, t0
    ld      a3, 0(a2)
    li      a4, MIN_ACTIVATION_BALANCE
    bltu    a4, a3, 3f
    li      a0, LANTERN_OK
    ret
3:  lui     t3, ((BeaconState_pending_deposits + 2048) >> 12)
    add     t3, a0, t3
    ld      a5, DR_PART(t3)
    ld      t1, DR_PART+8(t3)
    ld      a6, DR_PART+16(t3)
    srli    t0, t1, DR_SHIFT
    bnez    t0, 9f
    li      a7, PendingDeposit__mem
    mul     t0, t1, a7
    add     a5, a5, t0
    sub     a6, a6, a5
    bgeu    a6, a7, 1f
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
1:  addi    t1, t1, 1
    sd      t1, DR_PART+8(t3)
    sd      a4, 0(a2)
    sub     a3, a3, a4
    ld      t0, QE_BAL-16(t4)
    add     t0, a0, t0
    slli    t2, a1, 7
    add     t0, t0, t2
    QE_FINISH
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
    .option push
    .option norvc
    .set QE_BAL, ((BeaconState_balances + 2048) & 4095) - 2048
    ld      a1, 0(a1)
    lui     t4, ((BeaconState_balances + 2048) >> 12)
    add     t4, a0, t4
    ld      a2, QE_BAL(t4)
    add     a2, a0, a2
    slli    t0, a1, 3
    add     a2, a2, t0
    ld      a3, 0(a2)
    li      a4, MIN_ACTIVATION_BALANCE
    lui     t3, ((BeaconState_pending_deposits + 2048) >> 12)
    add     t3, a0, t3
    ld      a5, DR_PART(t3)
    ld      t1, DR_PART+8(t3)
    ld      a6, DR_PART+16(t3)
    srli    t0, t1, DR_SHIFT
    bnez    t0, 9f
    li      a7, PendingDeposit__mem
    mul     t0, t1, a7
    add     a5, a5, t0
    sub     a6, a6, a5
    bgeu    a6, a7, 1f
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
1:  ld      t0, QE_BAL-16(t4)
    add     t0, a0, t0
    slli    t2, a1, 7
    add     t0, t0, t2
    li      t2, COMPOUNDING_WITHDRAWAL_PREFIX
    sb      t2, Validator_withdrawal_credentials(t0)
    bltu    a4, a3, 3f
    li      a0, LANTERN_OK
    ret
3:  addi    t1, t1, 1
    sd      t1, DR_PART+8(t3)
    sd      a4, 0(a2)
    sub     a3, a3, a4
    QE_FINISH
SPEC_END switch_to_compounding_validator
.endif

.if FORK >= FORK_ELECTRA
/*
 * s1 state, s2 balance, s3 config, s4 scratch, s5 out, s6 earliest, s7 churn,
 * s8 to consume, s9 result. Locals: L current epoch, L+8 activation exit epoch, L+16 churn.
 */
SPEC_FUNCTION compute_consolidation_epoch_and_update_churn
    ENTER 32
    mv      s1, a0
    ld      s2, 0(a1)
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s9, a5
    NEED_SCRATCH s4, s1, 1, 9f
    sd      zero, 0(s9)
    mv      a0, s1
    addi    a1, sp, L
    call    lantern_get_current_epoch
    addi    a0, sp, L
    addi    a1, sp, (L + 8)
    call    lantern_compute_activation_exit_epoch
    LDQ     t0, s1, BeaconState_earliest_consolidation_epoch
    ld      t1, (L + 8)(sp)
    mv      s6, t0
    bgtu    t0, t1, 1f
    mv      s6, t1
1:  mv      a0, s1
    mv      a1, s3
    mv      a2, s4
    addi    a3, sp, (L + 16)
    call    lantern_get_consolidation_churn_limit
    bnez    a0, 7f
    ld      s7, (L + 16)(sp)
    LDQ     t0, s1, BeaconState_earliest_consolidation_epoch
    LDQ     s8, s1, BeaconState_consolidation_balance_to_consume
    bgeu    t0, s6, 2f
    mv      s8, s7
2:  bleu    s2, s8, 3f
    beqz    s7, 6f                          # the spec divides by the churn
    sub     t0, s2, s8
    addi    t0, t0, -1
    divu    t0, t0, s7
    addi    t0, t0, 1
    add     t1, s6, t0
    bltu    t1, s6, 6f
    mv      s6, t1
    mul     t1, t0, s7
    mulhu   t2, t0, s7
    bnez    t2, 6f
    add     t2, s8, t1
    bltu    t2, s8, 6f
    mv      s8, t2
3:  sub     s8, s8, s2
    STQ     s8, s1, BeaconState_consolidation_balance_to_consume
    STQ     s6, s1, BeaconState_earliest_consolidation_epoch
    sd      s6, 0(s5)
    li      a0, LANTERN_OK
7:  LEAVE 32
6:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(s9)
    li      a0, LANTERN_OK
    LEAVE 32
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 32
SPEC_END compute_consolidation_epoch_and_update_churn
.endif

.if FORK >= FORK_ELECTRA
/*
 * s1 state, s2 request, s3 config, s4 scratch, s5 result, s6 source, s7 target,
 * s8 source index, s9 target index. Locals: L predicate, L+8 epoch, L+16 churn, L+24 pending,
 * L+32 index, L+40 exit epoch.
 */
SPEC_FUNCTION process_consolidation_request
    ENTER 128
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    NEED_SCRATCH s4, s1, 1, 9f
    LDQ     t0, s1, BeaconState_pending_deposits        # room: one pending deposit or one pending consolidation
    LDQ     t1, s1, BeaconState_pending_deposits + 8
    LDQ     t2, s1, BeaconState_pending_partial_withdrawals
    sub     t2, t2, t0
    addi    t1, t1, 1
    li      t3, PendingDeposit__mem
    mul     t1, t1, t3
    bgtu    t1, t2, 9f
    LDQ     t0, s1, BeaconState_pending_consolidations
    LDQ     t1, s1, BeaconState_pending_consolidations + 8
    ld      t2, 0(s1)
    sub     t2, t2, t0
    addi    t1, t1, 1
    slli    t1, t1, 4
    bgtu    t1, t2, 9f
    sd      zero, 0(s5)
    mv      a0, s1
    mv      a1, s2
    addi    a2, sp, L
    call    lantern_is_valid_switch_to_compounding_request
    ld      t0, L(sp)
    beqz    t0, 1f
    mv      a0, s1                          # switch_to_compounding_validator(state, source_index)
    addi    a1, s2, ConsolidationRequest_source_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 48)
    sd      a0, (L + 32)(sp)
    mv      a0, s1
    addi    a1, sp, (L + 32)
    call    lantern_switch_to_compounding_validator
    j       7f
1:  addi    t0, s2, ConsolidationRequest_source_pubkey  # source_pubkey == target_pubkey: return
    addi    t1, s2, ConsolidationRequest_target_pubkey
    NE48W   t0, t1, 2f
    j       8f
2:  LDQ     t0, s1, BeaconState_pending_consolidations + 8
    li      t1, PENDING_CONSOLIDATIONS_LIMIT
    beq     t0, t1, 8f
    mv      a0, s1                          # get_consolidation_churn_limit(state) <= MIN_ACTIVATION_BALANCE: return
    mv      a1, s3
    mv      a2, s4
    addi    a3, sp, (L + 16)
    call    lantern_get_consolidation_churn_limit
    bnez    a0, 7f
    ld      t0, (L + 16)(sp)
    li      t1, MIN_ACTIVATION_BALANCE
    bleu    t0, t1, 8f
    mv      a0, s1
    addi    a1, s2, ConsolidationRequest_source_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 48)
    li      t0, -1
    beq     a0, t0, 8f
    mv      s8, a0
    mv      a0, s1
    addi    a1, s2, ConsolidationRequest_target_pubkey
    FIND_PUBKEY_INDEX lantern_find_pubkey, BeaconState_validators, Validator__mem, (L + 48)
    li      t0, -1
    beq     a0, t0, 8f
    mv      s9, a0
    PART    s6, t0, s1, BeaconState_validators
    slli    t0, s9, 7
    add     s7, s6, t0
    slli    t0, s8, 7
    add     s6, s6, t0
    mv      a0, s6
    addi    a1, sp, L
    call    lantern_has_execution_withdrawal_credential
    ld      t0, L(sp)
    beqz    t0, 8f
    addi    t0, s2, ConsolidationRequest_source_address
    DIFF_ADDRESS t0, s6, 8f
    mv      a0, s7
    addi    a1, sp, L
    call    lantern_has_compounding_withdrawal_credential
    ld      t0, L(sp)
    beqz    t0, 8f
    mv      a0, s1
    addi    a1, sp, (L + 8)
    call    lantern_get_current_epoch
    mv      a0, s6
    addi    a1, sp, (L + 8)
    addi    a2, sp, L
    call    lantern_is_active_validator
    ld      t0, L(sp)
    beqz    t0, 8f
    mv      a0, s7
    addi    a1, sp, (L + 8)
    addi    a2, sp, L
    call    lantern_is_active_validator
    ld      t0, L(sp)
    beqz    t0, 8f
    li      t1, -1
    ld      t0, Validator_exit_epoch(s6)
    bne     t0, t1, 8f
    ld      t0, Validator_exit_epoch(s7)
    bne     t0, t1, 8f
    ld      t0, Validator_activation_epoch(s6)
    ld      t1, CONFIG_SHARD_COMMITTEE_PERIOD(s3)
    add     t1, t0, t1
    bltu    t1, t0, 5f
    ld      t0, (L + 8)(sp)
    bltu    t0, t1, 8f
    sd      s8, (L + 32)(sp)
    mv      a0, s1
    addi    a1, sp, (L + 32)
    addi    a2, sp, (L + 24)
    call    lantern_get_pending_balance_to_withdraw
    CHECK_STATUS s5, 7f, 8f
    ld      t0, (L + 24)(sp)
    bnez    t0, 8f
    mv      a0, s1                          # source.exit_epoch = compute_consolidation_epoch_and_update_churn(...)
    addi    a1, s6, Validator_effective_balance
    mv      a2, s3
    mv      a3, s4
    addi    a4, sp, (L + 40)
    mv      a5, s5
    call    lantern_compute_consolidation_epoch_and_update_churn
    bnez    a0, 7f
    ld      t0, 0(s5)
    bnez    t0, 8f
    ld      t0, (L + 40)(sp)
    sd      t0, Validator_exit_epoch(s6)
    ld      t1, CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY(s3)
    add     t1, t0, t1
    bltu    t1, t0, 5f
    sd      t1, Validator_withdrawable_epoch(s6)
    PART    t0, t1, s1, BeaconState_pending_consolidations
    slli    t2, t1, 4
    add     t0, t0, t2
    sd      s8, PendingConsolidation_source_index(t0)
    sd      s9, PendingConsolidation_target_index(t0)
    addi    t1, t1, 1
    STQ     t1, s1, BeaconState_pending_consolidations + 8
8:  li      a0, LANTERN_OK
7:  LEAVE 128
5:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(s5)
    li      a0, LANTERN_OK
    LEAVE 128
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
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
 * (execution_requests, out): s1 the requests, s2 out, s3 the write position, s4 the type,
 * s5 the entries, s6 their count, s7 the SSZ bytes of one, s8 the bytes of its value, s9 the bytes
 * of the value that are SSZ bytes.
 */
SPEC_FUNCTION get_execution_requests_list
    ENTER 0
    mv      s1, a0
    mv      s2, a1
    addi    s3, s2, 24
    li      s4, 0
1:  li      t0, REQUEST_KINDS               # each kind, in type order
    bgeu    s4, t0, 9f
    beqz    s4, 10f
    li      t0, 2
    bltu    s4, t0, 11f
    beq     s4, t0, 12f
.if FORK >= FORK_GLOAS
    li      t0, 3
    beq     s4, t0, 13f
    PART    s5, s6, s1, ExecutionRequests_builder_exits
    li      s7, BUILDER_EXIT_REQUEST_SSZ
    li      s8, BuilderExitRequest__mem
    li      s9, BUILDER_EXIT_REQUEST_SSZ
    j       4f
13: PART    s5, s6, s1, ExecutionRequests_builder_deposits
    li      s7, BUILDER_DEPOSIT_REQUEST_SSZ
    li      s8, BuilderDepositRequest__mem
    li      s9, BUILDER_DEPOSIT_REQUEST_SSZ
    j       4f
.endif
10: PART    s5, s6, s1, ExecutionRequests_deposits
    li      s7, DEPOSIT_REQUEST_SSZ
    li      s8, DepositRequest__mem
    li      s9, DEPOSIT_REQUEST_SSZ
    j       4f
11: PART    s5, s6, s1, ExecutionRequests_withdrawals
    li      s7, WITHDRAWAL_REQUEST_SSZ
    li      s8, WithdrawalRequest__mem
    li      s9, 20 + 48
    j       4f
12: PART    s5, s6, s1, ExecutionRequests_consolidations
    li      s7, CONSOLIDATION_REQUEST_SSZ
    li      s8, ConsolidationRequest__mem
    li      s9, CONSOLIDATION_REQUEST_SSZ
4:  beqz    s6, 8f                          # an empty list: no element
    mul     t0, s7, s6                      # the element: its length, the type, the requests
    addi    t0, t0, 1
    ld      t1, 0(s2)                       # room: 8 + the element
    add     t1, s2, t1
    sub     t1, t1, s3
    addi    t2, t0, 8
    bltu    t1, t2, 7f
    li      t2, 8                           # the length, a byte at a time
5:  sb      t0, 0(s3)
    srli    t0, t0, 8
    addi    s3, s3, 1
    addi    t2, t2, -1
    bnez    t2, 5b
    sb      s4, 0(s3)
    addi    s3, s3, 1
6:  mv      a0, s3                          # each request's SSZ bytes
    mv      a1, s5
    mv      a2, s9
    call    lantern_copy
    li      t0, 1                           # a withdrawal request: its amount after a pad of its value
    bne     s4, t0, 14f
    ld      t0, WithdrawalRequest_amount(s5)
    add     t1, s3, s9
    li      t2, 8
15: sb      t0, 0(t1)
    srli    t0, t0, 8
    addi    t1, t1, 1
    addi    t2, t2, -1
    bnez    t2, 15b
14: add     s3, s3, s7
    add     s5, s5, s8
    addi    s6, s6, -1
    bnez    s6, 6b
8:  addi    s4, s4, 1
    j       1b
9:  addi    t0, s2, 24
    sub     t0, s3, t0
    li      t1, 24
    sd      t1, 8(s2)
    sd      t0, 16(s2)
    li      a0, LANTERN_OK
    LEAVE 0
7:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 0
SPEC_END get_execution_requests_list
.endif
