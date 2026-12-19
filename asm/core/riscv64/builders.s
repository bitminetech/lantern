/*
 * Builders, gloas, RISC-V. Requirements: docs/reference/block-processing.md and
 * docs/reference/epoch-processing.md.
 */

.if (BuilderDepositRequest_pubkey != DepositData_pubkey) || (BuilderDepositRequest_withdrawal_credentials != DepositData_withdrawal_credentials) || (BuilderDepositRequest_amount != DepositData_amount) || (BuilderDepositRequest_signature != DepositData_signature)
.error "BuilderDepositRequest does not have the DepositData layout"
.endif
.if (BUILDER_INDEX_FLAG != (1 << 40)) || (BUILDER_WITHDRAWAL_PREFIX != 0xb0)
.error "the builder code tests bit 40 and the prefix 0xb0"
.endif
.if (Builder_pubkey & 7) || (BuilderDepositRequest__mem & 7) || ((BuilderExitRequest_pubkey | BuilderExitRequest__mem) & 3)
.error "lantern_builder_find reads pubkeys as words"
.endif

/* The builder lists, as PartSpecs: PartRef, next PartRef, stride. */
    RODATA
    .p2align 3
part_builders:
    .quad BeaconState_builders, BeaconState_builder_pending_withdrawals, Builder__mem
part_builder_pending_withdrawals:
    .quad BeaconState_builder_pending_withdrawals, BeaconState_latest_execution_payload_bid, BuilderPendingWithdrawal__mem
    .text

/* ---------------------------------------------------------------- Predicates and conversions */

SPEC_LEAF is_builder_index
    ld      t0, 0(a0)
    srli    t0, t0, 40                      # validator_index & BUILDER_INDEX_FLAG != 0
    andi    t0, t0, 1
    sd      t0, 0(a1)
    RETURN_OK
SPEC_END is_builder_index

SPEC_LEAF convert_builder_index_to_validator_index
    ld      t0, 0(a0)
    li      t1, BUILDER_INDEX_FLAG
    or      t0, t0, t1
    sd      t0, 0(a1)
    RETURN_OK
SPEC_END convert_builder_index_to_validator_index

SPEC_LEAF convert_validator_index_to_builder_index
    ld      t0, 0(a0)
    li      t1, BUILDER_INDEX_FLAG
    not     t1, t1
    and     t0, t0, t1
    sd      t0, 0(a1)
    RETURN_OK
SPEC_END convert_validator_index_to_builder_index

SPEC_LEAF is_builder_withdrawal_credential
    lbu     t0, 0(a0)                       # withdrawal_credentials[:1] == BUILDER_WITHDRAWAL_PREFIX
    addi    t0, t0, -BUILDER_WITHDRAWAL_PREFIX
    seqz    t0, t0
    sd      t0, 0(a1)
    RETURN_OK
SPEC_END is_builder_withdrawal_credential

/* t0 = the Builder of state a0 at index a1 (a value); to fail when a1 is not below the builder count. Uses t0, t1, a7. */
.macro BUILDER_AT fail
    PART    t0, t1, a0, BeaconState_builders
    bgeu    a1, t1, \fail
    li      t1, Builder__mem
    mul     t1, a1, t1
    add     t0, t0, t1
.endm

SPEC_LEAF is_active_builder
    ld      a1, 0(a1)
    BUILDER_AT 9f
    sd      zero, 0(a2)
    ld      t1, (Builder_deposit_epoch)(t0) # builder.deposit_epoch < state.finalized_checkpoint.epoch
    LDQ     t2, a0, BeaconState_finalized_checkpoint + Checkpoint_epoch
    bgeu    t1, t2, 1f
    ld      t1, (Builder_withdrawable_epoch)(t0)    # and builder.withdrawable_epoch == FAR_FUTURE_EPOCH
    addi    t1, t1, 1
    seqz    t1, t1
    sd      t1, 0(a2)
1:  RETURN_OK
9:  li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    ret
SPEC_END is_active_builder

/* ---------------------------------------------------------------- Balances */

SPEC_LEAF get_pending_balance_to_withdraw_for_builder
    ld      a1, 0(a1)
    li      a3, 0                           # balance
    PART    a4, a5, a0, BeaconState_builder_pending_withdrawals
1:  beqz    a5, 2f                          # for withdrawal in state.builder_pending_withdrawals
    ld      t0, (BuilderPendingWithdrawal_builder_index)(a4)
    bne     t0, a1, 11f
    ld      t0, (BuilderPendingWithdrawal_amount)(a4)
    add     t1, a3, t0
    bltu    t1, a3, 9f
    mv      a3, t1
11: addi    a4, a4, BuilderPendingWithdrawal__mem
    addi    a5, a5, -1
    j       1b
2:  ADDQ    a4, a0, BeaconState_builder_pending_payments
    li      a5, (2 * SLOTS_PER_EPOCH)       # for payment in state.builder_pending_payments
3:  ld      t0, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_builder_index)(a4)
    bne     t0, a1, 31f
    ld      t0, (BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_amount)(a4)
    add     t1, a3, t0
    bltu    t1, a3, 9f
    mv      a3, t1
31: addi    a4, a4, BuilderPendingPayment__mem
    addi    a5, a5, -1
    bnez    a5, 3b
    sd      a3, 0(a2)
    RETURN_OK
9:  li      a0, LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_pending_balance_to_withdraw_for_builder

/* s1 state, s2 builder index pointer, s3 bid amount pointer, s4 out. Locals: L pending withdrawals amount. */
SPEC_FUNCTION can_builder_cover_bid
    ENTER 16
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    sd      zero, 0(s4)
    mv      a0, s1
    ld      a1, 0(s2)
    BUILDER_AT 6f
    mv      a0, s1                          # pending_withdrawals_amount
    mv      a1, s2
    addi    a2, sp, L
    call    lantern_get_pending_balance_to_withdraw_for_builder
    bnez    a0, 7f
    mv      a0, s1
    ld      a1, 0(s2)
    BUILDER_AT 6f
    ld      t1, (Builder_balance)(t0)       # builder_balance
    ld      t2, L(sp)
    li      t3, MIN_DEPOSIT_AMOUNT
    add     t3, t2, t3                      # min_balance = MIN_DEPOSIT_AMOUNT + pending_withdrawals_amount
    bltu    t3, t2, 5f
    bltu    t1, t3, 8f                      # builder_balance < min_balance: False
    sub     t1, t1, t3
    ld      t4, 0(s3)
    sltu    t1, t1, t4
    xori    t1, t1, 1                       # builder_balance - min_balance >= bid_amount
    sd      t1, 0(s4)
8:  li      a0, LANTERN_OK
7:  LEAVE 16
5:  li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE 16
6:  li      a0, LANTERN_INVALID_VALIDATOR_INDEX
    LEAVE 16
SPEC_END can_builder_cover_bid

/* s1 out. Locals: L total active balance. */
SPEC_FUNCTION get_builder_payment_quorum_threshold
    ENTER 16
    mv      s1, a2
    addi    a2, sp, L
    call    lantern_get_total_active_balance
    bnez    a0, 7f
    ld      t0, L(sp)
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH    # per_slot_balance = get_total_active_balance(state) // SLOTS_PER_EPOCH
    li      t1, BUILDER_PAYMENT_THRESHOLD_NUMERATOR
    mulhu   t2, t0, t1
    bnez    t2, 6f
    mul     t0, t0, t1                      # quorum = per_slot_balance * BUILDER_PAYMENT_THRESHOLD_NUMERATOR
    li      t1, BUILDER_PAYMENT_THRESHOLD_DENOMINATOR
    divu    t0, t0, t1
    sd      t0, 0(s1)
    li      a0, LANTERN_OK
7:  LEAVE 16
6:  li      a0, LANTERN_INVALID_OVERFLOW
    LEAVE 16
SPEC_END get_builder_payment_quorum_threshold

/* ---------------------------------------------------------------- Mutators */

/* (state, builder_index, config, result). */
SPEC_LEAF initiate_builder_exit
    sd      zero, 0(a3)
    mv      a4, a2
    ld      a1, 0(a1)
    BUILDER_AT 9f
    LDQ     t1, a0, BeaconState_slot
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH
    LDQ     t2, a4, CONFIG_MIN_BUILDER_WITHDRAWABILITY_DELAY
    add     t2, t1, t2                      # get_current_epoch(state) + MIN_BUILDER_WITHDRAWABILITY_DELAY
    bltu    t2, t1, 8f
    sd      t2, (Builder_withdrawable_epoch)(t0)
    RETURN_OK
8:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(a3)
    RETURN_OK
9:  li      t0, LANTERN_INVALID_VALIDATOR_INDEX
    sd      t0, 0(a3)
    RETURN_OK
SPEC_END initiate_builder_exit

/* Settle one Gloas payment. The queue ends at the execution payload bid.
 * Test the remaining space before the first write, including for a full queue. */
.if BuilderPendingWithdrawal__mem != 40 || BuilderPendingPayment__mem != 56
.error "unexpected builder payment layout"
.endif
.if BuilderPendingPayment_withdrawal != 8 || BuilderPendingWithdrawal_amount != 24
.error "unexpected withdrawal layout"
.endif
.if BeaconState_latest_execution_payload_bid != (BeaconState_builder_pending_withdrawals + 16)
.error "unexpected pending withdrawals boundary"
.endif
SPEC_LEAF settle_builder_payment
    .option push
    .option norvc
    ld      a2, 0(a1)
    li      a3, (2 * SLOTS_PER_EPOCH)
    bgeu    a2, a3, 6f
    li      a3, 56
    mul     a2, a2, a3
    li      a4, BeaconState_builder_pending_payments
    add     a4, a0, a4
    add     a4, a4, a2
    ld      a5, 32(a4)
    beq     a5, zero, 1f
    li      a1, BeaconState_builder_pending_withdrawals
    add     a1, a0, a1
    ld      a2, 8(a1)
    ld      a3, 0(a1)
    li      a7, 40
    mul     a5, a2, a7
    add     a3, a3, a5
    ld      a6, 16(a1)
    sub     a6, a6, a3
    bltu    a6, a7, 9f
    addi    a2, a2, 1
    sd      a2, 8(a1)
    add     a3, a0, a3
    .irp k, 0, 8, 16, 24, 32
    ld      a5, (8 + \k)(a4)
    sd      a5, \k(a3)
    .endr
1:  .irp k, 0, 8, 16, 24, 32, 40, 48
    sd      zero, \k(a4)
    .endr
    li      a0, LANTERN_OK
    ret
6:  li      a0, LANTERN_INVALID_INDEX
    ret
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
SPEC_END settle_builder_payment

/* ---------------------------------------------------------------- Builder deposit requests */

/* (request, config, scratch, valid). s1 request, s2 config, s3 scratch, s4 out. Locals as is_valid_deposit_signature's. */
SPEC_FUNCTION is_valid_builder_deposit_signature
    ENTER 128
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    li      t0, DOMAIN_BUILDER_DEPOSIT
    sw      t0, L(sp)
    sd      zero, (L + 8)(sp)
    sd      zero, (L + 16)(sp)
    sd      zero, (L + 24)(sp)
    sd      zero, (L + 32)(sp)
    addi    a0, sp, L                       # domain = compute_domain(DOMAIN_BUILDER_DEPOSIT)
    ADDQ    a1, s2, CONFIG_GENESIS_FORK_VERSION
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
    addi    a0, s1, BuilderDepositRequest_pubkey    # bls.Verify(request.pubkey, signing_root, request.signature)
    addi    a1, sp, (L + 72)
    addi    a2, s1, BuilderDepositRequest_signature
    mv      a3, s3
    mv      a4, s4
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 128
SPEC_END is_valid_builder_deposit_signature

/*
 * (pending_deposits, count, pubkey, config, scratch, out). s1 the deposit, s2 deposits left, s3 pubkey,
 * s4 config, s5 scratch, s6 out, s7 scratch size.
 */
SPEC_FUNCTION is_pending_validator
    ENTER 16
    mv      s1, a0
    ld      s2, 0(a1)
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    sd      zero, 0(s6)
    ld      s7, 0(s5)
1:  beqz    s2, 8f                          # for pending_deposit in pending_deposits
    .irp o, 0, 8, 16, 24, 32, 40
    ld      t0, (PendingDeposit_pubkey + \o)(s1)    # pending_deposit.pubkey != pubkey: continue
    LDU64   t1, s3, \o, t2
    bne     t0, t1, 2f
    .endr
    sd      s7, 0(s5)
    mv      a0, s1                          # is_valid_deposit_signature(pubkey, withdrawal_credentials, amount, signature): True
    mv      a1, s4
    mv      a2, s5
    mv      a3, s6
    call    lantern_is_valid_deposit_signature
    bnez    a0, 7f
    ld      t0, 0(s6)
    bnez    t0, 8f
2:  addi    s1, s1, PendingDeposit__mem
    addi    s2, s2, -1
    j       1b
8:  li      a0, LANTERN_OK
7:  sd      s7, 0(s5)
    LEAVE 16
SPEC_END is_pending_validator

/* Public-key rows, aligned query and output index. */
LOCAL_FUNCTION lantern_builder_find
    UNWIND_END_PROLOGUE
    PUBKEY_LOOKUP
END_FUNCTION lantern_builder_find

SPEC_LEAF get_index_for_new_builder
    LDQ     t0, a0, BeaconState_slot
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH    # get_current_epoch(state)
    PART    a2, a3, a0, BeaconState_builders
    li      a4, 0
1:  bgeu    a4, a3, 2f
    ld      t1, (Builder_withdrawable_epoch)(a2)    # builder.withdrawable_epoch <= get_current_epoch(state)
    bltu    t0, t1, 11f
    ld      t1, (Builder_balance)(a2)       # and builder.balance == 0
    beqz    t1, 2f
11: addi    a2, a2, Builder__mem
    addi    a4, a4, 1
    j       1b
2:  sd      a4, 0(a1)                       # else len(state.builders)
    RETURN_OK
SPEC_END get_index_for_new_builder

/* Scan in index order, reusing the first withdrawn zero-balance entry.
 * Append only when the next part leaves enough room. The address starts
 * at an odd byte in Builder, so copy its 20 bytes without overreading. */
.if Builder__mem != 96 || Builder_version != 48 || Builder_execution_address != 49 || Builder_balance != 72
.error "recheck Builder field packing"
.endif
.if BeaconState_builder_pending_withdrawals != BeaconState_builders + 24 + SLOTS_PER_HISTORICAL_ROOT / 8 + 2 * SLOTS_PER_EPOCH * 56
.error "recheck builders capacity"
.endif
SPEC_LEAF add_builder_to_registry
    .option push
    .option norvc
    ld      a6, BeaconState_slot(a0)
    srli    a6, a6, LOG2_SLOTS_PER_EPOCH
    lui     a7, ((BeaconState_builders + 2048) >> 12)
    addi    a7, a7, (((BeaconState_builders + 2048) & 4095) - 2048)
    add     a7, a0, a7
    ld      t0, 0(a7)
    add     t0, a0, t0
    ld      t1, 8(a7)
1:  beqz    t1, 3f
    ld      t2, Builder_withdrawable_epoch(t0)
    bltu    a6, t2, 2f
    ld      t2, Builder_balance(t0)
    beqz    t2, 4f
2:  addi    t0, t0, Builder__mem
    addi    t1, t1, -1
    j       1b
3:  lui     t2, ((BeaconState_builder_pending_withdrawals + 2048) >> 12)
    addi    t2, t2, (((BeaconState_builder_pending_withdrawals + 2048) & 4095) - 2048)
    add     t2, a0, t2
    ld      t2, 0(t2)
    add     t2, a0, t2
    sub     t2, t2, t0
    li      t1, Builder__mem
    bltu    t2, t1, 9f
    ld      t1, 8(a7)
    addi    t1, t1, 1
    sd      t1, 8(a7)
4:
    .irp i, 0, 8, 16, 24, 32, 40
    ld      t1, \i(a1)
    sd      t1, \i(t0)
    .endr
    lbu     t1, 0(a2)
    sd      t1, Builder_version(t0)
    sd      zero, 64(t0)
    .irp i, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    lbu     t1, \i(a3)
    sb      t1, (Builder_execution_address + \i)(t0)
    .endr
    ld      t1, 0(a4)
    sd      t1, Builder_balance(t0)
    ld      t1, 0(a5)
    srli    t1, t1, LOG2_SLOTS_PER_EPOCH
    sd      t1, Builder_deposit_epoch(t0)
    li      t1, -1
    sd      t1, Builder_withdrawable_epoch(t0)
    RETURN_OK
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
SPEC_END add_builder_to_registry

/*
 * s1 state, s2 request, s3 config, s4 scratch, s5 result, s6 the builder.
 * Locals: L valid, L+8 PAYLOAD_BUILDER_VERSION.
 */
SPEC_FUNCTION process_builder_deposit_request
    ENTER 96
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    sd      zero, 0(s5)
    addi    a0, s2, BuilderDepositRequest_withdrawal_credentials
    addi    a1, sp, L
    call    lantern_is_builder_withdrawal_credential
    ld      t0, L(sp)
    beqz    t0, 8f                          # an unexpected prefix: ignored
    mv      a0, s1                          # request.pubkey in builder_pubkeys
    addi    a1, s2, BuilderDepositRequest_pubkey
    FIND_PUBKEY_INDEX lantern_builder_find, BeaconState_builders, Builder__mem, (L + 16)
    PART    t0, t1, s1, BeaconState_builders
    bltu    a0, t1, 2f
    mv      a0, s2                          # if is_valid_builder_deposit_signature(request):
    mv      a1, s3
    mv      a2, s4
    addi    a3, sp, L
    call    lantern_is_valid_builder_deposit_signature
    bnez    a0, 7f
    ld      t0, L(sp)
    beqz    t0, 8f
    li      t0, PAYLOAD_BUILDER_VERSION
    sd      t0, (L + 8)(sp)
    mv      a0, s1                          # add_builder_to_registry(state, pubkey, PAYLOAD_BUILDER_VERSION, withdrawal_credentials[12:], amount, state.slot)
    addi    a1, s2, BuilderDepositRequest_pubkey
    addi    a2, sp, (L + 8)
    addi    a3, s2, (BuilderDepositRequest_withdrawal_credentials + 12)
    addi    a4, s2, BuilderDepositRequest_amount
    ld      t0, BeaconState_slot(s1)
    sd      t0, L(sp)
    addi    a5, sp, L
    call    lantern_add_builder_to_registry
    j       7f
2:  li      t1, Builder__mem                # builder = state.builders[builder_pubkeys.index(request.pubkey)]
    mul     t1, a0, t1
    add     s6, t0, t1
    ld      t0, (Builder_withdrawable_epoch)(s6)
    addi    t0, t0, 1
    beqz    t0, 3f
    ld      t0, (Builder_balance)(s6)
    bnez    t0, 3f                          # exited and swept:
    LDQ     t0, s1, BeaconState_slot
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    LDQ     t1, s3, CONFIG_MIN_BUILDER_WITHDRAWABILITY_DELAY
    add     t1, t0, t1                      # builder.withdrawable_epoch = epoch + MIN_BUILDER_WITHDRAWABILITY_DELAY
    bltu    t1, t0, 5f
    sd      t1, (Builder_withdrawable_epoch)(s6)
3:  ld      t0, (Builder_balance)(s6)       # builder.balance += request.amount
    ld      t1, (BuilderDepositRequest_amount)(s2)
    add     t1, t0, t1
    bltu    t1, t0, 5f
    sd      t1, (Builder_balance)(s6)
8:  li      a0, LANTERN_OK
7:  LEAVE 96
5:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(s5)
    li      a0, LANTERN_OK
    LEAVE 96
SPEC_END process_builder_deposit_request

/* ---------------------------------------------------------------- Builder exit requests */

/* Find the first key in registry order. Compare exactly 48 key bytes and
 * 20 address bytes, including the unaligned address starting at byte 49.
 * Accumulate both sources of pending balance before committing an exit. */
.if BuilderExitRequest_pubkey != 20 || BuilderExitRequest_source_address != 0 || Builder_execution_address != 49
.error "unexpected builder exit request layout"
.endif
.if Builder_deposit_epoch != 80 || Builder_withdrawable_epoch != 88 || Builder__mem != 96
.error "unexpected builder layout"
.endif
SPEC_LEAF process_builder_exit_request
    .option push
    .option norvc
    lui     t3, ((BeaconState_builders + 2048) >> 12)
    addi    t3, t3, (((BeaconState_builders + 2048) & 4095) - 2048)
    add     t3, a0, t3
    ld      a5, 0(t3)
    add     a5, a0, a5
    ld      a3, 8(t3)
    li      a6, 0
1:  beqz    a3, 8f
    li      a7, 0
2:  add     t0, a5, a7
    lwu     t0, 0(t0)
    add     t1, a1, a7
    lwu     t1, 20(t1)
    bne     t0, t1, 3f
    addi    a7, a7, 4
    li      t0, 48
    bne     a7, t0, 2b
    j       4f
3:  addi    a5, a5, 96
    addi    a6, a6, 1
    addi    a3, a3, -1
    j       1b
4:
    lui     t3, ((BeaconState_finalized_checkpoint + 2048) >> 12)
    addi    t3, t3, (((BeaconState_finalized_checkpoint + 2048) & 4095) - 2048)
    add     t3, a0, t3
    ld      t1, 0(t3)
    ld      t0, 80(a5)
    bgeu    t0, t1, 8f
    ld      t0, 88(a5)
    addi    t0, t0, 1
    bnez    t0, 8f
    li      a7, 0
5:  add     t0, a5, a7
    lbu     t0, 49(t0)
    add     t1, a1, a7
    lbu     t1, 0(t1)
    bne     t0, t1, 8f
    addi    a7, a7, 1
    li      t0, 20
    bne     a7, t0, 5b
    li      a7, 0
    lui     t3, ((BeaconState_builder_pending_withdrawals + 2048) >> 12)
    addi    t3, t3, (((BeaconState_builder_pending_withdrawals + 2048) & 4095) - 2048)
    add     t3, a0, t3
    ld      a1, 0(t3)
    add     a1, a0, a1
    ld      a3, 8(t3)
6:  beqz    a3, 7f
    ld      t0, 32(a1)
    bne     a6, t0, 61f
    ld      t0, 24(a1)
    add     a7, a7, t0
    bltu    a7, t0, 9f
61: addi    a1, a1, 40
    addi    a3, a3, -1
    j       6b
7:
    lui     a1, ((BeaconState_builder_pending_payments + 2048) >> 12)
    addi    a1, a1, (((BeaconState_builder_pending_payments + 2048) & 4095) - 2048)
    add     a1, a0, a1
    li      a3, (2*SLOTS_PER_EPOCH)
71: ld      t0, 40(a1)
    bne     a6, t0, 72f
    ld      t0, 32(a1)
    add     a7, a7, t0
    bltu    a7, t0, 9f
72: addi    a1, a1, 56
    addi    a3, a3, -1
    bnez    a3, 71b
    bnez    a7, 8f
    ld      t0, BeaconState_slot(a0)
    srli    t0, t0, LOG2_SLOTS_PER_EPOCH
    ld      t1, CONFIG_MIN_BUILDER_WITHDRAWABILITY_DELAY(a2)
    add     t0, t0, t1
    bltu    t0, t1, 9f
    sd      t0, 88(a5)
8:  li      a0, 0
    sd      a0, 0(a4)
    ret
9:  li      a0, LANTERN_INVALID_OVERFLOW
    sd      a0, 0(a4)
    li      a0, 0
    ret
    .option pop
SPEC_END process_builder_exit_request

/* ---------------------------------------------------------------- Epoch processing */

/* Test room before updating state. Sum active balances with carry checks,
 * then release qualifying withdrawals in order. Rotate the two payment
 * windows one word at a time, clearing each consumed word. */
.if BeaconState_latest_execution_payload_bid != BeaconState_builder_pending_withdrawals + 16
.error "builder withdrawal bounds"
.endif
.if BuilderPendingPayment__mem != 56 || BuilderPendingPayment_withdrawal != 8 || BuilderPendingWithdrawal__mem != 40 || Validator__mem != 128
.error "builder payment layout"
.endif
.if BUILDER_PAYMENT_THRESHOLD_NUMERATOR != 6 || BUILDER_PAYMENT_THRESHOLD_DENOMINATOR != 10
.error "builder payment quorum"
.endif
SPEC_LEAF process_builder_pending_payments
    .option push
    .option norvc
    lui     t3, ((BeaconState_builder_pending_withdrawals + 2048) >> 12)
    addi    t3, t3, (((BeaconState_builder_pending_withdrawals + 2048) & 4095) - 2048)
    add     t3, a0, t3
    ld      a5, 0(t3)
    ld      a6, 8(t3)
    ld      a4, 16(t3)
    slli    t0, a6, 5
    add     a5, a5, t0
    slli    t0, a6, 3
    add     a5, a5, t0
    sub     a4, a4, a5
    li      t0, (SLOTS_PER_EPOCH * 40)
    bltu    a4, t0, 9f
    add     a5, a0, a5
    lui     t2, ((BeaconState_validators + 2048) >> 12)
    addi    t2, t2, (((BeaconState_validators + 2048) & 4095) - 2048)
    add     t2, a0, t2
    ld      a4, 8(t2)
    slli    t0, a4, 3
    addi    t0, t0, 32
    ld      a7, 0(a2)
    bltu    a7, t0, 9f
    ld      a1, 0(t2)
    add     a1, a0, a1
    ld      a2, BeaconState_slot(a0)
    srli    a2, a2, LOG2_SLOTS_PER_EPOCH
    li      a7, 0
1:  beqz    a4, 3f
    ld      t0, Validator_activation_epoch(a1)
    bltu    a2, t0, 2f
    ld      t0, Validator_exit_epoch(a1)
    bgeu    a2, t0, 2f
    ld      t0, Validator_effective_balance(a1)
    add     t1, a7, t0
    bltu    t1, a7, 8f
    mv      a7, t1
2:  addi    a1, a1, 128
    addi    a4, a4, -1
    j       1b
3:  lui     t0, ((EFFECTIVE_BALANCE_INCREMENT + 2048) >> 12)
    addi    t0, t0, (((EFFECTIVE_BALANCE_INCREMENT + 2048) & 4095) - 2048)
    bgeu    a7, t0, 31f
    mv      a7, t0
31: srli    a7, a7, LOG2_SLOTS_PER_EPOCH
    slli    t0, a7, 1
    slli    a7, a7, 2
    add     t0, t0, a7
    li      a4, 10
    divu    a4, t0, a4
    lui     a1, ((BeaconState_builder_pending_payments + 2048) >> 12)
    addi    a1, a1, (((BeaconState_builder_pending_payments + 2048) & 4095) - 2048)
    add     a1, a0, a1
    li      a2, SLOTS_PER_EPOCH
4:  ld      t0, 0(a1)
    bltu    t0, a4, 5f
    .irp    k, 0, 8, 16, 24, 32
    ld      t0, (8+\k)(a1)
    sd      t0, \k(a5)
    .endr
    addi    a5, a5, 40
    addi    a6, a6, 1
5:  addi    a1, a1, 56
    addi    a2, a2, -1
    bnez    a2, 4b
    sd      a6, 8(t3)
    lui     t0, ((BeaconState_builder_pending_payments + 2048) >> 12)
    addi    t0, t0, (((BeaconState_builder_pending_payments + 2048) & 4095) - 2048)
    add     a0, a0, t0
    li      a2, (SLOTS_PER_EPOCH * 7)
6:  ld      t0, 0(a1)
    sd      t0, 0(a0)
    sd      zero, 0(a1)
    addi    a1, a1, 8
    addi    a0, a0, 8
    addi    a2, a2, -1
    bnez    a2, 6b
    sd      zero, 0(a3)
    li      a0, LANTERN_OK
    ret
8:  li      t0, LANTERN_INVALID_OVERFLOW
    sd      t0, 0(a3)
    li      a0, LANTERN_OK
    ret
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    ret
    .option pop
SPEC_END process_builder_pending_payments
