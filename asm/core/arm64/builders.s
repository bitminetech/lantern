/*
 * Builders, gloas, ARM64. Requirements: docs/reference/block-processing.md and
 * docs/reference/epoch-processing.md.
 */

.if (BuilderDepositRequest_pubkey != DepositData_pubkey) || (BuilderDepositRequest_withdrawal_credentials != DepositData_withdrawal_credentials) || (BuilderDepositRequest_amount != DepositData_amount) || (BuilderDepositRequest_signature != DepositData_signature)
.error "BuilderDepositRequest does not have the DepositData layout"
.endif
.if (BUILDER_INDEX_FLAG != (1 << 40)) || (BUILDER_WITHDRAWAL_PREFIX != 0xb0)
.error "the builder code tests bit 40 and the prefix 0xb0"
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
    ldr     x9, [x0]
    tst     x9, #BUILDER_INDEX_FLAG         /* validator_index & BUILDER_INDEX_FLAG != 0 */
    cset    x9, ne
    str     x9, [x1]
    RETURN_OK
SPEC_END is_builder_index

SPEC_LEAF convert_builder_index_to_validator_index
    ldr     x9, [x0]
    orr     x9, x9, #BUILDER_INDEX_FLAG
    str     x9, [x1]
    RETURN_OK
SPEC_END convert_builder_index_to_validator_index

SPEC_LEAF convert_validator_index_to_builder_index
    ldr     x9, [x0]
    and     x9, x9, #~BUILDER_INDEX_FLAG
    str     x9, [x1]
    RETURN_OK
SPEC_END convert_validator_index_to_builder_index

SPEC_LEAF is_builder_withdrawal_credential
    ldrb    w9, [x0]                        /* withdrawal_credentials[:1] == BUILDER_WITHDRAWAL_PREFIX */
    cmp     w9, #BUILDER_WITHDRAWAL_PREFIX
    cset    x9, eq
    str     x9, [x1]
    RETURN_OK
SPEC_END is_builder_withdrawal_credential

/* x0 = LANTERN_OK and x9 = the Builder of state x0 at index x1 (a value); else x0 = LANTERN_INVALID_VALIDATOR_INDEX. Uses x9, x10, x16. */
.macro BUILDER_AT fail
    PART    x9, x10, x0, BeaconState_builders
    cmp     x1, x10
    b.hs    \fail
    mov     x10, #Builder__mem
    madd    x9, x1, x10, x9
.endm

SPEC_LEAF is_active_builder
    ldr     x1, [x1]
    BUILDER_AT 9f
    str     xzr, [x2]
    ldr     x10, [x9, #Builder_deposit_epoch]   /* builder.deposit_epoch < state.finalized_checkpoint.epoch */
    LDQ     x11, x0, BeaconState_finalized_checkpoint + Checkpoint_epoch
    cmp     x10, x11
    b.hs    1f
    ldr     x10, [x9, #Builder_withdrawable_epoch]  /* and builder.withdrawable_epoch == FAR_FUTURE_EPOCH */
    cmn     x10, #1
    cset    x10, eq
    str     x10, [x2]
1:  RETURN_OK
9:  mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    ret
SPEC_END is_active_builder

/* ---------------------------------------------------------------- Balances */

SPEC_LEAF get_pending_balance_to_withdraw_for_builder
    ldr     x1, [x1]
    mov     x3, #0                          /* balance */
    PART    x4, x5, x0, BeaconState_builder_pending_withdrawals
1:  cbz     x5, 2f                          /* for withdrawal in state.builder_pending_withdrawals */
    ldr     x6, [x4, #BuilderPendingWithdrawal_builder_index]
    cmp     x6, x1
    b.ne    11f
    ldr     x6, [x4, #BuilderPendingWithdrawal_amount]
    adds    x3, x3, x6
    b.cs    9f
11: add     x4, x4, #BuilderPendingWithdrawal__mem
    sub     x5, x5, #1
    b       1b
2:  ADDQ    x4, x0, BeaconState_builder_pending_payments
    mov     x5, #(2 * SLOTS_PER_EPOCH)      /* for payment in state.builder_pending_payments */
3:  ldr     x6, [x4, #(BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_builder_index)]
    cmp     x6, x1
    b.ne    31f
    ldr     x6, [x4, #(BuilderPendingPayment_withdrawal + BuilderPendingWithdrawal_amount)]
    adds    x3, x3, x6
    b.cs    9f
31: add     x4, x4, #BuilderPendingPayment__mem
    subs    x5, x5, #1
    b.ne    3b
    str     x3, [x2]
    RETURN_OK
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
SPEC_END get_pending_balance_to_withdraw_for_builder

/* x19 state, x20 builder index pointer, x21 bid amount pointer, x22 out. Locals: L pending withdrawals amount. */
SPEC_FUNCTION can_builder_cover_bid
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    str     xzr, [x22]
    mov     x0, x19
    ldr     x1, [x20]
    BUILDER_AT 6f
    mov     x0, x19                         /* pending_withdrawals_amount */
    mov     x1, x20
    add     x2, sp, #L
    bl      lantern_get_pending_balance_to_withdraw_for_builder
    cbnz    x0, 7f
    mov     x0, x19
    ldr     x1, [x20]
    BUILDER_AT 6f
    ldr     x10, [x9, #Builder_balance]     /* builder_balance */
    ldr     x11, [sp, #L]
    MOVQ    x12, MIN_DEPOSIT_AMOUNT
    adds    x11, x11, x12                   /* min_balance = MIN_DEPOSIT_AMOUNT + pending_withdrawals_amount */
    b.cs    5f
    cmp     x10, x11
    b.lo    8f                              /* builder_balance < min_balance: False */
    sub     x10, x10, x11
    ldr     x12, [x21]
    cmp     x10, x12                        /* builder_balance - min_balance >= bid_amount */
    cset    x10, hs
    str     x10, [x22]
8:  mov     x0, #LANTERN_OK
7:  LEAVE 16
5:  mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE 16
6:  mov     x0, #LANTERN_INVALID_VALIDATOR_INDEX
    LEAVE 16
SPEC_END can_builder_cover_bid

/* x19 out. Locals: L total active balance. */
SPEC_FUNCTION get_builder_payment_quorum_threshold
    ENTER 16
    mov     x19, x2
    add     x2, sp, #L
    bl      lantern_get_total_active_balance
    cbnz    x0, 7f
    ldr     x9, [sp, #L]
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH   /* per_slot_balance = get_total_active_balance(state) // SLOTS_PER_EPOCH */
    mov     x10, #BUILDER_PAYMENT_THRESHOLD_NUMERATOR
    umulh   x11, x9, x10
    cbnz    x11, 6f
    mul     x9, x9, x10                     /* quorum = per_slot_balance * BUILDER_PAYMENT_THRESHOLD_NUMERATOR */
    mov     x10, #BUILDER_PAYMENT_THRESHOLD_DENOMINATOR
    udiv    x9, x9, x10
    str     x9, [x19]
    mov     x0, #LANTERN_OK
7:  LEAVE 16
6:  mov     x0, #LANTERN_INVALID_OVERFLOW
    LEAVE 16
SPEC_END get_builder_payment_quorum_threshold

/* ---------------------------------------------------------------- Mutators */

/* (state, builder_index, config, result). */
SPEC_LEAF initiate_builder_exit
    str     xzr, [x3]
    mov     x4, x2
    ldr     x1, [x1]
    BUILDER_AT 9f
    LDQ     x10, x0, BeaconState_slot
    lsr     x10, x10, #LOG2_SLOTS_PER_EPOCH
    ldr     x11, [x4, #CONFIG_MIN_BUILDER_WITHDRAWABILITY_DELAY]
    adds    x10, x10, x11                   /* get_current_epoch(state) + MIN_BUILDER_WITHDRAWABILITY_DELAY */
    b.cs    8f
    str     x10, [x9, #Builder_withdrawable_epoch]
    RETURN_OK
8:  mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [x3]
    RETURN_OK
9:  mov     x9, #LANTERN_INVALID_VALIDATOR_INDEX
    str     x9, [x3]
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
    ldr     x2, [x1]
    cmp     x2, #(2 * SLOTS_PER_EPOCH)
    b.hs    6f
    mov     x3, #56
    add     x4, x0, #(BeaconState_builder_pending_payments >> 12), lsl #12
    add     x4, x4, #(BeaconState_builder_pending_payments & 4095)
    madd    x4, x2, x3, x4
    ldr     x5, [x4, #32]
    cbz     x5, 1f
    add     x1, x0, #(BeaconState_builder_pending_withdrawals >> 12), lsl #12
    add     x1, x1, #(BeaconState_builder_pending_withdrawals & 4095)
    ldr     x2, [x1, #8]
    ldr     x3, [x1]
    mov     x5, #40
    madd    x3, x2, x5, x3
    ldr     x6, [x1, #16]
    sub     x6, x6, x3
    cmp     x6, #40
    b.lo    9f
    add     x2, x2, #1
    str     x2, [x1, #8]
    add     x3, x0, x3
    .irp k, 0, 8, 16, 24, 32
    ldr     x5, [x4, #(8 + \k)]
    str     x5, [x3, #\k]
    .endr
1:  .irp k, 0, 8, 16, 24, 32, 40, 48
    str     xzr, [x4, #\k]
    .endr
    mov     x0, #LANTERN_OK
    ret
6:  mov     x0, #LANTERN_INVALID_INDEX
    ret
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
SPEC_END settle_builder_payment

/* ---------------------------------------------------------------- Builder deposit requests */

/* (request, config, scratch, valid). x19 request, x20 config, x21 scratch, x22 out. Locals as is_valid_deposit_signature's. */
SPEC_FUNCTION is_valid_builder_deposit_signature
    ENTER 128
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     w9, #DOMAIN_BUILDER_DEPOSIT
    str     w9, [sp, #L]
    stp     xzr, xzr, [sp, #(L + 8)]
    stp     xzr, xzr, [sp, #(L + 24)]
    add     x0, sp, #L                      /* domain = compute_domain(DOMAIN_BUILDER_DEPOSIT) */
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
    add     x0, x19, #BuilderDepositRequest_pubkey  /* bls.Verify(request.pubkey, signing_root, request.signature) */
    add     x1, sp, #(L + 72)
    add     x2, x19, #BuilderDepositRequest_signature
    mov     x3, x21
    mov     x4, x22
    CALL_GLOBAL crypto_bls_verify
7:  LEAVE 128
SPEC_END is_valid_builder_deposit_signature

/*
 * (pending_deposits, count, pubkey, config, scratch, out). x19 the deposit, x20 deposits left, x21 pubkey,
 * x22 config, x23 scratch, x24 out, x25 scratch size.
 */
SPEC_FUNCTION is_pending_validator
    ENTER 16
    mov     x19, x0
    ldr     x20, [x1]
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    str     xzr, [x24]
    ldr     x25, [x23]
1:  cbz     x20, 8f                         /* for pending_deposit in pending_deposits */
    ldp     x9, x10, [x19, #PendingDeposit_pubkey]      /* pending_deposit.pubkey != pubkey: continue */
    ldp     x11, x12, [x21]
    cmp     x9, x11
    ccmp    x10, x12, #0, eq
    b.ne    2f
    ldp     x9, x10, [x19, #(PendingDeposit_pubkey + 16)]
    ldp     x11, x12, [x21, #16]
    cmp     x9, x11
    ccmp    x10, x12, #0, eq
    b.ne    2f
    ldp     x9, x10, [x19, #(PendingDeposit_pubkey + 32)]
    ldp     x11, x12, [x21, #32]
    cmp     x9, x11
    ccmp    x10, x12, #0, eq
    b.ne    2f
    str     x25, [x23]
    mov     x0, x19                         /* is_valid_deposit_signature(pubkey, withdrawal_credentials, amount, signature): True */
    mov     x1, x22
    mov     x2, x23
    mov     x3, x24
    bl      lantern_is_valid_deposit_signature
    cbnz    x0, 7f
    ldr     x9, [x24]
    cbnz    x9, 8f
2:  add     x19, x19, #PendingDeposit__mem
    sub     x20, x20, #1
    b       1b
8:  mov     x0, #LANTERN_OK
7:  str     x25, [x23]
    LEAVE 16
SPEC_END is_pending_validator

/* Public-key rows, aligned query and output index. */
LOCAL_FUNCTION lantern_builder_find
    UNWIND_END_PROLOGUE
    PUBKEY_LOOKUP
END_FUNCTION lantern_builder_find

SPEC_LEAF get_index_for_new_builder
    LDQ     x9, x0, BeaconState_slot
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH   /* get_current_epoch(state) */
    PART    x2, x3, x0, BeaconState_builders
    mov     x4, #0
1:  cmp     x4, x3
    b.hs    2f
    ldr     x5, [x2, #Builder_withdrawable_epoch]   /* builder.withdrawable_epoch <= get_current_epoch(state) */
    cmp     x5, x9
    b.hi    11f
    ldr     x5, [x2, #Builder_balance]      /* and builder.balance == 0 */
    cbz     x5, 2f
11: add     x2, x2, #Builder__mem
    add     x4, x4, #1
    b       1b
2:  str     x4, [x1]                        /* else len(state.builders) */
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
    ldr     x6, [x0, #BeaconState_slot]
    lsr     x6, x6, #LOG2_SLOTS_PER_EPOCH
    movz    x7, #(BeaconState_builders & 0xffff)
    movk    x7, #(BeaconState_builders >> 16), lsl #16
    add     x7, x0, x7
    ldr     x8, [x7]
    add     x8, x0, x8
    ldr     x9, [x7, #8]
1:  cbz     x9, 3f
    ldr     x10, [x8, #Builder_withdrawable_epoch]
    cmp     x10, x6
    b.hi    2f
    ldr     x10, [x8, #Builder_balance]
    cbz     x10, 4f
2:  add     x8, x8, #Builder__mem
    sub     x9, x9, #1
    b       1b
3:  movz    x10, #(BeaconState_builder_pending_withdrawals & 0xffff)
    movk    x10, #(BeaconState_builder_pending_withdrawals >> 16), lsl #16
    add     x10, x0, x10
    ldr     x10, [x10]
    add     x10, x0, x10
    sub     x10, x10, x8
    cmp     x10, #Builder__mem
    b.lo    9f
    ldr     x9, [x7, #8]
    add     x9, x9, #1
    str     x9, [x7, #8]
4:
    .irp i, 0, 8, 16, 24, 32, 40
    ldr     x9, [x1, #\i]
    str     x9, [x8, #\i]
    .endr
    ldrb    w9, [x2]
    str     x9, [x8, #Builder_version]
    str     xzr, [x8, #64]
    .irp i, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    ldrb    w9, [x3, #\i]
    strb    w9, [x8, #(Builder_execution_address + \i)]
    .endr
    ldr     x9, [x4]
    str     x9, [x8, #Builder_balance]
    ldr     x9, [x5]
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    str     x9, [x8, #Builder_deposit_epoch]
    mov     x9, #-1
    str     x9, [x8, #Builder_withdrawable_epoch]
    RETURN_OK
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
SPEC_END add_builder_to_registry

/*
 * x19 state, x20 request, x21 config, x22 scratch, x23 result, x24 the builder.
 * Locals: L valid, L+8 PAYLOAD_BUILDER_VERSION.
 */
SPEC_FUNCTION process_builder_deposit_request
    ENTER 96
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    str     xzr, [x23]
    add     x0, x20, #BuilderDepositRequest_withdrawal_credentials
    add     x1, sp, #L
    bl      lantern_is_builder_withdrawal_credential
    ldr     x9, [sp, #L]
    cbz     x9, 8f                          /* an unexpected prefix: ignored */
    mov     x0, x19                         /* request.pubkey in builder_pubkeys */
    add     x1, x20, #BuilderDepositRequest_pubkey
    FIND_PUBKEY_INDEX lantern_builder_find, BeaconState_builders, Builder__mem, (L + 16)
    PART    x9, x10, x19, BeaconState_builders
    cmp     x0, x10
    b.lo    2f
    mov     x0, x20                         /* if is_valid_builder_deposit_signature(request): */
    mov     x1, x21
    mov     x2, x22
    add     x3, sp, #L
    bl      lantern_is_valid_builder_deposit_signature
    cbnz    x0, 7f
    ldr     x9, [sp, #L]
    cbz     x9, 8f
    mov     x9, #PAYLOAD_BUILDER_VERSION
    str     x9, [sp, #(L + 8)]
    mov     x0, x19                         /* add_builder_to_registry(state, pubkey, PAYLOAD_BUILDER_VERSION, withdrawal_credentials[12:], amount, state.slot) */
    add     x1, x20, #BuilderDepositRequest_pubkey
    add     x2, sp, #(L + 8)
    add     x3, x20, #(BuilderDepositRequest_withdrawal_credentials + 12)
    add     x4, x20, #BuilderDepositRequest_amount
    ldr     x9, [x19, #BeaconState_slot]
    str     x9, [sp, #L]
    add     x5, sp, #L
    bl      lantern_add_builder_to_registry
    b       7f
2:  mov     x10, #Builder__mem              /* builder = state.builders[builder_pubkeys.index(request.pubkey)] */
    madd    x24, x0, x10, x9
    ldr     x9, [x24, #Builder_withdrawable_epoch]
    cmn     x9, #1
    b.eq    3f
    ldr     x9, [x24, #Builder_balance]
    cbnz    x9, 3f                          /* exited and swept: */
    LDQ     x9, x19, BeaconState_slot
    lsr     x9, x9, #LOG2_SLOTS_PER_EPOCH
    ldr     x10, [x21, #CONFIG_MIN_BUILDER_WITHDRAWABILITY_DELAY]
    adds    x9, x9, x10                     /* builder.withdrawable_epoch = epoch + MIN_BUILDER_WITHDRAWABILITY_DELAY */
    b.cs    5f
    str     x9, [x24, #Builder_withdrawable_epoch]
3:  ldr     x9, [x24, #Builder_balance]     /* builder.balance += request.amount */
    ldr     x10, [x20, #BuilderDepositRequest_amount]
    adds    x9, x9, x10
    b.cs    5f
    str     x9, [x24, #Builder_balance]
8:  mov     x0, #LANTERN_OK
7:  LEAVE 96
5:  mov     x9, #LANTERN_INVALID_OVERFLOW
    str     x9, [x23]
    mov     x0, #LANTERN_OK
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
    movz    x11, #(BeaconState_builders & 0xffff)
    movk    x11, #((BeaconState_builders >> 16) & 0xffff), lsl #16
    add     x11, x0, x11
    ldr     x5, [x11]
    add     x5, x0, x5
    ldr     x3, [x11, #8]
    mov     x6, #0
1:  cbz     x3, 8f
    mov     x7, #0
2:  add     x8, x5, x7
    ldr     w8, [x8]
    add     x9, x1, x7
    ldr     w9, [x9, #20]
    cmp     x8, x9
    b.ne    3f
    add     x7, x7, #4
    cmp     x7, #48
    b.ne    2b
    b       4f
3:  add     x5, x5, #96
    add     x6, x6, #1
    sub     x3, x3, #1
    b       1b
4:
    movz    x11, #(BeaconState_finalized_checkpoint & 0xffff)
    movk    x11, #((BeaconState_finalized_checkpoint >> 16) & 0xffff), lsl #16
    add     x11, x0, x11
    ldr     x9, [x11]
    ldr     x8, [x5, #80]
    cmp     x8, x9
    b.hs    8f
    ldr     x8, [x5, #88]
    add     x8, x8, #1
    cbnz    x8, 8f
    mov     x7, #0
5:  add     x8, x5, x7
    ldrb    w8, [x8, #49]
    add     x9, x1, x7
    ldrb    w9, [x9]
    cmp     x8, x9
    b.ne    8f
    add     x7, x7, #1
    cmp     x7, #20
    b.ne    5b
    mov     x7, #0
    movz    x11, #(BeaconState_builder_pending_withdrawals & 0xffff)
    movk    x11, #((BeaconState_builder_pending_withdrawals >> 16) & 0xffff), lsl #16
    add     x11, x0, x11
    ldr     x1, [x11]
    add     x1, x0, x1
    ldr     x3, [x11, #8]
6:  cbz     x3, 7f
    ldr     x8, [x1, #32]
    cmp     x6, x8
    b.ne    61f
    ldr     x8, [x1, #24]
    adds    x7, x7, x8
    b.cs    9f
61: add     x1, x1, #40
    sub     x3, x3, #1
    b       6b
7:
    movz    x1, #(BeaconState_builder_pending_payments & 0xffff)
    movk    x1, #((BeaconState_builder_pending_payments >> 16) & 0xffff), lsl #16
    add     x1, x0, x1
    mov     x3, #(2*SLOTS_PER_EPOCH)
71: ldr     x8, [x1, #40]
    cmp     x6, x8
    b.ne    72f
    ldr     x8, [x1, #32]
    adds    x7, x7, x8
    b.cs    9f
72: add     x1, x1, #56
    sub     x3, x3, #1
    cbnz    x3, 71b
    cbnz    x7, 8f
    ldr     x8, [x0, #BeaconState_slot]
    lsr     x8, x8, #LOG2_SLOTS_PER_EPOCH
    ldr     x9, [x2, #CONFIG_MIN_BUILDER_WITHDRAWABILITY_DELAY]
    adds    x8, x8, x9
    b.cs    9f
    str     x8, [x5, #88]
8:  mov     x0, #0
    str     x0, [x4]
    ret
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    str     x0, [x4]
    mov     x0, #0
    ret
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
    movz    x11, #(BeaconState_builder_pending_withdrawals & 0xffff)
    movk    x11, #((BeaconState_builder_pending_withdrawals >> 16) & 0xffff), lsl #16
    add     x11, x0, x11
    ldr     x5, [x11]
    ldr     x6, [x11, #8]
    ldr     x4, [x11, #16]
    lsl     x8, x6, #5
    add     x5, x5, x8
    lsl     x8, x6, #3
    add     x5, x5, x8
    sub     x4, x4, x5
    movz    x8, #(SLOTS_PER_EPOCH * 40)
    cmp     x4, x8
    b.lo    9f
    add     x5, x0, x5
    movz    x10, #(BeaconState_validators & 0xffff)
    movk    x10, #((BeaconState_validators >> 16) & 0xffff), lsl #16
    add     x10, x0, x10
    ldr     x4, [x10, #8]
    lsl     x8, x4, #3
    add     x8, x8, #32
    ldr     x7, [x2]
    cmp     x7, x8
    b.lo    9f
    ldr     x1, [x10]
    add     x1, x0, x1
    ldr     x2, [x0, #BeaconState_slot]
    lsr     x2, x2, #LOG2_SLOTS_PER_EPOCH
    movz    x7, #0
1:  cbz     x4, 3f
    ldr     x8, [x1, #Validator_activation_epoch]
    cmp     x2, x8
    b.lo    2f
    ldr     x8, [x1, #Validator_exit_epoch]
    cmp     x2, x8
    b.hs    2f
    ldr     x8, [x1, #Validator_effective_balance]
    adds    x7, x7, x8
    b.hs    8f
2:  add     x1, x1, #128
    sub     x4, x4, #1
    b       1b
3:  movz    x8, #(EFFECTIVE_BALANCE_INCREMENT & 0xffff)
    movk    x8, #(EFFECTIVE_BALANCE_INCREMENT >> 16), lsl #16
    cmp     x7, x8
    b.hs    31f
    mov     x7, x8
31: lsr     x7, x7, #LOG2_SLOTS_PER_EPOCH
    lsl     x8, x7, #1
    lsl     x7, x7, #2
    add     x8, x8, x7
    movz    x4, #10
    udiv    x4, x8, x4
    movz    x1, #(BeaconState_builder_pending_payments & 0xffff)
    movk    x1, #((BeaconState_builder_pending_payments >> 16) & 0xffff), lsl #16
    add     x1, x0, x1
    movz    x2, #SLOTS_PER_EPOCH
4:  ldr     x8, [x1]
    cmp     x8, x4
    b.lo    5f
    .irp k, 0, 8, 16, 24, 32
    ldr     x8, [x1, #(8+\k)]
    str     x8, [x5, #\k]
    .endr
    add     x5, x5, #40
    add     x6, x6, #1
5:  add     x1, x1, #56
    sub     x2, x2, #1
    cbnz    x2, 4b
    str     x6, [x11, #8]
    movz    x8, #(BeaconState_builder_pending_payments & 0xffff)
    movk    x8, #((BeaconState_builder_pending_payments >> 16) & 0xffff), lsl #16
    add     x0, x0, x8
    movz    x2, #(SLOTS_PER_EPOCH * 7)
6:  ldr     x8, [x1]
    str     x8, [x0]
    str     xzr, [x1]
    add     x1, x1, #8
    add     x0, x0, #8
    sub     x2, x2, #1
    cbnz    x2, 6b
    str     xzr, [x3]
    movz    x0, #LANTERN_OK
    ret
8:  movz    x8, #LANTERN_INVALID_OVERFLOW
    str     x8, [x3]
    movz    x0, #LANTERN_OK
    ret
9:  movz    x0, #LANTERN_BUFFER_TOO_SMALL
    ret
SPEC_END process_builder_pending_payments
