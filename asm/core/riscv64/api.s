/*
 * The Beacon API answers of the node, RISC-V: in the common object. Requirements:
 * docs/reference/beacon-api.md (lantern_node_api_event) and docs/reference/node.md (NODE_EV_API).
 *
 * The writer: s6 the cursor, s7 the pass (0 counts the bytes, 1 writes them), s8 the end of the
 * room, s9 1 when the room ran out, s4 the ApiView, s10 the body kind. The writer's functions
 * keep s4 and s6-s10 for it; only lantern_api_respond calls them.
 */

    RODATA
.include "api_text.inc"
.include "api_spec.inc"

/* A record of API_SPEC_KEYS: the name's length, its kind, its value, then the name in CONFIG_KEY_NAME_MAX bytes. */
.set API_SPEC_BYTES, 24 + CONFIG_KEY_NAME_MAX
.macro API_SPEC_RECORD name, kind, value
    .quad 72f - 71f, \kind, \value
71: .ascii "\name"
72: .space CONFIG_KEY_NAME_MAX - (72b - 71b)
.endm
    .p2align 3
api_spec_keys:
    API_SPEC_KEYS API_SPEC_RECORD
api_spec_keys_end:

/* The text at label joins the response. */
.macro API_LIT label
    ADDRESS a0, \label
    li      a1, \label\()_len
    call    lantern_api_put
.endm

/* The a1 bytes at a0 join the response; the first pass only counts them. Uses t0, t1, a0, a1. */
LOCAL_FUNCTION lantern_api_put
    UNWIND_END_PROLOGUE
    beqz    s7, 2f
    add     t0, s6, a1
    bgtu    t0, s8, 3f
1:  beqz    a1, 9f
    lbu     t1, 0(a0)
    sb      t1, 0(s6)
    addi    a0, a0, 1
    addi    s6, s6, 1
    addi    a1, a1, -1
    j       1b
2:  add     s6, s6, a1
9:  ret
3:  li      s9, 1
    ret
END_FUNCTION lantern_api_put

/* The decimal digits of a0 join the response. Locals: the digits, from the end. */
LOCAL_FUNCTION lantern_api_dec
    FRAME 32
    addi    t2, sp, 32
    li      t3, 10
1:  remu    t4, a0, t3
    divu    a0, a0, t3
    addi    t4, t4, 0x30
    addi    t2, t2, -1
    sb      t4, 0(t2)
    bnez    a0, 1b
    mv      a0, t2
    addi    a1, sp, 32
    sub     a1, a1, t2
    call    lantern_api_put
    UNFRAME 32
END_FUNCTION lantern_api_dec

/*
 * The decimal digits of the 256-bit little-endian number at a0 join the response. Locals: its
 * eight 32-bit words, then the digits from the end.
 */
LOCAL_FUNCTION lantern_api_dec256
    FRAME 128
    ld      t0, 0(a0)
    sd      t0, 0(sp)
    ld      t0, 8(a0)
    sd      t0, 8(sp)
    ld      t0, 16(a0)
    sd      t0, 16(sp)
    ld      t0, 24(a0)
    sd      t0, 24(sp)
    addi    t2, sp, 128
    li      t3, 10
1:  li      t4, 0                           # divide by 10, from the top word down
    li      t5, 7
    li      t6, 0
2:  slli    a2, t5, 2
    add     a2, sp, a2
    lwu     a3, 0(a2)
    slli    a4, t4, 32
    or      a3, a3, a4
    divu    a4, a3, t3
    remu    t4, a3, t3
    sw      a4, 0(a2)
    or      t6, t6, a4
    addi    t5, t5, -1
    bgez    t5, 2b
    addi    t4, t4, 0x30
    addi    t2, t2, -1
    sb      t4, 0(t2)
    bnez    t6, 1b
    mv      a0, t2
    addi    a1, sp, 128
    sub     a1, a1, t2
    call    lantern_api_put
    UNFRAME 128
END_FUNCTION lantern_api_dec256

/* The Gwei a0 in Wei, decimal digits, join the response. Locals: a0. */
LOCAL_FUNCTION lantern_api_wei
    FRAME 16
    sd      a0, 0(sp)
    call    lantern_api_dec
    ld      a0, 0(sp)
    beqz    a0, 1f
    API_LIT api_nines
1:  UNFRAME 16
END_FUNCTION lantern_api_wei

/* The decimal digits of a0, in quotes. Locals: a0. */
LOCAL_FUNCTION lantern_api_qdec
    FRAME 16
    sd      a0, 0(sp)
    API_LIT api_quote
    ld      a0, 0(sp)
    call    lantern_api_dec
    API_LIT api_quote
    UNFRAME 16
END_FUNCTION lantern_api_qdec

/* "0x" and the lower case hex of the a1 bytes at a0, in quotes. Locals: a0, a1, then 2 digits. */
LOCAL_FUNCTION lantern_api_qhex
    FRAME 32
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    API_LIT api_quote
    API_LIT api_0x
1:  ld      a1, 8(sp)
    beqz    a1, 2f
    ld      a0, 0(sp)
    lbu     t2, 0(a0)
    addi    a0, a0, 1
    addi    a1, a1, -1
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    ADDRESS t3, api_hex
    srli    t4, t2, 4
    add     t4, t3, t4
    lbu     t4, 0(t4)
    sb      t4, 16(sp)
    andi    t4, t2, 15
    add     t4, t3, t4
    lbu     t4, 0(t4)
    sb      t4, 17(sp)
    addi    a0, sp, 16
    li      a1, 2
    call    lantern_api_put
    j       1b
2:  API_LIT api_quote
    UNFRAME 32
END_FUNCTION lantern_api_qhex

/* The text at a0 (its length, then its bytes), in quotes. Locals: a0. */
LOCAL_FUNCTION lantern_api_text
    FRAME 16
    sd      a0, 0(sp)
    API_LIT api_quote
    ld      t2, 0(sp)
    ld      a1, 0(t2)
    addi    a0, t2, 8
    call    lantern_api_put
    API_LIT api_quote
    UNFRAME 16
END_FUNCTION lantern_api_text

/* true when a0 is not 0, else false. */
LOCAL_FUNCTION lantern_api_bool
    FRAME 0
    beqz    a0, 1f
    API_LIT api_true
    UNFRAME 0
1:  API_LIT api_false
    UNFRAME 0
END_FUNCTION lantern_api_bool

/* A Checkpoint of the view at a0: {"epoch":…,"root":…}. Locals: a0. */
LOCAL_FUNCTION lantern_api_checkpoint
    FRAME 16
    sd      a0, 0(sp)
    API_LIT api_f_epoch
    ld      t2, 0(sp)
    ld      a0, 0(t2)
    call    lantern_api_qdec
    API_LIT api_f_root
    ld      a0, 0(sp)
    addi    a0, a0, 8
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_end1
    UNFRAME 16
END_FUNCTION lantern_api_checkpoint

/* a0 = the api_codes entry of the status a0, or 0. Uses t0-t2. */
LOCAL_FUNCTION lantern_api_code
    UNWIND_END_PROLOGUE
    ADDRESS t0, api_codes
    ADDRESS t1, api_codes_end
1:  bgeu    t0, t1, 2f
    ld      t2, 0(t0)
    beq     t2, a0, 3f
    addi    t0, t0, API_CODE_ENTRY
    j       1b
2:  li      a0, 0
    ret
3:  mv      a0, t0
    ret
END_FUNCTION lantern_api_code

/* The text of the api_codes entry a0 at its byte a1 (8 the reason, 24 the message), or none for no entry. */
LOCAL_FUNCTION lantern_api_code_text
    FRAME 0
    beqz    a0, 9f
    add     t0, a0, a1
    ld      t1, 0(t0)
    ld      a1, 8(t0)
    ADDRESS a0, api_texts
    add     a0, a0, t1
    call    lantern_api_put
9:  UNFRAME 0
END_FUNCTION lantern_api_code_text

/*
 * The body of the kind s10 for the view s4: an error body of the status at (a0), or the JSON of
 * an operation (beacon-api.md, lantern_node_api_event). Locals: a0.
 */
/* The decimal digits of the Uint256 at a0, little endian, in quotes. Locals: its eight 32-bit words, then the text from its end. */
LOCAL_FUNCTION lantern_api_qdec256
    FRAME 128
    ld      t0, 0(a0)
    sd      t0, 0(sp)
    ld      t0, 8(a0)
    sd      t0, 8(sp)
    ld      t0, 16(a0)
    sd      t0, 16(sp)
    ld      t0, 24(a0)
    sd      t0, 24(sp)
    addi    t2, sp, 127                     # the closing quote, then the digits backwards
    li      t0, 0x22
    sb      t0, 0(t2)
    li      t3, 10
1:  li      t4, 0                           # divide by 10, from the top word down
    li      t5, 28                          # the word's offset
    li      a2, 0                           # any word not zero
2:  add     a1, sp, t5
    lwu     t0, 0(a1)
    slli    t4, t4, 32
    or      t0, t0, t4
    divu    t1, t0, t3
    remu    t4, t0, t3
    sw      t1, 0(a1)
    or      a2, a2, t1
    addi    t5, t5, -4
    bgez    t5, 2b
    addi    t4, t4, 0x30
    addi    t2, t2, -1
    sb      t4, 0(t2)
    bnez    a2, 1b
    addi    t2, t2, -1
    li      t0, 0x22
    sb      t0, 0(t2)
    mv      a0, t2
    addi    a1, sp, 128
    sub     a1, a1, t2
    call    lantern_api_put
    UNFRAME 128
END_FUNCTION lantern_api_qdec256

/*
 * The body of getSpec (beacon-api.md, lantern_node_api_event): each key of API_SPEC_KEYS, with the config
 * of the view s4. Locals: the record, an index, 32 bytes of a value, a count.
 */
LOCAL_FUNCTION lantern_api_spec
    FRAME 64
    ADDRESS t0, api_spec_keys
    sd      t0, 0(sp)
    API_LIT api_p_open
    j       2f
1:  ld      t0, 0(sp)                       # the next record
    addi    t0, t0, API_SPEC_BYTES
    sd      t0, 0(sp)
    ADDRESS t1, api_spec_keys_end
    bgeu    t0, t1, 9f
    API_LIT api_p_next
2:  ld      t0, 0(sp)                       # "<name>":
    ld      a1, 0(t0)
    addi    a0, t0, 24
    call    lantern_api_put
    API_LIT api_p_key
    ld      t0, 0(sp)
    ld      t1, 8(t0)                       # the kind, the value
    ld      a0, 16(t0)
    srli    t2, t1, 8                       # the kind's arg
    andi    t1, t1, 255
    sd      a0, 16(sp)                      # the value's bytes, then zero bytes
    sd      zero, 24(sp)
    sd      zero, 32(sp)
    sd      zero, 40(sp)
    sd      t2, 48(sp)
    li      t0, SPEC_NUMBER
    bne     t1, t0, 3f
    call    lantern_api_qdec
    j       1b
3:  li      t0, SPEC_HEX
    bne     t1, t0, 4f
    addi    a0, sp, 16
    mv      a1, t2
    call    lantern_api_qhex
    j       1b
4:  li      t0, SPEC_TEXT
    bne     t1, t0, 5f
    API_LIT api_quote
    addi    a0, sp, 16
    ld      a1, 48(sp)
    call    lantern_api_put
    API_LIT api_quote
    j       1b
5:  li      t0, SPEC_LIST
    bne     t1, t0, 6f
    API_LIT api_p_lbracket
    sd      zero, 8(sp)
51: ld      t0, 8(sp)
    ld      t1, 48(sp)
    bgeu    t0, t1, 52f
    beqz    t0, 53f
    API_LIT api_p_comma
53: ld      t0, 8(sp)
    add     t1, sp, t0
    lbu     a0, 16(t1)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    call    lantern_api_qdec
    j       51b
52: API_LIT api_p_rbracket
    j       1b
6:  ld      t0, ApiView_config(s4)          # the config's field
    add     a0, t0, a0
    li      t0, SPEC_SECONDS
    bne     t1, t0, 7f
    ld      a0, 0(a0)
    li      t0, 1000
    divu    a0, a0, t0
    call    lantern_api_qdec
    j       1b
7:  li      t0, SPEC_CONFIG
    bne     t1, t0, 8f
    li      t0, CONFIG_KIND_U64
    bne     t2, t0, 71f
    ld      a0, 0(a0)
    call    lantern_api_qdec
    j       1b
71: li      t0, CONFIG_KIND_UINT256
    bne     t2, t0, 72f
    call    lantern_api_qdec256
    j       1b
72: li      t0, CONFIG_KIND_TEXT
    bne     t2, t0, 73f
    call    lantern_api_text                        # in quotes
    j       1b
73: li      a1, 4                           # Version: 4 bytes; Hash32: 32; Address: 20
    li      t0, CONFIG_KIND_HASH32
    bne     t2, t0, 74f
    li      a1, 32
74: li      t0, CONFIG_KIND_ADDRESS
    bne     t2, t0, 75f
    li      a1, 20
75: call    lantern_api_qhex
    j       1b
    # SPEC_SCHEDULE: [{"EPOCH":…,"MAX_BLOBS_PER_BLOCK":…},…]
8:  API_LIT api_p_lbracket
    sd      zero, 8(sp)
81: ld      t0, 8(sp)
    ld      t1, ApiView_config(s4)
    ld      t1, CONFIG_BLOB_SCHEDULE_COUNT(t1)
    bgeu    t0, t1, 82f
    beqz    t0, 83f
    API_LIT api_p_comma
83: API_LIT api_p_epoch
    ld      t0, 8(sp)
    slli    t0, t0, 4
    ld      t1, ApiView_config(s4)
    add     t0, t0, t1
    ld      a0, CONFIG_BLOB_SCHEDULE(t0)
    call    lantern_api_qdec
    API_LIT api_p_max
    ld      t0, 8(sp)
    slli    t0, t0, 4
    ld      t1, ApiView_config(s4)
    add     t0, t0, t1
    ld      a0, (CONFIG_BLOB_SCHEDULE + 8)(t0)
    call    lantern_api_qdec
    API_LIT api_end1
    ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    j       81b
82: API_LIT api_p_rbracket
    j       1b
9:  API_LIT api_end2
    UNFRAME 64
END_FUNCTION lantern_api_spec

/*
 * The body of getForkSchedule (beacon-api.md, lantern_node_api_event), with the config of the view s4:
 * phase0, then each fork to gloas whose epoch is below 2^64 - 1. Locals: the fork, the previous
 * version, the version, the epoch.
 */
LOCAL_FUNCTION lantern_api_fork_schedule
    FRAME 32
    API_LIT api_o_open
    ld      t0, ApiView_config(s4)
    ld      t0, CONFIG_GENESIS_FORK_VERSION(t0)
    sd      zero, 0(sp)
    sd      t0, 8(sp)
    sd      t0, 16(sp)
    sd      zero, 24(sp)
    j       2f
1:  ld      t0, 0(sp)                       # the next fork: its version at 16 * fork - 8, its epoch at 16 * fork
    addi    t0, t0, 1
    sd      t0, 0(sp)
    li      t1, FORK_GLOAS
    bgtu    t0, t1, 9f
    slli    t0, t0, 4
    ld      t1, ApiView_config(s4)
    add     t0, t0, t1
    ld      t1, -8(t0)
    ld      t2, 0(t0)
    li      t3, -1
    beq     t2, t3, 1b
    sd      t1, 16(sp)
    sd      t2, 24(sp)
    API_LIT api_p_comma
    # {"previous_version":…,"current_version":…,"epoch":…}
2:  API_LIT api_o_entry
    addi    a0, sp, 8
    li      a1, 4
    call    lantern_api_qhex
    API_LIT api_k_current
    addi    a0, sp, 16
    li      a1, 4
    call    lantern_api_qhex
    API_LIT api_k_epoch
    ld      a0, 24(sp)
    call    lantern_api_qdec
    API_LIT api_end1
    ld      t0, 16(sp)                      # the next fork's previous version
    sd      t0, 8(sp)
    j       1b
9:  API_LIT api_o_end
    UNFRAME 32
END_FUNCTION lantern_api_fork_schedule

/* ---------------------------------------------------------------- Validators (beacon-api.md, lantern_node_api_event) */

.set API_ITEM_MAX, 576                      # the most bytes of an item and its comma

/* a0 = the API_STATUS_* of the validator at a0 at the epoch a1. A leaf. Uses t0-t3. */
LOCAL_FUNCTION lantern_api_validator_status
    UNWIND_END_PROLOGUE
    ld      t0, NODE_VALIDATOR_WITHDRAWABLE(a0)
    bgtu    t0, a1, 1f
    ld      t0, NODE_VALIDATOR_EFFECTIVE_BALANCE(a0)
    li      a0, API_STATUS_WITHDRAWAL_POSSIBLE
    bnez    t0, 9f
    li      a0, API_STATUS_WITHDRAWAL_DONE
    ret
1:  lbu     t2, NODE_VALIDATOR_SLASHED(a0)
    ld      t1, NODE_VALIDATOR_EXIT(a0)
    bgtu    t1, a1, 2f
    li      a0, API_STATUS_EXITED_UNSLASHED
    beqz    t2, 9f
    li      a0, API_STATUS_EXITED_SLASHED
    ret
2:  ld      t0, NODE_VALIDATOR_ACTIVATION(a0)
    bgtu    t0, a1, 4f
    li      t3, -1                          # active: exiting with an exit epoch below FAR_FUTURE_EPOCH
    li      a0, API_STATUS_ACTIVE_ONGOING
    beq     t1, t3, 9f
    li      a0, API_STATUS_ACTIVE_EXITING
    beqz    t2, 9f
    li      a0, API_STATUS_ACTIVE_SLASHED
    ret
4:  ld      t0, NODE_VALIDATOR_ELIGIBILITY(a0)
    li      t3, -1
    li      a0, API_STATUS_PENDING_QUEUED
    bne     t0, t3, 9f
    li      a0, API_STATUS_PENDING_INITIALIZED
9:  ret
END_FUNCTION lantern_api_validator_status

/*
 * The item of the validator a1 of the state a0: a2 0 for getStateValidators, 1 for the balances,
 * 2 for the identities, 3 for their SSZ (64 bytes). Locals: the validator, the index, the kind, the
 * balance, the epoch, then an SSZ item at 48.
 */
LOCAL_FUNCTION lantern_api_validator_item
    FRAME 112
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    PART    t0, t1, a0, NODE_STATE_BALANCES
    slli    t2, a1, 3
    add     t0, t0, t2
    ld      t0, 0(t0)
    sd      t0, 24(sp)
    ld      t0, NODE_STATE_SLOT(a0)
    li      t1, SLOTS_PER_EPOCH
    divu    t0, t0, t1
    sd      t0, 32(sp)
    PART    t0, t1, a0, NODE_STATE_VALIDATORS
    slli    t2, a1, 7                       # NODE_VALIDATOR_MEM
    add     t0, t0, t2
    sd      t0, 0(sp)
    li      t1, 3
    bne     a2, t1, 1f
    sd      a1, 48(sp)                      # SSZ: index, pubkey, activation_epoch
    addi    a0, sp, 56
    mv      a1, t0
    li      a2, 48
    call    lantern_copy
    ld      t0, 0(sp)
    ld      t0, NODE_VALIDATOR_ACTIVATION(t0)
    sd      t0, 104(sp)
    addi    a0, sp, 48
    li      a1, 64
    call    lantern_api_put
    UNFRAME 112
1:  API_LIT api_v_index
    ld      a0, 8(sp)
    call    lantern_api_qdec
    ld      t0, 16(sp)
    li      t1, 2
    beq     t0, t1, 2f
    API_LIT api_v_balance
    ld      a0, 24(sp)
    call    lantern_api_qdec
    ld      t0, 16(sp)
    bnez    t0, 9f
    API_LIT api_v_status
    ld      a0, 0(sp)
    ld      a1, 32(sp)
    call    lantern_api_validator_status
    ADDRESS t0, api_v_statuses
    li      t1, 24
    mul     t1, a0, t1
    add     t0, t0, t1
    lbu     a1, 0(t0)
    addi    a0, t0, 1
    call    lantern_api_put
    API_LIT api_v_validator
    ld      a0, 0(sp)
    li      a1, 48
    call    lantern_api_qhex
    API_LIT api_v_credentials
    ld      a0, 0(sp)
    addi    a0, a0, NODE_VALIDATOR_CREDENTIALS
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_v_effective
    ld      t0, 0(sp)
    ld      a0, NODE_VALIDATOR_EFFECTIVE_BALANCE(t0)
    call    lantern_api_qdec
    API_LIT api_v_slashed
    ld      t0, 0(sp)
    lbu     a0, NODE_VALIDATOR_SLASHED(t0)
    call    lantern_api_bool
    API_LIT api_v_eligibility
    ld      t0, 0(sp)
    ld      a0, NODE_VALIDATOR_ELIGIBILITY(t0)
    call    lantern_api_qdec
    API_LIT api_v_activation
    ld      t0, 0(sp)
    ld      a0, NODE_VALIDATOR_ACTIVATION(t0)
    call    lantern_api_qdec
    API_LIT api_v_exit
    ld      t0, 0(sp)
    ld      a0, NODE_VALIDATOR_EXIT(t0)
    call    lantern_api_qdec
    API_LIT api_v_withdrawable
    ld      t0, 0(sp)
    ld      a0, NODE_VALIDATOR_WITHDRAWABLE(t0)
    call    lantern_api_qdec
    API_LIT api_end2
    UNFRAME 112
    # identities
2:  API_LIT api_v_pubkey
    ld      a0, 0(sp)
    li      a1, 48
    call    lantern_api_qhex
    API_LIT api_v_activation
    ld      t0, 0(sp)
    ld      a0, NODE_VALIDATOR_ACTIVATION(t0)
    call    lantern_api_qdec
9:  API_LIT api_end1
    UNFRAME 112
END_FUNCTION lantern_api_validator_item

/* a0 = the index of the validator of the ValidatorRef in the ByteList a1 in the state a0, or 2^64 - 1. A leaf. Uses t0-t6, a1, a7. */
LOCAL_FUNCTION lantern_node_api_find_validator
    UNWIND_END_PROLOGUE
    ld      t0, 16(a1)
    li      t1, 64
    bne     t0, t1, 8f
    ld      t0, 8(a1)
    add     a1, a1, t0
    PART    t2, t3, a0, NODE_STATE_VALIDATORS
    ld      t0, 0(a1)
    li      t1, API_VALIDATOR_INDEX
    bne     t0, t1, 2f
    ld      a0, 8(a1)
    bgeu    a0, t3, 8f
    ret
2:  li      a0, 0
3:  bgeu    a0, t3, 8f
    li      t4, 0
31: add     t5, t2, t4
    ld      t5, 0(t5)
    add     t6, a1, t4
    ld      t6, ValidatorRef_pubkey(t6)
    bne     t5, t6, 4f
    addi    t4, t4, 8
    li      t0, 48
    bltu    t4, t0, 31b
    ret
4:  addi    t2, t2, NODE_VALIDATOR_MEM
    addi    a0, a0, 1
    j       3b
8:  li      a0, -1
    ret
END_FUNCTION lantern_node_api_find_validator

/*
 * The selection of a chunk of a validator stream (node.md, NODE_WORK_API_CHUNK), at the cursor at
 * NodeEvent_api + 16 of the event s5: +16 a bitmap, in the scratch a0, of the validators of the
 * state a1 that the ValidatorRef items of data a2 name (0 with no data); +24 the epoch of the
 * state's slot; +40 the count of the validators selected. getStateBuilders of the entry s4: of its
 * builders (lantern_node_builders at +48), +24 the finalized epoch. a0 = 0, or LANTERN_BUFFER_TOO_SMALL.
 * Locals: the scratch's next byte, its end, the validators, their count, the items, their count, the
 * table of the public keys, its mask, the bytes of a validator, data.
 */
LOCAL_FUNCTION lantern_node_api_validators_prep
    FRAME 80
    ld      t0, 0(a0)
    add     t0, a0, t0
    addi    t1, a0, 16
    sd      t1, 0(sp)
    sd      t0, 8(sp)
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_GET_STATE_BUILDERS
    bne     t0, t1, 10f
    sd      a1, 64(sp)                      # getStateBuilders: the state's builders; none before gloas
    sd      a2, 72(sp)
    mv      a0, a1
    addi    a1, s5, (NodeEvent_api + 16 + 48)
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_builders
    beqz    a0, 12f
    sd      zero, (NodeEvent_api + 16 + 48)(s5)   # the pre-Gloas empty view
    sd      zero, (NodeEvent_api + 16 + 56)(s5)
    sd      zero, (NodeEvent_api + 16 + 64)(s5)
12: ld      a2, 72(sp)
    ld      t3, 64(sp)
    LDQ     t1, t3, NODE_STATE_FINALIZED    # its epoch
    sd      t1, (NodeEvent_api + 16 + 24)(s5)
    ld      t1, (NodeEvent_api + 16 + 56)(s5)
    ld      t2, (NodeEvent_api + 16 + 64)(s5)
    li      t0, 0
    beqz    t1, 11f
    ld      t0, (NodeEvent_api + 16 + 48)(s5)
    add     t0, t3, t0                     # nonempty; local to this call
    j       11f
10: ld      t0, NODE_STATE_SLOT(a1)         # the epoch
    li      t1, SLOTS_PER_EPOCH
    divu    t0, t0, t1
    sd      t0, (NodeEvent_api + 16 + 24)(s5)
    PART    t0, t1, a1, NODE_STATE_VALIDATORS
    li      t2, NODE_VALIDATOR_MEM
11: sd      t0, 16(sp)
    sd      t1, 24(sp)
    sd      t2, 64(sp)
    sd      t1, (NodeEvent_api + 16 + 40)(s5)   # no items: every validator
    sd      zero, (NodeEvent_api + 16 + 16)(s5)
    beqz    a2, 90f
    ld      t0, 8(a2)                       # the items
    add     t0, a2, t0
    sd      t0, 32(sp)
    ld      t0, 16(a2)
    srli    t0, t0, 6
    sd      t0, 40(sp)
    ld      a1, 24(sp)                      # the bitmap: a bit for each validator
    addi    a1, a1, 63
    srli    a1, a1, 6
    slli    a1, a1, 3
    ld      a0, 0(sp)
    add     t0, a0, a1
    ld      t1, 8(sp)
    bgtu    t0, t1, 97f
    sd      t0, 0(sp)
    sd      a0, 72(sp)                     # bitmap borrow for this call
    mv      t0, a0
    ld      t1, NodeApi_op(s4)
    li      t2, API_OP_GET_STATE_BUILDERS
    bne     t1, t2, 13f
    li      t0, 16                         # builder cursor uses a scratch-relative offset
13: sd      t0, (NodeEvent_api + 16 + 16)(s5)
    ZERO_SPAN a0, a1, (8 + 80)
    ld      t4, 72(sp)   # index items: their bits; then count the public keys
    ld      t0, 32(sp)
    ld      t1, 40(sp)
    ld      t2, 24(sp)
    li      t3, 0
1:  beqz    t1, 3f
    ld      t5, 0(t0)
    li      t6, API_VALIDATOR_INDEX
    bne     t5, t6, 2f
    ld      t5, 8(t0)
    bgeu    t5, t2, 21f
    srli    t6, t5, 6
    slli    t6, t6, 3
    add     t6, t4, t6
    ld      a0, 0(t6)
    li      a1, 1
    sll     a1, a1, t5
    or      a0, a0, a1
    sd      a0, 0(t6)
    j       21f
2:  addi    t3, t3, 1
21: addi    t0, t0, 64
    addi    t1, t1, -1
    j       1b
3:  beqz    t3, 80f
    slli    t3, t3, 1                       # the table: the least power of two at least twice the keys
    li      t0, 1
31: bgeu    t0, t3, 32f
    slli    t0, t0, 1
    j       31b
32: addi    t1, t0, -1
    sd      t1, 56(sp)
    ld      a0, 0(sp)
    slli    a1, t0, 3
    add     t0, a0, a1
    ld      t1, 8(sp)
    bgtu    t0, t1, 97f
    sd      a0, 48(sp)
    ZERO_SPAN a0, a1, (8 + 80)
    ld      t0, 32(sp)                      # each public key item: its number + 1, at bytes 8 to 16 of the key
    ld      t1, 40(sp)
    ld      t2, 48(sp)
    ld      t3, 56(sp)
    li      t4, 0
4:  bgeu    t4, t1, 5f
    ld      t5, 0(t0)
    li      t6, API_VALIDATOR_PUBKEY
    bne     t5, t6, 42f
    ld      t5, (ValidatorRef_pubkey + 8)(t0)
41: and     t5, t5, t3
    slli    t6, t5, 3
    add     t6, t2, t6
    ld      a0, 0(t6)
    beqz    a0, 43f
    addi    t5, t5, 1
    j       41b
43: addi    a0, t4, 1
    sd      a0, 0(t6)
42: addi    t0, t0, 64
    addi    t4, t4, 1
    j       4b
5:  ld      t0, 16(sp)                      # each validator whose key the table holds: its bit
    li      t1, 0
    ld      t4, 72(sp)
    ld      a3, 24(sp)
51: bgeu    t1, a3, 80f
    ld      t5, 8(t0)
52: and     t5, t5, t3
    slli    t6, t5, 3
    add     t6, t2, t6
    ld      a0, 0(t6)
    beqz    a0, 59f
    addi    a0, a0, -1
    slli    a0, a0, 6
    ld      a1, 32(sp)
    add     a0, a1, a0
    addi    a0, a0, ValidatorRef_pubkey
    li      a1, 0
53: add     a2, t0, a1
    ld      a2, 0(a2)
    add     a4, a0, a1
    ld      a4, 0(a4)
    bne     a2, a4, 58f
    addi    a1, a1, 8
    li      a2, 48
    bltu    a1, a2, 53b
    srli    a2, t1, 6
    slli    a2, a2, 3
    add     a2, t4, a2
    ld      a4, 0(a2)
    li      a5, 1
    sll     a5, a5, t1
    or      a4, a4, a5
    sd      a4, 0(a2)
    j       59f
58: addi    t5, t5, 1
    j       52b
59: ld      a0, 64(sp)
    add     t0, t0, a0
    addi    t1, t1, 1
    j       51b
80: ld      t0, 24(sp)                      # the count: the bits set
    addi    t0, t0, 63
    srli    t0, t0, 6
    ld      t1, 72(sp)
    li      t2, 0
81: beqz    t0, 83f
    ld      t3, 0(t1)
    addi    t1, t1, 8
82: beqz    t3, 84f
    addi    t4, t3, -1
    and     t3, t3, t4
    addi    t2, t2, 1
    j       82b
84: addi    t0, t0, -1
    j       81b
83: sd      t2, (NodeEvent_api + 16 + 40)(s5)
90: li      a0, 0
    UNFRAME 80
97: li      a0, LANTERN_BUFFER_TOO_SMALL
    UNFRAME 80
END_FUNCTION lantern_node_api_validators_prep

/*
 * The items of the pending stream of the entry s4, of the state s3 (node.md, NODE_WORK_API_CHUNK),
 * from the index at NodeEvent_api + 16 of the event s5, at the writer's cursor s6 up to s8, with ,
 * between; then ]} once they are all written. a0 = 1 when whole, 0 when more is to come, 2 when the
 * state has no such list. Locals: lantern_node_pending's out, the kind.
 */
LOCAL_FUNCTION lantern_api_pending_json
    FRAME 32
    addi    a0, s4, NodeApi_op              # the kind of lantern_node_pending
    addi    a1, sp, 24
    call    lantern_api_pending_kind
    mv      a0, s3
    mv      a2, sp
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_pending
    bnez    a0, 7f
2:  ld      t0, (NodeEvent_api + 16)(s5)
    ld      t1, 8(sp)
    bgeu    t0, t1, 8f
    sub     t2, s8, s6                      # room for one more item
    li      t3, API_ITEM_MAX
    bltu    t2, t3, 9f
    beqz    t0, 3f
    API_LIT api_p_comma
3:  ld      t0, (NodeEvent_api + 16)(s5)
    ld      t1, 16(sp)
    mul     t0, t0, t1
    ld      t1, 0(sp)
    add     a0, t1, t0
    add     a0, s3, a0
    ld      a1, 24(sp)
    call    lantern_api_pending_item
    ld      t0, (NodeEvent_api + 16)(s5)
    addi    t0, t0, 1
    sd      t0, (NodeEvent_api + 16)(s5)
    j       2b
8:  API_LIT api_v_end
    li      a0, 1
    UNFRAME 32
9:  li      a0, 0
    UNFRAME 32
7:  li      a0, 2
    UNFRAME 32
END_FUNCTION lantern_api_pending_json

/*
 * The JSON of the pending item at a0 of the kind a1 (lantern_node_pending): a PendingDeposit, a
 * PendingPartialWithdrawal or a PendingConsolidation, from its SSZ fields. Locals: the item.
 */
LOCAL_FUNCTION lantern_api_pending_item
    FRAME 16
    sd      a0, 0(sp)
    li      t0, 3
    beq     a1, t0, 40f
    bgtu    a1, t0, 50f
    li      t0, 1
    beq     a1, t0, 20f
    bgtu    a1, t0, 30f
    # {"pubkey":…,"withdrawal_credentials":…,"amount":…,"signature":…,"slot":…}
    API_LIT api_q_pubkey
    ld      a0, 0(sp)
    li      a1, 48
    call    lantern_api_qhex
    API_LIT api_q_credentials
    ld      a0, 0(sp)
    addi    a0, a0, 48
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_q_amount
    ld      t0, 0(sp)
    ld      a0, 80(t0)
    call    lantern_api_qdec
    API_LIT api_q_signature
    ld      a0, 0(sp)
    addi    a0, a0, 88
    li      a1, 96
    call    lantern_api_qhex
    API_LIT api_q_slot
    ld      t0, 0(sp)
    ld      a0, 184(t0)
    call    lantern_api_qdec
    j       9f
    # {"validator_index":…,"amount":…,"withdrawable_epoch":…}
20: API_LIT api_q_validator
    ld      t0, 0(sp)
    ld      a0, 0(t0)
    call    lantern_api_qdec
    API_LIT api_q_amount
    ld      t0, 0(sp)
    ld      a0, 8(t0)
    call    lantern_api_qdec
    API_LIT api_q_withdrawable
    ld      t0, 0(sp)
    ld      a0, 16(t0)
    call    lantern_api_qdec
    j       9f
    # {"source_index":…,"target_index":…}
30: API_LIT api_q_source
    ld      t0, 0(sp)
    ld      a0, 0(t0)
    call    lantern_api_qdec
    API_LIT api_q_target
    ld      t0, 0(sp)
    ld      a0, 8(t0)
    call    lantern_api_qdec
    j       9f
    # {"weight":…,"withdrawal":{…},"proposer_index":…}
40: API_LIT api_q_weight
    ld      t0, 0(sp)
    ld      a0, 0(t0)
    call    lantern_api_qdec
    API_LIT api_q_withdrawal
    ld      a0, 0(sp)
    addi    a0, a0, 8
    li      a1, 4
    call    lantern_api_pending_item
    API_LIT api_h_proposer
    ld      t0, 0(sp)
    ld      a0, 48(t0)
    call    lantern_api_qdec
    j       9f
    # {"fee_recipient":…,"amount":…,"builder_index":…}
50: API_LIT api_q_fee_recipient
    ld      a0, 0(sp)
    li      a1, 20
    call    lantern_api_qhex
    API_LIT api_q_amount
    ld      t0, 0(sp)
    ld      a0, 24(t0)
    call    lantern_api_qdec
    API_LIT api_ev_builder_index
    ld      t0, 0(sp)
    ld      a0, 32(t0)
    call    lantern_api_qdec
9:  API_LIT api_end1
    UNFRAME 16
END_FUNCTION lantern_api_pending_item

/* The operation word and output kind word are separate buffers. Returns LANTERN_OK. */
LOCAL_FUNCTION lantern_api_pending_kind
    UNWIND_END_PROLOGUE
    ld      a2, 0(a0)
    li      a0, 2
    li      t0, API_OP_GET_PENDING_CONSOLIDATIONS
    beq     a2, t0, 9f
    addi    a0, a2, -(API_OP_GET_BUILDER_PENDING_PAYMENTS - 3)
    li      t0, API_OP_GET_BUILDER_PENDING_PAYMENTS
    bgeu    a2, t0, 9f
    addi    a0, a2, -API_OP_GET_PENDING_DEPOSITS
9:  sd      a0, 0(a1)
    li      a0, 0
    ret
END_FUNCTION lantern_api_pending_kind

/*
 * The SSZ bytes of the a2 builder pending items at a1, a3 bytes each in place (lantern_node_pending:
 * 56 a BuilderPendingPayment, 40 a BuilderPendingWithdrawal), to a0. In place an item has 4 bytes of
 * padding after its fee_recipient, which its SSZ bytes have not. a0 = the bytes written. Locals: the
 * count, the bytes in place, the bytes before the padding, the start.
 */
LOCAL_FUNCTION lantern_api_pending_ssz
    FRAME 32
    sd      a0, 24(sp)
1:  beqz    a2, 9f
    sd      a2, 0(sp)
    sd      a3, 8(sp)
    li      t0, 56                          # the bytes before the padding: 28 of a payment, 20 of a withdrawal
    li      a2, 28
    beq     a3, t0, 2f
    li      a2, 20
2:  sd      a2, 16(sp)
    call    lantern_copy
    addi    a1, a1, 4
    ld      a2, 8(sp)                       # the bytes after it
    ld      t0, 16(sp)
    sub     a2, a2, t0
    addi    a2, a2, -4
    call    lantern_copy
    ld      a2, 0(sp)
    ld      a3, 8(sp)
    addi    a2, a2, -1
    j       1b
9:  ld      t0, 24(sp)
    sub     a0, a0, t0
    UNFRAME 32
END_FUNCTION lantern_api_pending_ssz

/*
 * The items of the validator stream of the entry s4, of the state s3, from the cursor at
 * NodeEvent_api + 16 of the event s5 (+0 the next index, +8 the status bits, +16 the bitmap, +24
 * the epoch, +32 the items written), at the writer's cursor s6 up to s8; then ]} for JSON once they
 * are all written. a0 = 1 when whole, else 0. Locals: the kind, the validators' count.
 */
LOCAL_FUNCTION lantern_api_validators_json
    FRAME 32
    li      t0, 0                           # the kind: 0, 1 the balances, 2 the identities, 3 their SSZ
    ld      t1, NodeApi_op(s4)
    li      t2, API_OP_GET_STATE_VALIDATOR_BALANCES
    beq     t1, t2, 11f
    li      t2, API_OP_POST_STATE_VALIDATOR_BALANCES
    bne     t1, t2, 12f
11: li      t0, 1
12: li      t2, API_OP_POST_STATE_VALIDATOR_IDENTITIES
    bne     t1, t2, 13f
    li      t0, 2
    ld      t2, NodeApi_flags(s4)
    andi    t2, t2, API_STREAM_SSZ
    beqz    t2, 13f
    li      t0, 3
13: sd      t0, 0(sp)
    LDQ     t0, s3, NODE_STATE_VALIDATORS + 8
    sd      t0, 8(sp)
2:  ld      t1, (NodeEvent_api + 16)(s5)
    ld      t0, 8(sp)
    bgeu    t1, t0, 8f
    ld      t2, (NodeEvent_api + 16 + 16)(s5)   # with a bitmap: the next validator it names
    beqz    t2, 3f
    srli    t3, t1, 6
    slli    t3, t3, 3
    add     t3, t2, t3
    ld      t3, 0(t3)
    srl     t3, t3, t1
    bnez    t3, 21f
    addi    t1, t1, 64
    andi    t1, t1, -64
    sd      t1, (NodeEvent_api + 16)(s5)
    j       2b
21: li      t4, 0                           # its lowest set bit
22: andi    t5, t3, 1
    bnez    t5, 23f
    srli    t3, t3, 1
    addi    t4, t4, 1
    j       22b
23: add     t1, t1, t4
    sd      t1, (NodeEvent_api + 16)(s5)
3:  ld      t2, (NodeEvent_api + 16 + 8)(s5)    # with status bits: its status has its bit
    beqz    t2, 4f
    PART    t3, t4, s3, NODE_STATE_VALIDATORS
    slli    t5, t1, 7
    add     a0, t3, t5
    ld      a1, (NodeEvent_api + 16 + 24)(s5)
    call    lantern_api_validator_status
    ld      t2, (NodeEvent_api + 16 + 8)(s5)
    srl     t2, t2, a0
    andi    t2, t2, 1
    bnez    t2, 4f
    ld      t1, (NodeEvent_api + 16)(s5)
    addi    t1, t1, 1
    sd      t1, (NodeEvent_api + 16)(s5)
    j       2b
4:  sub     t0, s8, s6                      # room for one more item
    li      t1, API_ITEM_MAX
    bltu    t0, t1, 9f
    ld      t0, 0(sp)
    li      t1, 3
    beq     t0, t1, 5f
    ld      t0, (NodeEvent_api + 16 + 32)(s5)
    beqz    t0, 5f
    API_LIT api_p_comma
5:  ld      t0, (NodeEvent_api + 16 + 32)(s5)
    addi    t0, t0, 1
    sd      t0, (NodeEvent_api + 16 + 32)(s5)
    mv      a0, s3
    ld      a1, (NodeEvent_api + 16)(s5)
    ld      a2, 0(sp)
    call    lantern_api_validator_item
    ld      t1, (NodeEvent_api + 16)(s5)
    addi    t1, t1, 1
    sd      t1, (NodeEvent_api + 16)(s5)
    j       2b
8:  ld      t0, 0(sp)                       # all: ]} for JSON
    li      t1, 3
    beq     t0, t1, 81f
    sub     t0, s8, s6
    li      t1, 2
    bltu    t0, t1, 9f
    API_LIT api_v_end
81: li      a0, 1
    UNFRAME 32
9:  li      a0, 0
    UNFRAME 32
END_FUNCTION lantern_api_validators_json

/*
 * Read a portable 96-byte Builder and the finalized epoch word; write the API_BUILDER_* word.
 * a0 = builder, a1 = finalized epoch pointer, a2 = output. Return call status zero.
 */
LOCAL_FUNCTION lantern_api_builder_status
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, 88(a0)                      # withdrawable_epoch
    ld      t1, 80(a0)                      # deposit_epoch
    ld      t2, 0(a1)
    sltiu   t0, t0, -1                      # exited bit
    sltu    t1, t1, t2                      # finalized bit
    addi    t2, t0, -1                      # mask to clear active if exited
    and     t1, t1, t2
    slli    t0, t0, 1                       # API_BUILDER_EXITED is 2
    or      t1, t1, t0
    sd      t1, 0(a2)
    li      a0, 0
    ret
    .option pop
END_FUNCTION lantern_api_builder_status

/*
 * The item of the Builder at a0, of the index a1 and the API_BUILDER_* a2 (lantern_node_builders'
 * layout): {"index":…,"status":"<status>","builder":{"pubkey":…,"version":…,"execution_address":…,
 * "balance":…,"deposit_epoch":…,"withdrawable_epoch":…}}. Locals: the builder, the index, the status.
 */
LOCAL_FUNCTION lantern_api_builder_item
    FRAME 32
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    API_LIT api_v_index
    ld      a0, 8(sp)
    call    lantern_api_qdec
    API_LIT api_v_status
    ADDRESS t0, api_b_statuses
    ld      t1, 16(sp)
    slli    t1, t1, 3
    add     t0, t0, t1
    lbu     a1, 0(t0)
    addi    a0, t0, 1
    call    lantern_api_put
    API_LIT api_b_builder
    ld      a0, 0(sp)
    li      a1, 48
    call    lantern_api_qhex
    API_LIT api_b_version
    ld      t0, 0(sp)
    lbu     a0, 48(t0)
    call    lantern_api_qdec
    API_LIT api_b_address
    ld      a0, 0(sp)
    addi    a0, a0, 49
    li      a1, 20
    call    lantern_api_qhex
    API_LIT api_v_balance
    ld      t0, 0(sp)
    ld      a0, 72(t0)
    call    lantern_api_qdec
    API_LIT api_b_deposit
    ld      t0, 0(sp)
    ld      a0, 80(t0)
    call    lantern_api_qdec
    API_LIT api_v_withdrawable
    ld      t0, 0(sp)
    ld      a0, 88(t0)
    call    lantern_api_qdec
    API_LIT api_end2
    UNFRAME 32
END_FUNCTION lantern_api_builder_item

/*
 * The items of the builder stream of the entry s4 (getStateBuilders), from the cursor at
 * NodeEvent_api + 16 of the event s5 (+0 the next index, +8 the status bits,
 * +16 the scratch-relative bitmap offset or zero, +24 the finalized epoch, +32 the items
 * written, +48 the state-relative builders offset, +56 the count, +64 the stride).
 * The live state is s3 and scratch is a2. Write at s6 up to s8, ending with ]}.
 * Return a0 = 1 when whole, else 0.
 */
LOCAL_FUNCTION lantern_api_builders_json
    FRAME 32
    sd      a2, 16(sp)                     # the live scratch borrow
1:  ld      t1, (NodeEvent_api + 16)(s5)
    ld      t0, (NodeEvent_api + 16 + 56)(s5)
    bgeu    t1, t0, 8f
    ld      t2, (NodeEvent_api + 16 + 16)(s5)   # with a bitmap: the next builder it names
    beqz    t2, 2f
    ld      t3, 16(sp)
    add     t2, t3, t2
    srli    t3, t1, 6
    slli    t3, t3, 3
    add     t3, t2, t3
    ld      t3, 0(t3)
    srl     t3, t3, t1
    bnez    t3, 11f
    addi    t1, t1, 64
    andi    t1, t1, -64
    sd      t1, (NodeEvent_api + 16)(s5)
    j       1b
11: li      t4, 0                           # its lowest set bit
12: andi    t5, t3, 1
    bnez    t5, 13f
    srli    t3, t3, 1
    addi    t4, t4, 1
    j       12b
13: add     t1, t1, t4
    sd      t1, (NodeEvent_api + 16)(s5)
2:  ld      t0, (NodeEvent_api + 16 + 48)(s5)   # its status; with status bits, only one of a bit
    ld      t2, (NodeEvent_api + 16 + 64)(s5)
    mul     t2, t1, t2
    add     t2, t0, t2
    add     a0, s3, t2
    sd      a0, 0(sp)
    addi    a1, s5, (NodeEvent_api + 16 + 24)
    addi    a2, sp, 8
    call    lantern_api_builder_status
    bnez    a0, 9f
    ld      a0, 8(sp)
    ld      t2, (NodeEvent_api + 16 + 8)(s5)
    beqz    t2, 3f
    srl     t2, t2, a0
    andi    t2, t2, 1
    bnez    t2, 3f
    ld      t1, (NodeEvent_api + 16)(s5)
    addi    t1, t1, 1
    sd      t1, (NodeEvent_api + 16)(s5)
    j       1b
3:  sub     t0, s8, s6                      # room for one more item
    li      t1, API_ITEM_MAX
    bltu    t0, t1, 9f
    ld      t0, (NodeEvent_api + 16 + 32)(s5)
    beqz    t0, 4f
    API_LIT api_p_comma
4:  ld      t0, (NodeEvent_api + 16 + 32)(s5)
    addi    t0, t0, 1
    sd      t0, (NodeEvent_api + 16 + 32)(s5)
    ld      a0, 0(sp)
    ld      a1, (NodeEvent_api + 16)(s5)
    ld      a2, 8(sp)
    call    lantern_api_builder_item
    ld      t1, (NodeEvent_api + 16)(s5)
    addi    t1, t1, 1
    sd      t1, (NodeEvent_api + 16)(s5)
    j       1b
8:  sub     t0, s8, s6                      # all: ]}
    li      t1, 2
    bltu    t0, t1, 9f
    API_LIT api_v_end
    li      a0, 1
    UNFRAME 32
9:  li      a0, 0
    UNFRAME 32
END_FUNCTION lantern_api_builders_json

/*
 * The fields ,"head":…,"target":…,"source":…,"inactivity":…} of the 48-byte item a0 of
 * lantern_node_attestation_rewards, with ,"inclusion_delay":… before inactivity when the fork of
 * the entry s4 is phase0. Locals: the item.
 */
LOCAL_FUNCTION lantern_api_reward_fields
    FRAME 16
    sd      a0, 0(sp)
    API_LIT api_ar_head
    ld      t2, 0(sp)
    ld      a0, 0(t2)
    call    lantern_api_qint
    API_LIT api_ar_target
    ld      t2, 0(sp)
    ld      a0, 8(t2)
    call    lantern_api_qint
    API_LIT api_ar_source
    ld      t2, 0(sp)
    ld      a0, 16(t2)
    call    lantern_api_qint
    ld      t2, NodeApi_fork(s4)
    bnez    t2, 1f
    API_LIT api_ar_inclusion
    ld      t2, 0(sp)
    ld      a0, 24(t2)
    call    lantern_api_qdec
1:  API_LIT api_ar_inactivity
    ld      t2, 0(sp)
    ld      a0, 32(t2)
    call    lantern_api_qint
    API_LIT api_end1
    UNFRAME 16
END_FUNCTION lantern_api_reward_fields

.set API_REWARD_WINDOW, 256                 # the validators of one call of lantern_node_attestation_rewards
.set API_REWARD_ITEM_MAX, 256               # the room an item may take

/*
 * The items of getAttestationsRewards (beacon-api.md) of the entry s4, of the state s3, from the
 * cursor at NodeEvent_api + 16 of the event s5 (+0 the next step or validator, +16 the bitmap of
 * the ids, +32 the items written, +48 the part: 0 no totals yet, 1 the ideal items, 2 the
 * validators' items; +56 the totals; +584 the node's config; +592 the chunk's scratch), at the
 * writer's cursor s6 up to s8; then ]}} once all are written. a0 = 1 when whole, 0 when more is to
 * come, 2 for a state the functions refuse, 3 for a scratch too small. Locals: 0 the cursor, 8 the
 * window's items, 16 its first validator, 24 its count, 32 a value, 40 an ideal item (48).
 */
LOCAL_FUNCTION lantern_api_rewards_json
    FRAME 96
    ADDQ    t0, s5, NodeEvent_api + 16
    sd      t0, 0(sp)
    ld      t1, 48(t0)
    li      t2, 2
    beq     t1, t2, 5f
    li      t2, 1
    beq     t1, t2, 3f
    mv      a0, s3                          # the first chunk: the totals, as process_epoch has them
    ld      a1, 584(t0)
    li      a2, 1
    ld      a3, 592(t0)
    addi    a4, t0, 56
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_reward_totals
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 93f
    bnez    a0, 92f
    ld      t0, 0(sp)
    li      t1, 1
    sd      t1, 48(t0)
    sd      t1, 0(t0)
    sd      zero, 32(t0)
3:  ld      t0, 0(sp)                       # the ideal items: each effective balance step
    ld      t1, 0(t0)
    li      t2, EFFECTIVE_BALANCE_INCREMENT
    mul     t1, t1, t2
    ld      t2, (56 + 72)(t0)
    bgtu    t1, t2, 4f
    sub     t2, s8, s6
    li      t3, API_REWARD_ITEM_MAX
    bltu    t2, t3, 90f
    sd      t1, 32(sp)
    addi    a0, t0, 56
    mv      a1, t1
    addi    a2, sp, 40
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_ideal_reward
    ld      t0, 0(sp)
    ld      t1, 0(t0)
    li      t2, 1
    beq     t1, t2, 31f
    API_LIT api_p_comma
31: API_LIT api_ar_eb
    ld      a0, 32(sp)
    call    lantern_api_qdec
    addi    a0, sp, 40
    call    lantern_api_reward_fields
    ld      t0, 0(sp)
    ld      t1, 0(t0)
    addi    t1, t1, 1
    sd      t1, 0(t0)
    j       3b
4:  sub     t2, s8, s6                      # then the validators
    li      t3, 32
    bltu    t2, t3, 90f
    API_LIT api_ar_total
    ld      t0, 0(sp)
    li      t1, 2
    sd      t1, 48(t0)
    sd      zero, 0(t0)
    sd      zero, 32(t0)
5:  ld      t0, 0(sp)                       # a window of validators from the next
    ld      t1, 0(t0)
    LDQ     t2, s3, NODE_STATE_VALIDATORS + 8
    bgeu    t1, t2, 8f
    sub     t2, t2, t1
    li      t3, API_REWARD_WINDOW
    bleu    t2, t3, 51f
    mv      t2, t3
51: sd      t1, 16(sp)
    sd      t2, 24(sp)
    ld      a5, 592(t0)                     # its items at the end of the chunk's scratch
    ld      t3, 0(a5)
    li      t4, 48
    mul     t4, t2, t4
    bltu    t3, t4, 93f
    sub     t3, t3, t4
    sd      t3, 0(a5)
    add     a6, a5, t3
    sd      a6, 8(sp)
    mv      a0, s3
    ld      a1, 584(t0)
    addi    a2, t0, 56
    ld      a3, 16(sp)
    ld      a4, 24(sp)
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_attestation_rewards
    ld      t0, 0(sp)                       # the scratch's size again
    ld      a5, 592(t0)
    ld      t3, 0(a5)
    ld      t2, 24(sp)
    li      t4, 48
    mul     t4, t2, t4
    add     t3, t3, t4
    sd      t3, 0(a5)
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 93f
    bnez    a0, 92f
    sd      zero, 32(sp)
6:  ld      t1, 32(sp)                      # each validator of the window: named by the ids, or with none eligible
    ld      t2, 24(sp)
    bgeu    t1, t2, 7f
    ld      t3, 16(sp)
    add     t3, t3, t1
    li      t4, 48
    mul     t4, t1, t4
    ld      t5, 8(sp)
    add     t4, t5, t4
    ld      t0, 0(sp)
    ld      t5, 16(t0)
    beqz    t5, 61f
    srli    a0, t3, 6
    slli    a0, a0, 3
    add     a0, t5, a0
    ld      a0, 0(a0)
    srl     a0, a0, t3
    andi    a0, a0, 1
    beqz    a0, 69f
    j       62f
61: ld      a0, 40(t4)
    beqz    a0, 69f
62: sub     a0, s8, s6
    li      a1, API_REWARD_ITEM_MAX
    bltu    a0, a1, 68f
    ld      a0, 32(t0)
    addi    a1, a0, 1
    sd      a1, 32(t0)
    beqz    a0, 63f
    API_LIT api_p_comma
63: API_LIT api_q_validator
    ld      a0, 16(sp)
    ld      t1, 32(sp)
    add     a0, a0, t1
    call    lantern_api_qdec
    ld      t1, 32(sp)
    li      t4, 48
    mul     t4, t1, t4
    ld      a0, 8(sp)
    add     a0, a0, t4
    call    lantern_api_reward_fields
69: ld      t1, 32(sp)
    addi    t1, t1, 1
    sd      t1, 32(sp)
    j       6b
68: ld      t1, 16(sp)                      # no room: the next chunk goes on from this validator
    ld      t2, 32(sp)
    add     t1, t1, t2
    ld      t0, 0(sp)
    sd      t1, 0(t0)
    j       90f
7:  ld      t1, 16(sp)
    ld      t2, 24(sp)
    add     t1, t1, t2
    ld      t0, 0(sp)
    sd      t1, 0(t0)
    j       5b
8:  sub     t2, s8, s6                      # all: ]}}
    li      t3, 4
    bltu    t2, t3, 90f
    API_LIT api_ar_end
    li      a0, 1
    UNFRAME 96
90: li      a0, 0
    UNFRAME 96
92: li      a0, 2
    UNFRAME 96
93: li      a0, 3
    UNFRAME 96
END_FUNCTION lantern_api_rewards_json

/*
 * a0 = the epoch of getEpochCommittees of the route a0 and the state of the view a1 (beacon-api.md,
 * lantern_node_api_event), or 2^64 - 1 for 400: an epoch above the state's + 1, one whose seed's RANDAO mix the
 * state no longer holds, or a slot of another epoch. A leaf. Uses t0-t4.
 */
LOCAL_FUNCTION lantern_node_api_committees_check
    UNWIND_END_PROLOGUE
    ld      t0, ApiView_head_slot(a1)       # the state's epoch at t0, the epoch at t1
    li      t2, SLOTS_PER_EPOCH
    divu    t0, t0, t2
    mv      t1, t0
    ld      t3, ApiRoute_present(a0)
    srli    t4, t3, API_PARAM_EPOCH
    andi    t4, t4, 1
    beqz    t4, 1f
    ld      t1, ApiRoute_epoch(a0)
1:  addi    t2, t0, 1                       # at most the state's epoch + 1
    bgtu    t1, t2, 8f
    li      t4, EPOCHS_PER_HISTORICAL_VECTOR    # epoch - MIN_SEED_LOOKAHEAD - 1 at least epoch + 1 - EPOCHS_PER_HISTORICAL_VECTOR, each 0 when below
    bltu    t2, t4, 11f
    sub     t2, t2, t4
    j       12f
11: li      t2, 0
12: li      t4, MIN_SEED_LOOKAHEAD + 1
    bltu    t1, t4, 13f
    sub     t4, t1, t4
    j       14f
13: li      t4, 0
14: bltu    t4, t2, 8f
    srli    t4, t3, API_PARAM_SLOT          # a slot of the epoch
    andi    t4, t4, 1
    beqz    t4, 2f
    ld      t4, ApiRoute_slot(a0)
    li      t2, SLOTS_PER_EPOCH
    divu    t4, t4, t2
    bne     t4, t1, 8f
2:  mv      a0, t1
    ret
8:  li      a0, -1
    ret
END_FUNCTION lantern_node_api_committees_check

/*
 * The cursor of the getEpochCommittees stream of the entry a0, for the route a1 and the epoch a2
 * (node.md, NODE_EV_API): the first slot at 0, the first index at 8, the epoch at 24, the slot and
 * the index asked at 40 and 48 (2^64 - 1 for none). A leaf. Uses t0-t3.
 */
LOCAL_FUNCTION lantern_node_api_committees_cursor
    UNWIND_END_PROLOGUE
    sd      a2, (NodeApi_cursor + 24)(a0)
    li      t0, SLOTS_PER_EPOCH
    mul     t0, a2, t0
    li      t1, -1
    ld      t2, ApiRoute_present(a1)
    srli    t3, t2, API_PARAM_SLOT
    andi    t3, t3, 1
    beqz    t3, 1f
    ld      t0, ApiRoute_slot(a1)
    mv      t1, t0
1:  sd      t0, NodeApi_cursor(a0)
    sd      t1, (NodeApi_cursor + 40)(a0)
    li      t0, 0
    li      t1, -1
    srli    t3, t2, API_PARAM_INDEX
    andi    t3, t3, 1
    beqz    t3, 2f
    ld      t0, ApiRoute_index(a1)
    mv      t1, t0
2:  sd      t0, (NodeApi_cursor + 8)(a0)
    sd      t1, (NodeApi_cursor + 48)(a0)
    ret
END_FUNCTION lantern_node_api_committees_cursor

/*
 * A chunk's start of a getEpochCommittees stream (node.md, NODE_WORK_API_CHUNK), at the cursor at
 * NodeEvent_api + 16 of the event s5: +56 get_committee_count_per_slot of the state a1 at the epoch
 * at +24; +72 the scratch a0 and +80 the CommitteeCache of the node a2, for lantern_api_committees_json. a0 =
 * 0; 400 for an index asked at or past the count, in the first chunk; LANTERN_BUFFER_TOO_SMALL for a
 * scratch with no room for a committee and lantern_get_beacon_committee; else the status of the
 * count. Locals: the epoch, the count, the state.
 */
LOCAL_FUNCTION lantern_node_api_committees_prep
    FRAME 32
    sd      a0, (NodeEvent_api + 16 + 72)(s5)
    sd      a1, 16(sp)
    ld      t0, (NodeEvent_api + 16 + 24)(s5)
    sd      t0, 0(sp)
    mv      a3, a0
    mv      a0, a1
    mv      a1, sp
    LDQ     a2, a2, Node_config + CONFIG_COMMITTEE_CACHE
    sd      a2, (NodeEvent_api + 16 + 80)(s5)
    addi    a4, sp, 8
    ld      t6, NodeApi_fork(s4)
    FORK_CALL get_committee_count_per_slot
    bnez    a0, 9f
    ld      t0, 8(sp)                       # the count
    sd      t0, (NodeEvent_api + 16 + 56)(s5)
    ld      t1, 16(sp)                      # the scratch: 16, a committee's list, then S(2)
    LDQ     t1, t1, NODE_STATE_VALIDATORS + 8
    li      t2, SLOTS_PER_EPOCH
    mul     t2, t0, t2
    divu    t2, t1, t2
    addi    t2, t2, 1
    slli    t2, t2, 3
    addi    t2, t2, (16 + LIST_FIXED)
    slli    t1, t1, 3
    addi    t1, t1, LIST_FIXED
    slli    t1, t1, 1
    add     t2, t2, t1
    li      t1, LANTERN_SCRATCH_FIXED
    add     t2, t2, t1
    ld      t1, (NodeEvent_api + 16 + 72)(s5)
    ld      t1, 0(t1)
    bltu    t1, t2, 97f
    ld      t1, (NodeEvent_api + 8)(s5)     # the first chunk: an index at or past the count, 400
    andi    t1, t1, API_STREAM_STARTED
    bnez    t1, 8f
    ld      t1, (NodeEvent_api + 16 + 48)(s5)
    li      t2, -1
    beq     t1, t2, 8f
    bltu    t1, t0, 8f
    li      a0, 400
    UNFRAME 32
8:  li      a0, 0
9:  UNFRAME 32
97: li      a0, LANTERN_BUFFER_TOO_SMALL
    UNFRAME 32
END_FUNCTION lantern_node_api_committees_prep

/*
 * The items of the getEpochCommittees stream of the entry s4, of the state s3, from the cursor at
 * NodeEvent_api + 16 of the event s5 (+0 the slot, +8 the index, +16 the member, +24 the epoch, +32
 * the items written, +40 and +48 the slot and the index asked or 2^64 - 1, +56 the committees per
 * slot, +64 1 within an item, +72 the scratch, +80 the CommitteeCache), at the writer's cursor s6 up
 * to s8; then ]} once they are all written. a0 = 1 when whole, 0 when more is to come, 2 when a
 * committee fails. Locals: the slot, the index, the committee's list.
 */
LOCAL_FUNCTION lantern_api_committees_json
    FRAME 32
1:  ld      t0, (NodeEvent_api + 16)(s5)    # the slot and the index
    ld      t1, (NodeEvent_api + 16 + 8)(s5)
    ld      t2, (NodeEvent_api + 16 + 40)(s5)   # the last slot: the one asked, else the epoch's last
    li      t3, -1
    bne     t2, t3, 2f
    ld      t2, (NodeEvent_api + 16 + 24)(s5)
    addi    t2, t2, 1
    li      t4, SLOTS_PER_EPOCH
    mul     t2, t2, t4
    addi    t2, t2, -1
2:  bgtu    t0, t2, 8f
    ld      t2, (NodeEvent_api + 16 + 48)(s5)   # the end of the indices: past the one asked, else the count
    ld      t4, (NodeEvent_api + 16 + 56)(s5)
    beq     t2, t3, 21f
    addi    t4, t2, 1
21: bltu    t1, t4, 3f
    addi    t0, t0, 1                       # the slot's committees are written: the next slot
    li      t1, 0
    beq     t2, t3, 22f
    mv      t1, t2
22: sd      t0, (NodeEvent_api + 16)(s5)
    sd      t1, (NodeEvent_api + 16 + 8)(s5)
    j       1b
3:  ld      t2, (NodeEvent_api + 16 + 64)(s5)
    bnez    t2, 4f
    sub     t2, s8, s6                      # the item's head: {"index":…,"slot":…,"validators":[
    li      t3, 80
    bltu    t2, t3, 9f
    ld      t2, (NodeEvent_api + 16 + 32)(s5)
    beqz    t2, 31f
    API_LIT api_p_comma
31: ld      t2, (NodeEvent_api + 16 + 32)(s5)
    addi    t2, t2, 1
    sd      t2, (NodeEvent_api + 16 + 32)(s5)
    li      t2, 1
    sd      t2, (NodeEvent_api + 16 + 64)(s5)
    sd      zero, (NodeEvent_api + 16 + 16)(s5)
    API_LIT api_v_index
    ld      a0, (NodeEvent_api + 16 + 8)(s5)
    call    lantern_api_qdec
    API_LIT api_c_slot
    ld      a0, (NodeEvent_api + 16)(s5)
    call    lantern_api_qdec
    API_LIT api_c_validators
4:  ld      t0, (NodeEvent_api + 16)(s5)    # the committee, in a list after 16 bytes of the scratch
    sd      t0, 0(sp)
    ld      t0, (NodeEvent_api + 16 + 8)(s5)
    sd      t0, 8(sp)
    LDQ     t0, s3, NODE_STATE_VALIDATORS + 8
    ld      t1, (NodeEvent_api + 16 + 56)(s5)
    li      t2, SLOTS_PER_EPOCH
    mul     t1, t1, t2
    divu    t0, t0, t1
    addi    t0, t0, 1
    slli    t0, t0, 3
    addi    t0, t0, LIST_FIXED
    ld      t1, (NodeEvent_api + 16 + 72)(s5)
    addi    t2, t1, 16
    sd      t0, 0(t2)
    li      t3, LIST_FIXED
    sd      t3, LIST_OFFSET(t2)
    sd      zero, LIST_COUNT(t2)
    sd      t2, 16(sp)
    addi    t3, t0, 16
    add     a4, t1, t3
    ld      t4, 0(t1)
    sub     t4, t4, t3
    sd      t4, 0(a4)
    mv      a0, s3
    mv      a1, sp
    addi    a2, sp, 8
    ld      a3, (NodeEvent_api + 16 + 80)(s5)
    mv      a5, t2
    ld      t6, NodeApi_fork(s4)
    FORK_CALL get_beacon_committee
    bnez    a0, 7f
41: ld      t0, (NodeEvent_api + 16 + 16)(s5)   # its members from the one at +16
    ld      t1, 16(sp)
    ld      t2, LIST_COUNT(t1)
    bgeu    t0, t2, 5f
    sub     t2, s8, s6
    li      t3, 24
    bltu    t2, t3, 9f
    beqz    t0, 42f
    API_LIT api_p_comma
42: ld      t0, (NodeEvent_api + 16 + 16)(s5)
    ld      t1, 16(sp)
    slli    t2, t0, 3
    add     t1, t1, t2
    ld      a0, LIST_FIXED(t1)
    addi    t0, t0, 1
    sd      t0, (NodeEvent_api + 16 + 16)(s5)
    call    lantern_api_qdec
    j       41b
5:  sub     t2, s8, s6                      # the item's end: ]}
    li      t3, 2
    bltu    t2, t3, 9f
    API_LIT api_v_end
    sd      zero, (NodeEvent_api + 16 + 64)(s5)
    ld      t1, (NodeEvent_api + 16 + 8)(s5)
    addi    t1, t1, 1
    sd      t1, (NodeEvent_api + 16 + 8)(s5)
    j       1b
7:  li      a0, 2
    UNFRAME 32
8:  sub     t2, s8, s6                      # all: ]}
    li      t3, 2
    bltu    t2, t3, 9f
    API_LIT api_v_end
    li      a0, 1
    UNFRAME 32
9:  li      a0, 0
    UNFRAME 32
END_FUNCTION lantern_api_committees_json

/*
 * a0 = the new id of a NODE_ACT_BYTES_PUT of the ValidatorRef items of the validator operation of
 * the route a0 (getStateValidator: its validator_id), or 0 with none (node.md, NODE_EV_API).
 * Locals: a ByteList head whose offset reaches the items.
 */
LOCAL_FUNCTION lantern_node_api_ids
    FRAME 32
    ld      t0, ApiRoute_op(a0)
    li      t1, API_OP_GET_STATE_VALIDATOR
    bne     t0, t1, 1f
    addi    t0, a0, ApiRoute_validator
    li      t1, 64
    j       2f
1:  ld      t0, ApiRoute_list(a0)
    add     t0, a0, t0
    ld      t1, (ApiRoute_list + 8)(a0)
    slli    t1, t1, 6
    bnez    t1, 2f
    li      a0, 0
    UNFRAME 32
2:  sub     t0, t0, sp
    sd      t1, 0(sp)
    sd      t0, 8(sp)
    sd      t1, 16(sp)
    mv      a0, sp
    call    lantern_node_put
    UNFRAME 32
END_FUNCTION lantern_node_api_ids

# getNodeVersionV2 of the view s4: {"data":{"beacon_node":{"code":"LN","name":…,"version":…,"commit":…}}},
# the name and the version the version text before and after its first "/". Locals: the name's length.
LOCAL_FUNCTION lantern_api_version_v2_body
    FRAME 16
    ld      t0, ApiView_version(s4)         # the name: the text up to its first "/"
    addi    t1, s4, ApiView_version + 8
    li      t2, 0
    li      t4, 0x2f
1:  bgeu    t2, t0, 2f
    add     t3, t1, t2
    lbu     t3, 0(t3)
    beq     t3, t4, 2f
    addi    t2, t2, 1
    j       1b
2:  sd      t2, 0(sp)
    API_LIT api_nv_name
    addi    a0, s4, ApiView_version + 8
    ld      a1, 0(sp)
    call    lantern_api_put
    # the version: the rest after the "/", empty with none
    API_LIT api_nv_version
    ld      t2, 0(sp)
    ld      t0, ApiView_version(s4)
    addi    t2, t2, 1
    bleu    t2, t0, 3f
    mv      t2, t0
3:  addi    a0, s4, ApiView_version + 8
    add     a0, a0, t2
    sub     a1, t0, t2
    call    lantern_api_put
    # the commit: its 4 bytes
    API_LIT api_nv_commit
    addi    a0, s4, ApiView_commit
    li      a1, 4
    call    lantern_api_qhex
    API_LIT api_end3
    UNFRAME 16
END_FUNCTION lantern_api_version_v2_body

LOCAL_FUNCTION lantern_api_body
    FRAME 16
    sd      a0, 0(sp)
    li      t0, API_BODY_ERROR
    bne     s10, t0, 1f
    # {"code":<n>,"message":"<m>"}
    API_LIT api_e_code
    ld      t0, 0(sp)
    ld      a0, 0(t0)
    call    lantern_api_dec
    API_LIT api_e_message
    ld      t0, 0(sp)
    ld      a0, 0(t0)
    call    lantern_api_code
    li      a1, 24
    call    lantern_api_code_text
    API_LIT api_e_end
    UNFRAME 16
1:  li      t0, API_OP_GET_LIGHT_CLIENT_UPDATES_BY_RANGE
    bne     s10, t0, 102f
    call    lantern_api_lc_updates_body
    UNFRAME 16
102: addi   t0, s10, -API_OP_GET_LIGHT_CLIENT_BOOTSTRAP   # the light client reads: SSZ, or {"version":…,"data":…}
    li      t1, API_OP_GET_LIGHT_CLIENT_OPTIMISTIC_UPDATE - API_OP_GET_LIGHT_CLIENT_BOOTSTRAP
    bgtu    t0, t1, 10f
    LDQ     t0, s4, ApiView_lc_json
    bnez    t0, 101f
    LDQ     t0, s4, ApiView_lc_bytes
    ld      t1, 8(t0)
    add     a0, t0, t1
    ld      a1, 16(t0)
    call    lantern_api_put
    UNFRAME 16
101: API_LIT api_j_version
    ld      a0, ApiView_fork(s4)
    call    lantern_api_fork_name
    API_LIT api_g_data
    LDQ     t0, s4, ApiView_lc_json
    ld      t1, 8(t0)
    add     a0, t0, t1
    ld      a1, 16(t0)
    call    lantern_api_put
    API_LIT api_end1
    UNFRAME 16
10: li      t0, API_OP_SUBMIT_POOL_BLS_TO_EXECUTION_CHANGE
    beq     s10, t0, 101f
    li      t0, API_OP_SUBMIT_PROPOSER_PREFERENCES
    bne     s10, t0, 11f
    # {"code":400,"message":"BAD_REQUEST","failures":[…]}: s4 the event of the work, or the local entry of submitProposerPreferences
101:
    API_LIT api_e_code
    ld      t0, 0(sp)
    ld      a0, 0(t0)
    call    lantern_api_dec
    API_LIT api_e_message
    ld      t0, 0(sp)
    ld      a0, 0(t0)
    call    lantern_api_code
    li      a1, 24
    call    lantern_api_code_text
    API_LIT api_f_list
    li      t0, API_OP_SUBMIT_POOL_BLS_TO_EXECUTION_CHANGE
    bne     s10, t0, 103f
    call    lantern_api_failures
    UNFRAME 16
103: call   lantern_api_failure_bits
    UNFRAME 16
11: li      t0, API_OP_GET_PEERS
    bne     s10, t0, 116f
    call    lantern_api_peers_body
    UNFRAME 16
116: li     t0, API_OP_GET_PEER
    bne     s10, t0, 117f
    API_LIT api_pe_data
    LDQ     a0, s4, ApiView_peer
    call    lantern_api_peer_item
    API_LIT api_end1
    UNFRAME 16
117: li     t0, API_OP_GET_DEBUG_CHAIN_HEADS_V2
    bne     s10, t0, 110f
    call    lantern_api_heads_body
    UNFRAME 16
110: li     t0, API_OP_GET_DEBUG_FORK_CHOICE
    bne     s10, t0, 116f
    call    lantern_api_fork_choice_body
    UNFRAME 16
116: li     t0, API_OP_GET_DEBUG_FORK_CHOICE_V2
    bne     s10, t0, 115f
    call    lantern_api_fork_choice_v2_body
    UNFRAME 16
115: li     t0, API_OP_GET_STATE_RANDAO
    beq     s10, t0, 113f
    li      t0, API_OP_GET_STATE_PTC
    beq     s10, t0, 113f
    li      t0, API_OP_GET_EPOCH_SYNC_COMMITTEES
    beq     s10, t0, 113f
    li      t0, API_OP_GET_PROPOSER_LOOKAHEAD
    bne     s10, t0, 114f
113: ld     a0, 0(sp)                       # the state reads
    call    lantern_api_state_read_body
    UNFRAME 16
114: li     t0, API_OP_PRODUCE_PAYLOAD_ATTESTATION_DATA
    bne     s10, t0, 1141f
    ld      t0, 0(sp)                       # producePayloadAttestationData: SSZ its 42 bytes
    ld      t0, 8(t0)
    andi    t0, t0, API_R_SSZ
    beqz    t0, 1142f
    ADDQ    a0, s4, ApiView_att
    li      a1, 42
    call    lantern_api_put
    UNFRAME 16
    # {"version":"<fork>","data":{"beacon_block_root":…,"slot":…,"payload_present":…,"blob_data_available":…}}
1142: API_LIT api_pa_version
    ld      a0, ApiView_fork(s4)
    call    lantern_api_fork_name
    API_LIT api_g_data
    API_LIT api_pd_root
    ADDQ    a0, s4, ApiView_att
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_c_slot
    LDQ     a0, s4, ApiView_att + 32
    call    lantern_api_qdec
    API_LIT api_pd_present
    ADDQ    t0, s4, ApiView_att + 40
    lbu     a0, 0(t0)
    call    lantern_api_bool
    API_LIT api_pd_available
    ADDQ    t0, s4, ApiView_att + 41
    lbu     a0, 0(t0)
    call    lantern_api_bool
    API_LIT api_end2
    UNFRAME 16
1141: li    t0, API_OP_PRODUCE_ATTESTATION_DATA
    bne     s10, t0, 12f
    ld      t0, 0(sp)                       # SSZ: its 128 bytes
    ld      t0, 8(t0)
    andi    t0, t0, API_R_SSZ
    beqz    t0, 13f
    ADDQ    a0, s4, ApiView_att
    li      a1, 128
    call    lantern_api_put
    UNFRAME 16
    # {"data":{"slot":…,"index":…,"beacon_block_root":…,"source":…,"target":…}}
13: API_LIT api_a_slot
    LDQ     a0, s4, ApiView_att
    call    lantern_api_qdec
    API_LIT api_a_index
    LDQ     a0, s4, ApiView_att + 8
    call    lantern_api_qdec
    API_LIT api_a_root
    ADDQ    a0, s4, ApiView_att + 16
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_a_source
    ADDQ    a0, s4, ApiView_att + 48
    call    lantern_api_checkpoint
    API_LIT api_a_target
    ADDQ    a0, s4, ApiView_att + 88
    call    lantern_api_checkpoint
    API_LIT api_end2
    UNFRAME 16
12: li      t0, API_OP_GET_NETWORK_IDENTITY
    bne     s10, t0, 2f
    API_LIT api_i_peer_id
    addi    a0, s4, ApiView_peer_id
    call    lantern_api_text
    API_LIT api_i_enr
    addi    a0, s4, ApiView_enr
    call    lantern_api_text
    API_LIT api_i_p2p
    ld      t0, ApiView_p2p_address(s4)
    beqz    t0, 14f
    addi    a0, s4, ApiView_p2p_address
    call    lantern_api_text
14: API_LIT api_i_discovery
    ld      t0, ApiView_discovery_address(s4)
    beqz    t0, 15f
    addi    a0, s4, ApiView_discovery_address
    call    lantern_api_text
15: API_LIT api_i_seq
    ld      a0, ApiView_seq_number(s4)
    call    lantern_api_qdec
    API_LIT api_i_attnets
    addi    a0, s4, ApiView_attnets
    li      a1, 8
    call    lantern_api_qhex
    ld      t0, ApiView_fork(s4)
    li      t1, FORK_ALTAIR
    bltu    t0, t1, 16f
    API_LIT api_i_syncnets
    addi    a0, s4, ApiView_syncnets
    li      a1, 1
    call    lantern_api_qhex
    ld      t0, ApiView_fork(s4)
    li      t1, FORK_FULU
    bltu    t0, t1, 16f
    API_LIT api_i_cgc
    ld      a0, ApiView_custody_group_count(s4)
    call    lantern_api_qdec
16: API_LIT api_end3
    UNFRAME 16
2:  li      t0, API_OP_GET_NODE_VERSION
    bne     s10, t0, 21f
    API_LIT api_v_version
    addi    a0, s4, ApiView_version
    call    lantern_api_text
    API_LIT api_end2
    UNFRAME 16
21: li      t0, API_OP_GET_NODE_VERSION_V2
    bne     s10, t0, 3f
    call    lantern_api_version_v2_body
    UNFRAME 16
3:  li      t0, API_OP_GET_SYNCING_STATUS
    bne     s10, t0, 4f
    API_LIT api_s_head
    ld      a0, ApiView_head_slot(s4)
    call    lantern_api_qdec
    API_LIT api_s_distance
    ld      t0, ApiView_current_slot(s4)
    ld      t1, ApiView_head_slot(s4)
    li      a0, 0
    bltu    t0, t1, 31f
    sub     a0, t0, t1
31: call    lantern_api_qdec
    API_LIT api_s_syncing
    ld      a0, ApiView_is_syncing(s4)
    call    lantern_api_bool
    API_LIT api_s_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_s_offline
    ld      a0, ApiView_el_offline(s4)
    call    lantern_api_bool
    API_LIT api_end2
    UNFRAME 16
4:  li      t0, API_OP_GET_PEER_COUNT
    bne     s10, t0, 5f
    API_LIT api_c_connected
    ld      a0, ApiView_peers(s4)
    call    lantern_api_qdec
    API_LIT api_c_end
    UNFRAME 16
5:  li      t0, API_OP_GET_GENESIS
    bne     s10, t0, 6f
    API_LIT api_g_time
    ld      a0, ApiView_genesis_time(s4)
    call    lantern_api_qdec
    API_LIT api_g_root
    addi    a0, s4, ApiView_genesis_validators_root
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_g_version
    addi    a0, s4, ApiView_genesis_fork_version
    li      a1, 4
    call    lantern_api_qhex
    API_LIT api_end2
    UNFRAME 16
6:  li      t0, API_OP_GET_BLOCK_HEADER
    bne     s10, t0, 7f
    API_LIT api_x_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, ApiView_head_finalized(s4)
    call    lantern_api_bool
    API_LIT api_x_data
    API_LIT api_h_root
    addi    a0, s4, ApiView_head_root
    li      a1, 32
    call    lantern_api_qhex
    ld      a0, ApiView_head_slot(s4)
    addi    a1, s4, ApiView_proposer_index
    ld      a2, ApiView_canonical(s4)
    call    lantern_api_header_json
    API_LIT api_end3
    UNFRAME 16
7:  li      t0, API_OP_GET_STATE_FINALITY_CHECKPOINTS
    bne     s10, t0, 9f
    API_LIT api_x_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, ApiView_head_finalized(s4)
    call    lantern_api_bool
    API_LIT api_x_data
    API_LIT api_f_previous
    addi    a0, s4, ApiView_previous_justified
    call    lantern_api_checkpoint
    API_LIT api_f_current
    addi    a0, s4, ApiView_current_justified
    call    lantern_api_checkpoint
    API_LIT api_f_finalized
    addi    a0, s4, ApiView_finalized
    call    lantern_api_checkpoint
    API_LIT api_end2
    UNFRAME 16
9:  li      t0, API_OP_GET_BLOCK_ROOT       # getBlockRoot, getStateRoot: {"execution_optimistic":…,"finalized":…,"data":{"root":…}}
    beq     s10, t0, 10f
    li      t0, API_OP_GET_STATE_ROOT
    beq     s10, t0, 10f
    li      t0, API_OP_GET_STATE_FORK
    bne     s10, t0, 12f
10: API_LIT api_x_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, ApiView_head_finalized(s4)
    call    lantern_api_bool
    API_LIT api_x_data
    li      t0, API_OP_GET_STATE_FORK
    beq     s10, t0, 11f
    API_LIT api_h_root
    addi    a0, s4, ApiView_head_root
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_end2
    UNFRAME 16
    # getStateFork: {"previous_version":…,"current_version":…,"epoch":…}
11: API_LIT api_k_previous
    addi    a0, s4, ApiView_state_fork
    li      a1, 4
    call    lantern_api_qhex
    API_LIT api_k_current
    addi    a0, s4, (ApiView_state_fork + 4)
    li      a1, 4
    call    lantern_api_qhex
    API_LIT api_k_epoch
    ld      a0, (ApiView_state_fork + 8)(s4)
    call    lantern_api_qdec
    API_LIT api_end2
    UNFRAME 16
12: li      t0, API_OP_GET_SPEC
    bne     s10, t0, 13f
    call    lantern_api_spec
    UNFRAME 16
13: li      t0, API_OP_GET_FORK_SCHEDULE
    bne     s10, t0, 17f
    call    lantern_api_fork_schedule
    UNFRAME 16
17: li      t0, API_OP_GET_DEPOSIT_CONTRACT  # {"data":{"chain_id":…,"address":…}}
    bne     s10, t0, 18f
    API_LIT api_d_chain
    ld      t0, ApiView_config(s4)
    ld      a0, CONFIG_DEPOSIT_CHAIN_ID(t0)
    call    lantern_api_qdec
    API_LIT api_d_address
    ld      t0, ApiView_config(s4)
    addi    a0, t0, CONFIG_DEPOSIT_CONTRACT_ADDRESS
    li      a1, 20
    call    lantern_api_qhex
    API_LIT api_end2
    UNFRAME 16
18: li      t0, API_OP_GET_STATE_VALIDATOR   # {"execution_optimistic":…,"finalized":…,"data":<item>}
    bne     s10, t0, 19f
    API_LIT api_v_open
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, ApiView_head_finalized(s4)
    call    lantern_api_bool
    API_LIT api_v_data
    ld      a0, ApiView_val_state(s4)
    ld      a1, ApiView_val_index(s4)
    li      a2, 0
    call    lantern_api_validator_item
    API_LIT api_end1
    UNFRAME 16
    # getProposerDuties and getProposerDutiesV2: {"dependent_root":…,"execution_optimistic":…,"data":[{"pubkey":…,"validator_index":…,"slot":…},…]}
19: li      t0, API_OP_GET_PROPOSER_DUTIES
    beq     s10, t0, 190f
    li      t0, API_OP_GET_PROPOSER_DUTIES_V2
    bne     s10, t0, 18f
190: API_LIT api_u_root
    addi    a0, s4, ApiView_duties
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_u_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_v_list
    sd      zero, 8(sp)                     # the slot's place in the epoch
20: ld      t0, 8(sp)
    li      t1, SLOTS_PER_EPOCH
    bgeu    t0, t1, 21f
    ld      t1, ApiView_val_state(s4)
    ld      t1, NODE_STATE_SLOT(t1)
    add     t1, t1, t0                      # the slot; slot 0 has no item: its block is the genesis block
    beqz    t1, 23f
    li      t2, 1                           # a comma before each item past the first: past the epoch's first slot and past slot 1
    bleu    t1, t2, 22f
    beqz    t0, 22f
    API_LIT api_p_comma
22: API_LIT api_u_pubkey
    ld      a0, ApiView_val_state(s4)
    PART    t0, t1, a0, NODE_STATE_VALIDATORS
    ld      t2, 8(sp)
    slli    t2, t2, 3
    add     t2, t2, s4
    ld      t2, (ApiView_duties + 32)(t2)
    slli    t2, t2, 7                       # NODE_VALIDATOR_MEM: the pubkey first
    add     a0, t0, t2
    li      a1, 48
    call    lantern_api_qhex
    API_LIT api_u_index
    ld      t2, 8(sp)
    slli    t2, t2, 3
    add     t2, t2, s4
    ld      a0, (ApiView_duties + 32)(t2)
    call    lantern_api_qdec
    API_LIT api_c_slot
    ld      t0, ApiView_val_state(s4)
    ld      a0, NODE_STATE_SLOT(t0)
    ld      t1, 8(sp)
    add     a0, a0, t1
    call    lantern_api_qdec
    API_LIT api_end1
23: ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    j       20b
21: API_LIT api_v_end
    UNFRAME 16
18: li      t0, API_OP_GET_SYNC_COMMITTEE_DUTIES
    bne     s10, t0, 181f
    call    lantern_api_sync_duties_body
    UNFRAME 16
181: li     a0, 0                           # getAttesterDuties, and getPtcDuties with a0 1
    li      t0, API_OP_GET_ATTESTER_DUTIES
    beq     s10, t0, 1811f
    li      a0, 1
    li      t0, API_OP_GET_PTC_DUTIES
    bne     s10, t0, 182f
1811: call  lantern_api_duties_json
    UNFRAME 16
182: li     t0, API_OP_GET_LIVENESS        # getLiveness: {"data":[{"index":…,"is_live":…},…]}
    bne     s10, t0, 183f
    call    lantern_api_liveness_body
    UNFRAME 16
183: li     t0, API_OP_GET_BLOCK_REWARDS   # getBlockRewards and getSyncCommitteeRewards
    bne     s10, t0, 184f
    call    lantern_api_rewards_body
    UNFRAME 16
184: li     t0, API_OP_GET_SYNC_COMMITTEE_REWARDS
    bne     s10, t0, 99f
    call    lantern_api_sync_rewards_body
99: UNFRAME 16
END_FUNCTION lantern_api_body

/* a0 = 1 when the ValidatorRef items of the ByteList a2 name the validator a0 of the state a1, by its index or its pubkey, else 0. A leaf. Uses t0-t6, a7. */
LOCAL_FUNCTION lantern_api_names
    UNWIND_END_PROLOGUE
    PART    t2, t3, a1, NODE_STATE_VALIDATORS
    li      t0, NODE_VALIDATOR_MEM
    mul     t0, a0, t0
    add     t2, t2, t0                      # the validator's pubkey
    ld      t4, 8(a2)
    add     t4, a2, t4
    ld      t5, 16(a2)
    srli    t5, t5, 6
1:  beqz    t5, 8f
    ld      t0, 0(t4)
    li      t1, API_VALIDATOR_INDEX
    bne     t0, t1, 2f
    ld      t0, 8(t4)
    beq     t0, a0, 9f
    j       3f
2:  li      t6, 0
21: add     t0, t2, t6
    ld      t0, 0(t0)
    add     t1, t4, t6
    ld      t1, ValidatorRef_pubkey(t1)
    bne     t0, t1, 3f
    addi    t6, t6, 8
    li      t0, 48
    bltu    t6, t0, 21b
    j       9f
3:  addi    t4, t4, 64
    addi    t5, t5, -1
    j       1b
8:  li      a0, 0
    ret
9:  li      a0, 1
    ret
END_FUNCTION lantern_api_names

/* The signed (two's complement) a0 in decimal, in quotes, with - before a value below 0. Locals: a0. */
LOCAL_FUNCTION lantern_api_qint
    FRAME 16
    sd      a0, 0(sp)
    API_LIT api_quote
    ld      a0, 0(sp)
    bgez    a0, 1f
    API_LIT api_rw_minus
    ld      a0, 0(sp)
    neg     a0, a0
1:  call    lantern_api_dec
    API_LIT api_quote
    UNFRAME 16
END_FUNCTION lantern_api_qint

.macro REWARD_FIELD text, off
    API_LIT \text
    LDQ     t0, s4, ApiView_live_out
    ld      a0, \off(t0)
    call    lantern_api_qdec
.endm

/*
 * The body of getBlockRewards (beacon-api.md) from the view s4: {"execution_optimistic":…,"finalized":…,"data":{"proposer_index":…,
 * "total":…,"attestations":…,"sync_aggregate":…,"proposer_slashings":…,"attester_slashings":…}} of the 48 bytes of
 * lantern_node_block_rewards at ApiView_live_out.
 */
LOCAL_FUNCTION lantern_api_rewards_body
    FRAME 0
    API_LIT api_x_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, ApiView_head_finalized(s4)
    call    lantern_api_bool
    API_LIT api_x_data
    REWARD_FIELD api_rw_proposer, 0
    REWARD_FIELD api_rw_total, 8
    REWARD_FIELD api_rw_attestations, 16
    REWARD_FIELD api_rw_sync, 24
    REWARD_FIELD api_rw_proposer_slashings, 32
    REWARD_FIELD api_rw_attester_slashings, 40
    API_LIT api_end2
    UNFRAME 0
END_FUNCTION lantern_api_rewards_body

/*
 * The body of getSyncCommitteeRewards (beacon-api.md) from the view s4: {"execution_optimistic":…,"finalized":…,"data":[
 * {"validator_index":…,"reward":…},…]} of the items of lantern_node_sync_rewards at ApiView_live_out; with ValidatorRef
 * items at ApiView_sd_ids, those of the validators of ApiView_val_state that one names. Locals: the item, the items written.
 */
LOCAL_FUNCTION lantern_api_sync_rewards_body
    FRAME 16
    API_LIT api_x_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, ApiView_head_finalized(s4)
    call    lantern_api_bool
    API_LIT api_v_list
    sd      zero, 0(sp)
    sd      zero, 8(sp)
1:  LDQ     t0, s4, ApiView_live_out
    ld      t1, 16(t0)
    srli    t1, t1, 4
    ld      t2, 0(sp)
    bgeu    t2, t1, 9f
    ld      t1, 8(t0)
    add     t1, t0, t1
    slli    t2, t2, 4
    add     t1, t1, t2
    ld      a0, 0(t1)
    LDQ     a2, s4, ApiView_sd_ids
    beqz    a2, 2f
    LDQ     a1, s4, ApiView_val_state
    call    lantern_api_names
    beqz    a0, 5f
2:  ld      t0, 8(sp)
    beqz    t0, 3f
    API_LIT api_p_comma
3:  API_LIT api_q_validator
    LDQ     t0, s4, ApiView_live_out
    ld      t1, 8(t0)
    add     t1, t0, t1
    ld      t2, 0(sp)
    slli    t2, t2, 4
    add     t1, t1, t2
    ld      a0, 0(t1)
    call    lantern_api_qdec
    API_LIT api_rw_reward
    LDQ     t0, s4, ApiView_live_out
    ld      t1, 8(t0)
    add     t1, t0, t1
    ld      t2, 0(sp)
    slli    t2, t2, 4
    add     t1, t1, t2
    ld      a0, 8(t1)
    call    lantern_api_qint
    API_LIT api_end1
    ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
5:  ld      t0, 0(sp)
    addi    t0, t0, 1
    sd      t0, 0(sp)
    j       1b
9:  API_LIT api_v_end
    UNFRAME 16
END_FUNCTION lantern_api_sync_rewards_body

/*
 * The body of getLiveness (beacon-api.md) from the view s4: {"data":[{"index":…,"is_live":…},…]}
 * of the ValidatorRef items at ApiView_sd_ids, each by its byte at ApiView_live_out. Locals: the
 * item's index.
 */
LOCAL_FUNCTION lantern_api_liveness_body
    FRAME 16
    API_LIT api_p_data
    sd      zero, 0(sp)
1:  LDQ     t0, s4, ApiView_sd_ids
    ld      t1, 16(t0)
    srli    t1, t1, 6
    ld      t2, 0(sp)
    bgeu    t2, t1, 9f
    beqz    t2, 2f
    API_LIT api_p_comma
2:  API_LIT api_l_index
    LDQ     t0, s4, ApiView_sd_ids
    ld      t1, 8(t0)
    add     t1, t0, t1
    ld      t2, 0(sp)
    slli    t2, t2, 6
    add     t1, t1, t2
    ld      a0, 8(t1)
    call    lantern_api_qdec
    API_LIT api_l_live
    LDQ     t0, s4, ApiView_live_out
    ld      t2, 0(sp)
    add     t0, t0, t2
    lbu     a0, 0(t0)
    call    lantern_api_bool
    API_LIT api_end1
    ld      t2, 0(sp)
    addi    t2, t2, 1
    sd      t2, 0(sp)
    j       1b
9:  API_LIT api_v_end
    UNFRAME 16
END_FUNCTION lantern_api_liveness_body

/*
 * The JSON of getAttesterDuties, or with a0 1 of getPtcDuties, from the view s4:
 * {"dependent_root":…,"execution_optimistic":…,"data":[{"pubkey":…,…,"slot":…},…]}, an item for each
 * record with an assignment; getPtcDuties' items with no committee fields. Locals: a record's place,
 * the items written, the record, a0.
 */
LOCAL_FUNCTION lantern_api_duties_json
    FRAME 32
    sd      a0, 24(sp)
    API_LIT api_u_root
    LDQ     a0, s4, ApiView_ad_out
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_u_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_v_list
    sd      zero, 0(sp)
    sd      zero, 8(sp)
1:  ld      t0, 0(sp)
    LDQ     t1, s4, ApiView_ad_count
    bgeu    t0, t1, 9f
    li      t1, 48
    mul     t0, t0, t1
    LDQ     t1, s4, ApiView_ad_out
    add     t0, t0, t1
    addi    t0, t0, 40
    sd      t0, 16(sp)
    ld      t1, 0(t0)
    beqz    t1, 8f
    ld      t1, 8(sp)
    beqz    t1, 2f
    API_LIT api_p_comma
2:  ld      t1, 8(sp)
    addi    t1, t1, 1
    sd      t1, 8(sp)
    API_LIT api_u_pubkey
    ld      t2, ApiView_val_state(s4)
    PART    t0, t1, t2, NODE_STATE_VALIDATORS
    ld      t1, 16(sp)
    ld      t1, 40(t1)
    slli    t1, t1, 7                       # NODE_VALIDATOR_MEM: the pubkey first
    add     a0, t0, t1
    li      a1, 48
    call    lantern_api_qhex
    API_LIT api_u_index
    ld      t0, 16(sp)
    ld      a0, 40(t0)
    call    lantern_api_qdec
    ld      t0, 24(sp)
    bnez    t0, 3f
    API_LIT api_t_committee_index
    ld      t0, 16(sp)
    ld      a0, 16(t0)
    call    lantern_api_qdec
    API_LIT api_t_committee_length
    ld      t0, 16(sp)
    ld      a0, 24(t0)
    call    lantern_api_qdec
    API_LIT api_t_committees_at_slot
    LDQ     t0, s4, ApiView_ad_out
    ld      a0, 32(t0)
    call    lantern_api_qdec
    API_LIT api_t_validator_committee_index
    ld      t0, 16(sp)
    ld      a0, 32(t0)
    call    lantern_api_qdec
3:  API_LIT api_c_slot
    ld      t0, 16(sp)
    ld      a0, 8(t0)
    call    lantern_api_qdec
    API_LIT api_end1
8:  ld      t0, 0(sp)
    addi    t0, t0, 1
    sd      t0, 0(sp)
    j       1b
9:  API_LIT api_v_end
    UNFRAME 32
END_FUNCTION lantern_api_duties_json

/*
 * The body of getDebugChainHeadsV2 (beacon-api.md): {"data":[{"root":…,"slot":…,"execution_optimistic":…},…]}
 * of the store nodes at ApiView_val_state of the view s4 whose byte at ApiView_heads is 0. Locals: the
 * index, 1 once an item is written, the node.
 */
LOCAL_FUNCTION lantern_api_heads_body
    FRAME 32
    API_LIT api_p_data
    sd      zero, 0(sp)
    sd      zero, 8(sp)
1:  ld      t0, ApiView_val_state(s4)
    ld      t1, (Store_blocks + 8)(t0)
    ld      t2, 0(sp)
    bgeu    t2, t1, 9f
    LDQ     t3, s4, ApiView_heads
    add     t3, t3, t2
    lbu     t3, 0(t3)
    bnez    t3, 8f
    ld      t0, 8(sp)
    beqz    t0, 2f
    API_LIT api_p_comma
2:  li      t0, 1
    sd      t0, 8(sp)
    API_LIT api_ch_root
    ld      t0, ApiView_val_state(s4)
    ld      t1, Store_blocks(t0)
    add     t1, t0, t1
    ld      t2, 0(sp)
    li      t3, BlockNode__mem
    mul     t2, t2, t3
    add     a0, t1, t2
    sd      a0, 16(sp)
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_q_slot
    ld      t0, 16(sp)
    ld      a0, BlockNode_slot(t0)
    call    lantern_api_qdec
    API_LIT api_ch_optimistic
    ld      t0, 16(sp)
    ld      t0, BlockNode_payload_status(t0)
    addi    t0, t0, -PAYLOAD_STATUS_NOT_VALIDATED
    seqz    a0, t0
    call    lantern_api_bool
    API_LIT api_end1
8:  ld      t0, 0(sp)
    addi    t0, t0, 1
    sd      t0, 0(sp)
    j       1b
9:  API_LIT api_v_end
    UNFRAME 32
END_FUNCTION lantern_api_heads_body

/*
 * The body of getDebugForkChoice (beacon-api.md): {"justified_checkpoint":…,"finalized_checkpoint":…,
 * "fork_choice_nodes":[…]} of the store at ApiView_val_state of the view s4, each node's weight at
 * ApiView_weights. Locals: the index, the node.
 */
LOCAL_FUNCTION lantern_api_fork_choice_body
    FRAME 16
    API_LIT api_fc_justified
    ld      a0, ApiView_val_state(s4)
    addi    a0, a0, Store_justified_checkpoint
    call    lantern_api_checkpoint
    API_LIT api_fc_finalized
    ld      a0, ApiView_val_state(s4)
    addi    a0, a0, Store_finalized_checkpoint
    call    lantern_api_checkpoint
    API_LIT api_fc_nodes
    sd      zero, 0(sp)
1:  ld      t0, ApiView_val_state(s4)
    ld      t1, (Store_blocks + 8)(t0)
    ld      t2, 0(sp)
    bgeu    t2, t1, 9f
    beqz    t2, 2f
    API_LIT api_p_comma
2:  ld      t0, ApiView_val_state(s4)
    ld      t1, Store_blocks(t0)
    add     t1, t0, t1
    ld      t2, 0(sp)
    li      t3, BlockNode__mem
    mul     t2, t2, t3
    add     t1, t1, t2
    sd      t1, 8(sp)
    API_LIT api_fc_slot
    ld      t0, 8(sp)
    ld      a0, BlockNode_slot(t0)
    call    lantern_api_qdec
    API_LIT api_fc_block_root
    ld      a0, 8(sp)
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_h_parent
    ld      a0, 8(sp)
    addi    a0, a0, BlockNode_parent_root
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_fc_justified_epoch
    ld      t0, 8(sp)
    ld      a0, BlockNode_justified_checkpoint(t0)   # its epoch, the Checkpoint's first field
    call    lantern_api_qdec
    API_LIT api_fc_finalized_epoch
    ld      t0, 8(sp)
    ld      a0, BlockNode_finalized_epoch(t0)
    call    lantern_api_qdec
    API_LIT api_fc_weight
    LDQ     t0, s4, ApiView_weights
    ld      t1, 0(sp)
    slli    t1, t1, 3
    add     t0, t0, t1
    ld      a0, 0(t0)
    call    lantern_api_qdec
    API_LIT api_fc_validity
    ld      t0, 8(sp)
    ld      a0, BlockNode_payload_status(t0)
    call    lantern_api_fc_validity
    API_LIT api_fc_hash
    ld      a0, 8(sp)
    addi    a0, a0, BlockNode_block_hash
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_end1
    ld      t0, 0(sp)
    addi    t0, t0, 1
    sd      t0, 0(sp)
    j       1b
9:  API_LIT api_v_end
    UNFRAME 16
END_FUNCTION lantern_api_fork_choice_body

# "valid", "invalid" or "optimistic" of the PAYLOAD_STATUS_* engine answer a0 (getDebugForkChoice).
LOCAL_FUNCTION lantern_api_fc_validity
    FRAME 0
    li      t0, PAYLOAD_STATUS_NOT_VALIDATED
    beq     a0, t0, 1f
    li      t0, PAYLOAD_STATUS_INVALIDATED
    beq     a0, t0, 2f
    API_LIT api_fc_valid
    UNFRAME 0
1:  API_LIT api_fc_optimistic
    UNFRAME 0
2:  API_LIT api_fc_invalid
    UNFRAME 0
END_FUNCTION lantern_api_fc_validity

# "pending", "empty" or "full" of the payload status a0: PAYLOAD_STATUS_PENDING, EMPTY or FULL.
LOCAL_FUNCTION lantern_api_fc_status
    FRAME 0
    li      t0, PAYLOAD_STATUS_EMPTY
    beq     a0, t0, 1f
    li      t0, PAYLOAD_STATUS_FULL
    beq     a0, t0, 2f
    API_LIT api_fc2_pending
    UNFRAME 0
1:  API_LIT api_fc2_empty
    UNFRAME 0
2:  API_LIT api_fc2_full
    UNFRAME 0
END_FUNCTION lantern_api_fc_status

# (set, value) -> count: the PTC_SIZE positions whose bit is set in the bit vector set, and with
# value not 0 also in the bit vector value (BlockNode, a bit k in bit k % 8 of byte k / 8).
LOCAL_FUNCTION lantern_api_ptc_count
    UNWIND_END_PROLOGUE
    li      t0, 0                           # the byte
    li      t1, 0                           # the count
1:  li      t2, PTC_SIZE / 8
    bgeu    t0, t2, 9f
    add     t2, a0, t0
    lbu     t3, 0(t2)
    beqz    a1, 2f
    add     t2, a1, t0
    lbu     t2, 0(t2)
    and     t3, t3, t2
2:  beqz    t3, 3f
    addi    t2, t3, -1
    and     t3, t3, t2
    addi    t1, t1, 1
    j       2b
3:  addi    t0, t0, 1
    j       1b
9:  mv      a0, t1
    ret
END_FUNCTION lantern_api_ptc_count

# getDebugForkChoiceV2's body (beacon-api.md): {"data":{"justified_checkpoint":…,"finalized_checkpoint":…,
# "fork_choice_nodes":[…],"extra_data":{}}} of the store at ApiView_val_state of the view s4: for each block,
# in node order, of a slot of gloas or later (lantern_node_fork with the config of the Node at ApiView_node)
# its pending and empty nodes, and its full node when its payload is verified; before gloas its full node.
# Locals: the block index.
LOCAL_FUNCTION lantern_api_fork_choice_v2_body
    FRAME (NODE_FORK_LOCALS + 16)
    API_LIT api_pe_data
    API_LIT api_fc_justified
    ld      a0, ApiView_val_state(s4)
    addi    a0, a0, Store_justified_checkpoint
    call    lantern_api_checkpoint
    API_LIT api_fc_finalized
    ld      a0, ApiView_val_state(s4)
    addi    a0, a0, Store_finalized_checkpoint
    call    lantern_api_checkpoint
    API_LIT api_fc_nodes
    sd      zero, 0(sp)
1:  ld      t0, ApiView_val_state(s4)
    ld      t1, (Store_blocks + 8)(t0)
    ld      t2, 0(sp)
    bgeu    t2, t1, 9f
    beqz    t2, 2f
    API_LIT api_p_comma
2:  ld      t0, ApiView_val_state(s4)
    ld      t1, Store_blocks(t0)
    add     t1, t0, t1
    ld      t2, 0(sp)
    li      t3, BlockNode__mem
    mul     t2, t2, t3
    add     t1, t1, t2
    ld      a0, BlockNode_slot(t1)
    LDQ     a1, s4, ApiView_node
    addi    a1, a1, Node_config
    NODE_FORK 16
    li      t0, FORK_GLOAS
    bgeu    a0, t0, 3f
    ld      a0, 0(sp)                       # before gloas: its full node
    li      a1, PAYLOAD_STATUS_FULL
    li      a2, 0
    call    lantern_api_fc_node
    j       8f
3:  ld      a0, 0(sp)                       # gloas: its pending and empty nodes
    li      a1, PAYLOAD_STATUS_PENDING
    li      a2, 1
    call    lantern_api_fc_node
    API_LIT api_p_comma
    ld      a0, 0(sp)
    li      a1, PAYLOAD_STATUS_EMPTY
    li      a2, 1
    call    lantern_api_fc_node
    ld      t0, ApiView_val_state(s4)       # and its full node, with its payload verified
    ld      t1, Store_blocks(t0)
    add     t1, t0, t1
    ld      t2, 0(sp)
    li      t3, BlockNode__mem
    mul     t2, t2, t3
    add     t1, t1, t2
    ld      t0, BlockNode_payload_verified(t1)
    beqz    t0, 8f
    API_LIT api_p_comma
    ld      a0, 0(sp)
    li      a1, PAYLOAD_STATUS_FULL
    li      a2, 1
    call    lantern_api_fc_node
8:  ld      t0, 0(sp)
    addi    t0, t0, 1
    sd      t0, 0(sp)
    j       1b
9:  API_LIT api_fc2_end
    UNFRAME (NODE_FORK_LOCALS + 16)
END_FUNCTION lantern_api_fork_choice_v2_body

# A NodeV2 of getDebugForkChoiceV2 (beacon-api.md): the node of the payload status a1 of the block of
# index a0 of the store at ApiView_val_state of the view s4, a2 = 1 for a block of gloas or later; its
# weight from the 24 bytes of the block at ApiView_weights. Locals: the index, the status, gloas, the
# block's address, then its finalized checkpoint (40 bytes).
LOCAL_FUNCTION lantern_api_fc_node
    FRAME 80
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    ld      t0, ApiView_val_state(s4)
    ld      t1, Store_blocks(t0)
    add     t1, t0, t1
    li      t2, BlockNode__mem
    mul     t2, a0, t2
    add     t1, t1, t2
    sd      t1, 24(sp)
    ld      t2, BlockNode_finalized_epoch(t1)   # its finalized checkpoint, as a Checkpoint
    sd      t2, 32(sp)
    addi    t2, sp, 40
    addi    t1, t1, BlockNode_finalized_root
    COPY32  t2, t1
    API_LIT api_fc_slot
    ld      t0, 24(sp)
    ld      a0, BlockNode_slot(t0)
    call    lantern_api_qdec
    API_LIT api_fc_block_root
    ld      a0, 24(sp)
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_fc2_status
    ld      a0, 8(sp)
    call    lantern_api_fc_status
    API_LIT api_h_parent
    ld      a0, 24(sp)                      # gloas empty and full: the block's own pending node
    ld      t0, 16(sp)
    beqz    t0, 1f
    ld      t0, 8(sp)
    li      t1, PAYLOAD_STATUS_PENDING
    bne     t0, t1, 2f
1:  addi    a0, a0, BlockNode_parent_root
2:  li      a1, 32
    call    lantern_api_qhex
    API_LIT api_fc2_parent_status
    li      a0, PAYLOAD_STATUS_PENDING
    ld      t0, 16(sp)
    beqz    t0, 3f
    ld      t0, 8(sp)
    bne     t0, a0, 4f
3:  ld      t0, 24(sp)                      # else get_parent_payload_status, null with no parent node
    ld      t1, BlockNode_parent(t0)
    li      t2, -1
    beq     t1, t2, 5f
    ld      a0, BlockNode_parent_payload(t0)
4:  call    lantern_api_fc_status
    j       6f
5:  API_LIT api_fc2_null
6:  API_LIT api_fc2_justified
    ld      a0, 24(sp)
    addi    a0, a0, BlockNode_justified_checkpoint
    call    lantern_api_checkpoint
    API_LIT api_fc_finalized
    addi    a0, sp, 32
    call    lantern_api_checkpoint
    API_LIT api_fc_weight
    ld      t0, 0(sp)                       # gloas: pending, empty and full at 0, 8 and 16 of the block's 24 bytes; else 0
    li      t1, 24
    mul     t0, t0, t1
    ld      t1, 16(sp)
    beqz    t1, 7f
    ld      t1, 8(sp)
    li      t2, PAYLOAD_STATUS_EMPTY
    bne     t1, t2, 71f
    addi    t0, t0, 8
71: li      t2, PAYLOAD_STATUS_FULL
    bne     t1, t2, 7f
    addi    t0, t0, 16
7:  LDQ     t1, s4, ApiView_weights
    add     t1, t1, t0
    ld      a0, 0(t1)
    call    lantern_api_qdec
    API_LIT api_fc_validity
    ld      t0, 24(sp)                      # a full node: its payload's; gloas pending and empty: that the bid builds on
    ld      t1, 8(sp)
    li      t2, PAYLOAD_STATUS_FULL
    beq     t1, t2, 10f
    ld      t1, BlockNode_payload_parent(t0)
    li      a0, PAYLOAD_STATUS_VALID
    li      t2, -1
    beq     t1, t2, 11f
    ld      t2, ApiView_val_state(s4)
    ld      t0, Store_blocks(t2)
    add     t0, t2, t0
    li      t2, BlockNode__mem
    mul     t1, t1, t2
    add     t0, t0, t1
10: ld      a0, BlockNode_payload_status(t0)
11: call    lantern_api_fc_validity
    API_LIT api_fc_hash
    ld      a0, 24(sp)                      # a full node: block_hash; pending and empty: parent_block_hash
    addi    a0, a0, BlockNode_block_hash
    ld      t1, 8(sp)
    li      t2, PAYLOAD_STATUS_FULL
    beq     t1, t2, 12f
    addi    a0, a0, BlockNode_parent_block_hash - BlockNode_block_hash
12: li      a1, 32
    call    lantern_api_qhex
    API_LIT api_fc2_attesters
    li      a0, 0                           # the PTC counts, 0 before gloas
    ld      t0, 16(sp)
    beqz    t0, 13f
    ld      a0, 24(sp)
    addi    a0, a0, BlockNode_timeliness_set
    li      a1, 0
    call    lantern_api_ptc_count
13: call    lantern_api_qdec
    API_LIT api_fc2_available
    li      a0, 0
    ld      t0, 16(sp)
    beqz    t0, 14f
    ld      t0, 24(sp)
    addi    a0, t0, BlockNode_timeliness_set
    addi    a1, t0, BlockNode_timeliness_value
    call    lantern_api_ptc_count
14: call    lantern_api_qdec
    API_LIT api_fc2_data_available
    li      a0, 0
    ld      t0, 16(sp)
    beqz    t0, 15f
    ld      t0, 24(sp)
    addi    a0, t0, BlockNode_availability_set
    addi    a1, t0, BlockNode_availability_value
    call    lantern_api_ptc_count
15: call    lantern_api_qdec
    API_LIT api_fc2_node_end
    UNFRAME 80
END_FUNCTION lantern_api_fc_node

# ,"canonical":…,"header":{"message":{"slot":…,"proposer_index":…,"parent_root":…,"state_root":…,"body_root":…},"signature":…
# of the slot a0, canonical a2, and at a1 the header's proposer_index, parent_root, state_root,
# body_root and signature, in that order. Locals: a0, a1, a2.
LOCAL_FUNCTION lantern_api_header_json
    FRAME 32
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    API_LIT api_h_canonical
    ld      a0, 16(sp)
    call    lantern_api_bool
    API_LIT api_h_slot
    ld      a0, 0(sp)
    call    lantern_api_qdec
    API_LIT api_h_proposer
    ld      t0, 8(sp)
    ld      a0, 0(t0)
    call    lantern_api_qdec
    API_LIT api_h_parent
    ld      a0, 8(sp)
    addi    a0, a0, ApiView_parent_root - ApiView_proposer_index
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_h_state
    ld      a0, 8(sp)
    addi    a0, a0, ApiView_state_root - ApiView_proposer_index
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_h_body
    ld      a0, 8(sp)
    addi    a0, a0, ApiView_body_root - ApiView_proposer_index
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_h_signature
    ld      a0, 8(sp)
    addi    a0, a0, ApiView_signature - ApiView_proposer_index
    li      a1, 96
    call    lantern_api_qhex
    UNFRAME 32
END_FUNCTION lantern_api_header_json
.if ApiView_parent_root - ApiView_proposer_index != 8 || ApiView_state_root - ApiView_proposer_index != 40 || ApiView_body_root - ApiView_proposer_index != 72 || ApiView_signature - ApiView_proposer_index != 104
.error "api_header_json reads the fields of a SignedBeaconBlockHeader after its slot"
.endif

# getBlockHeaders' JSON, as lantern_api_stream_json: with s3, the address of an item's header (its slot,
# then the fields lantern_api_header_json reads), the item {"root":…,"canonical":…,"header":…}, its root at
# byte 0 of the entry s4's cursor and canonical bit 0 of its member, after , when API_STREAM_ITEMS
# is set; then API_STREAM_ITEMS and API_STREAM_ITEM_DONE in the event s5. With s3 = 0: ]}. a0 = 1
# when the answer is whole, else 0.
LOCAL_FUNCTION lantern_api_headers_json
    FRAME 0
    bnez    s3, 1f
    API_LIT api_v_end
    li      a0, 1
    UNFRAME 0
1:  ld      t0, (NodeEvent_api + 8)(s5)
    li      t1, API_STREAM_ITEMS
    and     t0, t0, t1
    beqz    t0, 2f
    API_LIT api_p_comma
2:  API_LIT api_ch_root
    addi    a0, s4, NodeApi_cursor
    li      a1, 32
    call    lantern_api_qhex
    ld      a0, 0(s3)
    addi    a1, s3, 8
    ld      a2, NodeApi_member(s4)
    andi    a2, a2, 1
    call    lantern_api_header_json
    API_LIT api_end2
    ld      t0, (NodeEvent_api + 8)(s5)
    li      t1, API_STREAM_ITEMS | API_STREAM_ITEM_DONE
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
    li      a0, 0
    UNFRAME 0
END_FUNCTION lantern_api_headers_json

/*
 * a0 = the base58btc text of the a1 bytes at a0 (at most 48), written at a2: a 1 for each
 * leading zero byte, then the digits. a3: a work area of 72 bytes. s2 the bytes, s3 their count,
 * s4 the text, s5 the work area, s6 the leading zero bytes.
 */
LOCAL_FUNCTION lantern_api_base58
    ENTER 0
    mv      s2, a0
    mv      s3, a1
    mv      s4, a2
    mv      s5, a3
    li      s6, 0                           # the leading zero bytes
1:  bgeu    s6, s3, 2f
    add     t0, s2, s6
    lbu     t0, 0(t0)
    bnez    t0, 2f
    addi    s6, s6, 1
    j       1b
2:  li      t1, 0                           # the digits so far, least significant at s5 + 71
    mv      t2, s6
    li      a4, 58
3:  bgeu    t2, s3, 6f                      # each byte: digits * 256 + byte
    add     t3, s2, t2
    lbu     t3, 0(t3)
    li      t4, 0
4:  bgeu    t4, t1, 5f
    li      t0, 71
    sub     t0, t0, t4
    add     t0, s5, t0
    lbu     t5, 0(t0)
    slli    t5, t5, 8
    add     t3, t3, t5
    remu    t5, t3, a4
    divu    t3, t3, a4
    sb      t5, 0(t0)
    addi    t4, t4, 1
    j       4b
5:  beqz    t3, 51f
    remu    t5, t3, a4
    divu    t3, t3, a4
    li      t0, 71
    sub     t0, t0, t1
    add     t0, s5, t0
    sb      t5, 0(t0)
    addi    t1, t1, 1
    j       5b
51: addi    t2, t2, 1
    j       3b
6:  li      a0, 0                           # the text: the ones, then the digits
    ADDRESS t3, api_base58_digits
7:  beqz    s6, 8f
    lbu     t0, 0(t3)
    add     t4, s4, a0
    sb      t0, 0(t4)
    addi    a0, a0, 1
    addi    s6, s6, -1
    j       7b
8:  beqz    t1, 9f
    li      t0, 72
    sub     t0, t0, t1
    add     t0, s5, t0
    lbu     t0, 0(t0)
    add     t0, t3, t0
    lbu     t0, 0(t0)
    add     t4, s4, a0
    sb      t0, 0(t4)
    addi    a0, a0, 1
    addi    t1, t1, -1
    j       8b
9:  LEAVE 0
END_FUNCTION lantern_api_base58

# A peer of getPeers and getPeer (beacon-api.md): {"peer_id":…,"enr":null,"last_seen_p2p_address":…,
# "state":"connected","direction":…} of the NodePeer a0. Locals: the peer, the text's length, an
# index, the text (72 bytes), base58's work area (72 bytes).
LOCAL_FUNCTION lantern_api_peer_item
    FRAME 176
    sd      a0, 0(sp)
    addi    a0, a0, NodePeer_id
    ld      t0, 0(sp)
    ld      a1, NodePeer_id_len(t0)
    addi    a2, sp, 24
    addi    a3, sp, 96
    call    lantern_api_base58
    sd      a0, 8(sp)
    API_LIT api_pe_open
    addi    a0, sp, 24
    ld      a1, 8(sp)
    call    lantern_api_put
    API_LIT api_pe_enr
    ld      t0, 0(sp)
    ld      t1, NodePeer_address(t0)        # the family
    li      t2, 6
    beq     t1, t2, 3f
    # IPv4: 4 bytes in decimal, . between
    API_LIT api_pe_ip4
    sd      zero, 16(sp)
1:  ld      t0, 0(sp)
    ld      t1, 16(sp)
    add     t0, t0, t1
    lbu     a0, (NodePeer_address + 16)(t0)
    call    lantern_api_dec
    ld      t1, 16(sp)
    addi    t1, t1, 1
    sd      t1, 16(sp)
    li      t2, 4
    bgeu    t1, t2, 5f
    API_LIT api_pe_dot
    j       1b
    # IPv6: 8 groups of 16 bits, lower case hex with no leading zeros, : between
3:  API_LIT api_pe_ip6
    sd      zero, 16(sp)
4:  ld      t0, 0(sp)
    ld      t1, 16(sp)
    slli    t1, t1, 1
    add     t0, t0, t1
    lbu     t2, (NodePeer_address + 16)(t0)
    lbu     t3, (NodePeer_address + 17)(t0)
    slli    t2, t2, 8
    or      a0, t2, t3
    call    lantern_api_hex16
    ld      t1, 16(sp)
    addi    t1, t1, 1
    sd      t1, 16(sp)
    li      t2, 8
    bgeu    t1, t2, 5f
    API_LIT api_pe_colon
    j       4b
5:  ld      t0, 0(sp)                       # the transport and its port
    ld      t1, NodePeer_transport(t0)
    li      t2, LIBP2P_QUIC
    beq     t1, t2, 6f
    API_LIT api_pe_tcp
    ld      t0, 0(sp)
    ld      a0, (NodePeer_address + 8)(t0)
    call    lantern_api_dec
    j       7f
6:  API_LIT api_pe_udp
    ld      t0, 0(sp)
    ld      a0, (NodePeer_address + 8)(t0)
    call    lantern_api_dec
    API_LIT api_pe_quic
7:  API_LIT api_pe_p2p
    addi    a0, sp, 24
    ld      a1, 8(sp)
    call    lantern_api_put
    API_LIT api_pe_state
    ld      t0, 0(sp)
    ld      t1, NodePeer_direction(t0)
    li      t2, LIBP2P_OUTBOUND
    beq     t1, t2, 8f
    API_LIT api_pe_inbound
    UNFRAME 176
8:  API_LIT api_pe_outbound
    UNFRAME 176
END_FUNCTION lantern_api_peer_item

# The lower case hex digits of the 16 bits a0, with no leading zeros, join the response. Locals: a0, a shift.
LOCAL_FUNCTION lantern_api_hex16
    FRAME 16
    sd      a0, 0(sp)
    li      t1, 12
1:  beqz    t1, 2f                          # the leading zero digits but the last
    srl     t2, a0, t1
    bnez    t2, 2f
    addi    t1, t1, -4
    j       1b
2:  sd      t1, 8(sp)
3:  ld      t0, 0(sp)
    ld      t1, 8(sp)
    srl     t0, t0, t1
    andi    t0, t0, 15
    ADDRESS a0, api_hex
    add     a0, a0, t0
    li      a1, 1
    call    lantern_api_put
    ld      t1, 8(sp)
    beqz    t1, 9f
    addi    t1, t1, -4
    sd      t1, 8(sp)
    j       3b
9:  UNFRAME 16
END_FUNCTION lantern_api_hex16

# getPeers' body (beacon-api.md): {"data":[<peer>,…],"meta":{"count":…}} of the NodePeers of the
# Node at ApiView_node of the view s4 whose state and direction are in the sets at
# ApiView_peer_states and ApiView_peer_directions. Locals: the index, the count, the peer.
LOCAL_FUNCTION lantern_api_peers_body
    FRAME 32
    API_LIT api_p_data
    sd      zero, 0(sp)
    sd      zero, 8(sp)
1:  LDQ     t3, s4, ApiView_node
    PART    t0, t1, t3, Node_peers
    ld      t2, 0(sp)
    bgeu    t2, t1, 9f
    li      t4, NodePeer__mem
    mul     t4, t2, t4
    add     a0, t0, t4
    addi    t2, t2, 1
    sd      t2, 0(sp)
    LDQ     t0, s4, ApiView_peer_states     # connected
    andi    t0, t0, 1 << API_PEER_CONNECTED
    beqz    t0, 1b
    ld      t1, NodePeer_direction(a0)
    LDQ     t0, s4, ApiView_peer_directions
    srl     t0, t0, t1
    andi    t0, t0, 1
    beqz    t0, 1b
    sd      a0, 16(sp)
    ld      t0, 8(sp)
    beqz    t0, 2f
    API_LIT api_p_comma
2:  ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    ld      a0, 16(sp)
    call    lantern_api_peer_item
    j       1b
9:  API_LIT api_pe_meta
    ld      a0, 8(sp)
    call    lantern_api_dec
    API_LIT api_end2
    UNFRAME 32
END_FUNCTION lantern_api_peers_body
.if API_DIRECTION_INBOUND != LIBP2P_INBOUND || API_DIRECTION_OUTBOUND != LIBP2P_OUTBOUND
.error "api_peers_body: the direction bits are the libp2p directions"
.endif

# (route a0) -> a0: the NodePeer whose peer ID's base58btc text is the route's peer_id, or 0. s1 the
# node. Locals: the route, the index, the text (72 bytes), base58's work area (72 bytes).
LOCAL_FUNCTION lantern_node_api_find_peer
    FRAME 176
    sd      a0, 0(sp)
    sd      zero, 8(sp)
1:  PART    t0, t1, s1, Node_peers
    ld      t2, 8(sp)
    bgeu    t2, t1, 8f
    li      t3, NodePeer__mem
    mul     t3, t2, t3
    add     t3, t0, t3
    addi    t2, t2, 1
    sd      t2, 8(sp)
    addi    a0, t3, NodePeer_id
    ld      a1, NodePeer_id_len(t3)
    addi    a2, sp, 24
    addi    a3, sp, 96
    call    lantern_api_base58
    ld      t0, 0(sp)
    PART    t1, t2, t0, ApiRoute_peer_id
    bne     a0, t2, 1b
    li      t3, 0
2:  bgeu    t3, t2, 3f
    add     t4, sp, t3
    lbu     t4, 24(t4)
    add     t5, t1, t3
    lbu     t5, 0(t5)
    bne     t4, t5, 1b
    addi    t3, t3, 1
    j       2b
3:  PART    t0, t1, s1, Node_peers          # that peer
    ld      t2, 8(sp)
    addi    t2, t2, -1
    li      t3, NodePeer__mem
    mul     t3, t2, t3
    add     a0, t0, t3
    UNFRAME 176
8:  li      a0, 0
    UNFRAME 176
END_FUNCTION lantern_node_api_find_peer

/*
 * The body of getSyncCommitteeDuties (beacon-api.md): {"execution_optimistic":…,"data":[{"pubkey":…,
 * "validator_index":…,"validator_sync_committee_indices":[…]},…]} of the ValidatorRef items at
 * ApiView_sd_ids of the view s4, each by its places in the committee at ApiView_sync_out, the pubkeys
 * those of the state at ApiView_val_state. Locals: the item's index, the items written, the
 * validator, the place, its places written.
 */
LOCAL_FUNCTION lantern_api_sync_duties_body
    FRAME 48
    API_LIT api_x_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_v_list
    sd      zero, 0(sp)
    sd      zero, 8(sp)
1:  LDQ     t0, s4, ApiView_sd_ids          # each item: a validator index the state has
    ld      t1, 16(t0)
    srli    t1, t1, 6
    ld      t2, 0(sp)
    bgeu    t2, t1, 9f
    addi    t3, t2, 1
    sd      t3, 0(sp)
    ld      t1, 8(t0)
    add     t1, t0, t1
    slli    t2, t2, 6
    add     t1, t1, t2
    ld      t2, 8(t1)
    sd      t2, 16(sp)
    ld      t0, ApiView_val_state(s4)
    PART    t3, t1, t0, NODE_STATE_VALIDATORS
    bgeu    t2, t1, 1b
    sd      zero, 24(sp)                    # its places in the committee
    sd      zero, 32(sp)
2:  ld      t1, 24(sp)
    li      t2, SYNC_COMMITTEE_SIZE
    bgeu    t1, t2, 7f
    addi    t2, t1, 1
    sd      t2, 24(sp)
    LDQ     t0, s4, ApiView_sync_out
    slli    t1, t1, 3
    add     t0, t0, t1
    ld      t0, 0(t0)
    ld      t1, 16(sp)
    bne     t0, t1, 2b
    ld      t0, 32(sp)
    bnez    t0, 5f
    ld      t0, 8(sp)                       # the first place: the item's head
    beqz    t0, 3f
    API_LIT api_p_comma
3:  ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    API_LIT api_u_pubkey
    ld      t0, ApiView_val_state(s4)
    PART    a0, t1, t0, NODE_STATE_VALIDATORS
    ld      t1, 16(sp)
    slli    t1, t1, 7                       # NODE_VALIDATOR_MEM: the pubkey first
    add     a0, a0, t1
    li      a1, 48
    call    lantern_api_qhex
    API_LIT api_u_index
    ld      a0, 16(sp)
    call    lantern_api_qdec
    API_LIT api_sd_indices
    j       6f
5:  API_LIT api_p_comma
6:  ld      t0, 32(sp)
    addi    t0, t0, 1
    sd      t0, 32(sp)
    ld      a0, 24(sp)
    addi    a0, a0, -1
    call    lantern_api_qdec
    j       2b
7:  ld      t0, 32(sp)                      # places written: the item's end
    beqz    t0, 1b
    API_LIT api_v_end
    j       1b
9:  API_LIT api_v_end
    UNFRAME 48
END_FUNCTION lantern_api_sync_duties_body
.if NODE_VALIDATOR_MEM != 128
.error "api_sync_duties_body reads a pubkey at index * 128"
.endif

/*
 * The bodies of getStateRandao, getEpochSyncCommittees, getProposerLookahead and getStatePtc
 * (beacon-api.md), as lantern_api_body: a0 its locals (flags at 8), s10 the kind, s4 the view.
 * Locals: those, an index.
 */
LOCAL_FUNCTION lantern_api_state_read_body
    FRAME 16
    sd      a0, 0(sp)
    li      t0, API_OP_GET_PROPOSER_LOOKAHEAD
    beq     s10, t0, 30f
    li      t0, API_OP_GET_STATE_PTC
    beq     s10, t0, 40f
    # {"execution_optimistic":…,"finalized":…,"data":{
    API_LIT api_x_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, ApiView_head_finalized(s4)
    call    lantern_api_bool
    API_LIT api_x_data
    li      t0, API_OP_GET_STATE_RANDAO
    bne     s10, t0, 10f
    # "randao":…}}
    API_LIT api_r_randao
    ADDQ    a0, s4, ApiView_randao
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_end2
    UNFRAME 16
    # "validators":[…],"validator_aggregates":[[…],…]}}
10: API_LIT api_s_validators
    sd      zero, 8(sp)
11: ld      t0, 8(sp)
    li      t1, SYNC_COMMITTEE_SIZE
    bgeu    t0, t1, 13f
    beqz    t0, 12f
    API_LIT api_p_comma
12: ld      t0, 8(sp)
    LDQ     t1, s4, ApiView_sync_out
    slli    t0, t0, 3
    add     t1, t1, t0
    ld      a0, 0(t1)
    call    lantern_api_qdec
    ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    j       11b
13: API_LIT api_s_aggregates
    sd      zero, 8(sp)
14: ld      t0, 8(sp)
    li      t1, SYNC_COMMITTEE_SIZE
    bgeu    t0, t1, 18f
    andi    t1, t0, SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT - 1
    bnez    t1, 16f
    beqz    t0, 15f
    API_LIT api_p_rbracket
    API_LIT api_p_comma
15: API_LIT api_p_lbracket
    j       17f
16: API_LIT api_p_comma
17: ld      t0, 8(sp)
    LDQ     t1, s4, ApiView_sync_out
    slli    t0, t0, 3
    add     t1, t1, t0
    ld      a0, 0(t1)
    call    lantern_api_qdec
    ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    j       14b
18: API_LIT api_p_rbracket
    API_LIT api_s_end
    UNFRAME 16
30: ld      t0, 0(sp)                       # getProposerLookahead: SSZ, its bytes
    ld      t0, 8(t0)
    andi    t0, t0, API_R_SSZ
    beqz    t0, 31f
    ADDQ    a0, s4, ApiView_lookahead
    li      a1, 8 * API_LOOKAHEAD_SLOTS
    call    lantern_api_put
    UNFRAME 16
    # {"version":"<fork>","execution_optimistic":…,"finalized":…,"data":[…]}
31: API_LIT api_j_version
    ld      a0, ApiView_fork(s4)
    call    lantern_api_fork_name
    API_LIT api_j_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, ApiView_head_finalized(s4)
    call    lantern_api_bool
    API_LIT api_v_list
    sd      zero, 8(sp)
32: ld      t0, 8(sp)
    li      t1, API_LOOKAHEAD_SLOTS
    bgeu    t0, t1, 34f
    beqz    t0, 33f
    API_LIT api_p_comma
33: ld      t0, 8(sp)
    ADDQ    t1, s4, ApiView_lookahead
    slli    t0, t0, 3
    add     t1, t1, t0
    ld      a0, 0(t1)
    call    lantern_api_qdec
    ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    j       32b
34: API_LIT api_v_end
    UNFRAME 16
40: ld      t0, 0(sp)                       # getStatePtc: SSZ, the bytes of its Container{slot, validators}
    ld      t0, 8(t0)
    andi    t0, t0, API_R_SSZ
    beqz    t0, 41f
    LDQ     a0, s4, ApiView_ptc_out
    li      a1, 8 + 8 * PTC_SIZE
    call    lantern_api_put
    UNFRAME 16
    # {"execution_optimistic":…,"finalized":…,"data":{"slot":…,"validators":[…]}}
41: API_LIT api_x_optimistic
    ld      a0, ApiView_is_optimistic(s4)
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, ApiView_head_finalized(s4)
    call    lantern_api_bool
    API_LIT api_ptc_slot
    LDQ     t0, s4, ApiView_ptc_out
    ld      a0, 0(t0)
    call    lantern_api_qdec
    API_LIT api_c_validators
    sd      zero, 8(sp)
42: ld      t0, 8(sp)
    li      t1, PTC_SIZE
    bgeu    t0, t1, 44f
    beqz    t0, 43f
    API_LIT api_p_comma
43: ld      t0, 8(sp)
    LDQ     t1, s4, ApiView_ptc_out
    slli    t0, t0, 3
    add     t1, t1, t0
    ld      a0, 8(t1)
    call    lantern_api_qdec
    ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    j       42b
44: API_LIT api_s_end
    UNFRAME 16
END_FUNCTION lantern_api_state_read_body

/*
 * (view a0, out a1, status a2, body a3, flags a4) -> a0: the HTTP response of beacon-api.md,
 * lantern_node_api_event, into the ByteList out, its count set: the status line, its fields, then the body
 * of the kind body (0 none, API_BODY_ERROR, or an API_OP_*) from the ApiView view. flags:
 * API_R_CLOSE, API_R_KEEP, API_R_NO_REASON, and the allow bits from bit 8. a0 = LANTERN_OK, or
 * LANTERN_BUFFER_TOO_SMALL when out has too little room. s5 out. Locals: L status, L+8 flags,
 * L+16 the body's bytes.
 */
LOCAL_FUNCTION lantern_api_respond
    ENTER 32
    mv      s4, a0
    mv      s5, a1
    sd      a2, (L + 0)(sp)
    sd      a4, (L + 8)(sp)
    mv      s10, a3
    li      s7, 0                           # the body's bytes
    li      s6, 0
    li      s9, 0
    beqz    s10, 1f
    addi    a0, sp, L
    call    lantern_api_body
1:  sd      s6, (L + 16)(sp)
    li      s7, 1                           # the response
    addi    s6, s5, 24
    ld      t0, 0(s5)
    add     s8, s5, t0
    # HTTP/1.1 <code> <reason> CRLF
    API_LIT api_http
    ld      a0, (L + 0)(sp)
    call    lantern_api_dec
    API_LIT api_sp
    ld      t0, (L + 8)(sp)
    andi    t0, t0, API_R_NO_REASON
    bnez    t0, 2f
    ld      a0, (L + 0)(sp)
    call    lantern_api_code
    li      a1, 8
    call    lantern_api_code_text
2:  API_LIT api_crlf
    ld      t0, (L + 16)(sp)
    beqz    t0, 3f
    ld      t0, (L + 8)(sp)
    andi    t0, t0, API_R_SSZ
    bnez    t0, 21f
    API_LIT api_type
    j       22f
21: API_LIT api_octet
22: ld      t0, (L + 8)(sp)                 # API_R_VERSION: Eth-Consensus-Version of the view's fork
    andi    t0, t0, API_R_VERSION
    beqz    t0, 3f
    API_LIT api_version
    ld      a0, ApiView_fork(s4)
    call    lantern_api_fork_name
    API_LIT api_crlf
3:  ld      t0, (L + 0)(sp)                 # Content-Length, but in a 204 (RFC 9110 section 8.6)
    li      t1, 204
    beq     t0, t1, 31f
    API_LIT api_length
    ld      a0, (L + 16)(sp)
    call    lantern_api_dec
    API_LIT api_crlf
31: ld      t0, (L + 0)(sp)
    li      t1, 405
    bne     t0, t1, 5f
    # Allow: GET, POST or GET, POST
    API_LIT api_allow
    ld      t0, (L + 8)(sp)
    andi    t0, t0, 0x100
    beqz    t0, 4f
    API_LIT api_get
    ld      t0, (L + 8)(sp)
    andi    t0, t0, 0x200
    beqz    t0, 41f
    API_LIT api_comma
4:  ld      t0, (L + 8)(sp)
    andi    t0, t0, 0x200
    beqz    t0, 41f
    API_LIT api_post
41: API_LIT api_crlf
5:  ld      t0, (L + 8)(sp)
    andi    t1, t0, API_R_CLOSE
    beqz    t1, 6f
    API_LIT api_close
    j       7f
6:  andi    t1, t0, API_R_KEEP
    beqz    t1, 7f
    API_LIT api_keep
7:  API_LIT api_crlf
    beqz    s10, 8f
    addi    a0, sp, L
    call    lantern_api_body
8:  bnez    s9, 9f
    addi    t0, s5, 24
    sub     t0, s6, t0
    li      t1, 24
    sd      t1, 8(s5)
    sd      t0, 16(s5)
    li      a0, LANTERN_OK
    LEAVE 32
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 32
END_FUNCTION lantern_api_respond

/*
 * The values of the ApiView a0 that the node, s1, and the store, s2, give (beacon-api.md, Common
 * rules); the header and the checkpoints zero. Locals: the view.
 */
LOCAL_FUNCTION lantern_node_api_view
    FRAME (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
    sd      a0, 0(sp)
    li      a1, ApiView__size
    ZERO_ALIGNED a0, a1, (NODE_FORK_LOCALS + NODE_CURRENT_SLOT_BYTES + 8 + 16)
    ld      a0, 0(sp)
    ld      t0, Store_genesis_time_ms(s2)
    li      t1, 1000
    divu    t0, t0, t1
    sd      t0, ApiView_genesis_time(a0)
    addi    t0, a0, ApiView_genesis_validators_root
    addi    t1, s1, Node_genesis_validators_root
    COPY32  t0, t1
    LDQ     t0, s1, Node_config + CONFIG_GENESIS_FORK_VERSION
    sd      t0, ApiView_genesis_fork_version(a0)
    addi    t0, s1, Node_config
    sd      t0, ApiView_config(a0)
    addi    a0, s1, Node_head_root          # the head
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 1f
    ld      a0, 0(sp)
    ld      t0, NodeBlock_slot(a1)
    sd      t0, ApiView_head_slot(a0)
    ld      t0, NodeBlock_payload_status(a1)
    addi    t0, t0, -PAYLOAD_STATUS_NOT_VALIDATED
    seqz    t0, t0
    sd      t0, ApiView_is_optimistic(a0)
    addi    t0, a0, ApiView_head_root
    COPY32  t0, a1
1:  mv      a0, s2                          # the clock, sync, peers, MetaData
    NODE_CURRENT_SLOT (16)
    ld      t3, 0(sp)
    sd      a0, ApiView_current_slot(t3)
    addi    a1, s1, Node_config
    NODE_FORK (16 + NODE_CURRENT_SLOT_BYTES)
    ld      t3, 0(sp)
    sd      a0, ApiView_fork(t3)
    ld      t0, Node_flags(s1)
    srli    t1, t0, 3                       # NODE_FLAG_SYNCING
    andi    t1, t1, 1
    sd      t1, ApiView_is_syncing(t3)
    srli    t1, t0, 9                       # NODE_FLAG_EL_OFFLINE
    andi    t1, t1, 1
    sd      t1, ApiView_el_offline(t3)
    ld      t0, (Node_peers + 8)(s1)
    sd      t0, ApiView_peers(t3)
    ld      t0, Node_metadata_seq(s1)
    sd      t0, ApiView_seq_number(t3)
    ld      t0, Node_attnets(s1)
    sd      t0, ApiView_attnets(t3)
    LDQ     t0, s1, Node_custody_count      # the custody group count
    sd      t0, ApiView_custody_group_count(t3)
    addi    a0, t3, ApiView_peer_id         # the identity's texts
    ADDQ    a1, s1, Node_api_identity
    li      a2, API_IDENTITY_SIZE
    call    lantern_copy
    ld      a0, 0(sp)
    call    lantern_api_view_finalized
    UNFRAME (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_api_view

/* ApiView_head_finalized of the view a0: 1 when its head_root is the root of the store s2's finalized checkpoint. Uses t0-t2, a6, a7. */
LOCAL_FUNCTION lantern_api_view_finalized
    UNWIND_END_PROLOGUE
    addi    t0, a0, ApiView_head_root
    addi    t1, s2, (Store_finalized_checkpoint + 8)
    li      t2, 0
    NE32    t0, t1, 1f
    li      t2, 1
1:  sd      t2, ApiView_head_finalized(a0)
    ret
END_FUNCTION lantern_api_view_finalized

/*
 * One NODE_ACT_API_SEND of the connection a0, with last 1, at the end of the actions s6: the
 * response of lantern_api_respond with the view a1, the status a2, the body a3 and the flags a4; when it
 * does not fit, the error 500. With API_R_CLOSE, then a NODE_ACT_API_CLOSE. Locals: the
 * connection, the flags, the action, its size.
 */
LOCAL_FUNCTION lantern_node_api_send
    FRAME 32
    sd      a0, 0(sp)
    sd      a4, 8(sp)
    ld      t0, 8(s6)                       # the action, and the room after it
    ld      t1, 16(s6)
    add     t2, s6, t0
    add     t2, t2, t1
    sd      t2, 16(sp)
    ld      t3, 0(s6)
    sub     t3, t3, t0
    sub     t3, t3, t1
    addi    t3, t3, -32
    andi    t3, t3, -8
    sd      t3, 32(t2)                      # its ByteList at 32
    mv      a0, a1
    addi    a1, t2, 32
    call    lantern_api_respond
    beqz    a0, 1f
    li      a0, 0                           # no room: the error 500
    ld      a1, 16(sp)
    addi    a1, a1, 32
    li      a2, 500
    li      a3, API_BODY_ERROR
    ld      a4, 8(sp)
    andi    a4, a4, (API_R_CLOSE | API_R_KEEP)
    call    lantern_api_respond
1:  ld      t2, 16(sp)
    ld      t0, 48(t2)                      # the count; the size to a multiple of 8, zero bytes after
    addi    t1, t0, (56 + 7)
    andi    t1, t1, -8
    sd      t1, 24(sp)
    add     a0, t2, t0
    addi    a0, a0, 56
    addi    a1, t1, -56
    sub     a1, a1, t0
    ZERO_SPAN a0, a1, (8 + 32)
    ld      t2, 16(sp)
    ld      t1, 24(sp)
    sd      t1, 0(t2)
    li      t0, NODE_ACT_API_SEND
    sd      t0, 8(t2)
    ld      t0, 0(sp)
    sd      t0, 16(t2)
    li      t0, 1
    sd      t0, 24(t2)
    addi    t0, t1, -32
    sd      t0, 32(t2)
    ld      t0, 16(s6)
    add     t0, t0, t1
    sd      t0, 16(s6)
    ld      t0, 8(sp)
    andi    t0, t0, API_R_CLOSE
    beqz    t0, 9f
    li      a0, NODE_ACT_API_CLOSE
    li      a1, NODE_ACT_API_CLOSE_SIZE
    call    lantern_node_act
    ld      t0, 0(sp)
    sd      t0, 16(a0)
9:  UNFRAME 32
END_FUNCTION lantern_node_api_send

/*
 * The NODE_EV_API or NODE_EV_API_IDENTITY a0, whose ByteList at 24 is inside it (node.md,
 * NodeEvent): a0 = 0 when it keeps its rules, else 1; a1 = the scratch it needs. Uses t0-t6.
 */
LOCAL_FUNCTION lantern_node_api_check
    UNWIND_END_PROLOGUE
    ld      t0, 8(a0)
    ld      t1, (NodeEvent_bytes + 16)(a0)  # the count
    addi    t2, a0, (NodeEvent_bytes + 24)  # the bytes
    li      t3, NODE_EV_API_IDENTITY
    bne     t0, t3, 5f
    li      t3, API_IDENTITY_SIZE           # IDENTITY: each text in its room, its bytes 0x21 to 0x7e but " and \
    bne     t1, t3, 8f
    ADDRESS t3, node_api_rooms
1:  ld      t4, 0(t3)
    addi    t3, t3, 8
    beqz    t4, 4f
    ld      t5, 0(t2)
    addi    t2, t2, 8
    bgtu    t5, t4, 8f
    li      t6, 0
2:  bgeu    t6, t5, 3f
    add     t0, t2, t6
    lbu     t0, 0(t0)
    addi    t1, t0, -0x21
    li      a1, (0x7e - 0x21)
    bgtu    t1, a1, 8f
    li      a1, 0x22
    beq     t0, a1, 8f
    li      a1, 0x5c
    beq     t0, a1, 8f
    addi    t6, t6, 1
    j       2b
3:  add     t2, t2, t4
    j       1b
4:  li      a0, 0
    li      a1, 0
    ret
5:  ld      t3, 16(a0)                      # API: a connection, not 0
    beqz    t3, 8f
    li      t3, HTTP_REQUEST_FIXED          # an HttpRequest of the count's size
    bltu    t1, t3, 8f
    andi    t3, t1, 7
    bnez    t3, 8f
    ld      t3, HttpRequest_size(t2)
    bne     t3, t1, 8f
    ld      t3, HttpRequest_status(t2)
    bnez    t3, 7f
    li      t4, HttpRequest_path            # with status 0, each part inside
6:  li      t3, HTTP_REQUEST_FIXED
    bgeu    t4, t3, 7f
    add     t3, t2, t4
    ld      t5, 0(t3)
    ld      t6, 8(t3)
    bgtu    t5, t1, 8f
    sub     t5, t1, t5
    bgtu    t6, t5, 8f
    addi    t4, t4, 16
    j       6b
7:  li      a1, NODE_API_SCRATCH
    ld      t3, HttpRequest_status(t2)
    bnez    t3, 71f
    ld      t3, (HttpRequest_query + 8)(t2)
    slli    t3, t3, 2
    add     a1, a1, t3
    ld      t3, (HttpRequest_body + 8)(t2)  # 16 bytes per byte of the body: its ids
    slli    t3, t3, 4
    add     a1, a1, t3
71: li      a0, 0
    ret
8:  li      a0, 1
    li      a1, 0
    ret
END_FUNCTION lantern_node_api_check

/* a0 = the NODE_DB_REF of the Db's record of the block at a0, or 0. Locals: the slot. */
LOCAL_FUNCTION lantern_node_api_db_ref
    FRAME 16
    ld      t0, Node_flags(s1)
    andi    t0, t0, NODE_FLAG_DB
    beqz    t0, 9f
    mv      a1, a0
    ld      a0, Node_db(s1)
    add     a0, s1, a0
    mv      a2, sp
    call    lantern_db_find_root
    ld      a0, 0(sp)
    li      t0, -1
    beq     a0, t0, 9f
    call    lantern_node_db_block
    UNFRAME 16
9:  li      a0, 0
    UNFRAME 16
END_FUNCTION lantern_node_api_db_ref

/*
 * The answer to the NODE_EV_API a0 (node.md, lantern_node_step): s1 the node, s2 the store, s5
 * the scratch, s6 the actions. s3 the event, s4 its HttpRequest, s7 the ApiRoute, s8 the ApiView,
 * s9 the connection, s10 the flags of lantern_api_respond. Locals: L the scratch's size.
 */
LOCAL_FUNCTION lantern_node_api_event
    ENTER (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
    mv      s3, a0
    ld      s9, 16(s3)
    ld      t0, (NodeEvent_bytes + 8)(s3)
    addi    s4, s3, NodeEvent_bytes
    add     s4, s4, t0
    li      s10, 0                          # close after a fault or with close; HTTP/1.0 kept open says so
    ld      t0, HttpRequest_status(s4)
    ld      t1, HttpRequest_close(s4)
    or      t0, t0, t1
    beqz    t0, 1f
    li      s10, API_R_CLOSE
    j       2f
1:  ld      t0, HttpRequest_version(s4)
    li      t1, 10
    bne     t0, t1, 2f
    li      s10, API_R_KEEP
2:  ld      t0, 0(s5)                       # the ApiView, then the ApiRoute, at the end of scratch
    sd      t0, (L + 0)(sp)
    mv      a0, s3
    call    lantern_node_api_check
    ld      t0, (L + 0)(sp)
    sub     t0, t0, a1
    sd      t0, 0(s5)
    add     s8, s5, t0
    ADDQ    s7, s8, ApiView__size
    li      t0, ApiView__size
    sub     t0, a1, t0
    sd      t0, 0(s7)
    mv      a0, s8
    call    lantern_node_api_view
    ld      a2, HttpRequest_status(s4)      # a fault of the request: its status
    bnez    a2, 80f
    mv      a0, s4
    mv      a1, s7
    call    lantern_api_route
    li      t0, LANTERN_INVALID_ROUTE
    bne     a0, t0, 3f
    ld      a2, ApiRoute_status(s7)
    ld      t0, ApiRoute_allow(s7)
    slli    t0, t0, 8
    or      s10, s10, t0
    j       80f
3:  li      a2, 500
    bnez    a0, 80f
    ld      a3, ApiRoute_op(s7)
    li      a2, 200
    li      t0, API_OP_GET_HEALTH
    bne     a3, t0, 4f
    ld      t0, ApiView_is_syncing(s8)      # health: 200, else 206 or syncing_status
    ld      t1, ApiView_is_optimistic(s8)
    or      t0, t0, t1
    ld      t1, ApiView_el_offline(s8)
    or      t0, t0, t1
    li      a3, 0
    beqz    t0, 81f
    li      a2, 206
    ld      t0, ApiRoute_present(s7)
    srli    t0, t0, API_PARAM_SYNCING_STATUS
    andi    t0, t0, 1
    beqz    t0, 81f
    ld      a2, ApiRoute_syncing_status(s7)
    ori     s10, s10, API_R_NO_REASON
    j       81f
4:  li      t0, API_OP_GET_NETWORK_IDENTITY
    beq     a3, t0, 81f
    li      t0, API_OP_GET_NODE_VERSION
    beq     a3, t0, 81f
    li      t0, API_OP_GET_NODE_VERSION_V2
    beq     a3, t0, 81f
    li      t0, API_OP_GET_SYNCING_STATUS
    beq     a3, t0, 81f
    li      t0, API_OP_GET_PEER_COUNT
    beq     a3, t0, 81f
    li      t0, API_OP_GET_PEERS
    beq     a3, t0, 56f
    li      t0, API_OP_GET_PEER
    beq     a3, t0, 55f
    li      t0, API_OP_GET_GENESIS
    beq     a3, t0, 81f
    li      t0, API_OP_GET_FORK_SCHEDULE
    beq     a3, t0, 81f
    li      t0, API_OP_GET_DEPOSIT_CONTRACT
    beq     a3, t0, 81f
    li      a2, 404
    andi    s3, s10, API_R_CLOSE            # s3: the answer flags of a work or a stream
    snez    s3, s3
    ld      t0, HttpRequest_version(s4)
    addi    t0, t0, -10
    seqz    t0, t0
    slli    t0, t0, 1
    or      s3, s3, t0
    addi    t0, a3, -API_OP_GET_LIGHT_CLIENT_BOOTSTRAP  # the light client reads: of the light client store
    li      t1, API_OP_GET_LIGHT_CLIENT_OPTIMISTIC_UPDATE - API_OP_GET_LIGHT_CLIENT_BOOTSTRAP
    bleu    t0, t1, 549f
    li      t0, API_OP_GET_BLOCK_ROOT
    beq     a3, t0, 65f
    li      t0, API_OP_GET_BLOCK_HEADER
    beq     a3, t0, 65f
    li      t0, API_OP_GET_BLOCK_V2
    beq     a3, t0, 65f
    li      t0, API_OP_GET_BLOCK_ATTESTATIONS_V2
    beq     a3, t0, 65f
    li      t0, API_OP_GET_BLINDED_BLOCK
    beq     a3, t0, 65f
    li      t0, API_OP_GET_SIGNED_EXECUTION_PAYLOAD_ENVELOPE
    beq     a3, t0, 65f
    li      t0, API_OP_GET_BLOB_SIDECARS
    beq     a3, t0, 65f
    li      t0, API_OP_GET_DEBUG_DATA_COLUMN_SIDECARS
    beq     a3, t0, 65f
    li      t0, API_OP_GET_BLOBS
    beq     a3, t0, 65f
    li      t0, API_OP_GET_BLOCK_REWARDS
    beq     a3, t0, 547f
    li      t0, API_OP_GET_SYNC_COMMITTEE_REWARDS
    beq     a3, t0, 547f
    li      t0, API_OP_GET_ATTESTATIONS_REWARDS
    beq     a3, t0, 548f
    li      t0, API_OP_GET_STATE_ROOT
    beq     a3, t0, 66f
    li      t0, API_OP_GET_STATE_FORK
    beq     a3, t0, 66f
    li      t0, API_OP_GET_STATE_FINALITY_CHECKPOINTS
    beq     a3, t0, 66f
    li      t0, API_OP_GET_STATE_RANDAO
    beq     a3, t0, 66f
    li      t0, API_OP_GET_EPOCH_SYNC_COMMITTEES
    beq     a3, t0, 66f
    li      t0, API_OP_GET_PROPOSER_LOOKAHEAD
    beq     a3, t0, 66f
    li      t0, API_OP_GET_STATE_PTC
    beq     a3, t0, 66f
    li      t0, API_OP_GET_STATE_BUILDERS
    beq     a3, t0, 66f
    addi    t1, a3, -API_OP_GET_PENDING_CONSOLIDATIONS
    li      t0, 2
    bleu    t1, t0, 66f
    addi    t1, a3, -API_OP_GET_BUILDER_PENDING_PAYMENTS    # and the builder pending lists
    li      t0, 1
    bleu    t1, t0, 66f
    li      t0, API_OP_GET_SPEC
    beq     a3, t0, 67f
    li      t0, API_OP_GET_DEBUG_CHAIN_HEADS_V2
    beq     a3, t0, 67f
    li      t0, API_OP_GET_DEBUG_FORK_CHOICE
    beq     a3, t0, 67f
    li      t0, API_OP_GET_DEBUG_FORK_CHOICE_V2
    beq     a3, t0, 67f
    li      t0, API_OP_GET_BLOCK_HEADERS
    beq     a3, t0, 57f
    li      t0, API_OP_GET_PROPOSER_DUTIES
    beq     a3, t0, 63f
    li      t0, API_OP_GET_PROPOSER_DUTIES_V2
    beq     a3, t0, 63f
    li      t0, API_OP_PRODUCE_ATTESTATION_DATA
    beq     a3, t0, 59f
    li      t0, API_OP_PRODUCE_BLOCK_V3
    beq     a3, t0, 540f
    li      t0, API_OP_PRODUCE_BLOCK_V4
    beq     a3, t0, 540f
    li      t0, API_OP_GET_EXECUTION_PAYLOAD_ENVELOPE
    beq     a3, t0, 5403f
    li      t0, API_OP_GET_ATTESTER_DUTIES
    beq     a3, t0, 58f
    li      t0, API_OP_GET_PTC_DUTIES
    beq     a3, t0, 58f
    li      t0, API_OP_PRODUCE_PAYLOAD_ATTESTATION_DATA
    beq     a3, t0, 586f
    li      t0, API_OP_GET_SYNC_COMMITTEE_DUTIES
    beq     a3, t0, 53f
    li      t0, API_OP_GET_LIVENESS
    beq     a3, t0, 52f
    li      t0, API_OP_EVENTSTREAM
    beq     a3, t0, 61f
    li      t0, API_OP_GET_POOL_VOLUNTARY_EXITS
    beq     a3, t0, 68f
    li      t0, API_OP_GET_POOL_PROPOSER_SLASHINGS
    beq     a3, t0, 68f
    li      t0, API_OP_GET_POOL_ATTESTER_SLASHINGS_V2
    beq     a3, t0, 68f
    li      t0, API_OP_GET_POOL_BLS_TO_EXECUTION_CHANGES
    beq     a3, t0, 68f
    li      t0, API_OP_GET_POOL_ATTESTATIONS_V2
    beq     a3, t0, 68f
    li      t0, API_OP_GET_AGGREGATED_ATTESTATION_V2
    beq     a3, t0, 68f
    li      t0, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    beq     a3, t0, 68f
    li      t0, API_OP_GET_POOL_PAYLOAD_ATTESTATIONS
    beq     a3, t0, 68f
    li      t0, API_OP_GET_PROPOSER_PREFERENCES
    beq     a3, t0, 68f
    li      t0, API_OP_PREPARE_BEACON_COMMITTEE_SUBNET     # the subscriptions: as a pool POST
    beq     a3, t0, 60f
    li      t0, API_OP_PREPARE_SYNC_COMMITTEE_SUBNETS
    beq     a3, t0, 60f
    li      t0, API_OP_PREPARE_BEACON_PROPOSER
    beq     a3, t0, 60f
    li      t0, API_OP_REGISTER_VALIDATOR
    beq     a3, t0, 60f
    li      t0, API_OP_PUBLISH_BLOCK_V2
    beq     a3, t0, 545f
    li      t0, API_OP_PUBLISH_BLINDED_BLOCK_V2
    beq     a3, t0, 545f
    li      t0, API_OP_PUBLISH_EXECUTION_PAYLOAD_ENVELOPE
    beq     a3, t0, 545f
    mv      a0, a3
    call    lantern_node_submit_topic
    bnez    a0, 60f
    addi    t0, a3, -API_OP_GET_STATE_VALIDATORS   # the six validator operations and getEpochCommittees: a state
    li      t1, API_OP_GET_EPOCH_COMMITTEES - API_OP_GET_STATE_VALIDATORS
    bleu    t0, t1, 66f
    li      t0, API_OP_GET_STATE_V2
    bne     a3, t0, 7f
66: ld      t0, ApiRoute_id_kind(s7)        # a state root: a work finds its slot first
    li      t1, API_ID_ROOT
    bne     t0, t1, 69f
    mv      a0, s9
    mv      a1, s7
    mv      a2, s3
    li      a3, 0
    call    lantern_node_api_lookup
    mv      a2, a0
    bnez    a0, 80f
    j       90f
69: li      t0, 1                           # a state: its lookup, then the state at its slot; the replay may come
    STQ     t0, s8, ApiView_look_replay
    mv      a0, s7
    mv      a1, s8
    call    lantern_node_api_state
    mv      a2, a0
    li      t0, 1
    beq     a0, t0, 698f
    bnez    a0, 80f
    sd      zero, ApiView_look_data(s8)
    mv      a0, s9
    mv      a1, s7
    mv      a2, s3
    mv      a3, s8
    call    lantern_node_api_state_answer
    mv      a2, a0
    bnez    a0, 80f
    j       90f
698: mv     a0, s9                          # the replay: the request waits in a lookup entry
    mv      a1, s7
    mv      a2, s3
    li      a3, 1
    call    lantern_node_api_lookup
    mv      a2, a0
    bnez    a0, 80f
    j       90f
53: li      a2, 503                         # getSyncCommitteeDuties: 503 while syncing; 400 past the next period, with no index or a key
    ld      t0, ApiView_is_syncing(s8)
    bnez    t0, 80f
    li      a2, 400
    ld      t0, ApiRoute_list(s7)
    ld      t1, (ApiRoute_list + 8)(s7)
    beqz    t1, 80f
    add     t0, s7, t0
531: ld     t2, 0(t0)
    li      t3, API_VALIDATOR_INDEX
    bne     t2, t3, 80f
    addi    t0, t0, 64
    addi    t1, t1, -1
    bnez    t1, 531b
    mv      a0, s2
    NODE_CURRENT_SLOT (L + 16)
    li      t1, SLOTS_PER_EPOCH * EPOCHS_PER_SYNC_COMMITTEE_PERIOD
    divu    t0, a0, t1
    addi    t0, t0, 1
    ld      t2, ApiRoute_epoch(s7)
    li      t1, EPOCHS_PER_SYNC_COMMITTEE_PERIOD
    divu    t2, t2, t1
    li      a2, 400
    bgtu    t2, t0, 80f
    sd      t2, (L + 8)(sp)                 # the epoch's period
    addi    a0, s1, Node_head_root          # the head's post-state, of altair on, at the epoch's period or the one before
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 532f
    ld      a0, NodeBlock_slot(a1)
    addi    a1, s1, Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    li      t0, FORK_ALTAIR
    bltu    a0, t0, 532f
    addi    a0, s1, Node_head_root
    call    lantern_node_find_block
    ld      t0, NodeBlock_slot(a1)
    li      t1, SLOTS_PER_EPOCH * EPOCHS_PER_SYNC_COMMITTEE_PERIOD
    divu    t0, t0, t1
    ld      t2, (L + 8)(sp)
    bltu    t2, t0, 532f
    sub     t2, t2, t0
    li      t1, 1
    bgtu    t2, t1, 532f
    sd      t2, (L + 8)(sp)                 # 1: the next period
    li      t0, API_ID_HEAD
    sd      t0, ApiRoute_id_kind(s7)
    mv      a0, s7
    mv      a1, s8
    call    lantern_node_api_state
    li      a2, 400
    bnez    a0, 80f
    ld      t0, (L + 8)(sp)
    STQ     t0, s8, ApiView_next_period
    mv      a0, s7                          # its ids in the work's data
    call    lantern_node_api_ids
    sd      a0, ApiView_look_data(s8)
    j       67f
532: mv     a0, s2                          # else the state of the epoch's first slot, as getAttesterDuties
    NODE_CURRENT_SLOT (L + 16)
    ld      t2, ApiRoute_epoch(s7)
    li      t1, SLOTS_PER_EPOCH
    j       583f
52: li      a2, 503                         # getLiveness: 503 while syncing; 400 outside the previous to the next epoch, with no index or a key
    ld      t0, ApiView_is_syncing(s8)
    bnez    t0, 80f
    li      a2, 400
    ld      t0, ApiRoute_list(s7)
    ld      t1, (ApiRoute_list + 8)(s7)
    beqz    t1, 80f
    add     t0, s7, t0
521: ld     t2, 0(t0)
    li      t3, API_VALIDATOR_INDEX
    bne     t2, t3, 80f
    addi    t0, t0, 64
    addi    t1, t1, -1
    bnez    t1, 521b
    mv      a0, s2
    NODE_CURRENT_SLOT (L + 16)
    li      t1, SLOTS_PER_EPOCH
    divu    t0, a0, t1                      # the store's epoch
    ld      t2, ApiRoute_epoch(s7)
    li      a2, 400
    addi    t1, t0, 1
    bgtu    t2, t1, 80f
    beqz    t0, 522f
    addi    t0, t0, -1
    bltu    t2, t0, 80f
522: li     t0, API_ID_HEAD                 # the head's post-state at its slot; none: 500
    sd      t0, ApiRoute_id_kind(s7)
    mv      a0, s7
    mv      a1, s8
    call    lantern_node_api_state
    li      a2, 500
    bnez    a0, 80f
    ld      t0, ApiRoute_epoch(s7)          # the epoch in the work's arg, in place of the slot
    sd      t0, ApiView_head_slot(s8)
    mv      a0, s7                          # its ids in the work's data
    call    lantern_node_api_ids
    sd      a0, ApiView_look_data(s8)
    j       67f
58: li      a2, 503                         # getAttesterDuties: 503 while syncing; 400 past the next epoch, with no index or a key
    ld      t0, ApiView_is_syncing(s8)
    bnez    t0, 80f
    li      a2, 400
    ld      t0, ApiRoute_list(s7)
    ld      t1, (ApiRoute_list + 8)(s7)
    beqz    t1, 80f
    add     t0, s7, t0
581: ld     t2, 0(t0)
    li      t3, API_VALIDATOR_INDEX
    bne     t2, t3, 80f
    addi    t0, t0, 64
    addi    t1, t1, -1
    bnez    t1, 581b
    mv      a0, s2
    NODE_CURRENT_SLOT (L + 16)
    li      t1, SLOTS_PER_EPOCH
    divu    t0, a0, t1
    addi    t0, t0, 1
    ld      t2, ApiRoute_epoch(s7)
    li      a2, 400
    bgtu    t2, t0, 80f
    ld      t3, ApiRoute_op(s7)             # getPtcDuties: 400 for an epoch of a fork before gloas
    li      t4, API_OP_GET_PTC_DUTIES
    bne     t3, t4, 583f
    mul     a0, t2, t1
    ADDQ    a1, s1, Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    li      a2, 400
    li      t0, FORK_GLOAS
    bltu    a0, t0, 80f
    mv      a0, s2
    NODE_CURRENT_SLOT (L + 16)
    li      t1, SLOTS_PER_EPOCH
    ld      t2, ApiRoute_epoch(s7)
583: mul    t2, t2, t1                      # the state of the first slot, as getProposerDuties; none: 400
    sd      t2, ApiRoute_id_slot(s7)
    li      t0, API_ID_SLOT
    bleu    t2, a0, 582f
    li      t0, API_ID_HEAD
582: sd     t0, ApiRoute_id_kind(s7)
    ld      t2, ApiRoute_op(s7)             # getAttesterDuties and getPtcDuties of a slot: the replay may come
    li      t1, API_OP_GET_ATTESTER_DUTIES
    beq     t2, t1, 5821f
    li      t1, API_OP_GET_PTC_DUTIES
    bne     t2, t1, 584f
5821: li    t1, API_ID_SLOT
    bne     t0, t1, 584f
    li      t1, 1
    STQ     t1, s8, ApiView_look_replay
584: mv     a0, s7
    mv      a1, s8
    call    lantern_node_api_state
    mv      a2, a0
    li      t1, 1
    bne     a0, t1, 585f
    j       698b
585: li     a2, 400
    bnez    a0, 80f
    ld      t0, ApiRoute_id_slot(s7)
    sd      t0, ApiView_head_slot(s8)
    mv      a0, s8
    call    lantern_node_api_advance
    mv      a0, s7                          # its ids in the work's data
    call    lantern_node_api_ids
    sd      a0, ApiView_look_data(s8)
    j       67f
586: li     a2, 503                         # producePayloadAttestationData: 503 while syncing
    ld      t0, ApiView_is_syncing(s8)
    bnez    t0, 80f
    mv      a0, s2                          # 400 for a slot other than the store's, or of a fork before gloas
    NODE_CURRENT_SLOT (L + 16)
    li      a2, 400
    ld      t0, ApiRoute_slot(s7)
    bne     t0, a0, 80f
    ADDQ    a1, s1, Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    li      a2, 400
    li      t0, FORK_GLOAS
    bltu    a0, t0, 80f
    sd      a0, ApiView_fork(s8)            # Eth-Consensus-Version: the slot's fork
    ADDQ    a0, s1, Node_head_root          # 204, with no body, when the head's slot is not the slot
    call    lantern_node_find_block
    li      a2, 204
    li      a3, 0
    li      t0, -1
    beq     a0, t0, 81f
    ld      t0, NodeBlock_slot(a1)
    ld      t1, ApiRoute_slot(s7)
    bne     t0, t1, 81f
    mv      s3, a1                          # its PayloadAttestationData's SSZ bytes at ApiView_att: the head's root and the slot
    ADDQ    a0, s8, ApiView_att
    COPY32  a0, s3
    STQ     t1, s8, ApiView_att + 32
    li      t3, 0                           # payload_present: an envelope that joined before get_payload_due_ms into the slot
    ld      t0, NodeBlock_envelope_status(s3)
    beqz    t0, 587f
    li      t2, NODE_ENVELOPE_INVALID
    beq     t0, t2, 587f
    LDQ     t0, s2, Store_config + CONFIG_PAYLOAD_DUE_BPS
    LDQ     t4, s2, Store_config + CONFIG_SLOT_DURATION_MS
    mulhu   t2, t0, t4
    bnez    t2, 5861f
    mul     t0, t0, t4
    li      t2, BASIS_POINTS / 2
    add     t0, t0, t2
    bltu    t0, t2, 5861f
    li      t2, BASIS_POINTS
    divu    t0, t0, t2                      # get_payload_due_ms(), rounded to the nearest ms
    mul     t2, t1, t4                      # the slot's start
    ld      t4, Store_genesis_time_ms(s2)
    add     t2, t2, t4
    add     t0, t2, t0
    bgeu    t0, t2, 5862f
5861: li    t0, -1                          # past 2^64: all of time
5862: ld    t2, NodeBlock_envelope_ms(s3)
    sltu    t3, t2, t0
587: ADDQ   t0, s8, ApiView_att + 40
    sb      t3, 0(t0)
    li      t3, 1                           # blob_data_available: no commitments, or each column it samples
    ld      t0, NodeBlock_blobs(s3)
    beqz    t0, 588f
    mv      a0, s3
    NODE_COLUMNS_LOOKUP (L + 16), 1
    mv      t3, a0
588: ADDQ   t0, s8, ApiView_att + 41
    sb      t3, 0(t0)
    ori     s10, s10, API_R_VERSION
    ld      t0, ApiRoute_response(s7)
    li      t1, API_TYPE_SSZ
    bne     t0, t1, 589f
    ori     s10, s10, API_R_SSZ
589: li     a2, 200
    li      a3, API_OP_PRODUCE_PAYLOAD_ATTESTATION_DATA
    j       81f
540: li     a2, 503                         # produceBlockV3 and V4: 503 while syncing; 400 for a slot of the other's forks, V4 with another consensus_version
    ld      t0, ApiView_is_syncing(s8)
    bnez    t0, 80f
    ld      a0, ApiRoute_slot(s7)
    ADDQ    a1, s1, Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    li      a2, 400
    ld      t0, ApiRoute_op(s7)
    li      t1, API_OP_PRODUCE_BLOCK_V4
    beq     t0, t1, 5401f
    li      t1, FORK_GLOAS                  # V3: before gloas
    bgeu    a0, t1, 80f
    j       5402f
5401: li    t1, FORK_GLOAS                  # V4: gloas or later, the slot's fork as consensus_version
    bltu    a0, t1, 80f
    LDQ     t0, s7, ApiRoute_consensus_version
    bne     t0, a0, 80f
    LDQ     t0, s4, HttpRequest_body + 8    # a body of no bytes
    beqz    t0, 80f
5402: mv    a0, s2                          # 400 at or below the head's slot, or past the store's slot + 1
    NODE_CURRENT_SLOT (L + 16)
    ld      t1, ApiRoute_slot(s7)
    li      a2, 400
    addi    a0, a0, 1
    bgtu    t1, a0, 80f
    ld      t0, ApiView_head_slot(s8)
    bleu    t1, t0, 80f
    li      t0, API_ID_HEAD                 # the head's post-state brought to the slot, which may be past the store's
    sd      t0, ApiRoute_id_kind(s7)
    mv      a0, s7
    mv      a1, s8
    call    lantern_node_api_state
    li      a2, 500
    bnez    a0, 80f
    ld      t0, ApiRoute_slot(s7)
    sd      t0, ApiView_head_slot(s8)
    mv      a0, s8
    call    lantern_node_api_advance
    mv      a0, s9
    mv      a1, s7
    mv      a2, s3
    mv      a3, s8
    mv      a4, s4
    call    lantern_node_api_produce
    mv      a2, a0
    bnez    a0, 80f
    j       90f
5403: li    a2, 404                         # getExecutionPayloadEnvelope: the cache of produceBlockV4 of its slot and root, then a stream of its envelope
    LDQ     t2, s1, Node_produced_id
    beqz    t2, 80f
    LDQ     t0, s1, Node_produced_slot
    ld      t1, ApiRoute_slot(s7)
    bne     t0, t1, 80f
    ADDQ    t0, s1, Node_produced_root
    ADDQ    t1, s7, ApiRoute_root
    NE32    t0, t1, 80f
    sd      t2, ApiView_look_data(s8)
    LDQ     t0, s1, Node_produced_slot
    sd      t0, ApiView_head_slot(s8)
    j       64f
59: li      a2, 503                         # produceAttestationData: 503 while syncing; 400 past the store's slot
    ld      t0, ApiView_is_syncing(s8)
    bnez    t0, 80f
    mv      a0, s2
    NODE_CURRENT_SLOT (L + 16)
    ld      t1, ApiRoute_slot(s7)
    li      a2, 400
    bgtu    t1, a0, 80f
    li      t0, API_ID_SLOT                 # the state of the slot, as a state_id of it; none: 400
    sd      t0, ApiRoute_id_kind(s7)
    sd      t1, ApiRoute_id_slot(s7)
    mv      a0, s7
    mv      a1, s8
    call    lantern_node_api_state
    li      a2, 400
    bnez    a0, 80f
    li      a2, 503                         # an optimistic block: 503
    ld      t0, ApiView_is_optimistic(s8)
    bnez    t0, 80f
    mv      a0, s8
    call    lantern_node_api_advance
    addi    a0, s7, ApiRoute_committee_index    # its committee index in the work's data
    call    lantern_node_api_put8
    sd      a0, ApiView_look_data(s8)
    ld      t0, ApiRoute_response(s7)       # SSZ: an answer flag
    li      t1, API_TYPE_SSZ
    bne     t0, t1, 67f
    ori     s3, s3, API_ANSWER_SSZ
    j       67f
56: ld      t0, ApiRoute_present(s7)        # getPeers: its state and direction sets, all bits with none
    li      t1, -1
    li      t2, 1 << API_PARAM_STATE
    and     t2, t0, t2
    beqz    t2, 561f
    ld      t1, ApiRoute_peer_states(s7)
561: STQ    t1, s8, ApiView_peer_states
    li      t1, -1
    li      t2, 1 << API_PARAM_DIRECTION
    and     t2, t0, t2
    beqz    t2, 562f
    ld      t1, ApiRoute_peer_directions(s7)
562: STQ    t1, s8, ApiView_peer_directions
    STQ     s1, s8, ApiView_node
    li      a2, 200
    li      a3, API_OP_GET_PEERS
    j       81f
55: mv      a0, s7                          # getPeer: the peer of its peer_id, else 404
    call    lantern_node_api_find_peer
    li      a2, 404
    beqz    a0, 80f
    STQ     a0, s8, ApiView_peer
    li      a2, 200
    li      a3, API_OP_GET_PEER
    j       81f
57: mv      a0, s9                          # getBlockHeaders: a stream of the blocks of its query
    mv      a1, s7
    mv      a2, s3
    call    lantern_node_api_headers_stream
    j       90f
68: mv      a0, s9                          # a pool GET: a stream of the pool; getAggregatedAttestationV2 with none 404
    mv      a1, s7
    mv      a2, s3
    mv      a3, s8
    call    lantern_node_api_pool_stream
    mv      a2, a0
    bnez    a0, 80f
    j       90f
548: ld     t0, ApiRoute_epoch(s7)          # getAttestationsRewards: the state of the last slot of epoch + 1, a stream of it
    li      a2, 404
    addi    t0, t0, 2
    li      t1, 2
    bltu    t0, t1, 80f
    sd      t0, (L + 8)(sp)
    mv      a0, s2
    NODE_CURRENT_SLOT (L + 16)
    addi    t1, a0, 1
    li      t2, SLOTS_PER_EPOCH
    divu    t1, t1, t2
    ld      t0, (L + 8)(sp)
    li      a2, 404
    bgtu    t0, t1, 80f
    mul     t0, t0, t2
    addi    t0, t0, -1
    li      t1, API_ID_SLOT
    sd      t1, ApiRoute_id_kind(s7)
    sd      t0, ApiRoute_id_slot(s7)
    mv      a0, s7
    mv      a1, s8
    call    lantern_node_api_state
    mv      a2, a0
    bnez    a0, 80f
    mv      a0, s8
    call    lantern_node_api_advance
    mv      a0, s7                          # its ids, as a validator stream's
    call    lantern_node_api_ids
    sd      a0, ApiView_look_data(s8)
    j       64f
547: mv     a0, s9                          # getBlockRewards, getSyncCommitteeRewards: a work of the block on its pre-state
    mv      a1, s7
    mv      a2, s3
    mv      a3, s8
    call    lantern_node_api_rewards
    mv      a2, a0
    bnez    a0, 80f
    j       90f
545: li     a2, 503                         # publishBlockV2, publishBlindedBlockV2, publishExecutionPayloadEnvelope: 503 while syncing; a work decodes the body
    ld      t0, ApiView_is_syncing(s8)
    bnez    t0, 80f
    mv      a0, s9
    mv      a1, s7
    mv      a2, s3
    mv      a3, s4
    call    lantern_node_api_publish
    mv      a2, a0
    bnez    a0, 80f
    j       90f
60: mv      a0, s9                          # a pool POST: a work checks its operations
    mv      a1, s7
    mv      a2, s3
    mv      a3, s4
    mv      a4, s8
    call    lantern_node_api_submit
    mv      a2, a0
    bnez    a0, 80f
    j       90f
61: mv      a0, s9                          # eventstream: an entry, and the head
    mv      a1, s7
    mv      a2, s3
    call    lantern_node_api_subscribe
    j       90f
63: li      a2, 503                         # getProposerDuties: 503 while syncing; 400 past the next epoch
    ld      t0, ApiView_is_syncing(s8)
    bnez    t0, 80f
    mv      a0, s2
    NODE_CURRENT_SLOT (L + 16)
    li      t1, SLOTS_PER_EPOCH
    divu    t0, a0, t1
    addi    t0, t0, 1
    ld      t2, ApiRoute_epoch(s7)
    li      a2, 400
    bgtu    t2, t0, 80f
    mul     t2, t2, t1                      # the first slot: as a state_id of it; past the store's slot, the head's post-state
    sd      t2, ApiRoute_id_slot(s7)
    li      t0, API_ID_SLOT
    bleu    t2, a0, 62f
    li      t0, API_ID_HEAD
62: sd      t0, ApiRoute_id_kind(s7)
    li      t1, API_ID_SLOT                 # a slot: the replay may come
    bne     t0, t1, 621f
    li      t1, 1
    STQ     t1, s8, ApiView_look_replay
621: mv     a0, s7
    mv      a1, s8
    call    lantern_node_api_state
    mv      a2, a0
    li      t1, 1
    bne     a0, t1, 622f
    j       698b
622: bnez   a0, 80f
    ld      t0, ApiRoute_id_slot(s7)        # brought to the first slot
    sd      t0, ApiView_head_slot(s8)
    mv      a0, s8
    call    lantern_node_api_advance
    j       67f
65: mv      a0, s7                          # a block: its lookup
    mv      a1, s8
    call    lantern_node_api_block
    mv      a2, a0
    bnez    a0, 80f
    ld      a3, ApiRoute_op(s7)
    li      a2, 200
    li      t0, API_OP_GET_BLOCK_ROOT       # getBlockRoot: the answer at once
    beq     a3, t0, 81f
    li      t0, API_OP_GET_BLOCK_V2
    beq     a3, t0, 64f
    li      t0, API_OP_GET_BLOCK_ATTESTATIONS_V2
    beq     a3, t0, 64f
    li      t0, API_OP_GET_BLINDED_BLOCK
    beq     a3, t0, 64f
    li      t0, API_OP_GET_SIGNED_EXECUTION_PAYLOAD_ENVELOPE
    beq     a3, t0, 541f
    li      t0, API_OP_GET_BLOB_SIDECARS
    beq     a3, t0, 54f
    li      t0, API_OP_GET_DEBUG_DATA_COLUMN_SIDECARS
    beq     a3, t0, 54f
    li      t0, API_OP_GET_BLOBS
    beq     a3, t0, 55f
67: ld      a0, ApiRoute_op(s7)             # a work
    mv      a1, s9
    mv      a2, s3
    mv      a3, s8
    call    lantern_node_api_encode
    mv      a2, a0
    bnez    a0, 80f
    j       90f
549: mv     a0, s7                          # the light client reads: a work
    mv      a1, s9
    mv      a2, s3
    call    lantern_node_api_lc
    mv      a2, a0
    bnez    a0, 80f
    j       90f
541: mv     a0, s8                          # getSignedExecutionPayloadEnvelope: the block's envelope, then a stream of it
    call    lantern_node_api_envelope
    mv      a2, a0
    bnez    a0, 80f
    j       64f
54: mv      a0, s9                          # a sidecar stream of the block
    mv      a1, s7
    mv      a2, s3
    mv      a3, s8
    call    lantern_node_api_sidecar_stream
    beqz    a0, 90f
    mv      a2, a0
    j       80f
55: mv      a0, s9                          # getBlobs: the blob stream of the block
    mv      a1, s7
    mv      a2, s3
    mv      a3, s8
    call    lantern_node_api_blob_stream
    beqz    a0, 90f
    mv      a2, a0
    j       80f
64: mv      a0, s9                          # a stream of the answer
    mv      a1, s7
    mv      a2, s3
    mv      a3, s8
    call    lantern_node_api_stream
    beqz    a0, 90f
    mv      a2, a0
    j       80f
7:  li      a2, 501                         # another operation
80: li      a3, API_BODY_ERROR
81: mv      a0, s9
    mv      a1, s8
    mv      a4, s10
    call    lantern_node_api_send
90: ld      t0, (L + 0)(sp)
    sd      t0, 0(s5)
    LEAVE (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_api_event

/*
 * The NODE_EV_WORK_DONE a0 of a NODE_WORK_API_ENCODE (node.md, lantern_node_step): its response
 * to the connection, or the error 500. s1 the node, s6 the actions. s3 the event, s4 the action,
 * s7 the flags.
 */
/*
 * The answer of a state operation (beacon-api.md) for the connection a0, the route a1, the answer
 * flags a2 and the view a3 whose state lantern_node_api_state found: the state at head_slot, then a stream
 * or a work. A validator operation's ids: look_data when it is not 0, else the route's. a0 = 0, or
 * the status of an error. s3 the flags, s7 the route, s8 the view, s9 the connection.
 */
LOCAL_FUNCTION lantern_node_api_state_answer
    ENTER 0
    mv      s9, a0
    mv      s7, a1
    mv      s3, a2
    mv      s8, a3
    mv      a0, s8
    call    lantern_node_api_advance
    ld      t0, ApiRoute_op(s7)
    li      t1, API_OP_GET_STATE_V2
    beq     t0, t1, 64f
    addi    t1, t0, -API_OP_GET_PENDING_CONSOLIDATIONS  # the pending lists: a stream of the state, no data
    li      t2, 2
    bleu    t1, t2, 781f
    addi    t1, t0, -API_OP_GET_BUILDER_PENDING_PAYMENTS    # and the builder pending lists
    li      t2, 1
    bgtu    t1, t2, 5f
781: sd     zero, ApiView_look_data(s8)
    j       64f
5:  li      t1, API_OP_GET_STATE_PTC        # getStatePtc: the route's slot in the work's data, no data when not given; SSZ an answer flag
    bne     t0, t1, 791f
    sd      zero, ApiView_look_data(s8)
    ld      t1, ApiRoute_present(s7)
    andi    t1, t1, (1 << API_PARAM_SLOT)
    beqz    t1, 792f
    addi    a0, s7, ApiRoute_slot
    call    lantern_node_api_put8
    sd      a0, ApiView_look_data(s8)
792: ld     t1, ApiRoute_response(s7)
    li      t2, API_TYPE_SSZ
    bne     t1, t2, 67f
    ori     s3, s3, API_ANSWER_SSZ
    j       67f
791: li     t1, API_OP_GET_STATE_RANDAO     # getStateRandao, getEpochSyncCommittees: the epoch in the work's data
    beq     t0, t1, 2f
    li      t1, API_OP_GET_EPOCH_SYNC_COMMITTEES
    beq     t0, t1, 2f
    li      t1, API_OP_GET_PROPOSER_LOOKAHEAD   # getProposerLookahead: SSZ, an answer flag
    bne     t0, t1, 3f
    ld      t1, ApiRoute_response(s7)
    li      t2, API_TYPE_SSZ
    bne     t1, t2, 67f
    ori     s3, s3, API_ANSWER_SSZ
    j       67f
2:  ld      t1, ApiRoute_present(s7)
    andi    t1, t1, (1 << API_PARAM_EPOCH)
    bnez    t1, 4f
    li      t1, -1
    sd      t1, ApiRoute_epoch(s7)
4:  addi    a0, s7, ApiRoute_epoch
    call    lantern_node_api_put8
    sd      a0, ApiView_look_data(s8)
    j       67f
3:  li      t1, API_OP_GET_STATE_BUILDERS   # getStateBuilders: as a validator stream
    beq     t0, t1, 31f
    addi    t0, t0, -API_OP_GET_STATE_VALIDATORS
    li      t1, API_OP_GET_EPOCH_COMMITTEES - API_OP_GET_STATE_VALIDATORS
    bgtu    t0, t1, 67f
31: ld      t0, ApiView_look_data(s8)       # the validator operations: their ids; getStateValidator a work, the others a stream
    bnez    t0, 6f
    mv      a0, s7
    call    lantern_node_api_ids
    sd      a0, ApiView_look_data(s8)
6:  ld      t0, ApiRoute_op(s7)
    li      t1, API_OP_GET_STATE_VALIDATOR
    bne     t0, t1, 64f
67: ld      a0, ApiRoute_op(s7)             # a work
    mv      a1, s9
    mv      a2, s3
    mv      a3, s8
    call    lantern_node_api_encode
    LEAVE 0
64: mv      a0, s9                          # a stream of the answer
    mv      a1, s7
    mv      a2, s3
    mv      a3, s8
    call    lantern_node_api_stream
    LEAVE 0
END_FUNCTION lantern_node_api_state_answer

/*
 * The state of the chain at the slot a0, as for a state_id of it, and past the store's slot the
 * head's post-state brought to it (beacon-api.md, getBlockRewards), with the route s3 and the view
 * s4: a0 = 0 or 404, a1 its id, a2 1 when it is a copy. Locals: L the slot.
 */
LOCAL_FUNCTION lantern_node_api_rewards_state
    ENTER (16 + NODE_CURRENT_SLOT_BYTES)
    sd      a0, (L + 0)(sp)
    mv      a0, s2
    NODE_CURRENT_SLOT (L + 16)
    ld      t1, (L + 0)(sp)
    li      t0, API_ID_SLOT
    bleu    t1, a0, 1f
    li      t0, API_ID_HEAD
1:  sd      t0, ApiRoute_id_kind(s3)
    sd      t1, ApiRoute_id_slot(s3)
    sd      zero, ApiView_look_copy(s4)
    mv      a0, s3
    mv      a1, s4
    call    lantern_node_api_state
    bnez    a0, 9f
    ld      t0, (L + 0)(sp)
    sd      t0, ApiView_head_slot(s4)
    mv      a0, s4
    call    lantern_node_api_advance
    ld      a1, ApiView_look_state(s4)
    ld      a2, ApiView_look_copy(s4)
    li      a0, 0
9:  LEAVE (16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_api_rewards_state

/*
 * getBlockRewards and getSyncCommitteeRewards (node.md, NODE_EV_API): the block, a NodeBlock with
 * bytes; P, its parent's post-state brought to its slot; getSyncCommitteeRewards its ids as state_b,
 * getBlockRewards of a phase0 block the E states as state_b and state_c; a NODE_WORK_API_ENCODE, then
 * a STATE_FREE of each copy. (connection a0, route a1, answer flags a2, view a3) -> a0 = 0, or the
 * error status. s3 the route, s4 the view, s7 the parent. Locals: L the connection, L+8 the flags,
 * L+16 P, L+24 state_b, L+32 state_c, L+40 1 when state_b is a copy, L+48 1 when state_c is, L+56 the
 * block's slot, L+64 its values, L+72 its bytes, L+80 its fork, L+88 a slot, L+96 the status.
 */
LOCAL_FUNCTION lantern_node_api_rewards
    ENTER (NODE_FORK_LOCALS + 112)
    sd      a0, (L + 0)(sp)
    sd      a2, (L + 8)(sp)
    mv      s3, a1
    mv      s4, a3
    mv      a0, s3
    mv      a1, s4
    call    lantern_node_api_block
    bnez    a0, 9f
    li      a0, 404
    ld      t0, ApiView_look_index(s4)      # a NodeBlock with bytes
    li      t1, -1
    beq     t0, t1, 9f
    ld      t0, ApiView_look_data(s4)
    beqz    t0, 9f
    sd      t0, (L + 72)(sp)
    ld      a0, ApiView_head_slot(s4)
    sd      a0, (L + 56)(sp)
    addi    a1, s1, Node_config
    NODE_FORK (L + 112)
    sd      a0, (L + 80)(sp)
    ld      t0, ApiRoute_op(s3)             # getSyncCommitteeRewards of a phase0 block: 400
    li      t1, API_OP_GET_SYNC_COMMITTEE_REWARDS
    bne     t0, t1, 1f
    mv      t0, a0
    li      a0, 400
    beqz    t0, 9f
1:  ld      t0, ApiView_canonical(s4)       # the values of the block
    ld      t1, ApiView_head_finalized(s4)
    slli    t1, t1, 1
    or      t0, t0, t1
    ld      t1, ApiView_is_optimistic(s4)
    slli    t1, t1, 2
    or      t0, t0, t1
    sd      t0, (L + 64)(sp)
    addi    a0, s4, ApiView_head_root       # the parent, imported, with a post-state
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 8f
    addi    a0, a1, NodeBlock_parent_root
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 8f
    mv      s7, a1
    ld      t0, NodeBlock_status(s7)
    li      t1, NODE_BLOCK_IMPORTED
    bne     t0, t1, 8f
    ld      a0, NodeBlock_state_id(s7)
    bnez    a0, 2f
    call    lantern_node_f_slot
    li      t0, -1
    beq     a0, t0, 8f
    ld      t0, NodeBlock_slot(s7)
    bleu    t0, a0, 8f
    mv      a0, s7
    call    lantern_node_rebuild
    beqz    a0, 8f
2:  sd      a0, ApiView_look_state(s4)      # P: a copy brought to the block's slot
    ld      t0, NodeBlock_slot(s7)
    sd      t0, ApiView_look_state_slot(s4)
    ld      t0, (L + 56)(sp)
    sd      t0, ApiView_head_slot(s4)
    mv      a0, s4
    call    lantern_node_api_advance
    ld      t0, ApiView_look_state(s4)
    sd      t0, (L + 16)(sp)
    sd      zero, (L + 24)(sp)
    sd      zero, (L + 32)(sp)
    sd      zero, (L + 40)(sp)
    sd      zero, (L + 48)(sp)
    sd      zero, (L + 96)(sp)
    ld      t0, ApiRoute_op(s3)
    li      t1, API_OP_GET_SYNC_COMMITTEE_REWARDS
    bne     t0, t1, 3f
    mv      a0, s3                          # getSyncCommitteeRewards: its ids as state_b
    call    lantern_node_api_ids
    sd      a0, (L + 24)(sp)
    j       6f
3:  ld      t0, (L + 80)(sp)                # getBlockRewards of a phase0 block of epoch b: the E states
    bnez    t0, 6f
    ld      t0, (L + 56)(sp)
    li      t1, SLOTS_PER_EPOCH
    divu    t0, t0, t1
    beqz    t0, 4f
    addi    a0, t0, 1                       # early: the state at the last slot of b
    mul     a0, a0, t1
    addi    a0, a0, -1
    call    lantern_node_api_rewards_state
    sd      a0, (L + 96)(sp)
    bnez    a0, 7f
    sd      a1, (L + 24)(sp)
    sd      a2, (L + 40)(sp)
4:  ld      t0, (L + 56)(sp)                # late: at the last slot of b + 1, when that epoch is phase0's
    li      t1, SLOTS_PER_EPOCH
    divu    t0, t0, t1
    addi    a0, t0, 2
    mul     a0, a0, t1
    addi    a0, a0, -1
    sd      a0, (L + 88)(sp)
    addi    a1, s1, Node_config
    NODE_FORK (L + 112)
    bnez    a0, 6f
    ld      a0, (L + 88)(sp)
    call    lantern_node_api_rewards_state
    sd      a0, (L + 96)(sp)
    bnez    a0, 7f
    sd      a1, (L + 32)(sp)
    sd      a2, (L + 48)(sp)
6:  ld      a5, ApiRoute_op(s3)             # the work: arg as lantern_node_api_encode packs it
    ld      t0, (L + 8)(sp)
    slli    t0, t0, 8
    or      a5, a5, t0
    ld      t0, (L + 64)(sp)
    slli    t0, t0, 16
    or      a5, a5, t0
    ld      t0, (L + 56)(sp)
    slli    t0, t0, 24
    or      a5, a5, t0
    li      a0, NODE_WORK_API_ENCODE
    ld      a1, (L + 16)(sp)
    ld      a2, (L + 24)(sp)
    ld      a3, (L + 72)(sp)
    ld      a4, (L + 0)(sp)
    call    lantern_node_work
    ld      t0, (L + 32)(sp)
    sd      t0, NodeAction_state_c(a0)
7:  li      a0, NODE_ACT_STATE_FREE         # the copies go after the work
    ld      a1, (L + 16)(sp)
    li      a2, 0
    call    lantern_node_ids
    ld      t0, (L + 40)(sp)
    beqz    t0, 71f
    li      a0, NODE_ACT_STATE_FREE
    ld      a1, (L + 24)(sp)
    li      a2, 0
    call    lantern_node_ids
71: ld      t0, (L + 48)(sp)
    beqz    t0, 72f
    li      a0, NODE_ACT_STATE_FREE
    ld      a1, (L + 32)(sp)
    li      a2, 0
    call    lantern_node_ids
72: ld      a0, (L + 96)(sp)
9:  LEAVE (NODE_FORK_LOCALS + 112)
8:  li      a0, 404
    LEAVE (NODE_FORK_LOCALS + 112)
END_FUNCTION lantern_node_api_rewards

LOCAL_FUNCTION lantern_node_api_done
    ENTER 0
    mv      s3, a0
    ld      t0, NodeAction_arg(s3)          # getSyncCommitteeRewards: its ids in state_b go
    andi    t0, t0, 255
    li      t1, API_OP_GET_SYNC_COMMITTEE_REWARDS
    bne     t0, t1, 4f
    ld      a1, NodeAction_state_b(s3)
    beqz    a1, 4f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
4:  ld      t0, NodeAction_arg(s3)          # getStateValidator: its ids go; produceAttestationData its index
    andi    t0, t0, 255
    li      t1, API_OP_GET_STATE_VALIDATOR
    beq     t0, t1, 3f
    li      t1, API_OP_PRODUCE_ATTESTATION_DATA
    beq     t0, t1, 3f
    li      t1, API_OP_GET_STATE_RANDAO
    beq     t0, t1, 3f
    li      t1, API_OP_GET_EPOCH_SYNC_COMMITTEES
    beq     t0, t1, 3f
    li      t1, API_OP_GET_SYNC_COMMITTEE_DUTIES
    beq     t0, t1, 3f
    li      t1, API_OP_GET_LIVENESS
    beq     t0, t1, 3f
    li      t1, API_OP_GET_STATE_PTC
    beq     t0, t1, 3f
    li      t1, API_OP_GET_PTC_DUTIES
    beq     t0, t1, 3f
    li      t1, API_OP_GET_LIGHT_CLIENT_BOOTSTRAP
    beq     t0, t1, 3f
    li      t1, API_OP_GET_LIGHT_CLIENT_UPDATES_BY_RANGE
    beq     t0, t1, 3f
    li      t1, API_OP_GET_ATTESTER_DUTIES
    bne     t0, t1, 2f
3:  ld      a1, NodeAction_data(s3)
    beqz    a1, 2f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
2:  ld      t0, NodeAction_arg(s3)
    srli    t0, t0, 8
    andi    t0, t0, 255
    andi    s7, t0, API_ANSWER_CLOSE        # API_R_CLOSE, or API_R_KEEP for HTTP/1.0 kept open
    bnez    s7, 1f
    andi    t1, t0, API_ANSWER_HTTP10
    beqz    t1, 1f
    li      s7, API_R_KEEP
1:  ld      t0, NodeEvent_result(s3)
    bnez    t0, 5f
    ld      a1, (NodeEvent_chunk + 16)(s3)  # the chunk's bytes in a SEND
    addi    a1, a1, (56 + 7)
    andi    a1, a1, -8
    li      a0, NODE_ACT_API_SEND
    call    lantern_node_act
    mv      s4, a0
    ld      t0, NodeAction_target(s3)
    sd      t0, 16(s4)
    li      t0, 1
    sd      t0, 24(s4)
    ld      t0, 0(s4)
    addi    t0, t0, -32
    sd      t0, 32(s4)
    li      t0, 24
    sd      t0, 40(s4)
    ld      a2, (NodeEvent_chunk + 16)(s3)
    sd      a2, 48(s4)
    addi    a0, s4, 56
    ld      t0, (NodeEvent_chunk + 8)(s3)
    addi    a1, s3, NodeEvent_chunk
    add     a1, a1, t0
    call    lantern_copy
    ld      t0, 48(s4)                      # zero bytes to the size
    addi    a0, s4, 56
    add     a0, a0, t0
    ld      a1, 0(s4)
    addi    a1, a1, -56
    sub     a1, a1, t0
    ZERO_SPAN a0, a1, (88)
    andi    t0, s7, API_R_CLOSE
    beqz    t0, 9f
    li      a0, NODE_ACT_API_CLOSE
    li      a1, NODE_ACT_API_CLOSE_SIZE
    call    lantern_node_act
    ld      t0, NodeAction_target(s3)
    sd      t0, 16(a0)
    LEAVE 0
5:  ld      a0, NodeAction_target(s3)       # not valid: the error 500
    li      a1, 0
    li      a2, 500
    li      a3, API_BODY_ERROR
    mv      a4, s7
    call    lantern_node_api_send
9:  LEAVE 0
END_FUNCTION lantern_node_api_done

/*
 * (node, store, work, state_a, data, scratch, event, room; the seen in t0) -> a0: a
 * NODE_WORK_API_ENCODE of lantern_node_run (node.md): the response at NodeEvent_chunk of the
 * event, whose buffer has room bytes. s1 the node, s2 the store, s3 the work, s4 state_a, s5 data,
 * s6 the scratch, s7 the event, s8 the ApiView at the end of scratch, s9 the operation, s10 the
 * room. Locals: L the scratch's size, L+8 the fork, L+16 a Result, L+24 a blob count, L+32 the seen,
 * L+40 state_b and state_c, L+64 a bid's NODE_BID_BYTES.
 */
LOCAL_FUNCTION lantern_node_api_run
    ENTER (NODE_FORK_LOCALS + 144)
    ld      t1, 0(t0)                       # t0: the seen, state_b and state_c
    sd      t1, (L + 32)(sp)
    ld      t1, 8(t0)
    sd      t1, (L + 40)(sp)
    ld      t1, 16(t0)
    sd      t1, (L + 48)(sp)
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    mv      s7, a6
    mv      s10, a7
    ld      t0, NodeAction_arg(s3)          # the operation; a block index past the blocks part
    andi    s9, t0, 255
    srli    t1, t0, 24
    li      t2, API_OP_GET_BLOCK_HEADER
    bne     s9, t2, 1f
    ld      t2, (Node_blocks + 8)(s1)
    bgtu    t1, t2, 8f
    bnez    s5, 2f                          # a header: bytes, or a block of the node with a post-state
    beqz    t1, 8f
    beqz    s4, 8f
    j       2f
1:  li      t2, API_OP_GET_SPEC             # getSpec, getDebugChainHeadsV2, getDebugForkChoice: no state
    beq     s9, t2, 2f
    addi    t2, s9, -API_OP_GET_LIGHT_CLIENT_BOOTSTRAP  # the light client reads: the light client store
    li      t3, API_OP_GET_LIGHT_CLIENT_OPTIMISTIC_UPDATE - API_OP_GET_LIGHT_CLIENT_BOOTSTRAP
    bleu    t2, t3, 2f
    li      t2, API_OP_GET_DEBUG_CHAIN_HEADS_V2
    beq     s9, t2, 2f
    li      t2, API_OP_GET_DEBUG_FORK_CHOICE
    beq     s9, t2, 2f
    li      t2, API_OP_GET_DEBUG_FORK_CHOICE_V2
    beq     s9, t2, 2f
    beqz    s4, 8f                          # a state's answer: a state
    li      t2, API_OP_GET_STATE_FINALITY_CHECKPOINTS
    beq     s9, t2, 2f
    li      t2, API_OP_GET_STATE_VALIDATOR
    beq     s9, t2, 2f
    li      t2, API_OP_GET_STATE_ROOT
    beq     s9, t2, 2f
    li      t2, API_OP_GET_PROPOSER_DUTIES
    beq     s9, t2, 2f
    li      t2, API_OP_GET_PROPOSER_DUTIES_V2
    beq     s9, t2, 2f
    li      t2, API_OP_PRODUCE_ATTESTATION_DATA
    beq     s9, t2, 2f
    li      t2, API_OP_GET_ATTESTER_DUTIES
    beq     s9, t2, 2f
    li      t2, API_OP_GET_SYNC_COMMITTEE_DUTIES
    beq     s9, t2, 2f
    li      t2, API_OP_GET_STATE_RANDAO
    beq     s9, t2, 2f
    li      t2, API_OP_GET_EPOCH_SYNC_COMMITTEES
    beq     s9, t2, 2f
    li      t2, API_OP_GET_PROPOSER_LOOKAHEAD
    beq     s9, t2, 2f
    li      t2, API_OP_GET_STATE_PTC
    beq     s9, t2, 2f
    li      t2, API_OP_GET_PTC_DUTIES
    beq     s9, t2, 2f
    li      t2, API_OP_GET_LIVENESS
    beq     s9, t2, 2f
    li      t2, API_OP_GET_BLOCK_REWARDS
    beq     s9, t2, 2f
    li      t2, API_OP_GET_SYNC_COMMITTEE_REWARDS
    beq     s9, t2, 2f
    li      t2, API_OP_GET_STATE_FORK
    bne     s9, t2, 8f
2:  ld      t0, 0(s6)                       # the ApiView at the end of scratch, with the work's values
    sd      t0, (L + 0)(sp)
    li      t1, ApiView__size
    bltu    t0, t1, 7f
    sub     t0, t0, t1
    sd      t0, 0(s6)
    add     s8, s6, t0
    mv      a0, s8
    call    lantern_node_api_view
    ld      t0, NodeAction_arg(s3)
    srli    t1, t0, 16
    andi    t1, t1, 1
    sd      t1, ApiView_canonical(s8)
    srli    t1, t0, 17
    andi    t1, t1, 1
    sd      t1, ApiView_head_finalized(s8)
    srli    t1, t0, 18
    andi    t1, t1, 1
    sd      t1, ApiView_is_optimistic(s8)
    STQ     zero, s8, ApiView_status
    li      t2, API_OP_GET_BLOCK_HEADER
    beq     s9, t2, 3f
    addi    t2, s9, -API_OP_GET_LIGHT_CLIENT_BOOTSTRAP   # t0: the work's arg, below
    li      t3, API_OP_GET_LIGHT_CLIENT_OPTIMISTIC_UPDATE - API_OP_GET_LIGHT_CLIENT_BOOTSTRAP
    bgtu    t2, t3, 30f
    ld      a0, (L + 48)(sp)                # the light client reads: the object, and its JSON
    mv      a1, s3
    mv      a2, s5
    mv      a3, s6
    mv      a4, s8
    call    lantern_node_api_lc_read
    beqz    a0, 5f
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    ld      t0, L(sp)
    sd      t0, 0(s6)
    LEAVE (NODE_FORK_LOCALS + 144)
30: li      t2, API_OP_GET_SPEC
    beq     s9, t2, 5f
    li      t2, API_OP_GET_DEBUG_CHAIN_HEADS_V2
    beq     s9, t2, 29f
    li      t2, API_OP_GET_DEBUG_FORK_CHOICE
    beq     s9, t2, 28f
    li      t2, API_OP_GET_DEBUG_FORK_CHOICE_V2
    beq     s9, t2, 28f
    srli    t0, t0, 24                      # a state at the work's slot, else the work that brought it there failed
    ld      a0, NODE_STATE_SLOT(s4)
    li      t1, API_OP_GET_LIVENESS         # getLiveness: the state at its own slot, the epoch in arg
    beq     s9, t1, 43f
    bne     a0, t0, 42f
43: addi    a1, s1, Node_config
    NODE_FORK (L + 144)
    mv      t6, a0
    li      t0, API_OP_GET_BLOCK_REWARDS
    beq     s9, t0, 277f
    li      t0, API_OP_GET_SYNC_COMMITTEE_REWARDS
    beq     s9, t0, 278f
    li      t0, API_OP_GET_STATE_VALIDATOR
    bne     s9, t0, 271f
    mv      a0, s4                          # getStateValidator: the validator of its ids
    mv      a1, s5
    beqz    a1, 8f
    call    lantern_node_api_find_validator
    sd      s4, ApiView_val_state(s8)
    sd      a0, ApiView_val_index(s8)
    j       5f
271: li     t0, API_OP_GET_STATE_RANDAO     # getStateRandao: lantern_node_randao of the epoch in data
    bne     s9, t0, 272f
    beqz    s5, 41f
    ld      t0, 16(s5)
    li      t1, 8
    bltu    t0, t1, 41f
    ld      t0, 8(s5)
    add     t0, s5, t0
    ld      a1, 0(t0)
    mv      a0, s4
    ADDQ    a2, s8, ApiView_randao
    FORK_CALL node_randao
    j       275f
272: li     t0, API_OP_GET_EPOCH_SYNC_COMMITTEES    # lantern_node_sync_committee of the epoch in data, its out at the end of scratch
    bne     s9, t0, 274f
    beqz    s5, 41f
    ld      t0, 16(s5)
    li      t1, 8
    bltu    t0, t1, 41f
    ld      t0, 8(s5)
    add     t0, s5, t0
    ld      a1, 0(t0)
    ld      t0, 0(s6)
    li      t1, 8 * SYNC_COMMITTEE_SIZE
    bltu    t0, t1, 71f
    sub     t0, t0, t1
    sd      t0, 0(s6)
    add     a3, s6, t0
    STQ     a3, s8, ApiView_sync_out
    mv      a0, s4
    mv      a2, s6
    FORK_CALL node_sync_committee
    j       275f
274: li     t0, API_OP_GET_SYNC_COMMITTEE_DUTIES    # lantern_node_sync_committee of the state's epoch, or of the next period's
    bne     s9, t0, 273f
    beqz    s5, 41f
    STQ     s5, s8, ApiView_sd_ids
    sd      s4, ApiView_val_state(s8)
    ld      a1, NODE_STATE_SLOT(s4)
    li      t0, SLOTS_PER_EPOCH
    divu    a1, a1, t0
    ld      t0, NodeAction_arg(s3)
    li      t1, API_VALUE_NEXT_PERIOD << 16
    and     t0, t0, t1
    beqz    t0, 2741f
    addi    a1, a1, EPOCHS_PER_SYNC_COMMITTEE_PERIOD
2741: ld    t0, 0(s6)
    li      t1, 8 * SYNC_COMMITTEE_SIZE
    bltu    t0, t1, 71f
    sub     t0, t0, t1
    sd      t0, 0(s6)
    add     a3, s6, t0
    STQ     a3, s8, ApiView_sync_out
    mv      a0, s4
    mv      a2, s6
    FORK_CALL node_sync_committee
    j       275f
273: li     t0, API_OP_GET_PROPOSER_LOOKAHEAD       # lantern_node_proposer_lookahead; the version the state's fork
    bne     s9, t0, 793f
    sd      t6, ApiView_fork(s8)
    mv      a0, s4
    ADDQ    a1, s8, ApiView_lookahead
    FORK_CALL node_proposer_lookahead
    j       275f
793: li     t0, API_OP_GET_STATE_PTC        # getStatePtc: lantern_node_ptc of the slot in data (no data: the state's), its out at the end of scratch
    bne     s9, t0, 20f
    ld      a1, NODE_STATE_SLOT(s4)
    beqz    s5, 794f
    ld      t0, 16(s5)
    li      t1, 8
    bltu    t0, t1, 41f
    ld      t0, 8(s5)
    add     t0, s5, t0
    ld      a1, 0(t0)
794: ld     t0, 0(s6)
    li      t1, 8 + 8 * PTC_SIZE
    bltu    t0, t1, 71f
    sub     t0, t0, t1
    sd      t0, 0(s6)
    add     a3, s6, t0
    STQ     a3, s8, ApiView_ptc_out
    mv      a0, s4
    addi    a2, s1, Node_config
    FORK_CALL node_ptc
275: li     t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    li      t0, LANTERN_NO_STATE_ANSWER     # no answer in the state: 400
    bne     a0, t0, 276f
    li      t0, 400
    STQ     t0, s8, ApiView_status
    j       5f
276: beqz   a0, 5f
    sd      a0, NodeEvent_result(s7)
    j       9f
277: beqz   s5, 41f                         # getBlockRewards: lantern_node_block_rewards of the block in data, its out at the end of scratch
    ld      t1, 0(s6)
    li      t0, 48
    bltu    t1, t0, 71f
    sub     t1, t1, t0
    sd      t1, 0(s6)
    add     a6, s6, t1
    STQ     a6, s8, ApiView_live_out
    mv      a0, s4
    mv      a1, s5
    ld      a2, (L + 40)(sp)
    ld      a3, (L + 48)(sp)
    addi    a4, s1, Node_config
    mv      a5, s6
    FORK_CALL node_block_rewards
    j       279f
278: beqz   s5, 41f                         # getSyncCommitteeRewards: lantern_node_sync_rewards, its out at the end of scratch; its ids in state_b
    ld      t0, (L + 40)(sp)
    STQ     t0, s8, ApiView_sd_ids
    STQ     s4, s8, ApiView_val_state
    ld      t1, 0(s6)
    li      t0, 24 + 16 * SYNC_COMMITTEE_SIZE
    bltu    t1, t0, 71f
    sub     t1, t1, t0
    sd      t1, 0(s6)
    add     a3, s6, t1
    sd      t0, 0(a3)
    STQ     a3, s8, ApiView_live_out
    mv      a0, s4
    mv      a1, s5
    mv      a2, s6
    FORK_CALL node_sync_rewards
279: li     t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    li      t0, LANTERN_NO_STATE_ANSWER     # no answer in the state: 400
    bne     a0, t0, 276b
    li      t0, 400
    STQ     t0, s8, ApiView_status
    j       5f
20: li      t0, API_OP_PRODUCE_ATTESTATION_DATA
    bne     s9, t0, 25f
    beqz    s5, 41f                         # produceAttestationData: lantern_node_attestation_data, its index in data
    ld      t0, 16(s5)
    li      t1, 8
    bltu    t0, t1, 41f
    ld      t0, 8(s5)
    add     t0, s5, t0
    ld      a2, 0(t0)
    mv      a0, s4
    addi    a1, s1, Node_config
    mv      a3, s6
    ADDQ    a4, s8, ApiView_att
    FORK_CALL node_attestation_data
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 5f
    sd      a0, NodeEvent_result(s7)
    j       9f
25: li      t0, API_OP_GET_ATTESTER_DUTIES
    beq     s9, t0, 2501f
    li      t0, API_OP_GET_PTC_DUTIES
    bne     s9, t0, 251f
2501: beqz  s5, 41f                         # getAttesterDuties: lantern_node_attester_duties of its ids, its out at the end of scratch; getPtcDuties lantern_node_ptc_duties
    ld      t0, 16(s5)
    srli    t0, t0, 6
    STQ     t0, s8, ApiView_ad_count
    li      t1, 48
    mul     t0, t0, t1
    addi    t0, t0, 40
    ld      t1, 0(s6)
    bltu    t1, t0, 71f
    sub     t1, t1, t0
    sd      t1, 0(s6)
    add     a4, s6, t1
    STQ     a4, s8, ApiView_ad_out
    mv      a0, s4
    addi    a1, s1, Node_config
    mv      a2, s5
    mv      a3, s6
    li      t0, API_OP_GET_PTC_DUTIES
    beq     s9, t0, 254f
    FORK_CALL node_attester_duties
    j       255f
254: FORK_CALL node_ptc_duties
255: li     t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 24f
    sd      a0, NodeEvent_result(s7)
    j       9f
251: li     t0, API_OP_GET_LIVENESS
    bne     s9, t0, 26f
    beqz    s5, 41f                         # getLiveness: lantern_node_liveness of its ids and the epoch, its out at the end of scratch
    STQ     s5, s8, ApiView_sd_ids
    ld      t0, 16(s5)
    srli    t0, t0, 6
    addi    t0, t0, 7
    andi    t0, t0, -8
    ld      t1, 0(s6)
    bltu    t1, t0, 71f
    sub     t1, t1, t0
    sd      t1, 0(s6)
    add     t2, s6, t1
    STQ     t2, s8, ApiView_live_out
    mv      a0, s4
    addi    a1, s1, Node_config
    ld      a2, (L + 32)(sp)
    mv      a3, s5
    ld      a4, NodeAction_arg(s3)
    srli    a4, a4, 24
    mv      a5, s6
    mv      a6, t2
    FORK_CALL node_liveness
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 24f
    sd      a0, NodeEvent_result(s7)
    j       9f
26: li      t0, API_OP_GET_PROPOSER_DUTIES
    beq     s9, t0, 261f
    li      t0, API_OP_GET_PROPOSER_DUTIES_V2
    bne     s9, t0, 23f
261: mv     a0, s4                          # getProposerDuties and V2: lantern_node_proposers
    addi    a1, s1, Node_config
    mv      a2, s6
    addi    a3, s8, ApiView_duties
    FORK_CALL node_proposers
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 262f
    sd      a0, NodeEvent_result(s7)
    j       9f
262: li     t0, API_OP_GET_PROPOSER_DUTIES_V2
    bne     s9, t0, 24f
    ld      t0, NODE_STATE_SLOT(s4)         # V2 from epoch 1: get_block_root_at_slot of max(the first slot - SLOTS_PER_EPOCH - 1, 0)
    beqz    t0, 24f
    li      t1, SLOTS_PER_EPOCH + 1
    sub     t2, t0, t1
    bgeu    t0, t1, 263f
    li      t2, 0
263: sd     t2, (L + 56)(sp)
    mv      a0, t0
    addi    a1, s1, Node_config
    NODE_FORK (L + 144)
    mv      t6, a0
    mv      a0, s4
    addi    a1, sp, (L + 56)
    addi    a2, s8, ApiView_duties
    FORK_CALL get_block_root_at_slot
    beqz    a0, 24f
    sd      a0, NodeEvent_result(s7)
    j       9f
24: sd      s4, ApiView_val_state(s8)
    j       5f
23: li      t0, API_OP_GET_STATE_FINALITY_CHECKPOINTS
    bne     s9, t0, 21f
    mv      a0, s4                          # finality_checkpoints
    addi    a1, s8, ApiView_previous_justified
    FORK_CALL node_state_checkpoints
    j       5f
21: li      t0, API_OP_GET_STATE_FORK
    bne     s9, t0, 22f
    addi    a0, s8, ApiView_state_fork      # fork
    addi    a1, s4, NODE_STATE_FORK
    li      a2, 16
    call    lantern_copy
    j       5f
22: mv      a0, s4                          # root
    LDQ     a1, s1, Node_config + CONFIG_STATE_CACHE
    mv      a2, s6
    addi    a3, s8, ApiView_head_root
    FORK_CALL state_root
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    bnez    a0, 41f
    j       5f
3:  beqz    s5, 33f
    ld      t0, 16(s5)                      # header: of the bytes, at the fork of their slot
    li      t1, (100 + 84)
    bltu    t0, t1, 41f
    ld      t0, 8(s5)
    add     t0, s5, t0
    lwu     a0, 100(t0)
    lwu     t1, 104(t0)
    slli    t1, t1, 32
    or      a0, a0, t1
    addi    a1, s1, Node_config
    NODE_FORK (L + 144)
    mv      t6, a0
    sd      a0, (L + 8)(sp)
    mv      a0, s5
    mv      a1, s6
    addi    a2, s8, (ApiView_proposer_index - 8)    # the header's slot lands on the root's last 8 bytes
    FORK_CALL node_block_header
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    bnez    a0, 41f
    ld      t0, (ApiView_proposer_index - 8)(s8)
    sd      t0, ApiView_head_slot(s8)
    ld      t0, NodeAction_arg(s3)          # the root: the node's block's, else of the bytes
    srli    t0, t0, 24
    bnez    t0, 34f
    ld      t6, (L + 8)(sp)
    mv      a0, s5
    mv      a1, s6
    addi    a2, s8, ApiView_head_root
    addi    a3, sp, (L + 16)
    addi    a4, sp, (L + 24)
    addi    a5, sp, (L + 64)                # the bid's NODE_BID_BYTES: not kept
    FORK_CALL node_block_root
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    bnez    a0, 41f
    ld      t0, (L + 16)(sp)
    bnez    t0, 41f
    j       5f
33: addi    a0, s8, ApiView_proposer_index  # no bytes: the state's latest_block_header, a zero signature
    addi    a1, s4, (NODE_STATE_HEADER + 8)
    li      a2, (112 - 8)
    call    lantern_copy
    ld      t0, NODE_STATE_HEADER(s4)
    sd      t0, ApiView_head_slot(s8)
    ld      t0, ApiView_state_root(s8)
    ld      t1, (ApiView_state_root + 8)(s8)
    or      t0, t0, t1
    ld      t1, (ApiView_state_root + 16)(s8)
    or      t0, t0, t1
    ld      t1, (ApiView_state_root + 24)(s8)
    or      t0, t0, t1
    bnez    t0, 34f
    ld      a0, NODE_STATE_SLOT(s4)         # a zero state_root: the state's root
    addi    a1, s1, Node_config
    NODE_FORK (L + 144)
    mv      t6, a0
    mv      a0, s4
    LDQ     a1, s1, Node_config + CONFIG_STATE_CACHE
    mv      a2, s6
    addi    a3, s8, ApiView_state_root
    FORK_CALL state_root
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    bnez    a0, 41f
34: ld      t0, NodeAction_arg(s3)          # the root of the node's block, index - 1
    srli    t0, t0, 24
    beqz    t0, 5f
    addi    t0, t0, -1
    li      t1, NodeBlock__mem
    mul     t0, t0, t1
    PART    t1, t2, s1, Node_blocks
    add     t0, t1, t0
    addi    t1, s8, ApiView_head_root
    COPY32  t1, t0
5:  ld      t0, NodeAction_arg(s3)          # the response, in the event
    srli    t0, t0, 8
    andi    t0, t0, 255
    andi    a4, t0, API_ANSWER_CLOSE
    bnez    a4, 51f
    andi    t1, t0, API_ANSWER_HTTP10
    beqz    t1, 51f
    li      a4, API_R_KEEP
51: andi    t1, t0, API_ANSWER_SSZ          # SSZ: API_R_SSZ
    beqz    t1, 53f
    ori     a4, a4, API_R_SSZ
53: addi    t0, s10, -NodeEvent_chunk
    andi    t0, t0, -8
    li      t1, 24
    bltu    t0, t1, 71f
    sd      t0, NodeEvent_chunk(s7)
    mv      a0, s8
    addi    a1, s7, NodeEvent_chunk
    li      a2, 200
    mv      a3, s9
    li      t0, API_OP_GET_STATE_VALIDATOR  # no such validator: 404
    bne     s9, t0, 52f
    ld      t0, ApiView_val_index(s8)
    li      t1, -1
    bne     t0, t1, 52f
    li      a2, 404
    li      a3, API_BODY_ERROR
52: LDQ     t0, s8, ApiView_status          # an error status of the work
    beqz    t0, 54f
    mv      a2, t0
    li      a3, API_BODY_ERROR
    andi    a4, a4, ~API_R_SSZ
    j       56f
54: li      t0, API_OP_GET_PROPOSER_LOOKAHEAD   # Eth-Consensus-Version of getProposerLookahead and the light client reads
    beq     s9, t0, 541f
    addi    t0, s9, -API_OP_GET_LIGHT_CLIENT_BOOTSTRAP
    li      t1, API_OP_GET_LIGHT_CLIENT_OPTIMISTIC_UPDATE - API_OP_GET_LIGHT_CLIENT_BOOTSTRAP
    bgtu    t0, t1, 56f
    li      t0, API_OP_GET_LIGHT_CLIENT_UPDATES_BY_RANGE  # no version: of each item
    beq     s9, t0, 56f
541: ori    a4, a4, API_R_VERSION
56: call    lantern_api_respond
    bnez    a0, 71f
    ld      t0, (NodeEvent_chunk + 16)(s7)  # the event's size covers the chunk
    addi    t0, t0, (NodeEvent_chunk + 24 + 7)
    andi    t0, t0, -8
    sd      t0, 0(s7)
    addi    t0, t0, -NodeEvent_chunk
    sd      t0, NodeEvent_chunk(s7)
    j       9f
    # getDebugChainHeadsV2: a byte for each store node at the end of scratch, 1 when it is out of the tree, 2 when a node not out has it as parent
29: ld      t0, Store_blocks(s2)
    add     t0, s2, t0
    ld      t1, (Store_blocks + 8)(s2)
    addi    t2, t1, 7
    andi    t2, t2, -8
    ld      t3, 0(s6)
    bltu    t3, t2, 71f
    sub     t3, t3, t2
    sd      t3, 0(s6)
    add     t3, s6, t3
    STQ     t3, s8, ApiView_heads
    sd      s2, ApiView_val_state(s8)
    li      t2, 0
291: bgeu   t2, t1, 5b
    li      t4, BlockNode__mem
    mul     t4, t2, t4
    add     t4, t0, t4
    ld      t5, BlockNode_payload_status(t4)
    addi    t5, t5, -PAYLOAD_STATUS_INVALIDATED
    seqz    t5, t5
    ld      t6, BlockNode_parent(t4)
    bgeu    t6, t1, 293f
    add     t6, t3, t6
    lbu     a0, 0(t6)
    andi    a0, a0, 1
    or      t5, t5, a0
    bnez    t5, 293f
    lbu     a0, 0(t6)
    ori     a0, a0, 2
    sb      a0, 0(t6)
293: add    a0, t3, t2
    sb      t5, 0(a0)
    addi    t2, t2, 1
    j       291b
    # getDebugForkChoice: lantern_node_weights of the fork of the head's slot into the end of scratch; a failure, the error 500.
    # getDebugForkChoiceV2: with all, 24 bytes a node, and the Node, for the fork of each block
28: ld      t1, (Store_blocks + 8)(s2)
    slli    t1, t1, 3
    li      t2, API_OP_GET_DEBUG_FORK_CHOICE_V2
    bne     s9, t2, 281f
    slli    t2, t1, 1
    add     t1, t1, t2
    STQ     s1, s8, ApiView_node
281: ld     t0, 0(s6)
    bltu    t0, t1, 71f
    sub     t0, t0, t1
    sd      t0, 0(s6)
    add     t0, s6, t0
    STQ     t0, s8, ApiView_weights
    sd      s2, ApiView_val_state(s8)
    ld      a0, ApiView_head_slot(s8)
    addi    a1, s1, Node_config
    NODE_FORK (L + 144)
    mv      t6, a0
    mv      a0, s2
    mv      a1, s6
    LDQ     a2, s8, ApiView_weights
    addi    a3, s9, -API_OP_GET_DEBUG_FORK_CHOICE_V2
    seqz    a3, a3
    FORK_CALL node_weights
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 5b
    li      t0, 500
    STQ     t0, s8, ApiView_status
    j       5b
42: li      t0, LANTERN_INVALID_SLOT
    sd      t0, NodeEvent_result(s7)
    j       9f
41: li      t0, LANTERN_INVALID_ENCODING
    sd      t0, NodeEvent_result(s7)
9:  ld      t0, (L + 0)(sp)
    sd      t0, 0(s6)
    li      a0, LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + 144)
8:  li      a0, LANTERN_INVALID_EVENT
    LEAVE (NODE_FORK_LOCALS + 144)
71: ld      t0, (L + 0)(sp)
    sd      t0, 0(s6)
7:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + 144)
END_FUNCTION lantern_node_api_run

/* ---------------------------------------------------------------- Lookup (beacon-api.md, lantern_node_api_event) */

/* a0 = the NodeBlock index of the imported parent of the entry a0, or 2^64 - 1; a1 = its entry. Uses t0-t2, a6, a7. */
LOCAL_FUNCTION lantern_node_api_parent
    FRAME 0
    addi    a0, a0, NodeBlock_parent_root
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 9f
    ld      t1, NodeBlock_status(a1)
    li      t2, NODE_BLOCK_IMPORTED
    beq     t1, t2, 9f
    li      a0, -1
9:  UNFRAME 0
END_FUNCTION lantern_node_api_parent

/*
 * The block of the chain at or below the slot a0: a0 = its NodeBlock index, a1 = its entry; or
 * a0 = 2^64 - 1 when the lowest block of the chain the node keeps, a1 (0 with no head), is above
 * the slot. Locals: the slot, an entry.
 */
LOCAL_FUNCTION lantern_node_api_below
    FRAME 16
    sd      a0, 0(sp)
    addi    a0, s1, Node_head_root
    call    lantern_node_find_block
    li      t0, -1
    bne     a0, t0, 1f
    li      a1, 0
    UNFRAME 16
1:  ld      t0, NodeBlock_slot(a1)
    ld      t1, 0(sp)
    bleu    t0, t1, 9f
    sd      a1, 8(sp)
    mv      a0, a1
    call    lantern_node_api_parent
    li      t0, -1
    bne     a0, t0, 1b
    ld      a1, 8(sp)
9:  UNFRAME 16
END_FUNCTION lantern_node_api_below

/* a0 = 1 when the block entry a0 is on the chain, else 0. Locals: the entry. */
LOCAL_FUNCTION lantern_node_api_on_chain
    FRAME 16
    sd      a0, 0(sp)
    ld      a0, NodeBlock_slot(a0)
    call    lantern_node_api_below
    li      t0, -1
    beq     a0, t0, 8f
    ld      t0, 0(sp)
    sub     t0, a1, t0
    seqz    a0, t0
    UNFRAME 16
8:  li      a0, 0
    UNFRAME 16
END_FUNCTION lantern_node_api_on_chain

/* a0 = 1 when the slot a0 is at most that of the block of the store's finalized root, else 0. Locals: a0. */
LOCAL_FUNCTION lantern_node_api_final_block
    FRAME 16
    sd      a0, 0(sp)
    call    lantern_node_f_slot
    li      t0, -1
    beq     a0, t0, 8f
    ld      t0, 0(sp)
    sltu    a0, a0, t0
    xori    a0, a0, 1
    UNFRAME 16
8:  li      a0, 0
    UNFRAME 16
END_FUNCTION lantern_node_api_final_block

/*
 * The block of the block_id of the ApiRoute a0 into the ApiView a1 (beacon-api.md, lantern_node_api_event):
 * head_root, head_slot, canonical, head_finalized, is_optimistic, look_index, look_data, and for a
 * block the node keeps look_state and look_state_slot. a0 = 0, or 404 for none. s1 the node, s2
 * the store. s3 the route, s4 the view, s7 the entry, s8 the slot. Locals: L the Db's slot.
 */
LOCAL_FUNCTION lantern_node_api_block
    ENTER 16
    mv      s3, a0
    mv      s4, a1
    li      t0, -1
    sd      t0, ApiView_look_index(s4)
    sd      zero, ApiView_look_data(s4)
    sd      zero, ApiView_look_state(s4)
    sd      zero, ApiView_look_copy(s4)
    ld      t1, ApiRoute_id_kind(s3)
    addi    a0, s1, Node_head_root          # head
    li      t0, API_ID_HEAD
    beq     t1, t0, 4f
    addi    a0, s2, (Store_finalized_checkpoint + 8)    # finalized
    li      t0, API_ID_FINALIZED
    beq     t1, t0, 4f
    li      t0, API_ID_ROOT
    bne     t1, t0, 3f
    addi    a0, s3, ApiRoute_id_root        # a root: the node's imported block, else the Db's
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 1f
    ld      t1, NodeBlock_status(a1)
    li      t2, NODE_BLOCK_IMPORTED
    beq     t1, t2, 5f
1:  ld      t0, Node_flags(s1)
    andi    t0, t0, NODE_FLAG_DB
    beqz    t0, 80f
    ld      a0, Node_db(s1)
    add     a0, s1, a0
    addi    a1, s3, ApiRoute_id_root
    addi    a2, sp, L
    call    lantern_db_find_root
    ld      s8, L(sp)
    li      t0, -1
    beq     s8, t0, 80f
    addi    a0, s3, ApiRoute_id_root
    j       6f
3:  li      s8, 0                           # genesis: the slot 0; a slot
    li      t0, API_ID_SLOT
    bne     t1, t0, 31f
    ld      s8, ApiRoute_id_slot(s3)
31: mv      a0, s8
    call    lantern_node_api_below
    li      t0, -1
    beq     a0, t0, 32f
    ld      t0, NodeBlock_slot(a1)
    bne     t0, s8, 80f                     # an empty slot, or past the head
    j       5f
32: ld      t0, Node_flags(s1)              # below the chain's blocks the node keeps: the Db's
    andi    t0, t0, NODE_FLAG_DB
    beqz    t0, 80f
    mv      a0, s8
    call    lantern_node_db_slot
    beqz    a0, 80f
    j       6f                              # DbSlot_root is at 0
4:  call    lantern_node_find_block                 # head, finalized: the block of that root
    li      t0, -1
    beq     a0, t0, 80f
5:  mv      s7, a1                          # a block the node keeps
    sd      a0, ApiView_look_index(s4)
    addi    t0, s4, ApiView_head_root
    COPY32  t0, s7
    ld      s8, NodeBlock_slot(s7)
    sd      s8, ApiView_head_slot(s4)
    sd      s8, ApiView_look_state_slot(s4)
    ld      t0, NodeBlock_payload_status(s7)
    addi    t0, t0, -PAYLOAD_STATUS_NOT_VALIDATED
    seqz    t0, t0
    sd      t0, ApiView_is_optimistic(s4)
    ld      t0, NodeBlock_state_id(s7)
    sd      t0, ApiView_look_state(s4)
    ld      a0, NodeBlock_data_id(s7)
    bnez    a0, 51f
    mv      a0, s7
    call    lantern_node_api_db_ref
51: sd      a0, ApiView_look_data(s4)
    mv      a0, s7
    call    lantern_node_api_on_chain
    sd      a0, ApiView_canonical(s4)
    beqz    a0, 52f
    mv      a0, s8
    call    lantern_node_api_final_block
52: sd      a0, ApiView_head_finalized(s4)
    li      a0, 0
    LEAVE 16
6:  addi    t0, s4, ApiView_head_root       # a block of the Db: its root at a0, its slot s8
    COPY32  t0, a0
    sd      s8, ApiView_head_slot(s4)
    sd      zero, ApiView_is_optimistic(s4)
    li      t0, 1
    sd      t0, ApiView_canonical(s4)
    mv      a0, s8
    call    lantern_node_db_block
    sd      a0, ApiView_look_data(s4)
    mv      a0, s8
    call    lantern_node_api_final_block
    sd      a0, ApiView_head_finalized(s4)
    li      a0, 0
    LEAVE 16
80: li      a0, 404
    LEAVE 16
END_FUNCTION lantern_node_api_block

/*
 * getSignedExecutionPayloadEnvelope: look_data of the ApiView a0 becomes the bytes of the envelope
 * of its block (lantern_node_api_block), as ExecutionPayloadEnvelopesByRoot serves it: of its
 * NodeBlock (look_index) in NODE_ENVELOPE_IMPORTED, else with NODE_FLAG_DB the Db's envelope record
 * of its root. a0 = 0, or 404 for none. Locals: the view, the Db's slot.
 */
LOCAL_FUNCTION lantern_node_api_envelope
    FRAME 32
    sd      a0, 0(sp)
    ld      t0, ApiView_look_index(a0)
    li      t1, -1
    beq     t0, t1, 1f
    PART    t1, t2, s1, Node_blocks
    li      t2, NodeBlock__mem
    mul     t0, t0, t2
    add     t0, t1, t0
    ld      t1, NodeBlock_envelope_status(t0)
    li      t2, NODE_ENVELOPE_IMPORTED
    bne     t1, t2, 1f
    ld      t1, NodeBlock_envelope_id(t0)
    beqz    t1, 1f
    sd      t1, ApiView_look_data(a0)
    li      a0, 0
    UNFRAME 32
1:  ld      t0, Node_flags(s1)              # the Db's
    andi    t0, t0, NODE_FLAG_DB
    beqz    t0, 8f
    ld      a0, Node_db(s1)
    add     a0, s1, a0
    ld      a1, 0(sp)
    addi    a1, a1, ApiView_head_root
    addi    a2, sp, 8
    call    lantern_db_find_root
    ld      a0, 8(sp)
    li      t0, -1
    beq     a0, t0, 8f
    ld      a0, Node_db(s1)
    add     a0, s1, a0
    addi    a1, sp, 8
    addi    a2, sp, 16
    call    lantern_node_db_envelope
    ld      a0, 16(sp)
    beqz    a0, 8f
    ld      t0, 0(sp)
    sd      a0, ApiView_look_data(t0)
    li      a0, 0
    UNFRAME 32
8:  li      a0, 404
    UNFRAME 32
END_FUNCTION lantern_node_api_envelope

/*
 * The state of the state_id of the ApiRoute a0 into the ApiView a1 (beacon-api.md, lantern_node_api_event):
 * look_state, a state the node keeps, at look_state_slot; head_slot the slot it goes to;
 * head_finalized and is_optimistic. a0 = 0, or 404 for none; with look_replay 1 (which goes to 0)
 * a block at or below F's slot with no post-state comes from the replay (node.md): a0 = 1 while the
 * request waits for it. s1 the node, s2 the store, s5 the scratch, s6 the actions. s3 the route, s4
 * the view, s7 the block's entry, then the slot scanned, s8 the slot, s9 the checkpoint, then the
 * base's slot. Locals: L look_replay.
 */
LOCAL_FUNCTION lantern_node_api_state
    ENTER (16 + NODE_CURRENT_SLOT_BYTES)
    mv      s3, a0
    mv      s4, a1
    LDQ     t0, s4, ApiView_look_replay
    sd      t0, L(sp)
    STQ     zero, s4, ApiView_look_replay
    sd      zero, ApiView_look_state(s4)
    sd      zero, ApiView_look_copy(s4)
    li      t0, -1
    sd      t0, ApiView_look_index(s4)
    ld      t1, ApiRoute_id_kind(s3)
    li      t0, API_ID_HEAD
    bne     t1, t0, 1f
    addi    a0, s1, Node_head_root          # head: its post-state at its slot
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 80f
    ld      s8, NodeBlock_slot(a1)
    j       5f
1:  addi    s9, s2, Store_finalized_checkpoint
    li      t0, API_ID_FINALIZED
    beq     t1, t0, 2f
    addi    s9, s2, Store_justified_checkpoint
    li      t0, API_ID_JUSTIFIED
    bne     t1, t0, 3f
2:  ld      s8, 0(s9)                       # a checkpoint: at the first slot of its epoch
    li      t0, SLOTS_PER_EPOCH
    mul     s8, s8, t0
    addi    a0, s9, 8                       # the optimistic status of its block
    call    lantern_node_find_block
    li      t1, 0
    li      t0, -1
    beq     a0, t0, 21f
    ld      t1, NodeBlock_payload_status(a1)
    addi    t1, t1, -PAYLOAD_STATUS_NOT_VALIDATED
    seqz    t1, t1
21: sd      t1, ApiView_is_optimistic(s4)
    ld      a0, 0(s9)                       # its NodeCheckpoint's state, else its block's post-state
    addi    a1, s9, 8
    call    lantern_node_find_checkpoint
    li      t0, -1
    beq     a0, t0, 22f
    ld      t0, NodeCheckpoint_state_id(a1)
    beqz    t0, 22f
    sd      t0, ApiView_look_state(s4)
    sd      s8, ApiView_look_state_slot(s4)
    j       7f
22: addi    a0, s9, 8
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 80f
    j       5f
3:  li      t0, API_ID_ROOT                 # a state root: none in this version
    beq     t1, t0, 80f
    li      s8, 0                           # genesis: the slot 0; a slot, at most the store's
    li      t0, API_ID_SLOT
    bne     t1, t0, 31f
    ld      s8, ApiRoute_id_slot(s3)
31: mv      a0, s2
    NODE_CURRENT_SLOT (L + 16)
    bgtu    s8, a0, 80f
    mv      a0, s8
    call    lantern_node_api_below
    li      t0, -1
    beq     a0, t0, 75f
5:  mv      s7, a1                          # the block's post-state, again when the node let it go
    ld      t0, NodeBlock_payload_status(s7)
    addi    t0, t0, -PAYLOAD_STATUS_NOT_VALIDATED
    seqz    t0, t0
    sd      t0, ApiView_is_optimistic(s4)
    ld      a0, NodeBlock_state_id(s7)
    bnez    a0, 6f
    call    lantern_node_f_slot
    li      t0, -1
    beq     a0, t0, 80f
    ld      t0, NodeBlock_slot(s7)
    bleu    t0, a0, 70f
    mv      a0, s7
    call    lantern_node_rebuild
    beqz    a0, 80f
6:  sd      a0, ApiView_look_state(s4)
    ld      t0, NodeBlock_slot(s7)
    sd      t0, ApiView_look_state_slot(s4)
7:  sd      s8, ApiView_head_slot(s4)       # finalized: at most the first slot of the finalized epoch
    ld      t0, Store_finalized_checkpoint(s2)
    li      t1, SLOTS_PER_EPOCH
    mul     t0, t0, t1
    sltu    t0, t0, s8
    xori    t0, t0, 1
    sd      t0, ApiView_head_finalized(s4)
    li      a0, 0
    LEAVE (16 + NODE_CURRENT_SLOT_BYTES)
70: addi    a0, s7, NodeBlock_root          # at or below F's slot: the replay
    ld      a1, NodeBlock_slot(s7)
    j       71f
75: ld      t0, Node_flags(s1)              # below the chain's lowest block: the Db's block at or below the slot
    andi    t0, t0, NODE_FLAG_DB
    beqz    t0, 80f
    LDQ     s9, s1, Node_base_slot
    mv      s7, s8
    bgeu    s7, s9, 76f
    LDQ     t0, s1, Node_archive_first      # below the base's slot: from the lowest state record on
    bltu    s7, t0, 80f
78: mv      a0, s7
    call    lantern_node_db_slot
    mv      a1, s7
    bnez    a0, 71f
    beqz    s7, 80f
    addi    s7, s7, -1
    j       78b
76: bleu    s7, s9, 77f
    mv      a0, s7
    call    lantern_node_db_slot
    mv      a1, s7
    bnez    a0, 71f                         # its DbSlot: the root at 0
    addi    s7, s7, -1
    j       76b
77: li      a0, 0                           # none above the base's slot: the base state
    mv      a1, s9
71: ld      t0, L(sp)
    beqz    t0, 80f
    call    lantern_node_replay_get
    beqz    a0, 80f
    li      t0, 1
    beq     a0, t0, 79f
    sd      a0, ApiView_look_state(s4)
    sd      a1, ApiView_look_state_slot(s4)
    li      t0, 1
    sd      t0, ApiView_look_copy(s4)
    sd      zero, ApiView_is_optimistic(s4)
    j       7b
79: LEAVE (16 + NODE_CURRENT_SLOT_BYTES)
80: li      a0, 404
    LEAVE (16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_api_state

/*
 * (root a0, or 0 for the base, slot a1): the post-state of the block of root a0 at slot a1, at or
 * below F's slot and at or above base_slot, by the replay (node.md): a0 = a copy of it and a1 its
 * slot; 1 when the request waits for the replay; 0 for none. s3 the root, s7 the slot, s8 the
 * state, s9 the copy.
 */
LOCAL_FUNCTION lantern_node_replay_get
    ENTER 0
    mv      s3, a0
    mv      s7, a1
    LDQ     t0, s1, Node_base_slot
    bgtu    s7, t0, 1f
    bltu    s7, t0, 6f
    ld      s8, Node_anchor_state_id(s1)    # the base's slot: the base state
    j       5f
6:  LDQ     t0, s1, Node_archive_first      # below it: from the lowest state record on
    bltu    s7, t0, 8f
1:  beqz    s3, 8f
    LDQ     s8, s1, Node_replay_state       # the last replay's state, of that root
    beqz    s8, 2f
    ADDQ    t0, s1, Node_replay_root
    NE32    t0, s3, 2f
5:  call    lantern_node_new_id                     # a copy for the answer
    mv      s9, a0
    li      a0, NODE_ACT_STATE_COPY
    mv      a1, s8
    mv      a2, s9
    call    lantern_node_ids
    mv      a0, s9
    mv      a1, s7
    LEAVE 0
2:  LDQ     t0, s1, Node_replay_copy        # a replay in flight: the request waits
    bnez    t0, 7f
    LDQ     a1, s1, Node_replay_state       # else one starts, for this block
    beqz    a1, 3f
    li      a0, NODE_ACT_STATE_FREE
    li      a2, 0
    call    lantern_node_ids
    STQ     zero, s1, Node_replay_state
3:  ADDQ    t0, s1, Node_replay_root
    COPY32  t0, s3
    STQ     s7, s1, Node_replay_slot
    call    lantern_node_new_id
    STQ     a0, s1, Node_replay_copy
    mv      a2, a0
    li      a0, NODE_ACT_STATE_COPY
    ld      a1, Node_anchor_state_id(s1)
    call    lantern_node_ids
    LDQ     t0, s1, Node_base_slot
    STQ     t0, s1, Node_replay_copy_slot
    addi    t0, t0, 1
    STQ     t0, s1, Node_replay_next
    mv      a0, s7                          # a nearer base among the state records: the copy loads it
    call    lantern_node_archive_base
    li      t0, -1
    beq     a0, t0, 7f
    STQ     a0, s1, Node_replay_copy_slot
    addi    t0, a0, 1
    STQ     t0, s1, Node_replay_next
    li      t0, 1
    STQ     t0, s1, Node_replay_loading
    srli    t0, a0, DB_SEGMENT_SHIFT        # the record's NODE_DB_REF, and with a diff the full state's at 0
    slli    t0, t0, NODE_DB_SEGMENT_SHIFT
    li      t1, 5
    slli    t1, t1, 61
    or      t0, t0, t1
    addi    a3, a1, -1
    or      a3, a3, t0
    li      a2, 0
    li      t1, 1
    beq     a1, t1, 4f
    mv      a2, t0
4:  li      a0, NODE_WORK_ARCHIVE_LOAD
    LDQ     a1, s1, Node_replay_copy
    li      a4, 0
    li      a5, 0
    call    lantern_node_work
7:  li      a0, 1
    LEAVE 0
8:  li      a0, 0
    LEAVE 0
END_FUNCTION lantern_node_replay_get

/*
 * The state of the ApiView a0 at its slot (node.md, NODE_EV_API): when head_slot is past
 * look_state_slot, a STATE_COPY of look_state, the copy across the fork boundaries to head_slot,
 * and a SLOTS work of it to head_slot when it is below it; look_state is the copy, look_copy 1.
 * s3 the view, s4 the copy, s7 the copy's slot, s8 the fork of look_state_slot.
 */
LOCAL_FUNCTION lantern_node_api_advance
    ENTER NODE_FORK_LOCALS
    mv      s3, a0
    ld      t0, ApiView_look_state_slot(s3)
    ld      t1, ApiView_head_slot(s3)
    bleu    t1, t0, 9f
    call    lantern_node_new_id
    mv      s4, a0
    mv      a2, a0
    li      a0, NODE_ACT_STATE_COPY
    ld      a1, ApiView_look_state(s3)
    call    lantern_node_ids
    mv      a0, s4
    ld      a1, ApiView_look_state(s3)
    ld      a2, ApiView_look_state_slot(s3)
    ld      a3, ApiView_head_slot(s3)
    call    lantern_node_cross
    mv      s4, a0
    ld      s7, ApiView_look_state_slot(s3) # the copy's slot: the first of the target's fork, when it crossed one
    mv      a0, s7
    addi    a1, s1, Node_config
    NODE_FORK L
    mv      s8, a0
    ld      a0, ApiView_head_slot(s3)
    addi    a1, s1, Node_config
    NODE_FORK L
    bleu    a0, s8, 1f
    slli    t0, a0, 4
    add     t0, s1, t0
    LDQ     t0, t0, Node_config
    li      t1, SLOTS_PER_EPOCH
    mul     t0, t0, t1
    bleu    t0, s7, 1f
    mv      s7, t0
1:  ld      a5, ApiView_head_slot(s3)
    bleu    a5, s7, 2f
    li      a0, NODE_WORK_SLOTS
    mv      a1, s4
    li      a2, 0
    li      a3, 0
    li      a4, 0
    call    lantern_node_work
2:  sd      s4, ApiView_look_state(s3)
    li      t0, 1
    sd      t0, ApiView_look_copy(s3)
9:  LEAVE NODE_FORK_LOCALS
END_FUNCTION lantern_node_api_advance

/*
 * A NODE_WORK_API_ENCODE of the operation a0 for the connection a1 with the answer flags a2, from
 * the lookup in the ApiView a3 (node.md, NODE_EV_API); then a STATE_FREE of the state when it is a
 * copy. a0 = 0, or 404 for a header with neither bytes nor a post-state. Locals: the view.
 */
LOCAL_FUNCTION lantern_node_api_encode
    FRAME 16
    sd      a3, 0(sp)
    ld      t0, ApiView_canonical(a3)
    ld      t1, ApiView_head_finalized(a3)
    slli    t1, t1, 1
    or      t0, t0, t1
    ld      t1, ApiView_is_optimistic(a3)
    slli    t1, t1, 2
    or      t0, t0, t1
    LDQ     t1, a3, ApiView_next_period     # API_VALUE_NEXT_PERIOD
    slli    t1, t1, 3
    or      t0, t0, t1
    slli    t0, t0, 16
    slli    a2, a2, 8
    or      a5, a0, a2
    mv      a4, a1
    li      t1, API_OP_GET_SPEC             # getSpec, getDebugChainHeadsV2: no state, no bytes, no values
    beq     a0, t1, 5f
    li      t1, API_OP_GET_DEBUG_CHAIN_HEADS_V2
    beq     a0, t1, 5f
    li      t1, API_OP_GET_DEBUG_FORK_CHOICE
    beq     a0, t1, 5f
    li      t1, API_OP_GET_DEBUG_FORK_CHOICE_V2
    bne     a0, t1, 1f
5:  li      a1, 0
    li      a3, 0
    j       3f
1:  or      a5, a5, t0
    li      t0, API_OP_GET_BLOCK_HEADER
    bne     a0, t0, 2f
    ld      t0, ApiView_look_index(a3)      # getBlockHeader: the block's index + 1, its bytes or post-state
    addi    t0, t0, 1
    slli    t0, t0, 24
    or      a5, a5, t0
    li      a1, 0
    ld      a3, ApiView_look_data(a3)
    bnez    a3, 3f
    ld      t0, 0(sp)
    ld      a1, ApiView_look_state(t0)
    bnez    a1, 3f
    li      a0, 404
    UNFRAME 16
2:  ld      t0, ApiView_head_slot(a3)       # the others: the state at its slot; getStateValidator its ids
    slli    t0, t0, 24
    or      a5, a5, t0
    ld      a1, ApiView_look_state(a3)
    ld      t0, ApiView_look_data(a3)
    li      a3, 0
    li      t1, API_OP_GET_STATE_VALIDATOR
    beq     a0, t1, 4f
    li      t1, API_OP_PRODUCE_ATTESTATION_DATA
    beq     a0, t1, 4f
    li      t1, API_OP_GET_STATE_RANDAO
    beq     a0, t1, 4f
    li      t1, API_OP_GET_EPOCH_SYNC_COMMITTEES
    beq     a0, t1, 4f
    li      t1, API_OP_GET_SYNC_COMMITTEE_DUTIES
    beq     a0, t1, 4f
    li      t1, API_OP_GET_LIVENESS
    beq     a0, t1, 4f
    li      t1, API_OP_GET_STATE_PTC
    beq     a0, t1, 4f
    li      t1, API_OP_GET_PTC_DUTIES
    beq     a0, t1, 4f
    li      t1, API_OP_GET_ATTESTER_DUTIES
    bne     a0, t1, 3f
4:  mv      a3, t0
3:  li      a0, NODE_WORK_API_ENCODE
    li      a2, 0
    call    lantern_node_work
    ld      t0, 0(sp)                       # a copy goes after the work
    ld      t1, ApiView_look_copy(t0)
    beqz    t1, 9f
    li      a0, NODE_ACT_STATE_FREE
    ld      a1, ApiView_look_state(t0)
    li      a2, 0
    call    lantern_node_ids
9:  li      a0, 0
    UNFRAME 16
END_FUNCTION lantern_node_api_encode

/*
 * (connection a0, route a1, answer flags a2, wait a3) -> a0: a state_id of a root (node.md,
 * NODE_EV_API): a NodeApi entry with API_STREAM_LOOKUP and a NODE_WORK_API_LOOKUP with the head's
 * post-state; with wait 1, a state_id of a slot whose state waits for the replay: the entry with
 * API_STREAM_REPLAY and the slot at API_REPLAY_SLOT of its cursor, and no work. 0, or 404 with no
 * head post-state. s1 the node, s6 the actions. s3 the route, s7 the flags, s8 the head's
 * post-state, s9 the connection, s10 wait. Locals: L the entry's index.
 */
LOCAL_FUNCTION lantern_node_api_lookup
    ENTER 16
    mv      s9, a0
    mv      s3, a1
    mv      s10, a3
    li      t0, API_STREAM_LOOKUP | API_STREAM_BUSY
    or      s7, a2, t0
    beqz    s10, 3f
    li      t0, API_STREAM_REPLAY
    or      s7, s7, t0
3:
    ld      t0, ApiRoute_response(s3)
    li      t1, API_TYPE_SSZ
    bne     t0, t1, 1f
    ori     s7, s7, API_STREAM_SSZ
1:  addi    a0, s1, Node_head_root
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 80f
    ld      s8, NodeBlock_state_id(a1)
    beqz    s8, 80f
    call    lantern_node_api_new
    sd      a0, L(sp)
    mv      s4, a1
    mv      a0, a1
    li      a1, NodeApi__mem
    ZERO_ALIGNED a0, a1, (88 + 16)
    sd      s9, NodeApi_connection(s4)
    ld      t0, ApiRoute_op(s3)
    sd      t0, NodeApi_op(s4)
    sd      s7, NodeApi_flags(s4)
    addi    t0, s4, NodeApi_cursor
    addi    t1, s3, ApiRoute_id_root
    COPY32  t0, t1
    ld      t0, ApiRoute_statuses(s3)       # statuses, validator_id, epoch, slot, index and present; the validator operations' ids
    sd      t0, (NodeApi_cursor + 32)(s4)
    ld      t0, ApiRoute_epoch(s3)
    sd      t0, (NodeApi_cursor + 104)(s4)
    ld      t0, ApiRoute_slot(s3)
    sd      t0, (NodeApi_cursor + 112)(s4)
    ld      t0, ApiRoute_index(s3)
    sd      t0, (NodeApi_cursor + 120)(s4)
    ld      t0, ApiRoute_present(s3)
    sd      t0, (NodeApi_cursor + 128)(s4)
    addi    a0, s4, (NodeApi_cursor + 40)
    addi    a1, s3, ApiRoute_validator
    li      a2, 64
    call    lantern_copy
    ld      t0, ApiRoute_op(s3)
    li      t1, API_OP_GET_ATTESTER_DUTIES  # and getAttesterDuties', getPtcDuties' and getStateBuilders'
    beq     t0, t1, 21f
    li      t1, API_OP_GET_PTC_DUTIES
    beq     t0, t1, 21f
    li      t1, API_OP_GET_STATE_BUILDERS
    beq     t0, t1, 21f
    addi    t0, t0, -API_OP_GET_STATE_VALIDATORS
    li      t1, API_OP_GET_EPOCH_COMMITTEES - API_OP_GET_STATE_VALIDATORS
    bgtu    t0, t1, 2f
21: mv      a0, s3
    call    lantern_node_api_ids
    sd      a0, NodeApi_data(s4)
    beqz    a0, 2f
    ld      t0, NodeApi_flags(s4)
    ori     t0, t0, API_STREAM_OWN
    sd      t0, NodeApi_flags(s4)
2:  beqz    s10, 4f                         # the replay's wait: the slot of the state_id, no work
    li      t0, 0
    ld      t1, ApiRoute_id_kind(s3)
    li      t2, API_ID_SLOT
    bne     t1, t2, 5f
    ld      t0, ApiRoute_id_slot(s3)
5:  sd      t0, (NodeApi_cursor + API_REPLAY_SLOT)(s4)
    li      a0, 0
    LEAVE 16
4:  li      a0, NODE_WORK_API_LOOKUP
    mv      a1, s8
    li      a2, 0
    li      a3, 0
    mv      a4, s9
    ld      a5, L(sp)
    call    lantern_node_work
    li      a0, 0
    LEAVE 16
80: li      a0, 404
    LEAVE 16
END_FUNCTION lantern_node_api_lookup

/*
 * The NODE_EV_WORK_DONE a0 of a NODE_WORK_API_LOOKUP (node.md, lantern_node_step): its entry goes on
 * with the slot found (lantern_node_api_rerun), the replay allowed. s3 the event.
 */
LOCAL_FUNCTION lantern_node_api_lookup_done
    ENTER 0
    mv      s3, a0
    ld      t0, NodeAction_arg(s3)
    PART    t1, t2, s1, Node_api
    bgeu    t0, t2, 99f
    li      t2, NodeApi__mem
    mul     t0, t0, t2
    add     a0, t1, t0
    ld      t1, NodeApi_connection(a0)
    beqz    t1, 99f
    ld      t0, NodeAction_target(s3)
    bne     t1, t0, 99f
    ld      t1, NodeApi_flags(a0)
    li      t0, API_STREAM_LOOKUP
    and     t0, t1, t0
    beqz    t0, 99f
    ld      a1, NodeEvent_index(s3)
    li      a2, 1
    call    lantern_node_api_rerun
99: LEAVE 0
END_FUNCTION lantern_node_api_lookup_done

/*
 * (entry a0, slot a1, replay a2): a lookup entry goes on with the slot of its state_id (node.md,
 * NODE_WORK_API_LOOKUP done, and the replay): it ends, then the answer of its operation for the
 * state_id of that slot, or 404 for 2^64 - 1; with replay 1 a state that needs the replay keeps the
 * entry waiting (API_STREAM_REPLAY, the slot at API_REPLAY_SLOT of its cursor). With
 * API_STREAM_GONE it ends. s1 the node, s2 the store, s5 the scratch, s6 the actions. s3 the entry,
 * s4 the route, s7 the flags, s8 the view, s9 the connection, s10 the operation. Locals: L the
 * scratch's size, L+16 the ids, L+24 statuses, L+32 validator (64), L+96 epoch, slot, index and
 * present, L+128 the slot, L+136 replay, then the status.
 */
LOCAL_FUNCTION lantern_node_api_rerun
    ENTER 144
    mv      s3, a0
    sd      a1, (L + 128)(sp)
    sd      a2, (L + 136)(sp)
    ld      s9, NodeApi_connection(s3)
    ld      s7, NodeApi_flags(s3)
    ld      s10, NodeApi_op(s3)
    andi    t0, s7, API_STREAM_GONE
    beqz    t0, 1f
    mv      a0, s3
    call    lantern_node_api_end                    # API_STREAM_GONE: the entry ends, its ids with it
    j       99f
1:  ld      t0, NodeApi_data(s3)            # its ids, statuses and validator_id go to the answer
    sd      t0, (L + 16)(sp)
    ld      t0, (NodeApi_cursor + 32)(s3)
    sd      t0, (L + 24)(sp)
    addi    a0, sp, (L + 32)
    addi    a1, s3, (NodeApi_cursor + 40)
    li      a2, 64
    call    lantern_copy
    addi    a0, sp, (L + 96)
    addi    a1, s3, (NodeApi_cursor + 104)
    li      a2, 32
    call    lantern_copy
    ld      t0, 0(s5)                       # the ApiView, then an ApiRoute, at the end of scratch
    sd      t0, L(sp)
    li      t1, ApiView__size + API_ROUTE_FIXED
    sub     t0, t0, t1
    sd      t0, 0(s5)
    add     s8, s5, t0
    mv      a0, s8
    call    lantern_node_api_view
    li      t0, ApiView__size
    add     s4, s8, t0
    mv      a0, s4
    li      a1, API_ROUTE_FIXED
    ZERO_ALIGNED a0, a1, (88 + 144)
    li      t0, API_ROUTE_FIXED
    sd      t0, 0(s4)
    sd      s10, ApiRoute_op(s4)
    li      t0, API_TYPE_JSON
    andi    t1, s7, API_STREAM_SSZ
    beqz    t1, 2f
    li      t0, API_TYPE_SSZ
2:  sd      t0, ApiRoute_response(s4)
    ld      t0, (L + 24)(sp)
    sd      t0, ApiRoute_statuses(s4)
    addi    a0, s4, ApiRoute_validator
    addi    a1, sp, (L + 32)
    li      a2, 64
    call    lantern_copy
    ld      t0, (L + 96)(sp)
    sd      t0, ApiRoute_epoch(s4)
    ld      t0, (L + 104)(sp)
    sd      t0, ApiRoute_slot(s4)
    ld      t0, (L + 112)(sp)
    sd      t0, ApiRoute_index(s4)
    ld      t0, (L + 120)(sp)
    sd      t0, ApiRoute_present(s4)
    li      t0, API_ID_SLOT
    sd      t0, ApiRoute_id_kind(s4)
    ld      t0, (L + 128)(sp)
    sd      t0, ApiRoute_id_slot(s4)
    li      a2, 404
    li      t1, -1
    beq     t0, t1, 70f
    ld      t0, (L + 136)(sp)
    STQ     t0, s8, ApiView_look_replay
    mv      a0, s4
    mv      a1, s8
    call    lantern_node_api_state
    mv      a2, a0
    li      t0, 1
    bne     a0, t0, 70f
    ld      t0, NodeApi_flags(s3)           # the replay: the entry waits
    li      t1, API_STREAM_REPLAY
    or      t0, t0, t1
    sd      t0, NodeApi_flags(s3)
    ld      t0, (L + 128)(sp)
    sd      t0, (NodeApi_cursor + API_REPLAY_SLOT)(s3)
    j       90f
70: li      t0, API_OP_GET_ATTESTER_DUTIES  # getAttesterDuties and getPtcDuties with no state: 400
    beq     s10, t0, 7071f
    li      t0, API_OP_GET_PTC_DUTIES
    bne     s10, t0, 707f
7071: li    t0, 404
    bne     a2, t0, 707f
    li      a2, 400
707: sd     a2, (L + 136)(sp)
    andi    t0, s7, ~API_STREAM_OWN         # the entry ends; it owns no bytes
    sd      t0, NodeApi_flags(s3)
    mv      a0, s3
    call    lantern_node_api_end
    ld      a2, (L + 136)(sp)
    bnez    a2, 80f
    ld      t0, (L + 16)(sp)                # the ids go to the answer
    sd      t0, ApiView_look_data(s8)
    sd      zero, (L + 16)(sp)
    mv      a0, s9
    mv      a1, s4
    andi    a2, s7, (API_STREAM_CLOSE | API_STREAM_HTTP10)
    mv      a3, s8
    call    lantern_node_api_state_answer
    mv      a2, a0
    beqz    a0, 90f
80: ld      a1, (L + 16)(sp)                # ids no answer took: they go
    beqz    a1, 82f
    sd      a2, (L + 24)(sp)
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
    ld      a2, (L + 24)(sp)
82: mv      a0, s9                          # an error: with close, or keep-alive for HTTP/1.0
    li      a1, 0
    li      a3, API_BODY_ERROR
    andi    a4, s7, API_R_CLOSE
    bnez    a4, 81f
    andi    t0, s7, API_STREAM_HTTP10
    beqz    t0, 81f
    li      a4, API_R_KEEP
81: call    lantern_node_api_send
90: ld      t0, L(sp)
    sd      t0, 0(s5)
99: LEAVE 144
END_FUNCTION lantern_node_api_rerun

/*
 * (data a0, slot a1): the copy of the replay in flight crosses the fork boundaries to the slot a1,
 * then a NODE_WORK_REPLAY of it with the block's bytes a0 (node.md, the replay). s3 the data, s7 the
 * slot.
 */
LOCAL_FUNCTION lantern_node_replay_block
    ENTER 0
    mv      s3, a0
    mv      s7, a1
    LDQ     a0, s1, Node_replay_copy
    ld      a1, Node_anchor_state_id(s1)
    LDQ     a2, s1, Node_replay_copy_slot
    mv      a3, s7
    call    lantern_node_cross
    STQ     a0, s1, Node_replay_copy
    STQ     s7, s1, Node_replay_copy_slot
    mv      a1, a0
    li      a0, NODE_WORK_REPLAY
    li      a2, 0
    mv      a3, s3
    li      a4, 0
    li      a5, 0
    call    lantern_node_work
    LEAVE 0
END_FUNCTION lantern_node_replay_block

/*
 * The replay in flight queues its next blocks (node.md, the replay): at most NODE_REPLAY_CHUNK, the
 * first always and the others while the actions have room for 1024 bytes more; the Db's blocks
 * below db_next_slot, then the NodeBlock path from replay_root, a list at the end of scratch. Once
 * it is queued whole, replay_state takes the copy and the entries that wait run again; a block it
 * cannot find ends it, and they run again with no replay. s3 an entry, s4 the entries left, s7 the
 * next slot, s8 the block's slot, s9 the blocks queued, s10 a block's data, then the path's count.
 * Locals: L the scratch's size, L+8 the path list, L+16 replay.
 */
LOCAL_FUNCTION lantern_node_replay_due
    ENTER 32
    LDQ     t0, s1, Node_replay_copy
    beqz    t0, 99f
    LDQ     s7, s1, Node_replay_next
    LDQ     s8, s1, Node_replay_slot
    li      s9, 0
    ld      t0, 0(s5)
    sd      t0, L(sp)
    LDQ     t0, s1, Node_replay_loading     # a load out: later; a failed one: no replay
    beqz    t0, 1f
    li      t1, 2
    bne     t0, t1, 99f
    STQ     zero, s1, Node_replay_loading
    j       60f
1:  bgtu    s7, s8, 50f
    ld      t0, Node_flags(s1)              # the Db's blocks, below db_next_slot
    andi    t0, t0, NODE_FLAG_DB
    beqz    t0, 10f
    LDQ     t0, s1, Node_db_next_slot
    bgeu    s7, t0, 10f
    mv      a0, s7
    call    lantern_node_db_block
    beqz    a0, 3f
    mv      s10, a0
    li      t0, NODE_REPLAY_CHUNK
    bgeu    s9, t0, 40f
    beqz    s9, 2f
    li      a0, 1024
    call    lantern_node_room
    beqz    a0, 40f
2:  mv      a0, s10
    mv      a1, s7
    call    lantern_node_replay_block
    addi    s9, s9, 1
3:  addi    s7, s7, 1
    j       1b
10: ADDQ    a0, s1, Node_replay_root        # the NodeBlock path from the replay's block, down to the next slot
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 60f
    ld      t0, 0(s5)
    ld      t1, (Node_blocks + 8)(s1)
    slli    t1, t1, 3
    bltu    t0, t1, 40f
    sub     t0, t0, t1
    sd      t0, 0(s5)
    add     t0, s5, t0
    sd      t0, (L + 8)(sp)
    li      s10, 0
    mv      a0, a1
11: ld      t0, NodeBlock_slot(a0)
    bltu    t0, s7, 14f
    ld      t1, NodeBlock_data_id(a0)       # a block of the path with no bytes: none
    beqz    t1, 60f
    ld      t1, (Node_blocks + 8)(s1)
    bgeu    s10, t1, 60f
    ld      t1, (L + 8)(sp)
    slli    t2, s10, 3
    add     t1, t1, t2
    sd      a0, 0(t1)
    addi    s10, s10, 1
    addi    a0, a0, NodeBlock_parent_root
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 14f
    mv      a0, a1
    j       11b
14: beqz    s10, 15f                        # from the lowest
    li      t0, NODE_REPLAY_CHUNK
    bgeu    s9, t0, 40f
    beqz    s9, 16f
    li      a0, 1024
    call    lantern_node_room
    beqz    a0, 40f
16: addi    s10, s10, -1
    ld      t1, (L + 8)(sp)
    slli    t2, s10, 3
    add     t1, t1, t2
    ld      t1, 0(t1)
    ld      a0, NodeBlock_data_id(t1)
    ld      a1, NodeBlock_slot(t1)
    addi    s7, a1, 1
    call    lantern_node_replay_block
    addi    s9, s9, 1
    j       14b
15: addi    s7, s8, 1                       # the path's last: the replay's block
50: LDQ     t0, s1, Node_replay_copy        # queued whole: its state
    STQ     t0, s1, Node_replay_state
    STQ     zero, s1, Node_replay_copy
    STQ     s7, s1, Node_replay_next
    li      t0, 1
    j       70f
40: STQ     s7, s1, Node_replay_next        # the rest in a later step
    j       90f
60: li      a0, NODE_ACT_STATE_FREE         # a block it cannot find: no replay
    LDQ     a1, s1, Node_replay_copy
    li      a2, 0
    call    lantern_node_ids
    STQ     zero, s1, Node_replay_copy
    ADDQ    a0, s1, Node_replay_root
    li      a1, 32
    ZERO_ALIGNED a0, a1, (88 + 32)
    li      t0, 0
70: sd      t0, (L + 16)(sp)                # the entries that wait run again
    ld      t0, L(sp)
    sd      t0, 0(s5)
    PART    s3, s4, s1, Node_api
71: beqz    s4, 99f
    ld      t0, NodeApi_connection(s3)
    beqz    t0, 72f
    ld      t0, NodeApi_flags(s3)
    li      t1, API_STREAM_REPLAY
    and     t2, t0, t1
    beqz    t2, 72f
    xor     t0, t0, t1
    sd      t0, NodeApi_flags(s3)
    mv      a0, s3
    ld      a1, (NodeApi_cursor + API_REPLAY_SLOT)(s3)
    ld      a2, (L + 16)(sp)
    call    lantern_node_api_rerun
72: addi    s3, s3, NodeApi__mem
    addi    s4, s4, -1
    j       71b
90: ld      t0, L(sp)
    sd      t0, 0(s5)
99: LEAVE 32
END_FUNCTION lantern_node_replay_due

/*
 * (node a0, work a1, state_a a2, scratch a3, event a4) -> a0: a NODE_WORK_API_LOOKUP of
 * lantern_node_run (node.md): at NodeEvent_index of the event, the slot whose state on the chain of
 * state_a has the root of the NodeApi entry at the work's arg, or 2^64 - 1. s1 the node, s3 the
 * state, s4 the event, s5 the root, s7 the slot, s8 the lowest slot.
 */
LOCAL_FUNCTION lantern_node_api_lookup_run
    ENTER NODE_FORK_LOCALS
    mv      s1, a0
    mv      s3, a2
    mv      s4, a4
    li      t0, -1
    sd      t0, NodeEvent_index(s4)
    beqz    s3, 98f
    ld      t0, NodeAction_arg(a1)
    PART    t1, t2, s1, Node_api
    bgeu    t0, t2, 90f
    li      t2, NodeApi__mem
    mul     t0, t0, t2
    add     t1, t1, t0
    ld      t0, NodeApi_flags(t1)
    li      t2, API_STREAM_LOOKUP
    and     t0, t0, t2
    beqz    t0, 90f
    addi    s5, t1, NodeApi_cursor
    mv      s8, a3
    ld      a0, NODE_STATE_SLOT(s3)         # the state's own root
    addi    a1, s1, Node_config
    NODE_FORK L
    mv      t6, a0
    mv      a0, s3
    LDQ     a1, s1, Node_config + CONFIG_STATE_CACHE
    mv      a2, s8
    addi    a3, s4, NodeEvent_root
    FORK_CALL state_root
    bnez    a0, 97f
    ld      s7, NODE_STATE_SLOT(s3)
    addi    t0, s4, NodeEvent_root
    NE32    t0, s5, 1f
    j       80f
1:  li      t0, SLOTS_PER_HISTORICAL_ROOT   # then its state_roots, from the slot below it down
    li      s8, 0
    bltu    s7, t0, 3f
    sub     s8, s7, t0
3:  bleu    s7, s8, 90f
    addi    s7, s7, -1
    li      t0, SLOTS_PER_HISTORICAL_ROOT - 1
    and     t0, s7, t0
    slli    t0, t0, 5
    li      t1, NODE_STATE_STATE_ROOTS
    add     t0, t0, t1
    add     t0, s3, t0
    NE32    t0, s5, 3b
80: sd      s7, NodeEvent_index(s4)
90: li      a0, LANTERN_OK
    LEAVE NODE_FORK_LOCALS
97: li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 96f
    li      t0, LANTERN_INVALID_ENCODING    # a state lantern_state_root does not take
    sd      t0, NodeEvent_result(s4)
    j       90f
96: li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE NODE_FORK_LOCALS
98: li      a0, LANTERN_INVALID_EVENT
    LEAVE NODE_FORK_LOCALS
END_FUNCTION lantern_node_api_lookup_run

/* ---------------------------------------------------------------- Streams (node.md, NodeApi) */

/* a0 = the free NodeApi entries of the node s1: the capacity past the count, and the free ones below it. Uses t0-t3, a7. */
LOCAL_FUNCTION lantern_node_api_free
    UNWIND_END_PROLOGUE
    PART    t0, t1, s1, Node_api
    LDQ     t2, s1, Node_pool
    LDQ     t3, s1, Node_api
    sub     t2, t2, t3
    li      t3, NodeApi__mem
    divu    a0, t2, t3
    sub     a0, a0, t1
1:  beqz    t1, 9f
    ld      t2, NodeApi_connection(t0)
    bnez    t2, 2f
    addi    a0, a0, 1
2:  addi    t0, t0, NodeApi__mem
    addi    t1, t1, -1
    j       1b
9:  ret
END_FUNCTION lantern_node_api_free

/* a0 = the index of the NodeApi entry of the connection a0, or 2^64 - 1; a1 = the entry. Uses t0-t3, a7. */
LOCAL_FUNCTION lantern_node_api_find
    UNWIND_END_PROLOGUE
    PART    a1, t1, s1, Node_api
    li      t0, 0
    beqz    a0, 3f
1:  bgeu    t0, t1, 3f
    ld      t2, NodeApi_connection(a1)
    beq     t2, a0, 4f
    addi    a1, a1, NodeApi__mem
    addi    t0, t0, 1
    j       1b
3:  li      a0, -1
    ret
4:  mv      a0, t0
    ret
END_FUNCTION lantern_node_api_find

/*
 * (connection a0, route a1, flags a2, request a3) -> a0: publishBlockV2 (node.md, Block
 * publishing): a NodeApi entry in NODE_PUBLISH_DECODE, the body's bytes as its data, and a
 * PUBLISH_DECODE work of them; 0 once it started, else the status of the error to answer. s3 the
 * entry, s4 its index, s7 the route, s8 the request, s9 the connection, s10 the flags. Locals: L a
 * ByteList view of the body.
 */
LOCAL_FUNCTION lantern_node_api_publish
    ENTER 32
    mv      s9, a0
    mv      s7, a1
    mv      s10, a2
    mv      s8, a3
    ld      t0, HttpRequest_body(s8)        # a body of no bytes: 400
    ld      t1, (HttpRequest_body + 8)(s8)
    beqz    t1, 8f
    LDQ     t2, s7, ApiRoute_op             # publishExecutionPayloadEnvelope before gloas: 400
    li      t3, API_OP_PUBLISH_EXECUTION_PAYLOAD_ENVELOPE
    bne     t2, t3, 1f
    LDQ     t2, s7, ApiRoute_consensus_version
    li      t3, FORK_GLOAS
    bltu    t2, t3, 8f
1:  add     t0, s8, t0
    addi    t2, sp, L
    sub     t0, t0, t2
    sd      t1, 0(t2)
    sd      t0, 8(t2)
    sd      t1, 16(t2)
    call    lantern_node_api_new
    mv      s4, a0
    mv      s3, a1
    mv      a0, s3
    li      a1, NodeApi__mem
    ZERO_ALIGNED a0, a1, (88 + 32)
    sd      s9, NodeApi_connection(s3)
    li      t0, API_OP_PUBLISH_BLOCK_V2
    sd      t0, NodeApi_op(s3)
    ori     t0, s10, API_STREAM_BUSY        # busy with its decode
    sd      t0, NodeApi_flags(s3)
    LDQ     t0, s7, ApiRoute_consensus_version
    sd      t0, NodeApi_fork(s3)
    li      t0, NODE_PUBLISH_DECODE
    sd      t0, NodeApi_member(s3)
    LDQ     t0, s7, ApiRoute_broadcast_validation   # the level, and 1 for a JSON body
    sd      t0, NodeApi_cursor(s3)
    LDQ     t0, s7, ApiRoute_body
    addi    t0, t0, -API_TYPE_SSZ
    snez    t0, t0
    sd      t0, (NodeApi_cursor + 24)(s3)
    LDQ     t0, s7, ApiRoute_op             # publishBlindedBlockV2 from bellatrix: a blinded block
    addi    t0, t0, -API_OP_PUBLISH_BLINDED_BLOCK_V2
    seqz    t0, t0
    LDQ     t1, s7, ApiRoute_consensus_version
    sltiu   t1, t1, FORK_BELLATRIX
    xori    t1, t1, 1
    and     t0, t0, t1
    LDQ     t1, s7, ApiRoute_op             # publishExecutionPayloadEnvelope: an envelope
    li      t2, API_OP_PUBLISH_EXECUTION_PAYLOAD_ENVELOPE
    bne     t1, t2, 2f
    li      t0, 2
2:  sd      t0, (NodeApi_cursor + PUBLISH_KIND)(s3)
    sd      zero, (NodeApi_cursor + PUBLISH_CACHED)(s3)
    addi    a0, sp, L
    call    lantern_node_put
    sd      a0, NodeApi_data(s3)
    mv      a3, a0
    li      a0, NODE_WORK_PUBLISH_DECODE
    li      a1, 0
    li      a2, 0
    mv      a4, s4
    ld      t0, (NodeApi_cursor + 24)(s3)
    xori    t0, t0, 1
    slli    t0, t0, 8
    ld      a5, NodeApi_fork(s3)
    or      a5, a5, t0
    ld      t0, (NodeApi_cursor + PUBLISH_KIND)(s3)
    slli    t1, t0, 9
    or      a5, a5, t1
    li      t1, 2                           # an envelope with Eth-Blob-Data-Included true: 2^11, its Contents
    bne     t0, t1, 3f
    LDQ     t0, s7, ApiRoute_blob_data_included
    slli    t0, t0, 11
    or      a5, a5, t0
3:  call    lantern_node_work
    li      a0, 0
    LEAVE 32
8:  li      a0, 400
    LEAVE 32
END_FUNCTION lantern_node_api_publish

/*
 * The NODE_EV_WORK_DONE a0 of a work of block publishing (node.md, Block publishing): the
 * publishBlockV2 entry at its target goes on, or answers. s3 the event, s4 the entry, s7 the
 * kind. Locals: L the block's index.
 */
LOCAL_FUNCTION lantern_node_publish_done
    ENTER (NODE_FORK_LOCALS + 16)
    mv      s3, a0
    ld      t0, NodeAction_target(s3)
    li      t1, -1                          # a sidecar of the reconstruction
    bne     t0, t1, 100f
    call    lantern_node_recon_sidecar_done
    LEAVE (NODE_FORK_LOCALS + 16)
100: PART   s4, t1, s1, Node_api
    bgeu    t0, t1, 99f
    li      t1, NodeApi__mem
    mul     t0, t0, t1
    add     s4, s4, t0
    ld      t0, NodeApi_connection(s4)      # an entry still there
    beqz    t0, 99f
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_PUBLISH_BLOCK_V2
    bne     t0, t1, 99f
    ld      s7, NodeAction_work_kind(s3)
    ld      t0, NodeApi_flags(s4)           # its work is done; the connection closed meanwhile: the entry ends,
    andi    t0, t0, ~API_STREAM_BUSY        # but after a check that passed, or a sidecar, the publish goes on unanswered
    sd      t0, NodeApi_flags(s4)
    andi    t0, t0, API_STREAM_GONE
    beqz    t0, 1f
    li      t1, NODE_WORK_PUBLISH_CHECK
    bltu    s7, t1, 2f
    bgtu    s7, t1, 1f
    ld      t0, NodeEvent_result(s3)
    beqz    t0, 1f
2:  mv      a0, s4
    call    lantern_node_publish_end
    LEAVE (NODE_FORK_LOCALS + 16)
1:  li      t1, NODE_WORK_PUBLISH_SIDECAR   # a sidecar past the last: the sidecars end
    bne     s7, t1, 12f
    ld      t0, NodeEvent_result(s3)
    beqz    t0, 12f
    sd      zero, (NodeApi_cursor + 40)(s4)
    mv      a0, s4
    call    lantern_node_publish_drop
    LEAVE (NODE_FORK_LOCALS + 16)
12: li      a1, 400                         # a check that fails: 400
    ld      t0, NodeEvent_result(s3)
    bnez    t0, 90f
    li      t1, NODE_WORK_PUBLISH_DECODE
    bne     s7, t1, 20f
    addi    a0, s3, NodeEvent_chunk         # DECODE: the block's bytes, root, slot, blob count, parent
    call    lantern_node_put
    sd      a0, NodeApi_filter_slot(s4)
    addi    a0, s4, NodeApi_root
    addi    a1, s3, NodeEvent_root
    COPY32  a0, a1
    ld      t0, NodeEvent_index(s3)
    sd      t0, NodeApi_slot(s4)
    ld      t0, NodeEvent_checkpoint(s3)
    sd      t0, (NodeApi_cursor + 16)(s4)
    ld      t0, (NodeApi_cursor + PUBLISH_KIND)(s4)   # a block: its parent root and bid fields
    li      t1, 2
    beq     t0, t1, 14f
    ld      t0, (NodeEvent_chunk + 8)(s3)   # the parent root, at byte 116 of the bytes: no alignment
    add     t0, s3, t0
    addi    a1, t0, NodeEvent_chunk + 116
    addi    a0, s4, (NodeApi_cursor + 32)
    li      a2, 32
    call    lantern_copy
    addi    a0, s4, (NodeApi_cursor + PUBLISH_HASH)
    addi    a1, s3, NodeEvent_hash
    COPY_BID a0, a1
    j       13f
14: ld      t0, NodeAction_arg(s3)          # an envelope alone: the blobs of the produce cache of its slot and root
    srli    t0, t0, 11
    andi    t0, t0, 1
    bnez    t0, 13f
    LDQ     t0, s1, Node_produced_id
    beqz    t0, 13f
    LDQ     t0, s1, Node_produced_slot
    ld      t1, NodeApi_slot(s4)
    bne     t0, t1, 13f
    ADDQ    t2, s1, Node_produced_root
    addi    t3, s4, NodeApi_root
    NE32    t2, t3, 13f
    LDQ     t0, s1, Node_produced_blobs
    sd      t0, (NodeApi_cursor + 16)(s4)
    li      t0, 1
    sd      t0, (NodeApi_cursor + PUBLISH_CACHED)(s4)
13: ld      a0, NodeApi_slot(s4)            # a slot of another fork than consensus_version's: 400
    ADDQ    a1, s1, Node_config
    NODE_FORK (L + 16)
    li      a1, 400
    ld      t0, NodeApi_fork(s4)
    bne     a0, t0, 90f
    ld      t0, (NodeApi_cursor + PUBLISH_KIND)(s4)
    li      t1, 2
    bne     t0, t1, 15f
    addi    a0, s4, NodeApi_root            # an envelope the node holds (its block's envelope_status but NONE and INVALID): 200
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 12f                     # else its sidecars, or its check
    ld      t0, NodeBlock_envelope_status(a1)
    beqz    t0, 12f
    li      t1, NODE_ENVELOPE_INVALID
    li      a1, 200
    bne     t0, t1, 90f
    j       12f
15: addi    a0, s4, NodeApi_root            # a block the node holds: 200
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 11f
    ld      t0, NodeBlock_status(a1)
    li      t1, NODE_BLOCK_INVALID
    li      a1, 200
    bne     t0, t1, 90f
11: ld      t0, (NodeApi_cursor + PUBLISH_KIND)(s4)   # a blinded block: no sidecars; a gloas block none, they come with its envelope
    li      t1, 1
    beq     t0, t1, 30f
    ld      t0, NodeApi_fork(s4)
    li      t1, FORK_GLOAS
    bgeu    t0, t1, 30f
12: ld      t0, (NodeApi_cursor + 16)(s4)   # with blobs: the sidecars, else the check
    beqz    t0, 30f
    mv      a0, s4
    call    lantern_node_publish_sidecars_work
    LEAVE (NODE_FORK_LOCALS + 16)
20: li      t1, NODE_WORK_PUBLISH_SIDECARS  # SIDECARS: the check
    beq     s7, t1, 30f
    li      t1, NODE_WORK_PUBLISH_SIDECAR
    bne     s7, t1, 22f
    mv      a0, s4                          # SIDECAR: it goes out and stays, then the next
    mv      a1, s3
    call    lantern_node_publish_sidecar_done
    LEAVE (NODE_FORK_LOCALS + 16)
22: li      t1, NODE_WORK_PUBLISH_CHECK
    bne     s7, t1, 99f
    ld      t0, (NodeApi_cursor + PUBLISH_KIND)(s4)   # a blinded block: to the builder
    beqz    t0, 25f
    li      t1, 2
    beq     t0, t1, 26f
    mv      a0, s4
    addi    a1, s3, NodeEvent_chunk
    call    lantern_node_publish_submit
    beqz    a0, 99f
    mv      a1, a0
    j       90f
25: mv      a0, s1                          # CHECK: reserve the published block at the index in L
    addi    a1, sp, L
    call    lantern_node_new_block
    ld      a0, L(sp)
    ld      t0, Node_blocks(s1)
    add     t0, t0, s1
    li      t1, NodeBlock__mem
    mul     t1, t1, a0
    add     t0, t0, t1
    mv      s7, t0
    addi    a0, s7, NodeBlock_root
    addi    a1, s4, NodeApi_root
    COPY32  a0, a1
    addi    a0, s7, NodeBlock_parent_root
    addi    a1, s4, (NodeApi_cursor + 32)
    COPY32  a0, a1
    addi    a0, s7, NodeBlock_parent_block_hash
    addi    a1, s4, (NodeApi_cursor + PUBLISH_HASH)
    COPY_BID a0, a1
    ld      t0, NodeApi_slot(s4)
    sd      t0, NodeBlock_slot(s7)
    ld      t0, NodeApi_filter_slot(s4)
    sd      t0, NodeBlock_data_id(s7)
    sd      zero, NodeApi_filter_slot(s4)
    li      t0, NODE_BLOCK_WAITING
    sd      t0, NodeBlock_status(s7)
    li      t0, 1
    sd      t0, NodeBlock_data_available(s7)
    ld      t0, (NodeApi_cursor + 16)(s4)
    sd      t0, NodeBlock_blobs(s7)
    ld      t0, (NodeEvent_chunk + 16)(s3)
    sd      t0, NodeBlock_length(s7)
    li      a0, API_TOPIC_BLOCK_GOSSIP      # its block_gossip event: its checks passed
    addi    a1, s4, NodeApi_root
    ld      a2, NodeApi_slot(s4)
    li      a3, 0
    li      a4, 0
    call    lantern_node_api_root_event
    ld      t0, Node_flags(s1)              # subscribed: the block out on beacon_block
    andi    t0, t0, NODE_FLAG_SUBSCRIBED
    beqz    t0, 21f
    li      a0, GOSSIP_BEACON_BLOCK
    addi    a1, s3, NodeEvent_chunk
    li      a2, 0
    call    lantern_node_publish
21: li      t0, NODE_PUBLISH_IMPORT         # the import, the sidecars one at a time, then the answer
    sd      t0, NodeApi_member(s4)
    ld      t0, NodeApi_filter_index(s4)
    beqz    t0, 23f
    sd      zero, (NodeApi_cursor + 40)(s4)
    mv      a0, s4
    call    lantern_node_publish_sidecar_work
    j       24f
23: mv      a0, s4
    call    lantern_node_publish_drop
24: ld      a0, L(sp)
    call    lantern_node_try_import
    LEAVE (NODE_FORK_LOCALS + 16)
26: li      a0, GOSSIP_EXECUTION_PAYLOAD    # CHECK of an envelope: its execution_payload_gossip event (node.md, The events)
    ld      a1, NodeApi_filter_slot(s4)
    ld      a2, NodeApi_fork(s4)
    call    lantern_node_op_event
    ld      t0, Node_flags(s1)              # subscribed, out on execution_payload; then to its block's entry
    andi    t0, t0, NODE_FLAG_SUBSCRIBED
    beqz    t0, 27f
    li      a0, GOSSIP_EXECUTION_PAYLOAD
    addi    a1, s3, NodeEvent_chunk
    li      a2, 0
    call    lantern_node_publish
27: addi    a0, s4, NodeApi_root
    ld      a1, NodeApi_filter_slot(s4)
    ld      a2, (NodeEvent_chunk + 16)(s3)
    call    lantern_node_envelope_gossip
    ld      a1, NodeApi_filter_slot(s4)
    sd      zero, NodeApi_filter_slot(s4)
    bnez    a0, 28f
    li      a0, NODE_ACT_BYTES_FREE         # not taken: its bytes go
    li      a2, 0
    call    lantern_node_ids
28: li      t0, NODE_PUBLISH_IMPORT         # the sidecars one at a time, then the answer
    sd      t0, NodeApi_member(s4)
    ld      t0, NodeApi_filter_index(s4)
    beqz    t0, 29f
    sd      zero, (NodeApi_cursor + 40)(s4)
    mv      a0, s4
    call    lantern_node_publish_sidecar_work
    LEAVE (NODE_FORK_LOCALS + 16)
29: mv      a0, s4
    call    lantern_node_publish_drop
    LEAVE (NODE_FORK_LOCALS + 16)
30: mv      a0, s4                          # the check
    call    lantern_node_publish_check_work
    beqz    a0, 99f
    mv      a1, a0
90: mv      a0, s4
    call    lantern_node_publish_answer
99: LEAVE (NODE_FORK_LOCALS + 16)
END_FUNCTION lantern_node_publish_done

/*
 * The PUBLISH_SIDECARS of the publishBlockV2 entry a0 (node.md, NODE_PUBLISH_SIDECARS): a
 * BYTES_NEW of the sidecars' room, its id the entry's filter_index, then the work. Locals: the
 * entry, the room, the action.
 */
LOCAL_FUNCTION lantern_node_publish_sidecars_work
    FRAME 32
    sd      a0, 0(sp)
    ld      t0, (NodeApi_cursor + 16)(a0)   # the blob count
    ld      t1, NodeApi_fork(a0)
    li      t2, FORK_FULU
    bgeu    t1, t2, 1f
    li      t2, PUB_BLOB_SIDECAR + 24       # deneb and electra: a BlobSidecar for each blob
    mul     t0, t0, t2
    j       2f
1:  li      t2, PUB_CELL_BYTES + 96         # fulu: NUMBER_OF_COLUMNS column sidecars of the count
    mul     t0, t0, t2
    li      t2, PUB_COLUMN_FIXED + 24 + 7
    add     t0, t0, t2
    andi    t0, t0, -8
    li      t2, NUMBER_OF_COLUMNS
    mul     t0, t0, t2
2:  addi    t0, t0, 24
    sd      t0, 8(sp)
    li      a0, NODE_ACT_BYTES_NEW
    li      a1, NODE_ACT_BYTES_NEW_SIZE
    call    lantern_node_act
    sd      a0, 16(sp)
    call    lantern_node_new_id
    ld      t0, 16(sp)
    sd      a0, 16(t0)
    ld      t1, 8(sp)
    sd      t1, 24(t0)
    ld      t0, 0(sp)
    sd      a0, NodeApi_filter_index(t0)
    li      t1, NODE_PUBLISH_SIDECARS
    sd      t1, NodeApi_member(t0)
    ld      t1, NodeApi_flags(t0)
    ori     t1, t1, API_STREAM_BUSY
    sd      t1, NodeApi_flags(t0)
    mv      a2, a0                          # the work: the sidecars as state_b, the body as data
    ld      a3, NodeApi_data(t0)
    PART    t1, t2, s1, Node_api
    sub     a4, t0, t1
    li      t2, NodeApi__mem
    divu    a4, a4, t2
    ld      a5, NodeApi_fork(t0)
    ld      t1, (NodeApi_cursor + 24)(t0)   # 2^8 for SSZ
    xori    t1, t1, 1
    slli    t1, t1, 8
    or      a5, a5, t1
    ld      t0, 0(sp)
    ld      t1, (NodeApi_cursor + PUBLISH_CACHED)(t0)   # the cache's BlockContents as data: SSZ, 2^12
    beqz    t1, 3f
    LDQ     a3, s1, Node_produced_id
    li      t1, 256 + 4096
    or      a5, a5, t1
3:  li      a0, NODE_WORK_PUBLISH_SIDECARS
    li      a1, 0
    call    lantern_node_work
    UNFRAME 32
END_FUNCTION lantern_node_publish_sidecars_work

/* The PUBLISH_SIDECAR of the next sidecar (cursor + 40) of the publishBlockV2 entry a0 in NODE_PUBLISH_IMPORT. */
LOCAL_FUNCTION lantern_node_publish_sidecar_work
    FRAME 16
    ld      t1, NodeApi_flags(a0)
    ori     t1, t1, API_STREAM_BUSY
    sd      t1, NodeApi_flags(a0)
    ld      a2, NodeApi_filter_index(a0)
    ld      a5, (NodeApi_cursor + 40)(a0)
    PART    t1, t2, s1, Node_api
    sub     a4, a0, t1
    li      t2, NodeApi__mem
    divu    a4, a4, t2
    li      a0, NODE_WORK_PUBLISH_SIDECAR
    li      a1, 0
    li      a3, 0
    call    lantern_node_work
    UNFRAME 16
END_FUNCTION lantern_node_publish_sidecar_work

/*
 * The WORK_DONE a0 of a PUBLISH_SIDECAR of the reconstruction (node.md): recon_state 2; a
 * valid one stays as a NodeBlob when the node lacks it, and goes out on its subnet's topic with
 * NODE_FLAG_SUBSCRIBED, a column of columns and recon_slot above F's slot. s4 the event, s7 the
 * sidecar's ByteList, s8 its id.
 */
LOCAL_FUNCTION lantern_node_recon_sidecar_done
    ENTER 64
    mv      s4, a0
    li      t0, 2
    STQ     t0, s1, Node_recon_state
    ld      t0, NodeEvent_result(s4)
    bnez    t0, 9f
    addi    s7, s4, NodeEvent_chunk
    addi    a0, s4, NodeEvent_root
    ld      a1, NodeEvent_index(s4)
    NODE_BLOB_LOOKUP L
    bnez    a0, 3f
    mv      a0, s7
    call    lantern_node_put
    mv      s8, a0
    call    lantern_node_new_blob
    addi    a0, t0, NodeBlob_block_root
    addi    a1, s4, NodeEvent_root
    COPY32  a0, a1
    ld      t1, NodeEvent_index(s4)
    sd      t1, NodeBlob_index(t0)
    ld      t1, NodeEvent_checkpoint(s4)
    sd      t1, NodeBlob_slot(t0)
    sd      s8, NodeBlob_data_id(t0)
    li      t1, NODE_BLOB_VALID
    sd      t1, NodeBlob_status(t0)
    ld      t1, 16(s7)
    sd      t1, NodeBlob_length(t0)
    addi    a0, s4, NodeEvent_root
    call    lantern_node_blob_added
3:  ld      t0, Node_flags(s1)              # subscribed: out on its subnet's topic
    andi    t0, t0, NODE_FLAG_SUBSCRIBED
    beqz    t0, 9f
    ld      a0, NodeEvent_index(s4)
    call    lantern_node_sampled
    beqz    a0, 9f
    LDQ     t0, s2, Store_finalized_checkpoint
    li      t1, SLOTS_PER_EPOCH
    mul     t0, t0, t1
    LDQ     t1, s1, Node_recon_slot
    bleu    t1, t0, 9f
    LDQ     t3, s1, Node_config + CONFIG_DATA_COLUMN_SIDECAR_SUBNET_COUNT
    beqz    t3, 9f
    ld      t2, NodeEvent_index(s4)
    remu    a2, t2, t3
    li      a0, GOSSIP_DATA_COLUMN_SIDECAR
    mv      a1, s7
    call    lantern_node_publish
9:  LEAVE 64
END_FUNCTION lantern_node_recon_sidecar_done

/*
 * The WORK_DONE a1 of a valid PUBLISH_SIDECAR of the publishBlockV2 entry a0: the sidecar
 * stays as a NodeBlob when the node keeps it (each blob sidecar; the column sidecars it samples),
 * goes out on its subnet's topic with NODE_FLAG_SUBSCRIBED, then the next. s3 the entry, s4 the
 * event, s7 the sidecar's ByteList, s8 its id. Step code keeps s5 and s6.
 */
LOCAL_FUNCTION lantern_node_publish_sidecar_done
    ENTER 64
    mv      s3, a0
    mv      s4, a1
    li      s8, 0
    addi    s7, s4, NodeEvent_chunk
    ld      t0, NodeApi_fork(s3)
    li      t1, FORK_FULU
    bltu    t0, t1, 1f
    ld      a0, NodeEvent_index(s4)         # a column the node samples
    call    lantern_node_sampled
    beqz    a0, 3f
1:  addi    a0, s4, NodeEvent_root          # one the node does not hold yet
    ld      a1, NodeEvent_index(s4)
    NODE_BLOB_LOOKUP L
    bnez    a0, 3f
    mv      a0, s7
    call    lantern_node_put
    mv      s8, a0
    call    lantern_node_new_blob
    addi    a0, t0, NodeBlob_block_root
    addi    a1, s4, NodeEvent_root
    COPY32  a0, a1
    ld      t1, NodeEvent_index(s4)
    sd      t1, NodeBlob_index(t0)
    ld      t1, NodeEvent_checkpoint(s4)
    sd      t1, NodeBlob_slot(t0)
    sd      s8, NodeBlob_data_id(t0)
    li      t1, NODE_BLOB_VALID
    sd      t1, NodeBlob_status(t0)
    ld      t1, 16(s7)
    sd      t1, NodeBlob_length(t0)
    addi    a0, s4, NodeEvent_root
    call    lantern_node_blob_added
3:  ld      t0, NodeApi_fork(s3)            # its event: of its NodeBlob's bytes, else of a copy for the work
    li      s9, API_TOPIC_BLOB_SIDECAR
    li      t1, FORK_FULU
    bltu    t0, t1, 37f
    li      s9, API_TOPIC_DATA_COLUMN_SIDECAR
37: mv      a0, s9
    call    lantern_node_api_subscribed
    beqz    a0, 39f
    mv      s10, s8
    bnez    s10, 38f
    mv      a0, s7
    call    lantern_node_put
    mv      s10, a0
38: li      a0, NODE_WORK_API_EVENT
    li      a1, 0
    li      a2, 0
    mv      a3, s10
    li      a4, 0
    ld      a5, NodeApi_fork(s3)
    slli    a5, a5, 16
    or      a5, a5, s9
    call    lantern_node_work
    beq     s10, s8, 39f
    li      a0, NODE_ACT_BYTES_FREE
    mv      a1, s10
    li      a2, 0
    call    lantern_node_ids
39: ld      t0, Node_flags(s1)              # subscribed: out on its subnet's topic
    andi    t0, t0, NODE_FLAG_SUBSCRIBED
    beqz    t0, 4f
    ld      t2, NodeEvent_index(s4)
    ld      t0, NodeApi_fork(s3)
    li      t1, FORK_FULU
    bltu    t0, t1, 31f
    li      a0, GOSSIP_DATA_COLUMN_SIDECAR
    LDQ     t3, s1, Node_config + CONFIG_DATA_COLUMN_SIDECAR_SUBNET_COUNT
    j       33f
31: li      a0, GOSSIP_BLOB_SIDECAR
    li      t1, FORK_ELECTRA
    bltu    t0, t1, 32f
    LDQ     t3, s1, Node_config + CONFIG_BLOB_SIDECAR_SUBNET_COUNT_ELECTRA
    j       33f
32: LDQ     t3, s1, Node_config + CONFIG_BLOB_SIDECAR_SUBNET_COUNT
33: beqz    t3, 4f
    remu    a2, t2, t3
    mv      a1, s7
    call    lantern_node_publish
4:  ld      t0, (NodeApi_cursor + 40)(s3)   # the next sidecar; after the last, the body and the sidecars go
    addi    t0, t0, 1
    sd      t0, (NodeApi_cursor + 40)(s3)
    ld      t1, (NodeApi_cursor + 16)(s3)
    ld      t2, NodeApi_fork(s3)
    li      t3, FORK_FULU
    bltu    t2, t3, 41f
    li      t1, NUMBER_OF_COLUMNS
41: mv      a0, s3
    bgeu    t0, t1, 5f
    call    lantern_node_publish_sidecar_work
    LEAVE 64
5:  call    lantern_node_publish_drop
    LEAVE 64
END_FUNCTION lantern_node_publish_sidecar_done

/*
 * The PUBLISH_CHECK of the publishBlockV2 entry a0 (node.md, NODE_PUBLISH_CHECK): a0 = 0 once
 * it went, else 400 with no post-state of the parent, or 500 with no head post-state. s3 the
 * entry, s4 the parent's entry, s7 the copy, s8 the head's state id, s9 the parent's fork, s10
 * the copy's slot.
 */
LOCAL_FUNCTION lantern_node_publish_check_work
    ENTER NODE_FORK_LOCALS
    mv      s3, a0
    ADDQ    a0, s1, Node_head_root
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 9f
    ld      s8, NodeBlock_state_id(a1)
    beqz    s8, 9f
    ld      t0, (NodeApi_cursor + PUBLISH_KIND)(s3)   # an envelope: its block's post-state
    li      t1, 2
    beq     t0, t1, 20f
    addi    a0, s3, (NodeApi_cursor + 32)
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 8f
    mv      s4, a1
    ld      t0, NodeBlock_state_id(s4)
    beqz    t0, 8f
    li      t0, NODE_PUBLISH_CHECK
    sd      t0, NodeApi_member(s3)
    ld      t0, NodeApi_flags(s3)
    ori     t0, t0, API_STREAM_BUSY
    sd      t0, NodeApi_flags(s3)
    call    lantern_node_new_id                     # the copy, across the fork boundaries to the slot
    mv      s7, a0
    mv      a2, a0
    li      a0, NODE_ACT_STATE_COPY
    ld      a1, NodeBlock_state_id(s4)
    call    lantern_node_ids
    mv      a0, s7
    ld      a1, NodeBlock_state_id(s4)
    ld      a2, NodeBlock_slot(s4)
    ld      a3, NodeApi_slot(s3)
    call    lantern_node_cross
    mv      s7, a0
    ld      a0, NodeBlock_slot(s4)          # the copy's slot: the parent's, or the first of the block's fork after an upgrade
    ADDQ    a1, s1, Node_config
    NODE_FORK L
    mv      s9, a0
    ld      a0, NodeApi_slot(s3)
    ADDQ    a1, s1, Node_config
    NODE_FORK L
    ld      s10, NodeBlock_slot(s4)
    bleu    a0, s9, 1f
    slli    t0, a0, 4
    add     t0, s1, t0
    LDQ     t0, t0, Node_config
    li      t1, SLOTS_PER_EPOCH
    mul     t0, t0, t1
    bleu    t0, s10, 1f
    mv      s10, t0
1:  ld      a5, NodeApi_slot(s3)            # then process_slots to the block's slot, as a lookup's
    bleu    a5, s10, 2f
    li      a0, NODE_WORK_SLOTS
    mv      a1, s7
    li      a2, 0
    li      a3, 0
    li      a4, 0
    call    lantern_node_work
2:  PART    t0, t1, s1, Node_api            # the entry's index
    sub     a4, s3, t0
    li      t1, NodeApi__mem
    divu    a4, a4, t1
    li      a0, NODE_WORK_PUBLISH_CHECK
    mv      a1, s7
    ld      a2, NodeApi_filter_index(s3)
    ld      a3, NodeApi_filter_slot(s3)
    ld      a5, NodeApi_cursor(s3)
    ld      t0, (NodeApi_cursor + PUBLISH_KIND)(s3)   # a blinded block's check
    slli    t0, t0, 8
    or      a5, a5, t0
    call    lantern_node_work
    sd      s8, NodeAction_state_c(a0)
    li      a0, NODE_ACT_STATE_FREE
    mv      a1, s7
    li      a2, 0
    call    lantern_node_ids
    li      a0, 0
    LEAVE NODE_FORK_LOCALS
20: addi    a0, s3, NodeApi_root            # an envelope: the check on its block's post-state, no copy
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 8f
    ld      s7, NodeBlock_state_id(a1)
    beqz    s7, 8f
    li      t0, NODE_PUBLISH_CHECK
    sd      t0, NodeApi_member(s3)
    ld      t0, NodeApi_flags(s3)
    ori     t0, t0, API_STREAM_BUSY
    sd      t0, NodeApi_flags(s3)
    PART    t0, t1, s1, Node_api            # the entry's index
    sub     a4, s3, t0
    li      t1, NodeApi__mem
    divu    a4, a4, t1
    li      a0, NODE_WORK_PUBLISH_CHECK
    mv      a1, s7
    ld      a2, NodeApi_filter_index(s3)
    ld      a3, NodeApi_filter_slot(s3)
    ld      a5, NodeApi_cursor(s3)
    li      t0, 2 << 8
    or      a5, a5, t0
    call    lantern_node_work
    sd      s8, NodeAction_state_c(a0)
    li      a0, 0
    LEAVE NODE_FORK_LOCALS
8:  li      a0, 400
    LEAVE NODE_FORK_LOCALS
9:  li      a0, 500
    LEAVE NODE_FORK_LOCALS
END_FUNCTION lantern_node_publish_check_work

/* The ids of the publishBlockV2 entry a0 but the block's bytes go: its body and sidecars. Locals: the entry. */
LOCAL_FUNCTION lantern_node_publish_drop
    FRAME 16
    sd      a0, 0(sp)
    ld      a1, NodeApi_data(a0)            # each field cleared first: lantern_node_ids leaves an entry's own bytes to it
    sd      zero, NodeApi_data(a0)
    beqz    a1, 1f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
1:  ld      a0, 0(sp)
    ld      a1, NodeApi_filter_index(a0)
    sd      zero, NodeApi_filter_index(a0)
    beqz    a1, 2f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
2:  UNFRAME 16
END_FUNCTION lantern_node_publish_drop

/* The end of the publishBlockV2 entry a0, its ids with it; its builder call in flight answers no entry. Locals: the entry. */
LOCAL_FUNCTION lantern_node_publish_end
    FRAME 16
    sd      a0, 0(sp)
    ld      t0, (NodeApi_cursor + PUBLISH_CALL)(a0)
    sd      zero, (NodeApi_cursor + PUBLISH_CALL)(a0)
    beqz    t0, 1f
    addi    t0, t0, -1
    li      t1, NODE_BUILDER_CALL_SIZE
    mul     t0, t0, t1
    ADDQ    t1, s1, Node_builder_calls
    add     t0, t0, t1
    li      t1, -1
    sd      t1, 8(t0)
1:  ld      a0, 0(sp)
    call    lantern_node_publish_drop
    ld      a0, 0(sp)
    ld      a1, NodeApi_filter_slot(a0)
    sd      zero, NodeApi_filter_slot(a0)
    beqz    a1, 1f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
1:  ld      a0, 0(sp)
    call    lantern_node_api_end
    UNFRAME 16
END_FUNCTION lantern_node_publish_end

/*
 * The answer a1 (200, 202, or an error) of the publishBlockV2 entry a0, then its end; with
 * API_STREAM_GONE no answer. Locals: the entry.
 */
LOCAL_FUNCTION lantern_node_publish_answer
    FRAME 16
    sd      a0, 0(sp)
    mv      a2, a1
    ld      t0, NodeApi_flags(a0)
    andi    t1, t0, API_STREAM_GONE         # the connection closed: no answer
    bnez    t1, 2f
    ld      a0, NodeApi_connection(a0)
    li      a1, 0
    li      a3, 0                           # 200 and 202: no body
    li      t1, 400
    bltu    a2, t1, 3f
    li      a3, API_BODY_ERROR
3:  andi    a4, t0, API_R_CLOSE             # API_STREAM_CLOSE is API_R_CLOSE; HTTP/1.0 kept open says so
    bnez    a4, 1f
    andi    t1, t0, API_STREAM_HTTP10
    beqz    t1, 1f
    li      a4, API_R_KEEP
1:  call    lantern_node_api_send
2:  ld      a0, 0(sp)
    call    lantern_node_publish_end
    UNFRAME 16
END_FUNCTION lantern_node_publish_answer

/*
 * After the head (node.md, NODE_PUBLISH_IMPORT): each publishBlockV2 entry whose block's import
 * ended answers, 200 for a block the node imported, 202 for another. s3 an entry, s4 the count.
 */
LOCAL_FUNCTION lantern_node_publish_poll
    ENTER 0
    PART    s3, s4, s1, Node_api
1:  beqz    s4, 9f
    ld      t0, NodeApi_connection(s3)
    beqz    t0, 2f
    ld      t0, NodeApi_op(s3)
    li      t1, API_OP_PUBLISH_BLOCK_V2
    bne     t0, t1, 2f
    ld      t0, NodeApi_member(s3)
    li      t1, NODE_PUBLISH_IMPORT
    bne     t0, t1, 2f
    ld      t0, NodeApi_flags(s3)
    andi    t0, t0, API_STREAM_BUSY         # a work of it in flight
    bnez    t0, 2f
    addi    a0, s3, NodeApi_root
    call    lantern_node_find_block
    li      a2, 202
    li      t0, -1
    beq     a0, t0, 3f
    ld      t0, (NodeApi_cursor + PUBLISH_KIND)(s3)   # an envelope: its block's envelope, imported 200, none or invalid 202
    li      t1, 2
    bne     t0, t1, 4f
    ld      t0, NodeBlock_envelope_status(a1)
    beqz    t0, 3f
    li      t1, NODE_ENVELOPE_INVALID
    beq     t0, t1, 3f
    li      t1, NODE_ENVELOPE_IMPORTED
    bne     t0, t1, 2f
    li      a2, 200
    j       3f
4:  ld      t0, NodeBlock_status(a1)
    li      t1, NODE_BLOCK_INVALID
    beq     t0, t1, 3f
    li      t1, NODE_BLOCK_IMPORTED
    bne     t0, t1, 2f
    li      a2, 200
3:  mv      a0, s3
    mv      a1, a2
    call    lantern_node_publish_answer
2:  addi    s3, s3, NodeApi__mem
    addi    s4, s4, -1
    j       1b
9:  LEAVE 0
END_FUNCTION lantern_node_publish_poll

/* a0 = the count of the publishBlockV2 entries. Uses t0-t3. */
LOCAL_FUNCTION lantern_node_api_publish_count
    UNWIND_END_PROLOGUE
    li      a0, 0
    PART    t0, t1, s1, Node_api
1:  beqz    t1, 9f
    ld      t2, NodeApi_connection(t0)
    beqz    t2, 2f
    ld      t2, NodeApi_op(t0)
    li      t3, API_OP_PUBLISH_BLOCK_V2
    bne     t2, t3, 2f
    addi    a0, a0, 1
2:  addi    t0, t0, NodeApi__mem
    addi    t1, t1, -1
    j       1b
9:  ret
END_FUNCTION lantern_node_api_publish_count

/*
 * (connection a0, route a1, flags a2, view a3, request a4) -> a0: produceBlockV3 or
 * produceBlockV4 (node.md, Block production): a NodeApi entry in NODE_PRODUCE_STATE that owns the
 * state of the view, a copy at the slot, with the request in its cursor, and a PRODUCE_CHECK work
 * of it; 0 once it started, else the status of the error to answer. s3 the entry, s4 its index,
 * s7 the route, s8 the view, s9 the connection, s10 the flags. Locals: L a ByteList view of the
 * body, L+24 the request.
 */
LOCAL_FUNCTION lantern_node_api_produce
    ENTER (NODE_FORK_LOCALS + 32)
    mv      s9, a0
    mv      s7, a1
    mv      s10, a2
    mv      s8, a3
    sd      a4, (L + 24)(sp)
    ld      t0, ApiRoute_op(s7)             # produceBlockV4: its flags
    li      t1, API_OP_PRODUCE_BLOCK_V4
    bne     t0, t1, 4f
    li      t0, API_STREAM_PRODUCE_V4
    or      s10, s10, t0
    LDQ     t0, s7, ApiRoute_include_payload
    beqz    t0, 4f
    li      t0, API_STREAM_PRODUCE_INCLUDED
    or      s10, s10, t0
4:  ld      t0, ApiRoute_response(s7)       # SSZ, else JSON
    li      t1, API_TYPE_SSZ
    bne     t0, t1, 1f
    ori     s10, s10, API_STREAM_SSZ
1:  ld      t0, ApiView_look_copy(s8)       # the state: a copy at the slot; busy with its check
    beqz    t0, 8f
    li      t0, API_STREAM_OWN_STATE | API_STREAM_BUSY
    or      s10, s10, t0
    call    lantern_node_api_new
    mv      s4, a0
    mv      s3, a1
    mv      a0, s3
    li      a1, NodeApi__mem
    ZERO_ALIGNED a0, a1, (NODE_FORK_LOCALS + 88 + 32)
    sd      s9, NodeApi_connection(s3)
    li      t0, API_OP_PRODUCE_BLOCK_V3
    sd      t0, NodeApi_op(s3)
    sd      s10, NodeApi_flags(s3)
    ld      t0, ApiView_look_state(s8)
    sd      t0, NodeApi_state(s3)
    ld      a0, ApiRoute_slot(s7)
    sd      a0, NodeApi_slot(s3)
    ADDQ    a1, s1, Node_config
    NODE_FORK (L + 32)
    sd      a0, NodeApi_fork(s3)
    li      t0, NODE_PRODUCE_STATE
    sd      t0, NodeApi_member(s3)
    addi    a0, s3, NodeApi_cursor          # the request: randao_reveal, graffiti, the skip flag
    addi    a1, s7, ApiRoute_randao_reveal
    li      a2, 96
    call    lantern_copy
    ld      t0, ApiRoute_present(s7)
    srli    t0, t0, API_PARAM_GRAFFITI
    andi    t0, t0, 1
    beqz    t0, 2f
    addi    a0, s3, (NodeApi_cursor + 96)
    addi    a1, s7, ApiRoute_graffiti
    COPY32  a0, a1
2:  ld      t0, ApiRoute_present(s7)
    srli    t0, t0, API_PARAM_SKIP_RANDAO_VERIFICATION
    andi    t0, t0, 1
    sd      t0, (NodeApi_cursor + 128)(s3)
    li      t0, 100                         # builder_boost_factor: 100 without it
    ld      t1, ApiRoute_present(s7)
    srli    t1, t1, API_PARAM_BUILDER_BOOST_FACTOR
    andi    t1, t1, 1
    beqz    t1, 3f
    ld      t0, ApiRoute_builder_boost_factor(s7)
3:  sd      t0, (NodeApi_cursor + PRODUCE_BOOST)(s3)
    li      a3, 0                           # the check's data and arg: none, or produceBlockV4's body, 1 for SSZ
    li      a5, 0
    li      t0, API_STREAM_PRODUCE_V4       # produceBlockV4: boost 0, the head's root, the body's bytes
    and     t0, s10, t0
    beqz    t0, 5f
    sd      zero, (NodeApi_cursor + PRODUCE_BOOST)(s3)
    addi    t0, s3, (NodeApi_cursor + PRODUCE_PARENT)
    ADDQ    t1, s1, Node_head_root
    COPY32  t0, t1
    ld      t0, (L + 24)(sp)
    LDQ     t1, t0, HttpRequest_body
    LDQ     t2, t0, HttpRequest_body + 8
    add     t1, t0, t1
    addi    a0, sp, L
    sub     t1, t1, a0
    sd      t2, 0(a0)
    sd      t1, 8(a0)
    sd      t2, 16(a0)
    call    lantern_node_put
    sd      a0, (NodeApi_cursor + PRODUCE_BODY)(s3)
    mv      a3, a0
    LDQ     t0, s7, ApiRoute_body
    addi    t0, t0, -API_TYPE_SSZ
    seqz    a5, t0
5:  li      a0, NODE_WORK_PRODUCE_CHECK
    ld      a1, NodeApi_state(s3)
    li      a2, 0
    mv      a4, s4
    call    lantern_node_work
    li      a0, 0
    LEAVE (NODE_FORK_LOCALS + 32)
8:  li      a0, 500
    LEAVE (NODE_FORK_LOCALS + 32)
END_FUNCTION lantern_node_api_produce

/*
 * The NODE_EV_WORK_DONE a0 of a work of block production (node.md, Block production): the
 * produceBlockV3 entry at its target goes on, or answers its error. s3 the event, s4 the entry,
 * s7 the result.
 */
LOCAL_FUNCTION lantern_node_produce_done
    ENTER NODE_FORK_LOCALS
    mv      s3, a0
    ld      t0, NodeAction_target(s3)
    PART    s4, t1, s1, Node_api
    bgeu    t0, t1, 9f
    li      t1, NodeApi__mem
    mul     t0, t0, t1
    add     s4, s4, t0
    ld      t0, NodeApi_connection(s4)      # an entry still there
    beqz    t0, 9f
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_PRODUCE_BLOCK_V3
    bne     t0, t1, 9f
    ld      s7, NodeEvent_result(s3)
    ld      t0, NodeApi_flags(s4)           # its work is done
    andi    t0, t0, ~API_STREAM_BUSY
    sd      t0, NodeApi_flags(s4)
    ld      t0, NodeAction_work_kind(s3)
    li      t1, NODE_WORK_PRODUCE_FOLD      # a fold: the pool entry's bytes, when they left the pool meanwhile
    bne     t0, t1, 2f
    ld      t0, NodeApi_flags(s4)
    li      t1, API_STREAM_PRODUCE_OWN
    and     t2, t0, t1
    beqz    t2, 1f
    xor     t0, t0, t1
    sd      t0, NodeApi_flags(s4)
    ld      a1, NodeApi_root(s4)
    sd      zero, NodeApi_root(s4)
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
1:  sd      zero, NodeApi_root(s4)
2:  ld      t0, NodeApi_flags(s4)           # the connection closed meanwhile: the entry ends
    andi    t0, t0, API_STREAM_GONE
    beqz    t0, 3f
    mv      a0, s4
    call    lantern_node_produce_release
    mv      a0, s4
    call    lantern_node_api_end
    LEAVE NODE_FORK_LOCALS
3:  ld      t0, NodeAction_work_kind(s3)
    li      t1, NODE_WORK_PRODUCE_CHECK
    bne     t0, t1, 20f
    ld      a1, (NodeApi_cursor + PRODUCE_BODY)(s4) # produceBlockV4: its body's bytes go
    beqz    a1, 4f
    sd      zero, (NodeApi_cursor + PRODUCE_BODY)(s4)
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
4:  li      a1, 400                         # the check: 400 for the reveal or the body, 500 for another
    li      t1, LANTERN_INVALID_RANDAO_REVEAL
    beq     s7, t1, 8f
    li      t1, LANTERN_INVALID_ENCODING
    beq     s7, t1, 8f
    li      a1, 500
    bnez    s7, 8f
    ld      a0, NodeApi_slot(s4)            # from bellatrix with a head of a payload: the engine's payload first
    ADDQ    a1, s1, Node_config
    NODE_FORK L
    li      t0, FORK_BELLATRIX
    bltu    a0, t0, 10f
    addi    a0, s1, Node_head_root
    call    lantern_node_store_find
    li      t0, -1
    beq     a0, t0, 10f
    ld      t0, BlockNode_block_hash(a1)
    ld      t1, (BlockNode_block_hash + 8)(a1)
    or      t0, t0, t1
    ld      t1, (BlockNode_block_hash + 16)(a1)
    or      t0, t0, t1
    ld      t1, (BlockNode_block_hash + 24)(a1)
    or      t0, t0, t1
    beqz    t0, 10f
    li      t0, NODE_PRODUCE_PAYLOAD
    sd      t0, NodeApi_member(s4)
    addi    a2, a1, BlockNode_block_hash    # with a builder: its getHeader
    mv      a0, s4
    mv      a1, s3
    call    lantern_node_produce_header
    LEAVE NODE_FORK_LOCALS
10: li      t0, NODE_PRODUCE_FOLD
    sd      t0, NodeApi_member(s4)
    sd      zero, NodeApi_filter_slot(s4)
    mv      a0, s4
    call    lantern_node_produce_next
    LEAVE NODE_FORK_LOCALS
20: li      t1, NODE_WORK_PRODUCE_FOLD      # the draft holds the entry, or the rules left it out: the next
    bne     t0, t1, 25f
    mv      a0, s4
    call    lantern_node_produce_next
    LEAVE NODE_FORK_LOCALS
25: li      t1, NODE_WORK_PRODUCE_ETH1      # PRODUCE_ETH1: the snapshot goes; then the header call's wait, at the quiet point
    bne     t0, t1, 30f
    ld      a1, (NodeApi_cursor + PRODUCE_ETH1_SNAP)(s4)
    sd      zero, (NodeApi_cursor + PRODUCE_ETH1_SNAP)(s4)
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
    li      a1, 500
    bnez    s7, 8f
    li      t0, NODE_PRODUCE_BID
    sd      t0, NodeApi_member(s4)
    LEAVE NODE_FORK_LOCALS
30: li      t1, NODE_WORK_PRODUCE_BID       # PRODUCE_BID: the answer goes, a valid bid stays; then the build
    bne     t0, t1, 31f
    ld      a1, (NodeApi_cursor + PRODUCE_BID)(s4)
    sd      zero, (NodeApi_cursor + PRODUCE_BID)(s4)
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
    bnez    s7, 32f
    addi    a0, s3, NodeEvent_chunk
    call    lantern_node_put
    sd      a0, (NodeApi_cursor + PRODUCE_BID)(s4)
32: mv      a0, s4
    call    lantern_node_produce_build
    LEAVE NODE_FORK_LOCALS
31: li      a1, 500                         # PRODUCE_BLOCK: the block's bytes, answered as a block's
    bnez    s7, 8f
    mv      a0, s4
    call    lantern_node_produce_release
    ld      t0, NodeApi_flags(s4)           # produceBlockV4: the cache, and without include_payload its block alone
    li      t1, API_STREAM_PRODUCE_V4
    and     t0, t0, t1
    beqz    t0, 34f
    mv      a0, s4
    mv      a1, s3
    call    lantern_node_produce_cache
    li      a1, 500
    bnez    a0, 8f
34: addi    a0, s3, NodeEvent_chunk
    call    lantern_node_put
    sd      a0, NodeApi_data(s4)
    ld      t0, NodeApi_flags(s4)
    ori     t0, t0, API_STREAM_OWN
    ld      t1, NodeEvent_checkpoint(s3)    # a blinded block
    beqz    t1, 33f
    li      t1, API_STREAM_PRODUCE_BLINDED
    or      t0, t0, t1
33: sd      t0, NodeApi_flags(s4)
    addi    a0, s4, NodeApi_root            # the values: execution_payload_value at root, consensus_block_value at filter_slot
    addi    a1, s3, NodeEvent_root
    COPY32  a0, a1
    ld      t0, NodeEvent_index(s3)
    sd      t0, NodeApi_filter_slot(s4)
    addi    a0, s4, NodeApi_cursor          # the request goes: the cursor is the answer's JsonCursor
    li      a1, (NodeApi_slot - NodeApi_cursor)
    ZERO_ALIGNED a0, a1, (NODE_FORK_LOCALS + 88)
    mv      a0, s4
    call    lantern_node_produce_answer
    LEAVE NODE_FORK_LOCALS
8:  mv      a0, s4
    call    lantern_node_produce_fail
9:  LEAVE NODE_FORK_LOCALS
END_FUNCTION lantern_node_produce_done

/* The answer of the produceBlockV3 entry a0, whose block's bytes are its data: its first chunk. Uses t0-t2, a7. */
LOCAL_FUNCTION lantern_node_produce_answer
    FRAME 0
    mv      a1, a0
    PART    t0, t1, s1, Node_api
    sub     a0, a1, t0
    li      t2, NodeApi__mem
    divu    a0, a0, t2
    call    lantern_node_api_chunk_work
    UNFRAME 0
END_FUNCTION lantern_node_produce_answer

/*
 * The next work of the produceBlockV3 entry a0 in NODE_PRODUCE_FOLD: a PRODUCE_FOLD of the
 * next kept pool entry of the kind at cursor + 144 from index filter_slot, the kinds in the order
 * of api_produce_kinds; after the last, NODE_PRODUCE_BUILD and its PRODUCE_BLOCK. s3 the entry,
 * s4 its index, s7 a pool entry, s8 the pool index, s9 the kind's index, s10 its topic.
 */
LOCAL_FUNCTION lantern_node_produce_next
    ENTER 0
    mv      s3, a0
    PART    t0, t1, s1, Node_api
    sub     s4, s3, t0
    li      t2, NodeApi__mem
    divu    s4, s4, t2
    ld      t0, NodeApi_flags(s3)           # busy with its next work
    ori     t0, t0, API_STREAM_BUSY
    sd      t0, NodeApi_flags(s3)
    ld      t0, NodeApi_data(s3)            # the draft, before the first fold: a zeroed buffer
    bnez    t0, 11f
    li      a0, NODE_ACT_BYTES_NEW
    li      a1, NODE_ACT_BYTES_NEW_SIZE
    call    lantern_node_act
    mv      s7, a0
    call    lantern_node_new_id
    sd      a0, 16(s7)
    sd      a0, NodeApi_data(s3)
    li      t0, ProduceDraft__size + 24
    sd      t0, 24(s7)
11: ld      s8, NodeApi_filter_slot(s3)
    ld      s9, (NodeApi_cursor + 144)(s3)  # the kind: its index in api_produce_kinds
1:  li      t0, API_PRODUCE_KINDS
    bgeu    s9, t0, 5f
    ADDRESS t0, api_produce_kinds
    add     t0, t0, s9
    lbu     s10, 0(t0)
2:  PART    t0, t1, s1, Node_pool
    bgeu    s8, t1, 3f
    li      t2, NodePool__mem
    mul     s7, s8, t2
    add     s7, t0, s7
    addi    s8, s8, 1
    ld      t0, NodePool_topic(s7)
    bne     t0, s10, 2b
    ld      t0, NodePool_state(s7)
    li      t1, NODE_POOL_KEPT
    bne     t0, t1, 2b
    sd      s8, NodeApi_filter_slot(s3)
    sd      s9, (NodeApi_cursor + 144)(s3)
    ld      t0, NodePool_data_id(s7)
    sd      t0, NodeApi_root(s3)
    ld      a5, NodePool_topic(s7)          # arg: the topic, the fork << 8, the member << 16
    ld      t0, NodePool_fork(s7)
    slli    t0, t0, 8
    or      a5, a5, t0
    ld      t0, NodePool_member(s7)
    slli    t0, t0, 16
    or      a5, a5, t0
    li      a0, NODE_WORK_PRODUCE_FOLD
    ld      a1, NodeApi_state(s3)
    ld      a2, NodePool_data_id(s7)
    ld      a3, NodeApi_data(s3)
    mv      a4, s4
    call    lantern_node_work
    LEAVE 0
3:  addi    s9, s9, 1                       # the next kind, from the pool's first entry
    li      s8, 0
    j       1b
5:  li      t0, NODE_PRODUCE_ETH1           # after the last fold: the eth1 vote and deposits from the follower's snapshot
    sd      t0, NodeApi_member(s3)
    call    lantern_node_eth1_snapshot
    sd      a0, (NodeApi_cursor + PRODUCE_ETH1_SNAP)(s3)
    mv      a2, a0
    li      a0, NODE_WORK_PRODUCE_ETH1
    ld      a1, NodeApi_state(s3)
    ld      a3, NodeApi_data(s3)
    mv      a4, s4
    li      a5, 0
    call    lantern_node_work
    LEAVE 0
END_FUNCTION lantern_node_produce_next

/*
 * The produceBlockV3 entry a0 in NODE_PRODUCE_BID with no call in flight goes on (node.md,
 * Block production): with the builder's answer at PRODUCE_BID a PRODUCE_BID work of it, else the
 * build. s3 the entry, s4 its index.
 */
LOCAL_FUNCTION lantern_node_produce_bid_go
    ENTER 0
    mv      s3, a0
    PART    t0, t1, s1, Node_api
    sub     s4, s3, t0
    li      t1, NodeApi__mem
    divu    s4, s4, t1
    ld      a3, (NodeApi_cursor + PRODUCE_BID)(s3)
    beqz    a3, 5f
    ld      t0, NodeApi_flags(s3)
    ori     t0, t0, API_STREAM_BUSY
    sd      t0, NodeApi_flags(s3)
    li      a0, NODE_WORK_PRODUCE_BID
    ld      a1, NodeApi_state(s3)
    li      a2, 0
    mv      a4, s4
    li      a5, 0
    call    lantern_node_work
    LEAVE 0
5:  mv      a0, s3
    call    lantern_node_produce_build
    LEAVE 0
END_FUNCTION lantern_node_produce_bid_go

/*
 * The build of the produceBlockV3 entry a0 (node.md, Block production): NODE_PRODUCE_BUILD and
 * its PRODUCE_BLOCK of the copy, the engine's result, the draft and the bid at PRODUCE_BID as
 * state_c. s3 the entry, s4 its index.
 */
LOCAL_FUNCTION lantern_node_produce_build
    ENTER 0
    mv      s3, a0
    PART    t0, t1, s1, Node_api
    sub     s4, s3, t0
    li      t1, NodeApi__mem
    divu    s4, s4, t1
    ld      t0, NodeApi_flags(s3)
    ori     t0, t0, API_STREAM_BUSY
    sd      t0, NodeApi_flags(s3)
    li      t0, NODE_PRODUCE_BUILD
    sd      t0, NodeApi_member(s3)
    li      a0, NODE_WORK_PRODUCE_BLOCK
    ld      a1, NodeApi_state(s3)
    ld      a2, NodeApi_filter_index(s3)
    ld      a3, NodeApi_data(s3)
    mv      a4, s4
    li      a5, 0
    call    lantern_node_work
    mv      s7, a0
    ld      t2, (NodeApi_cursor + PRODUCE_BID)(s3)
    ld      t0, NodeApi_flags(s3)           # produceBlockV4: the envelope of its parent block, or 0
    li      t1, API_STREAM_PRODUCE_V4
    and     t0, t0, t1
    beqz    t0, 1f
    addi    a0, s3, (NodeApi_cursor + PRODUCE_PARENT)
    call    lantern_node_find_block
    li      t2, 0
    li      t0, -1
    beq     a0, t0, 1f
    ld      t2, NodeBlock_envelope_id(a1)
1:  sd      t2, NodeAction_state_c(s7)
    LEAVE 0
END_FUNCTION lantern_node_produce_build

/*
 * The produceBlockV4 entry a0 and the event a1 of its build (node.md, Block production of
 * gloas): the BlockContents bytes at NodeEvent_chunk become the cache (produced_id, its slot, its
 * envelope's beacon_block_root and its blob count), the cache before goes; without API_STREAM_PRODUCE_INCLUDED
 * the chunk's ByteList then holds its block alone. a0 = 0, or 1 for bytes that are no
 * BlockContents. s3 the entry, s4 the chunk, s7 the bytes, s8 their count.
 */
LOCAL_FUNCTION lantern_node_produce_cache
    ENTER 0
    mv      s3, a0
    addi    s4, a1, NodeEvent_chunk
    ld      t0, 8(s4)
    ld      s8, 16(s4)
    add     s7, s4, t0
    li      t0, 16
    bltu    s8, t0, 8f
    lwu     t0, 0(s7)                       # the block [o0, o1), the envelope from o1: its beacon_block_root at 16
    lwu     t1, 4(s7)
    bltu    t1, t0, 8f
    addi    t2, t1, 48
    bltu    s8, t2, 8f
    lwu     t2, 12(s7)                      # the blobs from o3
    bltu    s8, t2, 8f
    LDQ     a1, s1, Node_produced_id        # the cache before goes
    beqz    a1, 1f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
1:  mv      a0, s4
    call    lantern_node_put
    STQ     a0, s1, Node_produced_id
    ld      t0, NodeApi_slot(s3)
    STQ     t0, s1, Node_produced_slot
    lwu     t1, 4(s7)
    add     t1, s7, t1
    addi    t1, t1, 16
    ADDQ    t0, s1, Node_produced_root
    COPY32  t0, t1
    lwu     t0, 12(s7)                      # produced_blobs: the bytes of the blobs over a Blob's
    sub     t0, s8, t0
    li      t1, PUB_BLOB_BYTES
    divu    t0, t0, t1
    STQ     t0, s1, Node_produced_blobs
    ld      t0, NodeApi_flags(s3)           # without include_payload: the block alone
    li      t1, API_STREAM_PRODUCE_INCLUDED
    and     t0, t0, t1
    bnez    t0, 9f
    lwu     t0, 0(s7)
    lwu     t1, 4(s7)
    ld      t2, 8(s4)
    add     t2, t2, t0
    sub     t3, t1, t0
    sd      t2, 8(s4)
    sd      t3, 16(s4)
9:  li      a0, 0
    LEAVE 0
8:  li      a0, 1
    LEAVE 0
END_FUNCTION lantern_node_produce_cache

/*
 * At a quiet point (node.md, Block production, NODE_PRODUCE_BID): each produceBlockV3 entry
 * waiting for its bid, with no work in flight: a header call in flight past
 * BUILDER_PROPOSAL_DELAY_TOLERANCE_MS answers no entry; with no call in flight, the entry goes on
 * while the actions have room for two works. s1 the node, s6 the actions; s3 an entry, s4 the
 * entries left.
 */
LOCAL_FUNCTION lantern_node_produce_due
    ENTER 0
    PART    s3, s4, s1, Node_api
1:  beqz    s4, 9f
    ld      t0, NodeApi_connection(s3)
    beqz    t0, 2f
    ld      t0, NodeApi_op(s3)
    li      t1, API_OP_PRODUCE_BLOCK_V3
    bne     t0, t1, 2f
    ld      t0, NodeApi_member(s3)
    li      t1, NODE_PRODUCE_BID
    bne     t0, t1, 2f
    ld      t0, NodeApi_flags(s3)           # API_STREAM_BUSY: its bid's check
    andi    t0, t0, API_STREAM_BUSY
    bnez    t0, 2f
    ld      t0, (NodeApi_cursor + PRODUCE_CALL)(s3)
    beqz    t0, 3f
    addi    t0, t0, -1                      # the call in flight: late at its time + the tolerance
    li      t1, NODE_BUILDER_CALL_SIZE
    mul     t0, t0, t1
    ADDQ    t1, s1, Node_builder_calls
    add     t1, t1, t0
    ld      t2, 16(t1)
    li      t3, BUILDER_PROPOSAL_DELAY_TOLERANCE_MS
    add     t2, t2, t3
    ld      t3, Node_time_ms(s1)
    bltu    t3, t2, 2f
    li      t2, -1
    sd      t2, 8(t1)
    sd      zero, (NodeApi_cursor + PRODUCE_CALL)(s3)
3:  li      a0, (2 * NODE_ACT_WORK_SIZE)
    call    lantern_node_room
    beqz    a0, 9f
    mv      a0, s3
    call    lantern_node_produce_bid_go
2:  addi    s3, s3, NodeApi__mem
    addi    s4, s4, -1
    j       1b
9:  LEAVE 0
END_FUNCTION lantern_node_produce_due

/* The draft and the engine's result of the produceBlockV3 entry a0 go. Locals: F the entry. */
LOCAL_FUNCTION lantern_node_produce_release
    FRAME 16
    sd      a0, 0(sp)
    ld      a1, NodeApi_data(a0)            # each field cleared first: lantern_node_ids leaves an entry's own bytes to it
    sd      zero, NodeApi_data(a0)
    beqz    a1, 1f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
1:  ld      a0, 0(sp)
    ld      a1, NodeApi_filter_index(a0)
    sd      zero, NodeApi_filter_index(a0)
    beqz    a1, 2f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
2:  ld      a0, 0(sp)                       # the eth1 snapshot of a work in flight
    ld      a1, (NodeApi_cursor + PRODUCE_ETH1_SNAP)(a0)
    sd      zero, (NodeApi_cursor + PRODUCE_ETH1_SNAP)(a0)
    beqz    a1, 21f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
21: ld      a0, 0(sp)                       # the builder's answer or bid
    ld      a1, (NodeApi_cursor + PRODUCE_BID)(a0)
    sd      zero, (NodeApi_cursor + PRODUCE_BID)(a0)
    beqz    a1, 22f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
22: ld      a0, 0(sp)                       # produceBlockV4: its body while the check is in flight
    ld      a1, (NodeApi_cursor + PRODUCE_BODY)(a0)
    sd      zero, (NodeApi_cursor + PRODUCE_BODY)(a0)
    beqz    a1, 3f
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
3:  ld      a0, 0(sp)                       # its header call in flight answers no entry
    ld      t0, (NodeApi_cursor + PRODUCE_CALL)(a0)
    sd      zero, (NodeApi_cursor + PRODUCE_CALL)(a0)
    beqz    t0, 4f
    addi    t0, t0, -1
    li      t1, NODE_BUILDER_CALL_SIZE
    mul     t0, t0, t1
    ADDQ    t1, s1, Node_builder_calls
    add     t1, t1, t0
    li      t2, -1
    sd      t2, 8(t1)
4:  UNFRAME 16
END_FUNCTION lantern_node_produce_release

/*
 * The error a1 to the produceBlockV3 entry a0, then its end: its draft and engine result go,
 * and its state with API_STREAM_OWN_STATE. Locals: F the entry.
 */
LOCAL_FUNCTION lantern_node_produce_fail
    FRAME 16
    sd      a0, 0(sp)
    mv      a2, a1
    ld      t0, NodeApi_flags(a0)
    andi    t1, t0, API_STREAM_GONE         # the connection closed: no answer
    bnez    t1, 2f
    ld      a0, NodeApi_connection(a0)
    li      a1, 0
    li      a3, API_BODY_ERROR
    andi    a4, t0, API_R_CLOSE             # API_STREAM_CLOSE is API_R_CLOSE; HTTP/1.0 kept open says so
    bnez    a4, 1f
    andi    t1, t0, API_STREAM_HTTP10
    beqz    t1, 1f
    li      a4, API_R_KEEP
1:  call    lantern_node_api_send
2:  ld      a0, 0(sp)
    call    lantern_node_produce_release
    ld      a0, 0(sp)
    call    lantern_node_api_end
    UNFRAME 16
END_FUNCTION lantern_node_produce_fail

/* a0 = the index of a free NodeApi entry (the first free, else the next; the step checked one is free), a1 = the entry. Uses t0-t2, a7. */
LOCAL_FUNCTION lantern_node_api_new
    UNWIND_END_PROLOGUE
    PART    a1, t1, s1, Node_api
    li      t0, 0
1:  bgeu    t0, t1, 2f
    ld      t2, NodeApi_connection(a1)
    beqz    t2, 3f
    addi    a1, a1, NodeApi__mem
    addi    t0, t0, 1
    j       1b
2:  addi    t1, t1, 1
    STQ     t1, s1, Node_api + 8
3:  mv      a0, t0
    ret
END_FUNCTION lantern_node_api_new

/*
 * The end of the stream of the NodeApi entry a0: the entry is free, the api part's count drops
 * past the free entries at its end; with API_STREAM_OWN, a BYTES_FREE of its data, which lantern_node_ids
 * gives to another entry that sends the same bytes. Uses t0-t3, a0-a2, a7.
 */
LOCAL_FUNCTION lantern_node_api_end
    FRAME 16
    sd      zero, NodeApi_connection(a0)
    sd      a0, 0(sp)
    PART    t0, t1, s1, Node_api
    li      t3, NodeApi__mem
1:  beqz    t1, 2f
    addi    t2, t1, -1
    mul     t2, t2, t3
    add     t2, t0, t2
    ld      t2, NodeApi_connection(t2)
    bnez    t2, 2f
    addi    t1, t1, -1
    j       1b
2:  STQ     t1, s1, Node_api + 8
    ld      a0, 0(sp)
    ld      t0, NodeApi_flags(a0)
    andi    t0, t0, API_STREAM_OWN
    beqz    t0, 8f
    ld      a1, NodeApi_data(a0)
    li      a0, NODE_ACT_BYTES_FREE
    li      a2, 0
    call    lantern_node_ids
8:  ld      a0, 0(sp)
    ld      t0, NodeApi_flags(a0)
    srli    t0, t0, 12                      # API_STREAM_OWN_STATE
    andi    t0, t0, 1
    beqz    t0, 9f
    ld      a1, NodeApi_state(a0)
    li      a0, NODE_ACT_STATE_FREE
    li      a2, 0
    call    lantern_node_ids
9:  UNFRAME 16
END_FUNCTION lantern_node_api_end

/* A NODE_WORK_API_CHUNK of the NodeApi entry a1 at index a0, which takes API_STREAM_BUSY. */
LOCAL_FUNCTION lantern_node_api_chunk_work
    UNWIND_END_PROLOGUE
    ld      t0, NodeApi_flags(a1)
    ori     t0, t0, API_STREAM_BUSY
    sd      t0, NodeApi_flags(a1)
    mv      a5, a0
    ld      a3, NodeApi_data(a1)
    ld      a4, NodeApi_connection(a1)
    ld      a1, NodeApi_state(a1)           # a validator stream's state
    li      a0, NODE_WORK_API_CHUNK
    li      a2, 0
    j       lantern_node_work
END_FUNCTION lantern_node_api_chunk_work

/* NODE_EV_API_SENT of the connection a0: the next chunk of its stream, unless one is queued. */
LOCAL_FUNCTION lantern_node_api_sent
    FRAME 0
    call    lantern_node_api_find
    li      t0, -1
    beq     a0, t0, 9f
    ld      t0, NodeApi_op(a1)              # an event stream: its sent is 0
    li      t1, API_OP_EVENTSTREAM
    bne     t0, t1, 1f
    sd      zero, NodeApi_sent(a1)
    j       9f
1:  ld      t0, NodeApi_flags(a1)
    andi    t0, t0, API_STREAM_BUSY
    bnez    t0, 9f
    call    lantern_node_api_chunk_work
9:  UNFRAME 0
END_FUNCTION lantern_node_api_sent

# ---------------------------------------------------------------- Events (beacon-api.md, eventstream)

/*
 * (out a0, answer flags a1) -> a0: the head of an eventstream answer into the ByteList out, its
 * count set; LANTERN_OK, or LANTERN_BUFFER_TOO_SMALL. The writer's registers; s5 out. Locals: L the flags.
 */
LOCAL_FUNCTION lantern_api_sse_head
    ENTER 16
    mv      s5, a0
    sd      a1, L(sp)
    li      s7, 1
    li      s9, 0
    addi    s6, s5, 24
    ld      t0, 0(s5)
    add     s8, s5, t0
    API_LIT api_ev_head
    ld      t0, L(sp)
    andi    t0, t0, API_ANSWER_HTTP10
    bnez    t0, 1f
    API_LIT api_ev_chunked
    ld      t0, L(sp)
    andi    t0, t0, API_ANSWER_CLOSE
    beqz    t0, 2f
1:  API_LIT api_ev_close
2:  API_LIT api_crlf
    bnez    s9, 9f
    addi    t0, s5, 24
    sub     t0, s6, t0
    li      t1, 24
    sd      t1, 8(s5)
    sd      t0, 16(s5)
    li      a0, LANTERN_OK
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
END_FUNCTION lantern_api_sse_head

/*
 * (view a0, out a1, topic a2) -> a0: the text of the event of the topic, from the view's event
 * fields, into the ByteList out, its count set; LANTERN_OK, or LANTERN_BUFFER_TOO_SMALL. The
 * writer's registers; s5 out, s10 the topic.
 */
LOCAL_FUNCTION lantern_api_event_text
    ENTER 0
    mv      s4, a0
    mv      s5, a1
    mv      s10, a2
    li      s7, 1
    li      s9, 0
    addi    s6, s5, 24
    ld      t0, 0(s5)
    add     s8, s5, t0
    API_LIT api_ev_event
    li      t0, API_TOPIC_HEAD
    bne     s10, t0, 13f
    API_LIT api_ev_t_head
    j       3f
13: li      t0, API_TOPIC_HEAD_V2
    bne     s10, t0, 1f
    # head_v2: {"version":…,"data":{"slot":…,"block":…,"state":…,"payload_status":"full" or "empty","epoch_transition":…,"current_epoch_dependent_root":…,"next_epoch_dependent_root":…,"execution_optimistic":…}}
    API_LIT api_ev_t_head_v2
    API_LIT api_ev_data
    API_LIT api_pa_version
    ld      a0, ApiView_fork(s4)
    call    lantern_api_fork_name
    API_LIT api_ev_v2_slot
    ld      a0, ApiView_event_slot(s4)
    call    lantern_api_qdec
    API_LIT api_ev_block
    addi    a0, s4, ApiView_event_block
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_ev_state
    addi    a0, s4, ApiView_event_state
    li      a1, 32
    call    lantern_api_qhex
    ld      t0, ApiView_event_flags(s4)
    andi    t0, t0, API_EVENT_FULL
    beqz    t0, 14f
    API_LIT api_ev_full
    j       15f
14: API_LIT api_ev_empty
15: API_LIT api_ev_transition
    ld      a0, ApiView_event_flags(s4)
    andi    a0, a0, 1
    call    lantern_api_bool
    API_LIT api_ev_current_epoch
    addi    a0, s4, ApiView_event_previous
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_ev_next_epoch
    addi    a0, s4, ApiView_event_current
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_u_optimistic
    ld      a0, ApiView_event_flags(s4)
    srli    a0, a0, 1
    andi    a0, a0, 1
    call    lantern_api_bool
    API_LIT api_end1
    j       61f
1:  li      t0, API_TOPIC_BLOCK
    bne     s10, t0, 11f
    API_LIT api_ev_t_block
    j       3f
11: li      t0, API_TOPIC_BLOCK_GOSSIP
    bne     s10, t0, 12f
    API_LIT api_ev_t_block_gossip
    j       3f
12: li      t0, API_TOPIC_CHAIN_REORG
    bne     s10, t0, 2f
    API_LIT api_ev_t_reorg
    j       3f
2:  API_LIT api_ev_t_finalized
3:  API_LIT api_ev_data
    li      t0, API_TOPIC_FINALIZED_CHECKPOINT
    beq     s10, t0, 5f
    li      t0, API_TOPIC_CHAIN_REORG
    beq     s10, t0, 7f
    # block, block_gossip and head: {"slot":…,"block":…
    API_LIT api_ev_slot
    ld      a0, ApiView_event_slot(s4)
    call    lantern_api_qdec
    API_LIT api_ev_block
    addi    a0, s4, ApiView_event_block
    li      a1, 32
    call    lantern_api_qhex
    li      t0, API_TOPIC_BLOCK_GOSSIP
    beq     s10, t0, 61f
    li      t0, API_TOPIC_HEAD
    bne     s10, t0, 6f
    # head: state, epoch_transition and the dependent roots
    API_LIT api_ev_state
    addi    a0, s4, ApiView_event_state
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_ev_transition
    ld      a0, ApiView_event_flags(s4)
    andi    a0, a0, 1
    call    lantern_api_bool
    API_LIT api_ev_previous
    addi    a0, s4, ApiView_event_previous
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_ev_current
    addi    a0, s4, ApiView_event_current
    li      a1, 32
    call    lantern_api_qhex
    j       6f
    # finalized_checkpoint: {"block":…,"state":…,"epoch":…
5:  API_LIT api_ev_block1
    addi    a0, s4, ApiView_event_block
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_ev_state
    addi    a0, s4, ApiView_event_state
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_k_epoch
    ld      a0, ApiView_event_epoch(s4)
    call    lantern_api_qdec
    j       6f
    # chain_reorg: {"slot":…,"depth":…,"old_head_block":…,"new_head_block":…,"old_head_state":…,"new_head_state":…,"epoch":…
7:  API_LIT api_ev_slot
    ld      a0, ApiView_event_slot(s4)
    call    lantern_api_qdec
    API_LIT api_cr_depth
    ld      a0, ApiView_event_epoch(s4)
    call    lantern_api_qdec
    API_LIT api_cr_old_block
    addi    a0, s4, ApiView_event_old_block
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_cr_new_block
    addi    a0, s4, ApiView_event_block
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_cr_old_state
    addi    a0, s4, ApiView_event_old_state
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_cr_new_state
    addi    a0, s4, ApiView_event_state
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_k_epoch
    ld      a0, ApiView_event_slot(s4)
    li      t0, SLOTS_PER_EPOCH
    divu    a0, a0, t0
    call    lantern_api_qdec
6:  API_LIT api_u_optimistic
    ld      a0, ApiView_event_flags(s4)
    srli    a0, a0, 1
    andi    a0, a0, 1
    call    lantern_api_bool
    ld      t0, ApiView_event_flags(s4)
    andi    t0, t0, API_EVENT_BID
    beqz    t0, 61f                         # API_EVENT_BID: a gloas block's builder_index and block_hash
    API_LIT api_ev_builder_index
    ld      a0, ApiView_event_current(s4)
    call    lantern_api_qdec
    API_LIT api_ev_block_hash
    addi    a0, s4, ApiView_event_previous
    li      a1, 32
    call    lantern_api_qhex
61: API_LIT api_ev_end
    bnez    s9, 9f
    addi    t0, s5, 24
    sub     t0, s6, t0
    li      t1, 24
    sd      t1, 8(s5)
    sd      t0, 16(s5)
    li      a0, LANTERN_OK
    LEAVE 0
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 0
END_FUNCTION lantern_api_event_text

/*
 * (out a0, topic a1, kind a2, ssz a3, cursor a4; the fork in t6) -> a0: the text of the event of an
 * operation topic (beacon-api.md, eventstream): event: <topic> LF data: <lantern_node_json of the
 * kind and the ssz> LF LF, into the ByteList out, its count set; LANTERN_OK, LANTERN_BUFFER_TOO_SMALL,
 * or LANTERN_INVALID_ENCODING. The writer's registers; s5 out, s10 the topic, s1 the kind, s2 the
 * ssz, s3 the cursor, s4 the fork.
 */
LOCAL_FUNCTION lantern_api_op_event_text
    ENTER 0
    mv      s5, a0
    mv      s10, a1
    mv      s1, a2
    mv      s2, a3
    mv      s3, a4
    mv      s4, t6
    li      s7, 1
    li      s9, 0
    addi    s6, s5, 24
    ld      t0, 0(s5)
    add     s8, s5, t0
    API_LIT api_ev_event
    li      t0, API_TOPIC_ATTESTATION
    bne     s10, t0, 1f
    API_LIT api_ev_t_attestation
    j       7f
1:  li      t0, API_TOPIC_SINGLE_ATTESTATION
    bne     s10, t0, 2f
    API_LIT api_ev_t_single
    j       7f
2:  li      t0, API_TOPIC_VOLUNTARY_EXIT
    bne     s10, t0, 3f
    API_LIT api_ev_t_exit
    j       7f
3:  li      t0, API_TOPIC_BLS_TO_EXECUTION_CHANGE
    bne     s10, t0, 4f
    API_LIT api_ev_t_bls
    j       7f
4:  li      t0, API_TOPIC_PROPOSER_SLASHING
    bne     s10, t0, 5f
    API_LIT api_ev_t_proposer
    j       7f
5:  li      t0, API_TOPIC_ATTESTER_SLASHING
    bne     s10, t0, 51f
    API_LIT api_ev_t_attester
    j       7f
51: li      t0, API_TOPIC_PAYLOAD_ATTESTATION_MESSAGE
    bne     s10, t0, 52f
    API_LIT api_ev_t_ptc_message
    j       7f
52: li      t0, API_TOPIC_EXECUTION_PAYLOAD_BID
    bne     s10, t0, 53f
    API_LIT api_ev_t_bid
    j       7f
53: li      t0, API_TOPIC_PROPOSER_PREFERENCES
    bne     s10, t0, 6f
    API_LIT api_ev_t_prefs
    j       7f
6:  API_LIT api_ev_t_contribution
7:  API_LIT api_ev_data
    li      t0, API_TOPIC_PAYLOAD_ATTESTATION_MESSAGE   # the gloas topics: {"version":"<fork>","data":
    beq     s10, t0, 70f
    li      t0, API_TOPIC_EXECUTION_PAYLOAD_BID
    beq     s10, t0, 70f
    li      t0, API_TOPIC_PROPOSER_PREFERENCES
    bne     s10, t0, 71f
70: API_LIT api_pa_version
    mv      a0, s4
    call    lantern_api_fork_name
    API_LIT api_g_data
71: bnez    s9, 9f
    addi    t0, s5, 24                      # the JSON after the bytes so far
    sub     t0, s6, t0
    li      t1, 24
    sd      t1, 8(s5)
    sd      t0, 16(s5)
    mv      a0, s3
    li      a1, JSON_CURSOR_SIZE
    ZERO_SPAN a0, a1, (88)
    mv      t6, s4
    mv      a0, s1
    mv      a1, s2
    mv      a2, s3
    mv      a3, s5
    FORK_CALL node_json
    li      t0, LANTERN_JSON_MORE           # the text passes the event's room
    beq     a0, t0, 9f
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 9f
    bnez    a0, 8f
    ld      t0, 16(s5)
    addi    s6, s5, 24
    add     s6, s6, t0
    li      t0, API_TOPIC_PAYLOAD_ATTESTATION_MESSAGE
    beq     s10, t0, 72f
    li      t0, API_TOPIC_EXECUTION_PAYLOAD_BID
    beq     s10, t0, 72f
    li      t0, API_TOPIC_PROPOSER_PREFERENCES
    bne     s10, t0, 73f
72: API_LIT api_end1
73: API_LIT api_ev_lf2
    bnez    s9, 9f
    addi    t0, s5, 24
    sub     t0, s6, t0
    li      t1, 24
    sd      t1, 8(s5)
    sd      t0, 16(s5)
    li      a0, LANTERN_OK
    LEAVE 0
8:  li      a0, LANTERN_INVALID_ENCODING
    LEAVE 0
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 0
END_FUNCTION lantern_api_op_event_text

/*
 * (out a0, topic a1, ssz a2, flags a3) -> a0: the text of the event of execution_payload_available,
 * execution_payload or execution_payload_gossip (beacon-api.md, eventstream) from the bytes of a
 * SignedExecutionPayloadEnvelope: event: <topic> LF data: {"slot":…,…} LF LF, into the ByteList out,
 * its count set; LANTERN_OK, LANTERN_BUFFER_TOO_SMALL, or LANTERN_INVALID_ENCODING. The writer's
 * registers; s1 the bytes, s2 the flags, s5 out, s10 the topic. Locals: L an integer at an aligned
 * place (SSZ bytes have no alignment).
 */
LOCAL_FUNCTION lantern_api_envelope_event_text
    ENTER 16
    mv      s5, a0
    mv      s10, a1
    mv      s2, a3
    ld      t0, 16(a2)                      # the fixed part, to its payload's slot_number
    li      t1, NODE_ENVELOPE_SLOT_END
    bltu    t0, t1, 8f
    ld      t0, 8(a2)
    add     s1, a2, t0
    li      s7, 1
    li      s9, 0
    addi    s6, s5, 24
    ld      t0, 0(s5)
    add     s8, s5, t0
    API_LIT api_ev_event
    li      t0, API_TOPIC_EXECUTION_PAYLOAD_AVAILABLE
    bne     s10, t0, 1f
    API_LIT api_ev_t_available
    j       3f
1:  li      t0, API_TOPIC_EXECUTION_PAYLOAD
    bne     s10, t0, 2f
    API_LIT api_ev_t_envelope
    j       3f
2:  API_LIT api_ev_t_envelope_gossip
3:  API_LIT api_ev_data
    API_LIT api_ev_slot
    addi    a0, sp, L                       # the payload's slot_number
    li      t0, NODE_ENVELOPE_SLOT_END - 8
    add     a1, s1, t0
    li      a2, 8
    call    lantern_copy
    ld      a0, L(sp)
    call    lantern_api_qdec
    li      t0, API_TOPIC_EXECUTION_PAYLOAD_AVAILABLE
    beq     s10, t0, 4f
    API_LIT api_ev_builder_index
    addi    a0, sp, L
    addi    a1, s1, NODE_ENVELOPE_BUILDER
    li      a2, 8
    call    lantern_copy
    ld      a0, L(sp)
    call    lantern_api_qdec
    API_LIT api_ev_block_hash
    li      t0, NODE_ENVELOPE_BLOCK_HASH
    add     a0, s1, t0
    li      a1, 32
    call    lantern_api_qhex
4:  API_LIT api_ev_block_root
    addi    a0, s1, NODE_ENVELOPE_ROOT
    li      a1, 32
    call    lantern_api_qhex
    li      t0, API_TOPIC_EXECUTION_PAYLOAD
    bne     s10, t0, 5f
    API_LIT api_u_optimistic
    srli    a0, s2, 1                       # execution_optimistic: bit 1 of the flags
    andi    a0, a0, 1
    call    lantern_api_bool
5:  API_LIT api_ev_end
    bnez    s9, 9f
    addi    t0, s5, 24
    sub     t0, s6, t0
    li      t1, 24
    sd      t1, 8(s5)
    sd      t0, 16(s5)
    li      a0, LANTERN_OK
    LEAVE 16
8:  li      a0, LANTERN_INVALID_ENCODING
    LEAVE 16
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
END_FUNCTION lantern_api_envelope_event_text

/*
 * (out a0, state a1, attributes a2, proposer a3, head root a4, ForkchoiceState a5; the fork in
 * t6) -> a0: the text of the payload_attributes event (beacon-api.md, eventstream) of a
 * preparation: event: payload_attributes LF data: {"version":…,"data":{…}} LF LF, into the
 * ByteList out, its count set; LANTERN_OK or LANTERN_BUFFER_TOO_SMALL. The writer's registers; s5
 * out, s1 the attributes, s2 the state, s3 the proposer, s4 the head root, s10 the fork. Locals:
 * L the parent's block number and hash (40; gloas: L the ForkchoiceState), L+40 a withdrawal's
 * index, L+48 its 44 bytes at an aligned place.
 */
LOCAL_FUNCTION lantern_api_payload_event_text
    ENTER 96
    mv      s5, a0
    mv      s2, a1
    mv      s1, a2
    mv      s3, a3
    mv      s4, a4
    mv      s10, t6
    sd      a5, L(sp)
    li      t0, FORK_GLOAS                  # gloas: the hashes of the ForkchoiceState
    bgeu    s10, t0, 20f
    mv      a0, s2                          # the parent's block number and hash
    addi    a1, sp, L
    FORK_CALL node_payload_parent
    bnez    a0, 9f
20: li      s7, 1
    li      s9, 0
    addi    s6, s5, 24
    ld      t0, 0(s5)
    add     s8, s5, t0
    API_LIT api_ev_event
    API_LIT api_ev_t_payload
    API_LIT api_ev_data
    API_LIT api_pa_version
    mv      a0, s10
    call    lantern_api_fork_name
    API_LIT api_pa_proposer
    mv      a0, s3
    call    lantern_api_qdec
    API_LIT api_pa_slot
    ld      a0, NODE_STATE_SLOT(s2)
    call    lantern_api_qdec
    li      t0, FORK_GLOAS                  # parent_block_number: before gloas
    bgeu    s10, t0, 21f
    API_LIT api_pa_number
    ld      a0, L(sp)
    call    lantern_api_qdec
21: API_LIT api_pa_root
    mv      a0, s4
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_pa_hash
    addi    a0, sp, L + 8
    li      t0, FORK_GLOAS
    bltu    s10, t0, 22f
    ld      a0, L(sp)                       # gloas: the head, safe and finalized hashes of the ForkchoiceState
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_pa_safe
    ld      a0, L(sp)
    addi    a0, a0, 32
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_pa_finalized
    ld      a0, L(sp)
    addi    a0, a0, 64
22: li      a1, 32
    call    lantern_api_qhex
    # the PayloadAttributes (engine-api.md)
    API_LIT api_pa_time
    ld      a0, 0(s1)
    call    lantern_api_qdec
    API_LIT api_pa_randao
    addi    a0, s1, 8
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_pa_fee
    addi    a0, s1, 40
    li      a1, 20
    call    lantern_api_qhex
    li      t0, FORK_CAPELLA                # from capella, the withdrawals: each 44 SSZ bytes, of no alignment
    bltu    s10, t0, 3f
    API_LIT api_pa_withdrawals
    sd      zero, (L + 40)(sp)
1:  ld      t0, (L + 40)(sp)
    ld      t1, PayloadAttributes_withdrawals(s1)
    bgeu    t0, t1, 2f
    beqz    t0, 11f
    API_LIT api_p_comma
11: ld      t0, (L + 40)(sp)
    li      t1, 44
    mul     t0, t0, t1
    add     a1, s1, t0
    addi    a1, a1, PAYLOAD_ATTRIBUTES_WITHDRAWAL
    addi    a0, sp, L + 48
    li      a2, 44
    call    lantern_copy
    API_LIT api_pa_index
    ld      a0, (L + 48)(sp)
    call    lantern_api_qdec
    API_LIT api_u_index
    ld      a0, (L + 56)(sp)
    call    lantern_api_qdec
    API_LIT api_pa_address
    addi    a0, sp, L + 64
    li      a1, 20
    call    lantern_api_qhex
    API_LIT api_pa_amount
    lwu     a0, (L + 84)(sp)
    lwu     t0, (L + 88)(sp)
    slli    t0, t0, 32
    or      a0, a0, t0
    call    lantern_api_qdec
    API_LIT api_end1
    ld      t0, (L + 40)(sp)
    addi    t0, t0, 1
    sd      t0, (L + 40)(sp)
    j       1b
2:  API_LIT api_p_rbracket
3:  li      t0, FORK_DENEB                  # from deneb, the parent beacon block root
    bltu    s10, t0, 4f
    API_LIT api_pa_parent
    addi    a0, s1, PayloadAttributes_parent_beacon_block_root
    li      a1, 32
    call    lantern_api_qhex
    li      t0, FORK_GLOAS                  # from gloas, slot_number and target_gas_limit
    bltu    s10, t0, 4f
    API_LIT api_pa_slot_number
    ld      a0, PayloadAttributes_slot_number(s1)
    call    lantern_api_qdec
    API_LIT api_pa_gas
    ld      a0, PayloadAttributes_target_gas_limit(s1)
    call    lantern_api_qdec
4:  API_LIT api_pa_end
    bnez    s9, 9f
    addi    t0, s5, 24
    sub     t0, s6, t0
    li      t1, 24
    sd      t1, 8(s5)
    sd      t0, 16(s5)
    li      a0, LANTERN_OK
    LEAVE 96
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 96
END_FUNCTION lantern_api_payload_event_text

/*
 * (out a0, topic a1, ssz a2, scratch a3; the fork in t6) -> a0: the text of the event of a sidecar
 * topic (beacon-api.md, eventstream): event: <topic> LF data: {"block_root":…,"index":…,"slot":…,…}
 * LF LF, from the sidecar's bytes, into the ByteList out, its count set; LANTERN_OK,
 * LANTERN_BUFFER_TOO_SMALL, or LANTERN_INVALID_ENCODING. The writer's registers; s5 out, s10 the
 * topic, s1 the bytes, s2 their count, s3 a commitment's index. Locals: L the block root, L+32 a
 * versioned hash, L+64 a ByteList of a commitment (24 + 48), L+136 a slot.
 */
LOCAL_FUNCTION lantern_api_sidecar_event_text
    ENTER 144
    mv      s5, a0
    mv      s10, a1
    mv      s4, t6                          # the fork
    ld      t0, 8(a2)
    add     s1, a2, t0
    ld      s2, 16(a2)
    mv      a0, a2                          # block_root: lantern_node_sidecar_root
    mv      a1, a3
    addi    a2, sp, L
    FORK_CALL node_sidecar_root
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 9f
    bnez    a0, 8f
    li      s7, 1
    li      s9, 0
    addi    s6, s5, 24
    ld      t0, 0(s5)
    add     s8, s5, t0
    API_LIT api_ev_event
    li      t0, API_TOPIC_BLOB_SIDECAR
    bne     s10, t0, 1f
    API_LIT api_ev_t_blob
    j       2f
1:  API_LIT api_ev_t_column
2:  API_LIT api_ev_data
    API_LIT api_sc_root
    addi    a0, sp, L
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_sc_index
    addi    a0, sp, L + 136                 # SSZ bytes have no alignment: each integer through an aligned copy
    mv      a1, s1
    li      a2, 8
    call    lantern_copy
    ld      a0, (L + 136)(sp)
    call    lantern_api_qdec
    API_LIT api_c_slot
    li      t0, API_TOPIC_BLOB_SIDECAR
    bne     s10, t0, 4f
    addi    a0, sp, L + 136                 # a BlobSidecar: the header's slot, the commitment, its versioned hash
    li      t0, 8 + PUB_BLOB_BYTES + 96
    add     a1, s1, t0
    li      a2, 8
    call    lantern_copy
    ld      a0, (L + 136)(sp)
    call    lantern_api_qdec
    API_LIT api_sc_commitment
    li      t0, 8 + PUB_BLOB_BYTES
    add     a0, s1, t0
    li      a1, 48
    call    lantern_api_qhex
    API_LIT api_sc_hash
    addi    a0, sp, L + 88
    li      t0, 8 + PUB_BLOB_BYTES
    add     a1, s1, t0
    li      a2, 48
    call    lantern_copy
    li      t0, 72
    sd      t0, (L + 64)(sp)
    li      t0, 24
    sd      t0, (L + 72)(sp)
    li      t0, 48
    sd      t0, (L + 80)(sp)
    addi    a0, sp, L + 64
    addi    a1, sp, L + 32
    CALL_GLOBAL crypto_sha256
    bnez    a0, 8f
    li      t0, VERSIONED_HASH_VERSION_KZG
    sb      t0, (L + 32)(sp)
    addi    a0, sp, L + 32
    li      a1, 32
    call    lantern_api_qhex
    API_LIT api_end1
    j       7f
4:  li      t0, FORK_GLOAS                  # gloas: its slot, and no commitments (beacon-APIs v5.0.0-beta.0)
    bltu    s4, t0, 41f
    addi    a0, sp, L + 136
    addi    a1, s1, 16
    li      a2, 8
    call    lantern_copy
    ld      a0, (L + 136)(sp)
    call    lantern_api_qdec
    API_LIT api_end1
    j       7f
41: addi    a0, sp, L + 136                 # a DataColumnSidecar: the header's slot, then the commitments
    addi    a1, s1, 20
    li      a2, 8
    call    lantern_copy
    ld      a0, (L + 136)(sp)
    call    lantern_api_qdec
    API_LIT api_sc_commitments
    addi    a0, sp, L + 136                 # the offsets of kzg_commitments and kzg_proofs
    addi    a1, s1, 12
    li      a2, 8
    call    lantern_copy
    lwu     t0, (L + 136)(sp)
    lwu     t1, (L + 140)(sp)
    bgtu    t0, t1, 8f
    bgtu    t1, s2, 8f
    sub     t1, t1, t0
    li      t2, 48
    remu    t3, t1, t2
    bnez    t3, 8f
    li      s3, 0
5:  lwu     t0, (L + 136)(sp)
    lwu     t1, (L + 140)(sp)
    sub     t1, t1, t0
    li      t2, 48
    divu    t1, t1, t2                      # the count: the bytes over 48
    bgeu    s3, t1, 6f
    beqz    s3, 51f
    API_LIT api_p_comma
51: lwu     t0, (L + 136)(sp)
    li      t2, 48
    mul     t1, s3, t2
    add     t0, t0, t1
    add     a0, s1, t0
    li      a1, 48
    call    lantern_api_qhex
    addi    s3, s3, 1
    j       5b
6:  API_LIT api_v_end
7:  API_LIT api_ev_lf2
    bnez    s9, 9f
    addi    t0, s5, 24
    sub     t0, s6, t0
    li      t1, 24
    sd      t1, 8(s5)
    sd      t0, 16(s5)
    li      a0, LANTERN_OK
    LEAVE 144
8:  li      a0, LANTERN_INVALID_ENCODING
    LEAVE 144
9:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 144
END_FUNCTION lantern_api_sidecar_event_text

/*
 * The event of a valid operation of the gossip topic a0, its bytes a1, of the fork a2 (node.md, The
 * events): a NODE_WORK_API_EVENT of its event topic when an entry has the topic. Locals: the bytes,
 * the work's arg.
 */
LOCAL_FUNCTION lantern_node_op_event
    FRAME 16
    sd      a1, 0(sp)
    li      t1, GOSSIP_VOLUNTARY_EXIT
    li      t0, API_TOPIC_VOLUNTARY_EXIT
    beq     a0, t1, 1f
    li      t1, GOSSIP_BLS_TO_EXECUTION_CHANGE
    li      t0, API_TOPIC_BLS_TO_EXECUTION_CHANGE
    beq     a0, t1, 1f
    li      t1, GOSSIP_PROPOSER_SLASHING
    li      t0, API_TOPIC_PROPOSER_SLASHING
    beq     a0, t1, 1f
    li      t1, GOSSIP_ATTESTER_SLASHING
    li      t0, API_TOPIC_ATTESTER_SLASHING
    beq     a0, t1, 1f
    li      t1, GOSSIP_SYNC_COMMITTEE_CONTRIBUTION_AND_PROOF
    li      t0, API_TOPIC_CONTRIBUTION_AND_PROOF
    beq     a0, t1, 1f
    li      t1, GOSSIP_BLOB_SIDECAR
    li      t0, API_TOPIC_BLOB_SIDECAR
    beq     a0, t1, 1f
    li      t1, GOSSIP_DATA_COLUMN_SIDECAR
    li      t0, API_TOPIC_DATA_COLUMN_SIDECAR
    beq     a0, t1, 1f
    li      t1, GOSSIP_PAYLOAD_ATTESTATION_MESSAGE
    li      t0, API_TOPIC_PAYLOAD_ATTESTATION_MESSAGE
    beq     a0, t1, 1f
    li      t1, GOSSIP_EXECUTION_PAYLOAD_BID
    li      t0, API_TOPIC_EXECUTION_PAYLOAD_BID
    beq     a0, t1, 1f
    li      t1, GOSSIP_PROPOSER_PREFERENCES
    li      t0, API_TOPIC_PROPOSER_PREFERENCES
    beq     a0, t1, 1f
    li      t1, GOSSIP_EXECUTION_PAYLOAD
    li      t0, API_TOPIC_EXECUTION_PAYLOAD_GOSSIP
    beq     a0, t1, 1f
    li      t1, GOSSIP_BEACON_ATTESTATION
    bne     a0, t1, 9f
    li      t0, API_TOPIC_ATTESTATION       # beacon_attestation: SingleAttestation from electra
    li      t1, FORK_ELECTRA
    bltu    a2, t1, 1f
    li      t0, API_TOPIC_SINGLE_ATTESTATION
1:  slli    t1, a2, 16
    or      t0, t0, t1
    sd      t0, 8(sp)
    andi    a0, t0, 255
    call    lantern_node_api_subscribed
    beqz    a0, 9f
    li      a0, NODE_WORK_API_EVENT
    li      a1, 0
    li      a2, 0
    ld      a3, 0(sp)
    li      a4, 0
    ld      a5, 8(sp)
    call    lantern_node_work
9:  UNFRAME 16
END_FUNCTION lantern_node_op_event

/* a0 = 1 when a NodeApi entry of eventstream has the topic a0, else 0. Uses t0-t3, a7. */
LOCAL_FUNCTION lantern_node_api_subscribed
    UNWIND_END_PROLOGUE
    PART    t0, t1, s1, Node_api
1:  beqz    t1, 8f
    ld      t2, NodeApi_connection(t0)
    beqz    t2, 2f
    ld      t2, NodeApi_op(t0)
    li      t3, API_OP_EVENTSTREAM
    bne     t2, t3, 2f
    ld      t2, NodeApi_cursor(t0)
    srl     t2, t2, a0
    andi    t2, t2, 1
    bnez    t2, 9f
2:  addi    t0, t0, NodeApi__mem
    addi    t1, t1, -1
    j       1b
8:  li      a0, 0
    ret
9:  li      a0, 1
    ret
END_FUNCTION lantern_node_api_subscribed

/* a0 = the NodeApi entries of eventstream. Uses t0-t3, a7. */
LOCAL_FUNCTION lantern_node_api_event_count
    UNWIND_END_PROLOGUE
    li      a0, 0
    PART    t0, t1, s1, Node_api
1:  beqz    t1, 9f
    ld      t2, NodeApi_connection(t0)
    beqz    t2, 2f
    ld      t2, NodeApi_op(t0)
    li      t3, API_OP_EVENTSTREAM
    bne     t2, t3, 2f
    addi    a0, a0, 1
2:  addi    t0, t0, NodeApi__mem
    addi    t1, t1, -1
    j       1b
9:  ret
END_FUNCTION lantern_node_api_event_count

/*
 * eventstream of the connection a0 with the route a1 and the answer flags a2 (node.md, NODE_EV_API):
 * a NodeApi entry of the route's topics, and a SEND of the head with last 0, its bytes the entry's
 * sent. s3 the connection, s4 the route, s7 the entry, s8 the action. Locals: L the flags.
 */
LOCAL_FUNCTION lantern_node_api_subscribe
    ENTER 16
    mv      s3, a0
    mv      s4, a1
    sd      a2, L(sp)
    call    lantern_node_api_new
    mv      s7, a1
    mv      a0, s7
    li      a1, NodeApi__mem
    ZERO_ALIGNED a0, a1, (88 + 16)
    sd      s3, NodeApi_connection(s7)
    li      t0, API_OP_EVENTSTREAM
    sd      t0, NodeApi_op(s7)
    li      t1, API_STREAM_STARTED
    ld      t2, L(sp)
    andi    t0, t2, API_ANSWER_HTTP10
    bnez    t0, 1f
    ori     t1, t1, API_STREAM_CHUNKED
    andi    t0, t2, API_ANSWER_CLOSE
    beqz    t0, 2f
    ori     t1, t1, API_STREAM_CLOSE
    j       2f
1:  ori     t1, t1, API_STREAM_CLOSE | API_STREAM_HTTP10
2:  sd      t1, NodeApi_flags(s7)
    ld      t0, ApiRoute_topics(s4)
    sd      t0, NodeApi_cursor(s7)
    li      a0, NODE_ACT_API_SEND           # the head: 56 + 128 bytes of room
    li      a1, 56 + 128
    call    lantern_node_act
    mv      s8, a0
    addi    a0, s8, 16
    li      a1, 56 + 128 - 16
    ZERO_ALIGNED a0, a1, (88 + 16)
    sd      s3, 16(s8)
    li      t0, 128 + 24
    sd      t0, 32(s8)
    addi    a0, s8, 32
    ld      a1, L(sp)
    call    lantern_api_sse_head
    ld      t0, 48(s8)
    sd      t0, NodeApi_sent(s7)
    LEAVE 16
END_FUNCTION lantern_node_api_subscribe

/*
 * The event text of the ByteList a0, of the topic a1, to each NodeApi entry of eventstream of the
 * topic (node.md, The events): a SEND of it, in one chunk with API_STREAM_CHUNKED, its bytes added
 * to the entry's sent; an entry whose sent would pass NODE_API_CHUNK gets a CLOSE and ends. s3 the
 * text, s4 the topic, s7 the index, s8 the entry, s9 the bytes sent, s10 the action.
 */
LOCAL_FUNCTION lantern_node_api_events
    ENTER 0
    mv      s3, a0
    mv      s4, a1
    li      s7, 0
1:  PART    t0, t1, s1, Node_api
    bgeu    s7, t1, 9f
    li      t2, NodeApi__mem
    mul     t2, t2, s7
    add     s8, t0, t2
    ld      t0, NodeApi_connection(s8)
    beqz    t0, 8f
    ld      t0, NodeApi_op(s8)
    li      t1, API_OP_EVENTSTREAM
    bne     t0, t1, 8f
    ld      t0, NodeApi_cursor(s8)
    srl     t0, t0, s4
    andi    t0, t0, 1
    beqz    t0, 8f
    ld      s9, 16(s3)
    ld      t0, NodeApi_flags(s8)
    andi    t0, t0, API_STREAM_CHUNKED
    beqz    t0, 2f
    addi    s9, s9, 8                       # a chunk: 4 hex digits, CRLF, the text, CRLF
2:  ld      t0, NodeApi_sent(s8)
    add     t0, t0, s9
    li      t1, NODE_API_CHUNK
    bgtu    t0, t1, 5f
    sd      t0, NodeApi_sent(s8)
    addi    a1, s9, 56 + 7
    andi    a1, a1, -8
    li      a0, NODE_ACT_API_SEND
    call    lantern_node_act
    mv      s10, a0
    addi    a0, s10, 16
    ld      a1, 0(s10)
    addi    a1, a1, -16
    ZERO_SPAN a0, a1, (88)
    ld      t0, NodeApi_connection(s8)
    sd      t0, 16(s10)
    ld      t0, 0(s10)
    addi    t0, t0, -32
    sd      t0, 32(s10)
    li      t0, 24
    sd      t0, 40(s10)
    sd      s9, 48(s10)
    addi    a0, s10, 56
    ld      t0, NodeApi_flags(s8)
    andi    t0, t0, API_STREAM_CHUNKED
    beqz    t0, 3f
    ld      t1, 16(s3)                      # the size in 4 lower case hex digits, CRLF
    li      t2, 12
4:  srl     t3, t1, t2
    andi    t3, t3, 15
    li      t4, 10
    bltu    t3, t4, 41f
    addi    t3, t3, 0x61 - 10 - 0x30
41: addi    t3, t3, 0x30
    sb      t3, 0(a0)
    addi    a0, a0, 1
    addi    t2, t2, -4
    bgez    t2, 4b
    li      t3, 0x0d
    sb      t3, 0(a0)
    li      t3, 0x0a
    sb      t3, 1(a0)
    addi    a0, a0, 2
3:  addi    a1, s3, 24
    ld      a2, 16(s3)
    call    lantern_copy
    ld      t0, NodeApi_flags(s8)
    andi    t0, t0, API_STREAM_CHUNKED
    beqz    t0, 8f
    ld      t0, 16(s3)                      # and CRLF after the text
    add     t0, t0, s10
    li      t1, 0x0d
    sb      t1, 56 + 6(t0)
    li      t1, 0x0a
    sb      t1, 56 + 7(t0)
    j       8f
5:  li      a0, NODE_ACT_API_CLOSE          # the stream falls behind: a CLOSE, and it ends
    li      a1, NODE_ACT_API_CLOSE_SIZE
    call    lantern_node_act
    ld      t0, NodeApi_connection(s8)
    sd      t0, 16(a0)
    mv      a0, s8
    call    lantern_node_api_end
8:  addi    s7, s7, 1
    j       1b
9:  LEAVE 0
END_FUNCTION lantern_node_api_events

/*
 * The block event of the NodeBlock entry a0 (node.md, The events): its slot and root,
 * execution_optimistic from its payload status; gloas: its bid's builder_index and block_hash
 * (beacon-APIs v5). Locals: sp+0 the entry.
 */
LOCAL_FUNCTION lantern_node_api_block_event
    FRAME (NODE_FORK_LOCALS + 16)
    sd      a0, 0(sp)
    ld      a0, NodeBlock_slot(a0)
    addi    a1, s1, Node_config
    NODE_FORK 16
    ld      t2, 0(sp)
    li      a4, 0
    li      t0, FORK_GLOAS
    bltu    a0, t0, 1f
    addi    a4, t2, NodeBlock_block_hash
1:  ld      t0, NodeBlock_payload_status(t2)
    addi    t0, t0, -PAYLOAD_STATUS_NOT_VALIDATED
    seqz    a3, t0
    slli    a3, a3, 1
    ld      a2, NodeBlock_slot(t2)
    addi    a1, t2, NodeBlock_root
    li      a0, API_TOPIC_BLOCK
    call    lantern_node_api_root_event
    UNFRAME (NODE_FORK_LOCALS + 16)
END_FUNCTION lantern_node_api_block_event

/*
 * The event of the topic a0 (block or block_gossip) of the block root a1 and slot a2, with the
 * values a3 (node.md, The events), and a4 0, or a block event's bid fields (block_hash, then
 * builder_index: API_EVENT_BID), with an entry of the topic: its text in a ByteList at the end of
 * scratch, after the ApiView of its values. s3 the root, s4 the view, s7 the ByteList, s8 the
 * topic, s9 the slot, s10 the values. Locals: L the scratch's size, L+8 the bid fields.
 */
LOCAL_FUNCTION lantern_node_api_root_event
    ENTER 16
    mv      s3, a1
    mv      s8, a0
    mv      s9, a2
    mv      s10, a3
    sd      a4, (L + 8)(sp)
    call    lantern_node_api_subscribed
    beqz    a0, 9f
    ld      t0, 0(s5)
    sd      t0, L(sp)
    li      t1, ApiView__size + 1024
    bltu    t0, t1, 9f
    sub     t0, t0, t1
    sd      t0, 0(s5)
    add     s4, s5, t0
    li      t1, ApiView__size
    add     s7, s4, t1
    li      t0, 1024
    sd      t0, 0(s7)
    li      t0, 24
    sd      t0, 8(s7)
    sd      zero, 16(s7)
    sd      s9, ApiView_event_slot(s4)
    addi    t0, s4, ApiView_event_block
    COPY32  t0, s3
    ld      t1, (L + 8)(sp)                 # gloas: the bid's block_hash and builder_index
    beqz    t1, 1f
    ori     s10, s10, API_EVENT_BID
    addi    t0, s4, ApiView_event_previous
    COPY32  t0, t1
    ld      t2, 32(t1)
    sd      t2, ApiView_event_current(s4)
1:  sd      s10, ApiView_event_flags(s4)
    mv      a0, s4
    mv      a1, s7
    mv      a2, s8
    call    lantern_api_event_text
    bnez    a0, 8f
    mv      a0, s7
    mv      a1, s8
    call    lantern_node_api_events
8:  ld      t0, L(sp)
    sd      t0, 0(s5)
9:  LEAVE 16
END_FUNCTION lantern_node_api_root_event

/*
 * (old head root a0, new head entry a1) -> a0: the depth of the reorg from the old head to the new
 * (node.md, The events: chain_reorg), or 2^64 - 1 with none: the new head's chain has the old head
 * below the new head's slot, or a walk meets no common block; a1 the old head's entry. The walk by
 * parent_root from both, the one at the higher slot first. s3 the old head's entry, s4 the new
 * head's, s5 the old chain's block, s7 the new chain's, s8 and s9 the blocks each walk left last.
 */
LOCAL_FUNCTION lantern_node_api_reorg
    ENTER 0
    mv      s4, a1
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 8f
    mv      s3, a1
    mv      s5, a1
    mv      s7, s4
    li      s8, 0
    li      s9, 0
1:  ld      t0, 0(s5)                       # the same block: the common one
    ld      t1, 0(s7)
    bne     t0, t1, 2f
    ld      t0, 8(s5)
    ld      t1, 8(s7)
    bne     t0, t1, 2f
    ld      t0, 16(s5)
    ld      t1, 16(s7)
    bne     t0, t1, 2f
    ld      t0, 24(s5)
    ld      t1, 24(s7)
    beq     t0, t1, 4f
2:  ld      t0, NodeBlock_slot(s5)
    ld      t1, NodeBlock_slot(s7)
    bltu    t0, t1, 3f
    mv      s8, s5                          # the old chain's block, a step down
    addi    a0, s5, NodeBlock_parent_root
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 8f
    mv      s5, a1
    j       1b
3:  mv      s9, s7                          # the new chain's block, a step down
    addi    a0, s7, NodeBlock_parent_root
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 8f
    mv      s7, a1
    j       1b
4:  ld      t0, NodeBlock_slot(s3)          # the old head common, below the new head's slot: no reorg
    ld      t1, NodeBlock_slot(s4)
    bne     s5, s3, 41f
    bltu    t0, t1, 8f
41: mv      t2, t1                          # the lowest of the two heads' slots and the slot before each chain's first block after it
    bgeu    t0, t1, 42f
    mv      t2, t0
42: beqz    s8, 5f
    ld      t3, NodeBlock_slot(s8)
    addi    t3, t3, -1
    bgeu    t3, t2, 5f
    mv      t2, t3
5:  beqz    s9, 6f
    ld      t3, NodeBlock_slot(s9)
    addi    t3, t3, -1
    bgeu    t3, t2, 6f
    mv      t2, t3
6:  sub     a0, t0, t2
    mv      a1, s3
    LEAVE 0
8:  li      a0, -1
    LEAVE 0
END_FUNCTION lantern_node_api_reorg

/*
 * The head and finalized_checkpoint events at a quiet point (node.md, The events): with no block
 * vote queued, a head other than event_head, then a finalized epoch above event_epoch; each a
 * NODE_WORK_API_EVENT when an entry has its topic. s3 the block, s4 the values.
 */
.if API_TOPIC_HEAD
.error "node_api_head_events: the arg of a head event takes API_TOPIC_HEAD as 0"
.endif
LOCAL_FUNCTION lantern_node_api_head_events
    ENTER 0
    LDQ     t0, s1, Node_event_votes
    bnez    t0, 9f
    ADDQ    t1, s1, Node_event_head
    li      t4, 0
0:  add     t2, s1, t4
    ld      t2, Node_head_root(t2)
    add     t3, t1, t4
    ld      t3, 0(t3)
    bne     t2, t3, 1f
    addi    t4, t4, 8
    li      t0, 32
    bltu    t4, t0, 0b
    j       20f
1:  addi    a0, s1, Node_head_root
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 5f
    mv      s3, a1
    li      a0, NODE_WORK_LC_HEAD           # the light client data first
    li      a1, 0
    li      a2, 0
    li      a3, 0
    li      a4, 0
    li      a5, 0
    call    lantern_node_work
    li      t0, NODE_LC_ID
    sd      t0, NodeAction_state_c(a0)
    ld      t0, NodeBlock_slot(s3)          # epoch_transition, execution_optimistic
    li      t1, SLOTS_PER_EPOCH
    divu    t2, t0, t1
    LDQ     t3, s1, Node_event_slot
    divu    t3, t3, t1
    sltu    s4, t3, t2
    ld      t4, NodeBlock_payload_status(s3)
    addi    t4, t4, -PAYLOAD_STATUS_NOT_VALIDATED
    seqz    t4, t4
    slli    t4, t4, 1
    or      s4, s4, t4
    mv      a0, s3                          # API_EVENT_FULL, and event_status
    call    lantern_node_api_head_full
    or      s4, s4, a0
    li      a0, API_TOPIC_CHAIN_REORG       # chain_reorg, before the head event: the new head's chain lacks the old head
    call    lantern_node_api_subscribed
    beqz    a0, 12f
    ld      t0, NodeBlock_state_id(s3)
    beqz    t0, 12f
    ADDQ    a0, s1, Node_event_head
    mv      a1, s3
    call    lantern_node_api_reorg
    li      t0, -1
    beq     a0, t0, 12f
    ld      a3, NodeBlock_data_id(a1)
    beqz    a3, 12f
    slli    a5, a0, 16
    andi    t0, s4, 2
    slli    t0, t0, 8
    or      a5, a5, t0
    addi    a5, a5, API_TOPIC_CHAIN_REORG
    li      a0, NODE_WORK_API_EVENT
    ld      a1, NodeBlock_state_id(s3)
    li      a2, 0
    li      a4, 0
    call    lantern_node_work
12: ld      t0, NodeBlock_slot(s3)
    STQ     t0, s1, Node_event_slot
    ADDQ    t0, s1, Node_event_head
    COPY32  t0, s3
    ld      a0, NodeBlock_state_id(s3)      # the pool's checks at the new head
    call    lantern_node_pool_checks
    li      a0, API_TOPIC_HEAD
    call    lantern_node_api_subscribed
    beqz    a0, 13f
    ld      a1, NodeBlock_state_id(s3)
    beqz    a1, 5f
    li      a0, NODE_WORK_API_EVENT
    li      a2, 0
    li      a3, 0
    li      a4, 0
    slli    a5, s4, 8                       # API_TOPIC_HEAD is 0
    call    lantern_node_work
13: li      a0, API_TOPIC_HEAD_V2           # head_v2: the same values, its own text
    call    lantern_node_api_subscribed
    beqz    a0, 5f
    ld      a1, NodeBlock_state_id(s3)
    beqz    a1, 5f
    li      a0, NODE_WORK_API_EVENT
    li      a2, 0
    li      a3, 0
    li      a4, 0
    slli    a5, s4, 8
    addi    a5, a5, API_TOPIC_HEAD_V2
    call    lantern_node_work
5:  ld      t0, Store_finalized_checkpoint(s2)
    LDQ     t1, s1, Node_event_epoch
    bleu    t0, t1, 9f
    STQ     t0, s1, Node_event_epoch
    li      a0, API_TOPIC_FINALIZED_CHECKPOINT
    call    lantern_node_api_subscribed
    beqz    a0, 9f
    addi    a0, s2, Store_finalized_checkpoint + 8
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 9f
    ld      t0, NodeBlock_payload_status(a1)
    addi    t0, t0, -PAYLOAD_STATUS_NOT_VALIDATED
    seqz    t0, t0
    slli    t0, t0, 9
    ld      a5, Store_finalized_checkpoint(s2)
    slli    a5, a5, 16
    or      a5, a5, t0
    addi    a5, a5, API_TOPIC_FINALIZED_CHECKPOINT
    ld      a3, NodeBlock_data_id(a1)       # the block's bytes, else its post-state
    ld      t2, NodeBlock_state_id(a1)
    beqz    a3, 6f
    li      t2, 0
6:  or      t0, a3, t2
    beqz    t0, 9f
    mv      a1, t2
    li      a0, NODE_WORK_API_EVENT
    li      a2, 0
    li      a4, 0
    call    lantern_node_work
    j       9f
20: addi    a0, s1, Node_head_root          # the same head: head_v2 again when its payload became full (gloas)
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 5b
    mv      s3, a1
    mv      a0, a1
    call    lantern_node_api_head_full
    beqz    a1, 5b
    mv      s4, a0
    ld      t4, NodeBlock_payload_status(s3)
    addi    t4, t4, -PAYLOAD_STATUS_NOT_VALIDATED
    seqz    t4, t4
    slli    t4, t4, 1
    or      s4, s4, t4
    j       13b
9:  LEAVE 0
END_FUNCTION lantern_node_api_head_events

/*
 * The head_v2 values of the head block's entry a0 (node.md, The events): a0 API_EVENT_FULL before
 * gloas, and in gloas when the head node's payload status is PAYLOAD_STATUS_FULL, else 0; a1 1 when
 * in gloas the head's payload status became PAYLOAD_STATUS_FULL since the last head event, else 0.
 * event_status takes the head's payload status.
 */
LOCAL_FUNCTION lantern_node_api_head_full
    FRAME NODE_FORK_LOCALS
    ld      a0, NodeBlock_slot(a0)
    addi    a1, s1, Node_config
    NODE_FORK 0
    LDQ     t3, s1, Node_head_status
    LDQ     t4, s1, Node_event_status
    STQ     t3, s1, Node_event_status
    li      a1, 0
    li      t0, FORK_GLOAS
    bltu    a0, t0, 1f
    li      a0, 0
    li      t0, PAYLOAD_STATUS_FULL
    bne     t3, t0, 2f
    sub     a1, t4, t0
    snez    a1, a1
1:  li      a0, API_EVENT_FULL
2:  UNFRAME NODE_FORK_LOCALS
END_FUNCTION lantern_node_api_head_full

/* NODE_EV_WORK_DONE a0 of a NODE_WORK_API_EVENT: LANTERN_VALID, its text to the entries of its topic. */
LOCAL_FUNCTION lantern_node_api_event_done
    FRAME 0
    ld      t0, NodeEvent_result(a0)
    bnez    t0, 9f
    ld      a1, NodeAction_arg(a0)
    andi    a1, a1, 255
    addi    a0, a0, NodeEvent_chunk
    call    lantern_node_api_events
9:  UNFRAME 0
END_FUNCTION lantern_node_api_event_done

/*
 * (node a0, work a1, state_a a2, data a3, scratch a4, event a5, room a6) -> a0: a NODE_WORK_API_EVENT
 * of lantern_node_run (node.md): the event's text at NodeEvent_chunk of the event. s1 the node, s2
 * the work, s3 state_a, s4 data, s5 the scratch, s6 the event, s7 the ApiView at the end of
 * scratch, s8 the topic, s9 the room. Locals: L the scratch's size, L+8 a Result, L+16 a blob count,
 * L+24 state_c, L+32 a bid's NODE_BID_BYTES.
 */
LOCAL_FUNCTION lantern_node_api_event_run
    ENTER (NODE_FORK_LOCALS + 112)
    sd      a7, (L + 24)(sp)                # state_c: the light client store
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      s4, a3
    mv      s5, a4
    mv      s6, a5
    mv      s9, a6
    ld      t0, NodeAction_arg(s2)
    andi    s8, t0, 255
    ld      t0, 0(s5)                       # the ApiView at the end of scratch, with the work's values
    sd      t0, L(sp)
    li      t1, ApiView__size
    bltu    t0, t1, 7f
    sub     t0, t0, t1
    sd      t0, 0(s5)
    add     s7, s5, t0
    ld      t0, NodeAction_arg(s2)
    srli    t1, t0, 8
    andi    t1, t1, 255
    sd      t1, ApiView_event_flags(s7)
    srli    t1, t0, 16
    sd      t1, ApiView_event_epoch(s7)
    li      t0, API_TOPIC_HEAD
    beq     s8, t0, 1f
    li      t0, API_TOPIC_HEAD_V2
    beq     s8, t0, 1f
    li      t0, API_TOPIC_CHAIN_REORG
    beq     s8, t0, 20f
    li      t0, API_TOPIC_FINALIZED_CHECKPOINT
    bne     s8, t0, 10f
    bnez    s4, 3f
1:  beqz    s3, 8f                          # of a post-state: lantern_node_event_roots
    ld      a0, NODE_STATE_SLOT(s3)
    sd      a0, ApiView_event_slot(s7)
    addi    a1, s1, Node_config
    NODE_FORK (L + 112)
    mv      t6, a0
    sd      a0, ApiView_fork(s7)            # head_v2's version
    mv      a0, s3
    addi    a1, s1, Node_config
    mv      a2, s5
    addi    a3, s7, ApiView_event_block
    FORK_CALL node_event_roots
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 5f
    sd      a0, NodeEvent_result(s6)
    j       9f
3:  ld      t0, 16(s4)                      # of a block's bytes: its state_root and its root
    li      t1, 100 + 84
    bltu    t0, t1, 41f
    ld      t0, 8(s4)
    add     t0, s4, t0
    addi    a1, t0, 100 + 48
    addi    a0, s7, ApiView_event_state
    li      a2, 32
    call    lantern_copy
    ld      t0, 8(s4)
    add     t0, s4, t0
    lwu     a0, 100(t0)
    lwu     t1, 104(t0)
    slli    t1, t1, 32
    or      a0, a0, t1
    addi    a1, s1, Node_config
    NODE_FORK (L + 112)
    mv      t6, a0
    mv      a0, s4
    mv      a1, s5
    addi    a2, s7, ApiView_event_block
    addi    a3, sp, L + 8
    addi    a4, sp, L + 16
    addi    a5, sp, (L + 32)                # the bid's NODE_BID_BYTES: not kept
    FORK_CALL node_block_root
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    bnez    a0, 41f
    ld      t0, (L + 8)(sp)
    bnez    t0, 41f
5:  addi    t0, s9, -NodeEvent_chunk        # the text, in the event
    andi    t0, t0, -8
    li      t1, 24
    bltu    t0, t1, 71f
    sd      t0, NodeEvent_chunk(s6)
    mv      a0, s7
    addi    a1, s6, NodeEvent_chunk
    mv      a2, s8
    call    lantern_api_event_text
    bnez    a0, 71f
55: ld      t0, (NodeEvent_chunk + 16)(s6)  # the event's size covers the text
    addi    t0, t0, NodeEvent_chunk + 24 + 7
    andi    t0, t0, -8
    sd      t0, 0(s6)
    addi    t0, t0, -NodeEvent_chunk
    sd      t0, NodeEvent_chunk(s6)
    j       9f
20: beqz    s3, 8f                          # chain_reorg: the new head from its post-state, the old from its block's bytes
    beqz    s4, 8f
    ld      a0, NODE_STATE_SLOT(s3)
    sd      a0, ApiView_event_slot(s7)
    addi    a1, s1, Node_config
    NODE_FORK (L + 112)
    mv      t6, a0
    mv      a0, s3
    addi    a1, s1, Node_config
    mv      a2, s5
    addi    a3, s7, ApiView_event_block
    FORK_CALL node_event_roots
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 21f
    sd      a0, NodeEvent_result(s6)
    j       9f
21: ld      t0, 16(s4)                      # the old head block's bytes: its state_root and its root
    li      t1, 100 + 84
    bltu    t0, t1, 41f
    ld      t0, 8(s4)
    add     t0, s4, t0
    addi    a1, t0, 100 + 48
    addi    a0, s7, ApiView_event_old_state
    li      a2, 32
    call    lantern_copy
    ld      t0, 8(s4)
    add     t0, s4, t0
    lwu     a0, 100(t0)
    lwu     t1, 104(t0)
    slli    t1, t1, 32
    or      a0, a0, t1
    addi    a1, s1, Node_config
    NODE_FORK (L + 112)
    mv      t6, a0
    mv      a0, s4
    mv      a1, s5
    addi    a2, s7, ApiView_event_old_block
    addi    a3, sp, L + 8
    addi    a4, sp, L + 16
    addi    a5, sp, (L + 32)                # the bid's NODE_BID_BYTES: not kept
    FORK_CALL node_block_root
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    bnez    a0, 41f
    ld      t0, (L + 8)(sp)
    bnez    t0, 41f
    j       5b
10: li      t0, API_TOPIC_LIGHT_CLIENT_FINALITY_UPDATE  # the light client topics: of the store's latest update
    beq     s8, t0, 100f
    li      t0, API_TOPIC_LIGHT_CLIENT_OPTIMISTIC_UPDATE
    bne     s8, t0, 101f
100: ld     a2, (L + 24)(sp)
    beqz    a2, 8f
    addi    t0, s9, -NodeEvent_chunk        # the text, in the event
    andi    t0, t0, -8
    li      t1, 64
    bltu    t0, t1, 71f
    sd      t0, NodeEvent_chunk(s6)
    addi    a0, s6, NodeEvent_chunk
    mv      a1, s8
    mv      a3, s5
    call    lantern_api_lc_event_text
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 55b
    sd      a0, NodeEvent_result(s6)
    j       9f
101: li     t0, API_TOPIC_VOLUNTARY_EXIT    # an operation topic: the JSON of its bytes, lantern_node_json of the fork in arg
    li      a2, NODE_JSON_EXIT
    beq     s8, t0, 11f
    li      t0, API_TOPIC_BLS_TO_EXECUTION_CHANGE
    li      a2, NODE_JSON_BLS_CHANGE
    beq     s8, t0, 11f
    li      t0, API_TOPIC_PROPOSER_SLASHING
    li      a2, NODE_JSON_PROPOSER_SLASHING
    beq     s8, t0, 11f
    li      t0, API_TOPIC_ATTESTER_SLASHING
    li      a2, NODE_JSON_ATTESTER_SLASHING
    beq     s8, t0, 11f
    li      t0, API_TOPIC_ATTESTATION
    li      a2, NODE_JSON_ATTESTATION
    beq     s8, t0, 11f
    li      t0, API_TOPIC_SINGLE_ATTESTATION
    li      a2, NODE_JSON_SINGLE_ATTESTATION
    beq     s8, t0, 11f
    li      t0, API_TOPIC_PAYLOAD_ATTESTATION_MESSAGE
    li      a2, NODE_JSON_PAYLOAD_ATTESTATION_MESSAGE
    beq     s8, t0, 11f
    li      t0, API_TOPIC_EXECUTION_PAYLOAD_BID
    li      a2, NODE_JSON_EXECUTION_PAYLOAD_BID
    beq     s8, t0, 11f
    li      t0, API_TOPIC_PROPOSER_PREFERENCES
    li      a2, NODE_JSON_PROPOSER_PREFERENCES
    beq     s8, t0, 11f
    li      t0, API_TOPIC_CONTRIBUTION_AND_PROOF
    li      a2, NODE_JSON_CONTRIBUTION_AND_PROOF
    bne     s8, t0, 12f
11: beqz    s4, 41f
    ld      t0, 0(s5)                       # a JsonCursor at the end of scratch
    li      t1, JSON_CURSOR_SIZE
    bltu    t0, t1, 71f
    sub     t0, t0, t1
    sd      t0, 0(s5)
    add     a4, s5, t0
    ld      t0, NodeAction_arg(s2)
    srli    t6, t0, 16
    andi    t6, t6, 255
    addi    t0, s9, -NodeEvent_chunk        # the text, in the event
    andi    t0, t0, -8
    li      t1, 64
    bltu    t0, t1, 71f
    sd      t0, NodeEvent_chunk(s6)
    addi    a0, s6, NodeEvent_chunk
    mv      a1, s8
    mv      a3, s4
    call    lantern_api_op_event_text
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 55b
    j       41f
12: li      t0, API_TOPIC_EXECUTION_PAYLOAD_AVAILABLE  # an envelope topic: its fields from its bytes
    bltu    s8, t0, 14f
    li      t0, API_TOPIC_EXECUTION_PAYLOAD_GOSSIP
    bgtu    s8, t0, 14f
    beqz    s4, 41f
    addi    t0, s9, -NodeEvent_chunk        # the text, in the event
    andi    t0, t0, -8
    li      t1, 64
    bltu    t0, t1, 71f
    sd      t0, NodeEvent_chunk(s6)
    addi    a0, s6, NodeEvent_chunk
    mv      a1, s8
    mv      a2, s4
    ld      a3, ApiView_event_flags(s7)
    call    lantern_api_envelope_event_text
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 55b
    j       41f
14: li      t0, API_TOPIC_BLOB_SIDECAR      # a sidecar topic: its fields from its bytes
    beq     s8, t0, 13f
    li      t0, API_TOPIC_DATA_COLUMN_SIDECAR
    bne     s8, t0, 8f
13: beqz    s4, 41f
    ld      t0, NodeAction_arg(s2)
    srli    t6, t0, 16
    andi    t6, t6, 255
    addi    t0, s9, -NodeEvent_chunk        # the text, in the event
    andi    t0, t0, -8
    li      t1, 64
    bltu    t0, t1, 71f
    sd      t0, NodeEvent_chunk(s6)
    addi    a0, s6, NodeEvent_chunk
    mv      a1, s8
    mv      a2, s4
    mv      a3, s5
    call    lantern_api_sidecar_event_text
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 71f
    beqz    a0, 55b
41: li      t0, LANTERN_INVALID_ENCODING
    sd      t0, NodeEvent_result(s6)
9:  ld      t0, L(sp)
    sd      t0, 0(s5)
    li      a0, LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + 112)
8:  ld      t0, L(sp)
    sd      t0, 0(s5)
    li      a0, LANTERN_INVALID_EVENT
    LEAVE (NODE_FORK_LOCALS + 112)
71: ld      t0, L(sp)
    sd      t0, 0(s5)
7:  li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + 112)
END_FUNCTION lantern_node_api_event_run

/* NODE_EV_API_CLOSED of the connection a0: its stream ends, or with a chunk or work queued takes API_STREAM_GONE. Locals: F the entry. */
LOCAL_FUNCTION lantern_node_api_closed
    FRAME 16
    call    lantern_node_api_find
    li      t0, -1
    beq     a0, t0, 9f
    ld      t0, NodeApi_flags(a1)
    andi    t1, t0, API_STREAM_BUSY
    beqz    t1, 1f
    ori     t0, t0, API_STREAM_GONE
    sd      t0, NodeApi_flags(a1)
    j       9f
1:  sd      a1, 0(sp)
    ld      t0, NodeApi_op(a1)              # a produceBlockV3: its draft and engine result go too
    li      t1, API_OP_PRODUCE_BLOCK_V3
    bne     t0, t1, 3f
    mv      a0, a1
    call    lantern_node_produce_release
2:  ld      a0, 0(sp)
    call    lantern_node_api_end
9:  UNFRAME 16
3:  li      t1, API_OP_PUBLISH_BLOCK_V2     # a publishBlockV2: its ids; in NODE_PUBLISH_IMPORT it goes on unanswered
    bne     t0, t1, 2b
    ld      t0, NodeApi_member(a1)
    li      t1, NODE_PUBLISH_IMPORT
    bne     t0, t1, 4f
    ld      t0, NodeApi_flags(a1)
    ori     t0, t0, API_STREAM_GONE
    sd      t0, NodeApi_flags(a1)
    UNFRAME 16
4:  mv      a0, a1
    call    lantern_node_publish_end
    UNFRAME 16
END_FUNCTION lantern_node_api_closed

/*
 * (connection a0, route a1, flags a2, view a3) -> a0: a stream of getBlockV2, getStateV2 or a validator operation of the
 * lookup in the view (node.md, NODE_EV_API): 0 once it started, else the status of the error to
 * answer. flags: API_STREAM_CLOSE and API_STREAM_HTTP10. s1 the node, s6 the actions. s3 the data,
 * s7 the route, s8 the view, s9 the connection, s10 the flags. Locals: L the entry's index, L+8 the
 * entry.
 */
LOCAL_FUNCTION lantern_node_api_stream
    ENTER (NODE_FORK_LOCALS + 32)
    sd      zero, (L + 16)(sp)
    mv      s9, a0
    mv      s7, a1
    mv      s10, a2
    mv      s8, a3
    ld      t0, ApiRoute_response(s7)       # SSZ, else JSON; the values of the JSON
    li      t1, API_TYPE_SSZ
    bne     t0, t1, 1f
    ori     s10, s10, API_STREAM_SSZ
1:  ld      t0, ApiView_is_optimistic(s8)
    beqz    t0, 2f
    ori     s10, s10, API_STREAM_OPTIMISTIC
2:  ld      t0, ApiView_head_finalized(s8)
    beqz    t0, 3f
    ori     s10, s10, API_STREAM_FINALIZED
3:  ld      t0, ApiRoute_op(s7)
    li      t1, API_OP_GET_STATE_V2
    beq     t0, t1, 5f
    li      t1, API_OP_GET_BLOCK_V2
    beq     t0, t1, 4f
    li      t1, API_OP_GET_BLOCK_ATTESTATIONS_V2
    beq     t0, t1, 4f
    li      t1, API_OP_GET_BLINDED_BLOCK
    beq     t0, t1, 4f
    li      t1, API_OP_GET_SIGNED_EXECUTION_PAYLOAD_ENVELOPE
    beq     t0, t1, 4f
    li      t1, API_OP_GET_EXECUTION_PAYLOAD_ENVELOPE
    beq     t0, t1, 4f
    ld      s3, ApiView_look_data(s8)       # a validator stream: its ids, and its state
    beqz    s3, 31f
    ori     s10, s10, API_STREAM_OWN
31: ld      t0, ApiView_look_copy(s8)
    beqz    t0, 32f
    li      t0, API_STREAM_OWN_STATE
    or      s10, s10, t0
32: ld      t0, ApiView_look_state(s8)
    sd      t0, (L + 16)(sp)
    ld      t0, ApiRoute_op(s7)             # getEpochCommittees: its epoch, else 400 and no stream
    li      t1, API_OP_GET_EPOCH_COMMITTEES
    bne     t0, t1, 34f
    mv      a0, s7
    mv      a1, s8
    call    lantern_node_api_committees_check
    sd      a0, (L + 24)(sp)
    li      t0, -1
    bne     a0, t0, 6f
    j       331f
34: addi    t1, t0, -API_OP_GET_PENDING_CONSOLIDATIONS  # the pending lists: 400 for a state before electra, and no stream
    li      t2, 2
    bleu    t1, t2, 782f
    addi    t1, t0, -API_OP_GET_BUILDER_PENDING_PAYMENTS    # the builder pending lists and getStateBuilders: before gloas
    li      t2, (API_OP_GET_STATE_BUILDERS - API_OP_GET_BUILDER_PENDING_PAYMENTS)
    bgtu    t1, t2, 6f
782: ld     a0, ApiView_head_slot(s8)
    addi    a1, s1, Node_config
    NODE_FORK (L + 32)
    ld      t1, ApiRoute_op(s7)
    li      t2, API_OP_GET_BUILDER_PENDING_PAYMENTS
    li      t0, FORK_ELECTRA
    bltu    t1, t2, 788f
    li      t0, FORK_GLOAS
788: bgeu   a0, t0, 6f
331: ld     t0, ApiView_look_copy(s8)
    beqz    t0, 332f
    li      a0, NODE_ACT_STATE_FREE
    ld      a1, ApiView_look_state(s8)
    li      a2, 0
    call    lantern_node_ids
332: beqz   s3, 33f                         # and the ids
    li      a0, NODE_ACT_BYTES_FREE
    mv      a1, s3
    li      a2, 0
    call    lantern_node_ids
33: li      a0, 400
    LEAVE (NODE_FORK_LOCALS + 32)
4:  ld      s3, ApiView_look_data(s8)       # getBlockV2: the block's bytes; getSignedExecutionPayloadEnvelope the envelope's; getExecutionPayloadEnvelope the cache's
    beqz    s3, 80f
    ld      t0, ApiRoute_op(s7)             # getBlindedBlock of a gloas block: 404, as it has no blinded form
    li      t1, API_OP_GET_BLINDED_BLOCK
    bne     t0, t1, 6f
    ld      a0, ApiView_head_slot(s8)
    addi    a1, s1, Node_config
    NODE_FORK (L + 32)
    li      t0, FORK_GLOAS
    bgeu    a0, t0, 80f
    j       6f
5:  call    lantern_node_new_id                     # getStateV2: the state's SSZ bytes, as a new id the stream owns
    mv      s3, a0
    li      a0, NODE_ACT_STATE_BYTES
    li      a1, NODE_ACT_STATE_BYTES_SIZE
    call    lantern_node_act
    ld      t0, ApiView_look_state(s8)
    sd      t0, 16(a0)
    sd      s3, 24(a0)
    ori     s10, s10, API_STREAM_OWN
    ld      t0, ApiView_look_copy(s8)       # a copy goes after its bytes
    beqz    t0, 6f
    li      a0, NODE_ACT_STATE_FREE
    ld      a1, ApiView_look_state(s8)
    li      a2, 0
    call    lantern_node_ids
6:  call    lantern_node_api_new                    # the entry
    sd      a0, (L + 0)(sp)
    sd      a1, (L + 8)(sp)
    mv      a0, a1
    li      a1, NodeApi__mem
    ZERO_ALIGNED a0, a1, (NODE_FORK_LOCALS + 88 + 32)
    ld      a0, ApiView_head_slot(s8)
    ld      a1, (L + 8)(sp)
    sd      a0, NodeApi_slot(a1)
    addi    a1, s1, Node_config
    NODE_FORK (L + 32)
    ld      a1, (L + 8)(sp)
    sd      a0, NodeApi_fork(a1)
    sd      s9, NodeApi_connection(a1)
    ld      t0, ApiRoute_op(s7)
    sd      t0, NodeApi_op(a1)
    sd      s10, NodeApi_flags(a1)
    sd      s3, NodeApi_data(a1)
    ld      t0, (L + 16)(sp)                # a validator stream: its state and status bits
    sd      t0, NodeApi_state(a1)
    ld      t0, ApiRoute_statuses(s7)
    sd      t0, NodeApi_statuses(a1)
    ld      t0, ApiRoute_op(s7)             # getEpochCommittees: its cursor
    li      t1, API_OP_GET_EPOCH_COMMITTEES
    bne     t0, t1, 7f
    mv      a0, a1
    mv      a1, s7
    ld      a2, (L + 24)(sp)
    call    lantern_node_api_committees_cursor
7:  ld      a0, (L + 0)(sp)
    ld      a1, (L + 8)(sp)
    call    lantern_node_api_chunk_work
    li      a0, 0
    LEAVE (NODE_FORK_LOCALS + 32)
80: li      a0, 404
    LEAVE (NODE_FORK_LOCALS + 32)
END_FUNCTION lantern_node_api_stream

/*
 * The NODE_EV_WORK_DONE a0 of a NODE_WORK_API_CHUNK (node.md, lantern_node_step). s1 the node,
 * s6 the actions. s3 the event, s4 the entry, s7 the action, s8 the flags.
 */
LOCAL_FUNCTION lantern_node_api_chunk_done
    ENTER 0
    mv      s3, a0
    ld      t0, NodeAction_arg(s3)
    PART    t1, t2, s1, Node_api
    bgeu    t0, t2, 99f
    li      t3, NodeApi__mem
    mul     t0, t0, t3
    add     s4, t1, t0
    ld      t0, NodeApi_connection(s4)
    beqz    t0, 99f
    ld      t1, NodeAction_target(s3)
    bne     t0, t1, 99f
    ld      s8, NodeApi_flags(s4)
    andi    s8, s8, ~API_STREAM_BUSY
    sd      s8, NodeApi_flags(s4)
    andi    t0, s8, API_STREAM_GONE
    bnez    t0, 90f                         # API_STREAM_GONE: the stream ends
    ld      t0, NodeEvent_result(s3)
    bnez    t0, 50f
    ld      t0, NodeEvent_api(s3)           # valid: the entry takes sent, flags and cursor
    sd      t0, NodeApi_sent(s4)
    ld      t0, (NodeEvent_api + 8)(s3)
    andi    t0, t0, ~(API_STREAM_BUSY | API_STREAM_OWN)
    andi    t1, s8, API_STREAM_OWN
    or      s8, t0, t1
    sd      s8, NodeApi_flags(s4)
    addi    a0, s4, NodeApi_cursor
    addi    a1, s3, (NodeEvent_api + 16)
    li      a2, JSON_CURSOR_SIZE
    call    lantern_copy
    li      t0, API_STREAM_ITEM_DONE        # API_STREAM_ITEM_DONE: the pool stream's next entry
    and     t0, s8, t0
    beqz    t0, 1f
    li      t0, ~API_STREAM_ITEM_DONE
    and     s8, s8, t0
    sd      s8, NodeApi_flags(s4)
    mv      a0, s4
    ld      t0, NodeApi_op(s4)              # getBlockHeaders: its next item
    li      t1, API_OP_GET_BLOCK_HEADERS
    bne     t0, t1, 2f
    ld      a1, NodeApi_slot(s4)
    addi    a1, a1, 1
    call    lantern_node_headers_next
    j       3f
2:  li      t1, API_OP_GET_BLOBS            # the blob stream: its next sidecar or cell
    bne     t0, t1, 21f
    call    lantern_node_blob_advance
    j       3f
21: li      t1, API_OP_GET_BLOB_SIDECARS    # a sidecar stream: its sidecar from member + 1 on
    beq     t0, t1, 4f
    li      t1, API_OP_GET_DEBUG_DATA_COLUMN_SIDECARS
    bne     t0, t1, 5f
4:  ld      a1, NodeApi_member(s4)
    addi    a1, a1, 1
    call    lantern_node_sidecar_next
    j       3f
5:  call    lantern_node_api_pool_advance
3:  ld      s8, NodeApi_flags(s4)
1:  li      t0, API_STREAM_FOLD             # API_STREAM_FOLD: no send, and the next chunk at once
    and     t0, s8, t0
    beqz    t0, 11f
    andi    t0, s8, API_STREAM_DONE         # the error that ends it goes
    bnez    t0, 11f
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_GET_POOL_PAYLOAD_ATTESTATIONS
    beq     t0, t1, 16f
    ld      t0, NodeApi_data(s4)
    bnez    t0, 12f                         # a fold
    ld      t0, (NodeEvent_api_bytes + 16)(s3)
    bnez    t0, 14f                         # the Attestation's bytes
    ld      t0, (NodeApi_cursor + 32)(s4)   # the fold's end: optimistic for a NOT_VALIDATED block
    beqz    t0, 12f
    addi    a0, s4, (NodeApi_cursor + 48 + 16)  # the aggregate's data.beacon_block_root, a contribution's at byte 0
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    bne     t0, t1, 15f
    addi    a0, s4, NodeApi_cursor
15:
    call    lantern_node_store_find
    li      t0, -1
    beq     a0, t0, 12f
    ld      t0, BlockNode_payload_status(a1)
    li      t1, PAYLOAD_STATUS_NOT_VALIDATED
    bne     t0, t1, 12f
    ld      t0, NodeApi_flags(s4)
    ori     t0, t0, API_STREAM_OPTIMISTIC
    sd      t0, NodeApi_flags(s4)
    j       12f
14: addi    a0, s3, NodeEvent_api_bytes     # they become the stream's own data; the answer from sent 0
    call    lantern_node_put
    sd      a0, NodeApi_data(s4)
    ld      t0, NodeApi_flags(s4)
    li      t1, ~API_STREAM_FOLD
    and     t0, t0, t1
    ori     t0, t0, API_STREAM_OWN
    sd      t0, NodeApi_flags(s4)
    sd      zero, NodeApi_sent(s4)
    addi    a0, s4, NodeApi_cursor
    li      a1, JSON_CURSOR_SIZE
    ZERO_ALIGNED a0, a1, (88)
12: ld      a0, NodeAction_arg(s3)
    mv      a1, s4
    call    lantern_node_api_chunk_work
    j       99f
16: ld      t0, (NodeEvent_api + 8)(s3)     # getPoolPayloadAttestations: an entry folded, the next chunk at once
    li      t1, API_STREAM_ITEM_DONE
    and     t0, t0, t1
    bnez    t0, 12b
    li      t0, -1                          # a pass's end: the next pass from the pool's first entry; its bytes sent
    sd      t0, NodeApi_slot(s4)
    mv      a0, s4
    call    lantern_node_api_pool_advance
    ld      t0, (NodeEvent_api_bytes + 16)(s3)
    beqz    t0, 12b
11: ld      a1, (NodeEvent_api_bytes + 16)(s3)  # the chunk in a SEND
    addi    a1, a1, (56 + 7)
    andi    a1, a1, -8
    li      a0, NODE_ACT_API_SEND
    call    lantern_node_act
    mv      s7, a0
    ld      t0, NodeApi_connection(s4)
    sd      t0, 16(s7)
    srli    t0, s8, 10                      # last: API_STREAM_DONE
    andi    t0, t0, 1
    sd      t0, 24(s7)
    ld      t0, 0(s7)
    addi    t0, t0, -32
    sd      t0, 32(s7)
    li      t0, 24
    sd      t0, 40(s7)
    ld      a2, (NodeEvent_api_bytes + 16)(s3)
    sd      a2, 48(s7)
    addi    a0, s7, 56
    ld      t0, (NodeEvent_api_bytes + 8)(s3)
    addi    a1, s3, NodeEvent_api_bytes
    add     a1, a1, t0
    call    lantern_copy
    ld      t0, 48(s7)                      # zero bytes to the size
    addi    a0, s7, 56
    add     a0, a0, t0
    ld      a1, 0(s7)
    addi    a1, a1, -56
    sub     a1, a1, t0
    ZERO_SPAN a0, a1, (88)
    srli    t0, s8, 10                      # not the last: the next chunk at the next API_SENT
    andi    t0, t0, 1
    beqz    t0, 99f
    andi    t0, s8, API_STREAM_CLOSE
    beqz    t0, 90f
    j       60f
50: andi    t0, s8, API_STREAM_STARTED      # another result: before API_STREAM_STARTED the error 500, after it a CLOSE
    bnez    t0, 60f
    ld      a0, NodeApi_connection(s4)
    li      a1, 0
    li      a2, 500
    li      a3, API_BODY_ERROR
    andi    a4, s8, API_R_CLOSE             # API_STREAM_CLOSE is API_R_CLOSE; HTTP/1.0 kept open says so
    bnez    a4, 51f
    andi    t0, s8, API_STREAM_HTTP10
    beqz    t0, 51f
    li      a4, API_R_KEEP
51: call    lantern_node_api_send
    j       90f
60: li      a0, NODE_ACT_API_CLOSE
    li      a1, NODE_ACT_API_CLOSE_SIZE
    call    lantern_node_act
    ld      t0, NodeApi_connection(s4)
    sd      t0, 16(a0)
90: mv      a0, s4
    call    lantern_node_api_end
99: LEAVE 0
END_FUNCTION lantern_node_api_chunk_done

/* The name of the fork a0 joins the response. */
LOCAL_FUNCTION lantern_api_fork_name
    UNWIND_END_PROLOGUE
    ADDRESS t0, api_forks
    slli    a0, a0, 4
    add     a0, t0, a0
    lbu     a1, 0(a0)
    addi    a0, a0, 1
    j       lantern_api_put
END_FUNCTION lantern_api_fork_name

/*
 * The head of a streamed answer (beacon-api.md, lantern_node_api_event) for the flags at NodeEvent_api + 8
 * of the event s5 and the fork of the entry s4: with Content-Length a0, or for a0 = 2^64 - 1
 * Transfer-Encoding: chunked when API_STREAM_CHUNKED is set, else neither. Locals: a0.
 */
LOCAL_FUNCTION lantern_api_stream_head
    FRAME 16
    sd      a0, 0(sp)
    API_LIT api_ok
    ld      t0, (NodeEvent_api + 8)(s5)
    andi    t0, t0, API_STREAM_SSZ
    beqz    t0, 1f
    API_LIT api_octet
    j       2f
1:  API_LIT api_type
2:  ld      t0, NodeApi_op(s4)              # Eth-Consensus-Version: of getBlockV2 and getStateV2
    li      t1, API_OP_PRODUCE_BLOCK_V3
    beq     t0, t1, 23f
    li      t1, API_OP_GET_BLOCK_V2
    beq     t0, t1, 21f
    li      t1, API_OP_GET_BLOCK_ATTESTATIONS_V2
    beq     t0, t1, 21f
    li      t1, API_OP_GET_BLINDED_BLOCK
    beq     t0, t1, 21f
    li      t1, API_OP_GET_SIGNED_EXECUTION_PAYLOAD_ENVELOPE
    beq     t0, t1, 21f
    li      t1, API_OP_GET_EXECUTION_PAYLOAD_ENVELOPE
    beq     t0, t1, 21f
    li      t1, API_OP_GET_STATE_V2
    beq     t0, t1, 21f
    li      t1, API_OP_GET_POOL_ATTESTER_SLASHINGS_V2
    beq     t0, t1, 21f
    li      t1, API_OP_GET_POOL_ATTESTATIONS_V2
    beq     t0, t1, 21f
    li      t1, API_OP_GET_AGGREGATED_ATTESTATION_V2
    beq     t0, t1, 21f
    li      t1, API_OP_GET_POOL_PAYLOAD_ATTESTATIONS
    beq     t0, t1, 21f
    li      t1, API_OP_GET_PROPOSER_PREFERENCES
    beq     t0, t1, 21f
    li      t1, API_OP_GET_BLOB_SIDECARS
    beq     t0, t1, 21f
    li      t1, API_OP_GET_DEBUG_DATA_COLUMN_SIDECARS
    beq     t0, t1, 21f
    addi    t1, t0, -API_OP_GET_PENDING_CONSOLIDATIONS  # and of the pending lists
    li      t2, 2
    bleu    t1, t2, 21f
    addi    t1, t0, -API_OP_GET_BUILDER_PENDING_PAYMENTS
    li      t2, 1
    bgtu    t1, t2, 22f
21: API_LIT api_version
    ld      a0, NodeApi_fork(s4)
    call    lantern_api_fork_name
    API_LIT api_crlf
    j       22f
    /* produceBlockV3: and its three headers */
23: API_LIT api_version
    ld      a0, NodeApi_fork(s4)
    call    lantern_api_fork_name
    API_LIT api_crlf
    ld      t0, NodeApi_flags(s4)           # blinded with API_STREAM_PRODUCE_BLINDED; produceBlockV4: included
    li      t1, API_STREAM_PRODUCE_V4
    and     t1, t0, t1
    bnez    t1, 233f
    li      t1, API_STREAM_PRODUCE_BLINDED
    and     t0, t0, t1
    bnez    t0, 231f
    API_LIT api_h_blinded
    j       232f
231: API_LIT api_h_blinded_true
    j       232f
233: li     t1, API_STREAM_PRODUCE_INCLUDED
    and     t0, t0, t1
    bnez    t0, 234f
    API_LIT api_h_included
    j       232f
234: API_LIT api_h_included_true
232: addi   a0, s4, NodeApi_root
    call    lantern_api_dec256
    API_LIT api_h_block_value
    ld      a0, NodeApi_filter_slot(s4)
    call    lantern_api_wei
    API_LIT api_crlf
22: ld      a0, 0(sp)
    li      t0, -1
    beq     a0, t0, 3f
    API_LIT api_length
    ld      a0, 0(sp)
    call    lantern_api_dec
    API_LIT api_crlf
    j       4f
3:  ld      t0, (NodeEvent_api + 8)(s5)
    andi    t0, t0, API_STREAM_CHUNKED
    beqz    t0, 4f
    API_LIT api_chunked
4:  ld      t0, (NodeEvent_api + 8)(s5)
    andi    t1, t0, API_STREAM_CLOSE
    beqz    t1, 5f
    API_LIT api_close
    j       6f
5:  andi    t1, t0, API_STREAM_HTTP10
    beqz    t1, 6f
    API_LIT api_keep
6:  API_LIT api_crlf
    UNFRAME 16
END_FUNCTION lantern_api_stream_head

/* The 4 lower case hex digits of a0 at a1. Uses t0-t2, a0, a2. */
LOCAL_FUNCTION lantern_api_hex4
    UNWIND_END_PROLOGUE
    ADDRESS t0, api_hex
    li      t2, 3
1:  andi    t1, a0, 15
    add     t1, t0, t1
    lbu     t1, 0(t1)
    add     a2, a1, t2
    sb      t1, 0(a2)
    srli    a0, a0, 4
    addi    t2, t2, -1
    bgez    t2, 1b
    ret
END_FUNCTION lantern_api_hex4

/*
 * The JSON of the entry s4's SSZ bytes s3 from the cursor at NodeEvent_api + 16 of the event s5,
 * at the writer's cursor s6 up to s8 less a byte, through the event's ByteList at
 * NodeEvent_api_bytes whose bytes start at s10; then } once it is whole. a0 = 1 when whole, 0
 * when more is to come, 2 for bytes that are no encoding.
 */
LOCAL_FUNCTION lantern_api_stream_json
    FRAME 0
    ld      t0, NodeApi_op(s4)              # a pool stream: its entries
    li      t1, API_OP_GET_POOL_VOLUNTARY_EXITS
    beq     t0, t1, 4f
    li      t1, API_OP_GET_POOL_PROPOSER_SLASHINGS
    beq     t0, t1, 4f
    li      t1, API_OP_GET_POOL_ATTESTER_SLASHINGS_V2
    beq     t0, t1, 4f
    li      t1, API_OP_GET_POOL_ATTESTATIONS_V2
    beq     t0, t1, 4f
    li      t1, API_OP_GET_PROPOSER_PREFERENCES
    beq     t0, t1, 4f
    li      t1, API_OP_GET_POOL_BLS_TO_EXECUTION_CHANGES
    bne     t0, t1, 3f
4:  call    lantern_api_pool_json
    UNFRAME 0
3:  ld      t0, NodeApi_op(s4)
    li      t1, API_OP_GET_POOL_PAYLOAD_ATTESTATIONS
    bne     t0, t1, 38f
    call    lantern_api_ptc_json
    UNFRAME 0
38: ld      t0, NodeApi_op(s4)
    li      t1, API_OP_GET_BLOCK_HEADERS
    bne     t0, t1, 32f
    call    lantern_api_headers_json
    UNFRAME 0
32: ld      t0, NodeApi_op(s4)
    li      t1, API_OP_GET_BLOBS            # the blob stream: the sidecar s3, the versioned hashes a1
    bne     t0, t1, 35f
    call    lantern_api_blob_body
    UNFRAME 0
35: li      t1, API_OP_GET_BLOB_SIDECARS
    beq     t0, t1, 33f
    li      t1, API_OP_GET_DEBUG_DATA_COLUMN_SIDECARS
    bne     t0, t1, 34f
33: call    lantern_api_sidecar_body
    UNFRAME 0
34: ld      t0, NodeApi_op(s4)              # the pending streams: their items, of the state s3
    addi    t1, t0, -API_OP_GET_PENDING_CONSOLIDATIONS
    li      t2, 2
    bleu    t1, t2, 783f
    addi    t1, t0, -API_OP_GET_BUILDER_PENDING_PAYMENTS
    li      t2, 1
    bgtu    t1, t2, 31f
783: call   lantern_api_pending_json
    UNFRAME 0
31: ld      t0, NodeApi_op(s4)              # the validator streams: their items, of the state s3
    li      t1, API_OP_GET_BLOCK_V2
    beq     t0, t1, 1f
    li      t1, API_OP_PRODUCE_BLOCK_V3
    beq     t0, t1, 1f
    li      t1, API_OP_GET_AGGREGATED_ATTESTATION_V2
    beq     t0, t1, 1f
    li      t1, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    beq     t0, t1, 1f
    li      t1, API_OP_GET_BLOCK_ATTESTATIONS_V2
    beq     t0, t1, 1f
    li      t1, API_OP_GET_BLINDED_BLOCK
    beq     t0, t1, 1f
    li      t1, API_OP_GET_SIGNED_EXECUTION_PAYLOAD_ENVELOPE
    beq     t0, t1, 1f
    li      t1, API_OP_GET_EXECUTION_PAYLOAD_ENVELOPE
    beq     t0, t1, 1f
    li      t1, API_OP_GET_STATE_V2
    beq     t0, t1, 1f
    li      t1, API_OP_GET_ATTESTATIONS_REWARDS
    beq     t0, t1, 35f
    li      t1, API_OP_GET_EPOCH_COMMITTEES
    beq     t0, t1, 2f
    li      t1, API_OP_GET_STATE_BUILDERS
    beq     t0, t1, 36f
    call    lantern_api_validators_json
    UNFRAME 0
35: call    lantern_api_rewards_json
    UNFRAME 0
2:  call    lantern_api_committees_json
    UNFRAME 0
36: call    lantern_api_builders_json
    UNFRAME 0
1:  addi    t0, s5, NodeEvent_api_bytes     # the ByteList: its room to s8 - 1, its bytes to s6
    addi    t1, s8, -1
    sub     t1, t1, t0
    sd      t1, 0(t0)
    li      t1, 24
    sd      t1, 8(t0)
    sub     t1, s6, s10
    sd      t1, 16(t0)
    ld      t1, NodeApi_op(s4)
    addi    t1, t1, -API_OP_GET_STATE_V2
    seqz    a0, t1                          # NODE_JSON_STATE, else NODE_JSON_BLOCK; NODE_JSON_ATTESTATIONS of a block's
    ld      t1, NodeApi_op(s4)
    li      t2, API_OP_GET_BLOCK_ATTESTATIONS_V2
    bne     t1, t2, 121f
    li      a0, NODE_JSON_ATTESTATIONS
121: li     t2, API_OP_GET_BLINDED_BLOCK
    bne     t1, t2, 122f
    li      a0, NODE_JSON_BLINDED_BLOCK
122: li     t2, API_OP_GET_SIGNED_EXECUTION_PAYLOAD_ENVELOPE
    bne     t1, t2, 126f
    li      a0, NODE_JSON_ENVELOPE
126: li     t2, API_OP_GET_EXECUTION_PAYLOAD_ENVELOPE
    bne     t1, t2, 127f
    li      a0, NODE_JSON_EXECUTION_PAYLOAD_ENVELOPE
127: li     t2, API_OP_GET_AGGREGATED_ATTESTATION_V2
    bne     t1, t2, 123f
    li      a0, NODE_JSON_ATTESTATION
123: li     t2, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    bne     t1, t2, 124f
    li      a0, NODE_JSON_SYNC_CONTRIBUTION
124: li     t2, API_OP_PRODUCE_BLOCK_V3      # produceBlockV3: the block, from deneb its BlockContents
    bne     t1, t2, 125f
    li      a0, NODE_JSON_BEACON_BLOCK
    ld      t2, NodeApi_fork(s4)
    li      t3, FORK_DENEB
    bltu    t2, t3, 1241f
    li      a0, NODE_JSON_BLOCK_CONTENTS
1241: ld    t2, NodeApi_flags(s4)           # a blinded block: its BlindedBeaconBlock
    li      t3, API_STREAM_PRODUCE_BLINDED
    and     t3, t2, t3
    beqz    t3, 1242f
    li      a0, NODE_JSON_BLINDED_BEACON_BLOCK
1242: li    t3, API_STREAM_PRODUCE_V4 | API_STREAM_PRODUCE_INCLUDED  # produceBlockV4 without include_payload: its BeaconBlock
    and     t2, t2, t3
    li      t3, API_STREAM_PRODUCE_V4
    bne     t2, t3, 125f
    li      a0, NODE_JSON_BEACON_BLOCK
125:
    mv      a1, s3
    addi    a2, s5, (NodeEvent_api + 16)
    addi    a3, s5, NodeEvent_api_bytes
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_json
    ld      t0, (NodeEvent_api_bytes + 16)(s5)
    add     s6, s10, t0
    li      t0, LANTERN_JSON_MORE
    beq     a0, t0, 8f
    bnez    a0, 7f
    API_LIT api_end1
    li      a0, 1
    UNFRAME 0
7:  li      a0, 2
    UNFRAME 0
8:  li      a0, 0
    UNFRAME 0
END_FUNCTION lantern_api_stream_json

/*
 * (node a0, work a1, data a2, scratch a3, event a4, room a5, state_a a6) -> a0: a
 * NODE_WORK_API_CHUNK of lantern_node_run (node.md): the next chunk of the NodeApi entry at the
 * work's arg, from the SSZ bytes in data, or for a validator stream from state_a and the ids in
 * data, at NodeEvent_api of the event, whose buffer has room bytes. s3 data (a validator stream's
 * state once its selection is made), s4 the entry, s5 the event; the writer's s6-s9 (lantern_api_put); s10
 * where the chunk's bytes start. Locals: L the end of the chunk's room, L+8 the SSZ bytes, L+16
 * their count, L+24 the body's start, L+32 the head's bytes, L+40 1 for a validator stream, L+48
 * state_a, L+56 the scratch, L+64 the node, L+72 a view of an envelope.
 */
LOCAL_FUNCTION lantern_node_api_chunk_run
    ENTER (NODE_FORK_LOCALS + 96)
    mv      s3, a2
    mv      s5, a4
    sd      a6, (L + 48)(sp)
    sd      a3, (L + 56)(sp)
    sd      a0, (L + 64)(sp)
    ld      t0, NodeAction_arg(a1)          # the entry
    PART    t1, t2, a0, Node_api
    bgeu    t0, t2, 98f
    li      t3, NodeApi__mem
    mul     t0, t0, t3
    add     s4, t1, t0
    ld      t0, NodeApi_connection(s4)
    beqz    t0, 98f
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_GET_BLOCK_V2
    beq     t0, t1, 1f
    li      t1, API_OP_GET_BLOCK_ATTESTATIONS_V2
    beq     t0, t1, 1f
    li      t1, API_OP_GET_BLINDED_BLOCK
    beq     t0, t1, 1f
    li      t1, API_OP_GET_SIGNED_EXECUTION_PAYLOAD_ENVELOPE
    beq     t0, t1, 1f
    li      t1, API_OP_PRODUCE_BLOCK_V3
    beq     t0, t1, 1f
    li      t1, API_OP_GET_STATE_V2
    beq     t0, t1, 1f
    li      t1, API_OP_GET_EXECUTION_PAYLOAD_ENVELOPE
    bne     t0, t1, 107f
    beqz    s3, 98f                         # getExecutionPayloadEnvelope: a view of the envelope [o1, o2) of the BlockContents at L+72
    ld      t1, 8(s3)
    ld      t2, 16(s3)
    add     t1, s3, t1
    li      t3, 12
    bltu    t2, t3, 96f
    lwu     t3, 4(t1)
    lwu     t4, 8(t1)
    bltu    t4, t3, 96f
    bltu    t2, t4, 96f
    addi    t5, sp, (L + 72)
    add     t1, t1, t3
    sub     t1, t1, t5
    sub     t4, t4, t3
    add     t6, t1, t4
    sd      t6, 0(t5)
    sd      t1, 8(t5)
    sd      t4, 16(t5)
    mv      s3, t5
    j       1f
107: li     t2, 3                           # a pool stream (3): data 0 at its end
    li      t1, API_OP_GET_POOL_VOLUNTARY_EXITS
    beq     t0, t1, 103f
    li      t1, API_OP_GET_POOL_PROPOSER_SLASHINGS
    beq     t0, t1, 103f
    li      t1, API_OP_GET_POOL_ATTESTER_SLASHINGS_V2
    beq     t0, t1, 103f
    li      t1, API_OP_GET_POOL_ATTESTATIONS_V2
    beq     t0, t1, 103f
    li      t1, API_OP_GET_POOL_BLS_TO_EXECUTION_CHANGES
    beq     t0, t1, 103f
    li      t1, API_OP_GET_PROPOSER_PREFERENCES
    beq     t0, t1, 103f
    li      t2, 8                           # getPoolPayloadAttestations (8): a fold in passes, an item at each pass's end
    li      t1, API_OP_GET_POOL_PAYLOAD_ATTESTATIONS
    beq     t0, t1, 103f
    li      t2, 7                           # getAggregatedAttestationV2 and produceSyncCommitteeContribution (7): their fold, then their answer
    li      t1, API_OP_GET_AGGREGATED_ATTESTATION_V2
    beq     t0, t1, 103f
    li      t1, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    beq     t0, t1, 103f
    li      t2, 6                           # a sidecar stream (6): data 0 at its end
    li      t1, API_OP_GET_BLOB_SIDECARS
    beq     t0, t1, 103f
    li      t1, API_OP_GET_DEBUG_DATA_COLUMN_SIDECARS
    beq     t0, t1, 103f
    li      t1, API_OP_GET_BLOBS            # the blob stream: as a sidecar stream
    beq     t0, t1, 103f
    li      t2, 5                           # getBlockHeaders (5): an item of data or state, none at its end
    li      t1, API_OP_GET_BLOCK_HEADERS
    beq     t0, t1, 103f
    addi    t1, t0, -API_OP_GET_PENDING_CONSOLIDATIONS  # a pending stream (4): a state
    li      t2, 2
    bleu    t1, t2, 784f
    addi    t1, t0, -API_OP_GET_BUILDER_PENDING_PAYMENTS
    li      t2, 1
    bgtu    t1, t2, 104f
784: ld     t2, (L + 48)(sp)
    beqz    t2, 98f
    li      t2, 4
    j       103f
104: li     t1, API_OP_GET_ATTESTATIONS_REWARDS     # getAttestationsRewards and getStateBuilders: as a validator stream (1), of a state
    beq     t0, t1, 105f
    li      t1, API_OP_GET_STATE_BUILDERS
    bne     t0, t1, 106f
105: ld     t2, (L + 48)(sp)
    beqz    t2, 98f
    li      t2, 1
    j       103f
106: li     t1, API_OP_GET_STATE_VALIDATOR  # a validator stream: a state
    beq     t0, t1, 98f
    addi    t0, t0, -API_OP_GET_STATE_VALIDATORS
    li      t1, API_OP_GET_EPOCH_COMMITTEES - API_OP_GET_STATE_VALIDATORS
    bgtu    t0, t1, 98f
    ld      t2, (L + 48)(sp)
    beqz    t2, 98f
    li      t2, 1                           # a validator stream (1) or getEpochCommittees (2)
    bne     t0, t1, 103f
    li      t2, 2
103: sd     t2, (L + 40)(sp)
    j       101f
1:  beqz    s3, 98f
    sd      zero, (L + 40)(sp)
101: li     t0, NodeEvent_api_bytes + 24    # the chunk's room: at most NODE_API_CHUNK
    bltu    a5, t0, 97f
    sub     t0, a5, t0
    andi    t0, t0, -8
    li      t1, NODE_API_CHUNK
    bleu    t0, t1, 2f
    mv      t0, t1
2:  ld      t2, NodeApi_flags(s4)
    andi    t2, t2, API_STREAM_STARTED
    li      t1, NODE_API_FIRST_ROOM
    beqz    t2, 3f
    ld      t2, (L + 40)(sp)                # a validator stream: an item in every chunk
    beqz    t2, 104f
    li      t3, 3
    beq     t2, t3, 104f
    li      t3, 7
    bne     t2, t3, 3f
104: li     t1, 64
3:  bltu    t0, t1, 97f
    addi    s10, s5, (NodeEvent_api_bytes + 24)
    add     t0, s10, t0
    sd      t0, (L + 0)(sp)
    ld      t1, (L + 40)(sp)
    beqz    t1, 102f
    li      t2, 3
    beq     t1, t2, 5f
    li      t2, 5
    beq     t1, t2, 5f
    li      t2, 6
    beq     t1, t2, 5f
    li      t2, 7
    beq     t1, t2, 5f
    li      t2, 8
    beq     t1, t2, 5f
    ld      t1, (L + 48)(sp)                # the state at the entry's slot
    ld      t1, NODE_STATE_SLOT(t1)
    ld      t2, NodeApi_slot(s4)
    bne     t1, t2, 95f
    j       5f
102: ld     t0, 8(s3)                       # the SSZ bytes
    add     t0, s3, t0
    sd      t0, (L + 8)(sp)
    ld      t0, 16(s3)
    sd      t0, (L + 16)(sp)
    li      t1, 40                          # their slot: a state's at byte 40, a signed block's at 100
    ld      t2, NodeApi_op(s4)
    li      t3, API_OP_GET_STATE_V2
    beq     t2, t3, 4f
    li      t1, 100
    li      t3, API_OP_GET_SIGNED_EXECUTION_PAYLOAD_ENVELOPE
    bne     t2, t3, 43f
    li      t1, NODE_ENVELOPE_SLOT_END - 8  # an envelope's: its payload's slot_number, its block's slot
    j       4f
43: li      t3, API_OP_GET_EXECUTION_PAYLOAD_ENVELOPE
    bne     t2, t3, 44f
    li      t1, NODE_ENVELOPE_SLOT_END - 108    # an ExecutionPayloadEnvelope's: its payload's slot_number
    j       4f
44: li      t3, API_OP_PRODUCE_BLOCK_V3     # produceBlockV3: a block's at 0, from deneb at the BlockContents' offset of its block
    bne     t2, t3, 4f
    li      t1, 0
    ld      t3, NodeApi_flags(s4)           # a blinded block's at 0; produceBlockV4 without include_payload its block's
    li      t2, API_STREAM_PRODUCE_BLINDED
    and     t2, t3, t2
    bnez    t2, 4f
    li      t2, API_STREAM_PRODUCE_V4
    and     t2, t3, t2
    beqz    t2, 46f
    li      t2, API_STREAM_PRODUCE_INCLUDED
    and     t2, t3, t2
    beqz    t2, 4f
46: ld      t3, NodeApi_fork(s4)
    li      t2, FORK_DENEB
    bltu    t3, t2, 4f
    li      t2, 4
    bltu    t0, t2, 96f
    ld      t2, (L + 8)(sp)
    lwu     t1, 0(t2)
4:  addi    t2, t1, 8
    bltu    t0, t2, 96f
    ld      t2, (L + 8)(sp)
    add     t2, t2, t1
    lwu     t3, 0(t2)
    lwu     t2, 4(t2)
    slli    t2, t2, 32
    or      t2, t2, t3
    ld      t3, NodeApi_slot(s4)
    bne     t2, t3, 96f
    ld      t0, NodeApi_op(s4)              # getBlockAttestationsV2: the body's attestations, a ByteList at the end of scratch
    li      t1, API_OP_GET_BLINDED_BLOCK
    beq     t0, t1, 52f
    li      t1, API_OP_GET_BLOCK_ATTESTATIONS_V2
    bne     t0, t1, 5f
    ld      t4, (L + 8)(sp)
    ld      t5, (L + 16)(sp)
    lwu     t0, 0(t4)                       # the message
    addi    t1, t0, 84
    bgtu    t1, t5, 96f
    add     t1, t4, t0
    lwu     t2, 80(t1)                      # its body
    add     t0, t0, t2
    addi    t1, t0, 216
    bgtu    t1, t5, 96f
    add     t1, t4, t0
    lwu     t2, 208(t1)                     # the list: from attestations to deposits
    lwu     t3, 212(t1)
    bgtu    t2, t3, 96f
    add     t3, t0, t3
    bgtu    t3, t5, 96f
    add     t2, t0, t2
    sub     t3, t3, t2
    ld      t1, (L + 56)(sp)                # its bytes copied into a ByteList at the end of scratch
    ld      t0, 0(t1)
    addi    t5, t3, 24 + 7
    andi    t5, t5, -8
    bltu    t0, t5, 97f
    sub     t0, t0, t5
    add     t1, t1, t0
    sd      t5, 0(t1)
    li      t0, 24
    sd      t0, 8(t1)
    sd      t3, 16(t1)
    mv      s3, t1
    addi    a0, t1, 24
    add     a1, t4, t2
    mv      a2, t3
    call    lantern_copy
    j       5f
52: ld      a1, (L + 56)(sp)                # getBlindedBlock: lantern_node_blinded_block into a ByteList at the end of scratch, then its bytes
    ld      t0, 0(a1)
    ld      t1, (L + 16)(sp)
    addi    t1, t1, 24 + 1024 + 7
    andi    t1, t1, -8
    addi    t2, t1, 64
    bltu    t0, t2, 97f
    sub     t0, t0, t1
    sd      t0, 0(a1)
    add     a2, a1, t0
    sd      t1, 0(a2)
    mv      a0, s3
    mv      s3, a2
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_blinded_block
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 97f
    bnez    a0, 96f
    ld      t0, 8(s3)
    add     t0, s3, t0
    sd      t0, (L + 8)(sp)
    ld      t0, 16(s3)
    sd      t0, (L + 16)(sp)
5:  ld      t0, NodeApi_sent(s4)            # the entry's sent, flags and cursor go on in the event
    sd      t0, NodeEvent_api(s5)
    ld      t0, NodeApi_flags(s4)
    sd      t0, (NodeEvent_api + 8)(s5)
    addi    a0, s5, (NodeEvent_api + 16)
    addi    a1, s4, NodeApi_cursor
    li      a2, JSON_CURSOR_SIZE
    call    lantern_copy
    mv      s6, s10                         # the writer
    li      s7, 1
    ld      s8, (L + 0)(sp)
    li      s9, 0
    ld      t0, (L + 40)(sp)                # a validator stream: its selection; getEpochCommittees its count; then lantern_api_stream_json reads the state
    beqz    t0, 6f
    li      t1, 3
    beq     t0, t1, 67f
    li      t1, 4
    beq     t0, t1, 68f
    li      t1, 5
    beq     t0, t1, 69f
    li      t1, 6
    beq     t0, t1, 6f
    li      t1, 7
    beq     t0, t1, 70f
    li      t1, 8
    beq     t0, t1, 698f
    ld      a0, (L + 56)(sp)
    ld      a1, (L + 48)(sp)
    li      t1, 2
    beq     t0, t1, 63f
    mv      a2, s3
    call    lantern_node_api_validators_prep
    bnez    a0, 97f
    ld      t0, NodeApi_op(s4)              # getAttestationsRewards: the scratch after the bitmap at +592 of the cursor, the node's config at +584
    li      t1, API_OP_GET_ATTESTATIONS_REWARDS
    bne     t0, t1, 66f
    ld      a0, (L + 56)(sp)
    ld      t0, (L + 48)(sp)
    LDQ     t1, t0, NODE_STATE_VALIDATORS + 8
    addi    t1, t1, 63
    srli    t1, t1, 6
    slli    t1, t1, 3
    addi    t1, t1, 16
    ld      t2, 0(a0)
    bltu    t2, t1, 97f
    sub     t2, t2, t1
    add     t3, a0, t1
    sd      t2, 0(t3)
    ADDQ    t4, s5, NodeEvent_api + 16
    sd      t3, 592(t4)
    ld      t0, (L + 64)(sp)
    ADDQ    t0, t0, Node_config
    sd      t0, 584(t4)
    j       66f
68: addi    a0, s4, NodeApi_op              # a pending stream: its items; for SSZ their bytes and their count
    addi    a1, sp, L + 72
    call    lantern_api_pending_kind
    ld      a0, (L + 48)(sp)
    addi    a2, sp, L + 8
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_pending
    bnez    a0, 96f
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_GET_BUILDER_PENDING_PAYMENTS
    bgeu    t0, t1, 785f
    ld      t0, (L + 16)(sp)
    ld      t1, (L + 24)(sp)
    mul     t0, t0, t1
    sd      t0, (L + 16)(sp)
786: ld     s3, (L + 48)(sp)                # the state is what lantern_api_stream_json reads
    j       6f
785: ld     t0, (NodeEvent_api + 8)(s5)     # the builder lists as SSZ: their SSZ bytes, a ByteList at the end of scratch
    andi    t0, t0, API_STREAM_SSZ
    beqz    t0, 786b
    ld      t0, (L + 16)(sp)
    beqz    t0, 786b
    ld      t1, (L + 24)(sp)
    li      t0, 56
    li      t2, 52
    beq     t1, t0, 787f
    li      t2, 36
787: ld     t0, (L + 16)(sp)
    mul     t3, t0, t2
    ld      t1, (L + 56)(sp)
    ld      t0, 0(t1)
    addi    t5, t3, 24 + 7
    andi    t5, t5, -8
    addi    t4, t5, 64
    bltu    t0, t4, 97f
    sub     t0, t0, t5
    sd      t0, 0(t1)
    add     t1, t1, t0
    sd      t5, 0(t1)
    li      t0, 24
    sd      t0, 8(t1)
    sd      t3, 16(t1)
    addi    a0, t1, 24
    ld      a1, (L + 8)(sp)
    ld      t0, (L + 48)(sp)
    add     a1, t0, a1
    ld      a2, (L + 16)(sp)
    ld      a3, (L + 24)(sp)
    ld      t0, (L + 56)(sp)
    sub     t0, a0, t0                      # keep the encoded bytes' scratch-relative offset
    sd      t0, (L + 8)(sp)
    call    lantern_api_pending_ssz
    sd      a0, (L + 16)(sp)
    j       786b
69: ld      t0, (L + 48)(sp)                # getBlockHeaders: an item's header at the end of scratch, s3 its address
    or      t0, t0, s3
    beqz    t0, 6f
    ld      t1, (L + 56)(sp)
    ld      t2, 0(t1)
    li      t3, 208 + 64
    bltu    t2, t3, 97f
    addi    t2, t2, -208
    sd      t2, 0(t1)
    add     t2, t1, t2
    sd      t2, (L + 32)(sp)
    beqz    s3, 691f
    ld      t0, 16(s3)                      # of the bytes: lantern_node_block_header of the fork of their slot
    li      t1, 108
    bltu    t0, t1, 96f
    ld      t0, 8(s3)
    add     t0, s3, t0
    ld      a0, 100(t0)
    ld      a1, (L + 64)(sp)
    addi    a1, a1, Node_config
    NODE_FORK (L + 96)
    mv      t6, a0
    mv      a0, s3
    ld      a1, (L + 56)(sp)
    ld      a2, (L + 32)(sp)
    FORK_CALL node_block_header
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 97f
    bnez    a0, 96f
    j       693f
691: ld     a1, (L + 48)(sp)                # of the post-state: its latest_block_header, a zero signature
    ld      a0, (L + 32)(sp)
    ld      t0, NODE_STATE_HEADER(a1)
    sd      t0, 0(a0)
    addi    a0, a0, 8
    addi    a1, a1, NODE_STATE_HEADER + 8
    li      a2, 112 - 8
    call    lantern_copy
    ld      a0, (L + 32)(sp)
    addi    a0, a0, 112
    li      a1, 96
    ZERO_SPAN a0, a1, (NODE_FORK_LOCALS + 88 + 96)
    ld      t0, (L + 32)(sp)
    ld      t1, 48(t0)
    ld      t2, 56(t0)
    or      t1, t1, t2
    ld      t2, 64(t0)
    or      t1, t1, t2
    ld      t2, 72(t0)
    or      t1, t1, t2
    bnez    t1, 693f
    ld      t0, (L + 48)(sp)                # a zero state_root: the state's root
    ld      a0, NODE_STATE_SLOT(t0)
    ld      a1, (L + 64)(sp)
    addi    a1, a1, Node_config
    NODE_FORK (L + 96)
    mv      t6, a0
    ld      a0, (L + 48)(sp)
    ld      t0, (L + 64)(sp)
    LDQ     a1, t0, Node_config + CONFIG_STATE_CACHE
    ld      a2, (L + 56)(sp)
    ld      a3, (L + 32)(sp)
    addi    a3, a3, 48
    FORK_CALL state_root
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 97f
    bnez    a0, 96f
693: ld     s3, (L + 32)(sp)
    j       6f
63: ld      a2, (L + 64)(sp)
    call    lantern_node_api_committees_prep
    li      t0, 400
    beq     a0, t0, 64f
    bnez    a0, 97f
66: ld      s3, (L + 48)(sp)
    j       6f
67: beqz    s3, 6f                          # getPoolAttestationsV2 from electra: the Attestation of a SingleAttestation
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_GET_POOL_ATTESTATIONS_V2
    bne     t0, t1, 6f
    ld      t0, NodeApi_sent(s4)
    li      t1, FORK_ELECTRA
    bltu    t0, t1, 6f
    ld      a0, (L + 56)(sp)
    mv      a1, s3
    ld      a2, NodeApi_member(s4)
    call    lantern_node_pool_attestation
    li      t0, 1
    beq     a0, t0, 96f
    bgtu    a0, t0, 97f
    mv      s3, a1
    j       6f
70: ld      t0, (NodeEvent_api + 8)(s5)     # getAggregatedAttestationV2
    li      t1, API_STREAM_FOLD
    and     t1, t0, t1
    beqz    t1, 73f
    beqz    s3, 71f
    ld      a0, (L + 56)(sp)                # a fold of the entry: no bytes
    mv      a1, s3
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    beq     t0, t1, 74f
    call    lantern_node_api_fold
    j       75f
74: ld      a2, (L + 48)(sp)
    call    lantern_node_api_sync_fold
75: li      t0, 1
    beq     a0, t0, 96f
    bgtu    a0, t0, 97f
    ld      t0, (NodeEvent_api + 8)(s5)
    li      t1, API_STREAM_ITEM_DONE
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
    j       80f
71: li      t1, 404                         # the fold's end: none 404, optimistic 503, else the Attestation's bytes
    ld      t2, (NodeEvent_api + 16 + 32)(s5)
    beqz    t2, 72f
    li      t1, 503
    andi    t2, t0, API_STREAM_OPTIMISTIC
    bnez    t2, 72f
    mv      a0, s6
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    beq     t0, t1, 76f
    call    lantern_node_api_aggregate
    j       77f
76: call    lantern_node_api_contribution
77: bnez    a0, 96f
    add     s6, s6, a1
    j       80f
72: sd      t1, (L + 32)(sp)
    j       641f
73: beqz    s3, 96f                         # the answer: from the Attestation's bytes
    ld      t0, 8(s3)
    add     t0, s3, t0
    sd      t0, (L + 8)(sp)
    ld      t0, 16(s3)
    sd      t0, (L + 16)(sp)
    j       6f
698: ld     a0, (L + 56)(sp)                # getPoolPayloadAttestations: an entry folds, no bytes
    beqz    s3, 699f
    mv      a1, s3
    ld      a2, (L + 48)(sp)
    ld      a3, (L + 64)(sp)
    call    lantern_node_api_ptc_fold
    li      t0, 1
    beq     a0, t0, 96f
    bgtu    a0, t0, 97f
    ld      t0, (NodeEvent_api + 8)(s5)
    li      t1, API_STREAM_ITEM_DONE
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
    j       80f
699: call   lantern_node_api_ptc_pass       # a pass's end: its item, s3 its bytes or 0, the answer's next bytes;
    bnez    a0, 97f                         # none before API_STREAM_STARTED with no item and more passes
    mv      s3, a1
    bnez    s3, 6f
    ld      t0, (NodeEvent_api + 16 + 48)(s5)
    andi    t0, t0, 4
    bnez    t0, 6f
    ld      t0, (NodeEvent_api + 8)(s5)
    andi    t0, t0, API_STREAM_STARTED
    bnez    t0, 6f
    j       80f
64: li      t0, 400                         # an index past the count: the error 400 is the answer
    sd      t0, (L + 32)(sp)
641: addi   a1, s5, NodeEvent_api_bytes     # the error of L + 32 is the answer
    ld      t0, (L + 0)(sp)
    sub     t0, t0, a1
    sd      t0, 0(a1)
    ld      t0, (NodeEvent_api + 8)(s5)
    andi    a4, t0, API_R_CLOSE
    bnez    a4, 65f
    andi    t1, t0, API_STREAM_HTTP10
    beqz    t1, 65f
    li      a4, API_R_KEEP
65: li      a0, 0
    ld      a2, (L + 32)(sp)
    li      a3, API_BODY_ERROR
    call    lantern_api_respond
    bnez    a0, 97f
    ld      t0, (NodeEvent_api_bytes + 16)(s5)
    add     s6, s10, t0
    ld      t0, (NodeEvent_api + 8)(s5)
    ori     t0, t0, (API_STREAM_STARTED | API_STREAM_DONE)
    sd      t0, (NodeEvent_api + 8)(s5)
    j       80f
6:  ld      t0, (NodeEvent_api + 8)(s5)
    andi    t1, t0, API_STREAM_SSZ
    beqz    t1, 30f
    ld      t2, (L + 40)(sp)
    li      t3, 6                           # a sidecar stream, a pool stream and getPoolPayloadAttestations: SSZ as a JSON answer
    beq     t2, t3, 30f
    li      t3, 3
    beq     t2, t3, 30f
    li      t3, 8
    beq     t2, t3, 30f
    li      t3, 4                           # a pending stream: its SSZ bytes as getStateV2's
    beq     t2, t3, 601f
    li      t3, 7                           # getAggregatedAttestationV2: the Attestation's SSZ bytes
    beq     t2, t3, 601f
    bnez    t2, 60f
601: andi   t1, t0, API_STREAM_STARTED
    bnez    t1, 11f
    ld      a0, (L + 16)(sp)                # SSZ: the head first, with Content-Length
    call    lantern_api_stream_head
11: ld      a2, (L + 16)(sp)                # then the bytes from sent, as many as fit
    ld      t0, NodeEvent_api(s5)
    sub     a2, a2, t0
    sub     t1, s8, s6
    bleu    a2, t1, 12f
    mv      a2, t1
12: ld      a1, (L + 8)(sp)
    ld      t1, (L + 40)(sp)
    li      t2, 4
    bne     t1, t2, 122f
    beqz    a2, 123f                         # do not resolve an empty pending view
    ld      t1, NodeApi_op(s4)
    li      t2, API_OP_GET_BUILDER_PENDING_PAYMENTS
    bgeu    t1, t2, 121f
    ld      t1, (L + 48)(sp)                # the pending list is in this chunk's state
    j       120f
121: ld     t1, (L + 56)(sp)                # the encoded builder list is in this chunk's scratch
120: add    a1, t1, a1
122: add    a1, a1, t0
    add     t0, t0, a2
    sd      t0, NodeEvent_api(s5)
    mv      a0, s6
    add     s6, s6, a2
    call    lantern_copy
123: ld     t0, (NodeEvent_api + 8)(s5)
    ori     t0, t0, API_STREAM_STARTED
    ld      t1, NodeEvent_api(s5)
    ld      t2, (L + 16)(sp)
    bne     t1, t2, 13f
    ori     t0, t0, API_STREAM_DONE
13: sd      t0, (NodeEvent_api + 8)(s5)
    j       80f
60: andi    t1, t0, API_STREAM_STARTED      # the identities as SSZ: Content-Length of 64 bytes each
    bnez    t1, 61f
    ld      a0, (NodeEvent_api + 16 + 40)(s5)
    slli    a0, a0, 6
    call    lantern_api_stream_head
61: call    lantern_api_validators_json
    ld      t0, (NodeEvent_api + 8)(s5)
    ori     t0, t0, API_STREAM_STARTED
    beqz    a0, 62f
    ori     t0, t0, API_STREAM_DONE
62: sd      t0, (NodeEvent_api + 8)(s5)
    j       80f
30: andi    t1, t0, API_STREAM_STARTED      # JSON, the first chunk: the body after room for the head
    bnez    t1, 40f
    addi    s6, s10, API_HEAD_ROOM
    ld      t1, NodeApi_op(s4)
    li      t2, API_OP_PRODUCE_BLOCK_V3
    bne     t1, t2, 301f
    addi    s6, s6, API_PRODUCE_HEAD_ROOM
301: sd     s6, (L + 24)(sp)
    ld      s8, (L + 0)(sp)
    addi    s8, s8, -7                      # room for CRLF and the last chunk
    ld      t0, (L + 40)(sp)
    beqz    t0, 35f
    li      t1, 6                           # a sidecar stream: as JSON the pending streams' head; as SSZ none
    bne     t0, t1, 393f
    ld      t2, (NodeEvent_api + 8)(s5)
    andi    t2, t2, API_STREAM_SSZ
    bnez    t2, 36f
    ld      t2, NodeApi_op(s4)              # getBlobs: as the validator streams
    li      t3, API_OP_GET_BLOBS
    beq     t2, t3, 38f
    j       392f
393: li     t1, 4
    beq     t0, t1, 392f
    li      t1, 7                           # getAggregatedAttestationV2: {"version":"<fork>","data":
    bne     t0, t1, 394f
    ld      t1, NodeApi_op(s4)
    li      t2, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    bne     t1, t2, 395f
    # produceSyncCommitteeContribution: {"data":
    API_LIT api_pe_data
    j       36f
395: API_LIT api_j_version
    ld      a0, NodeApi_fork(s4)
    call    lantern_api_fork_name
    API_LIT api_g_data
    j       36f
394: li     t1, 8                           # getPoolPayloadAttestations: as JSON as the V2 pool GETs, as SSZ no head
    bne     t0, t1, 396f
    ld      t1, (NodeEvent_api + 8)(s5)
    andi    t1, t1, API_STREAM_SSZ
    bnez    t1, 36f
    j       391f
396: li     t1, 3
    bne     t0, t1, 38f
    ld      t1, (NodeEvent_api + 8)(s5)     # a pool stream: as SSZ no head; {"data":[, the V2 GETs and
    andi    t1, t1, API_STREAM_SSZ          # getProposerPreferences {"version":"<fork>","data":[
    bnez    t1, 36f
    ld      t0, NodeApi_op(s4)
    li      t1, API_OP_GET_POOL_ATTESTER_SLASHINGS_V2
    beq     t0, t1, 391f
    li      t1, API_OP_GET_PROPOSER_PREFERENCES
    beq     t0, t1, 391f
    li      t1, API_OP_GET_POOL_ATTESTATIONS_V2
    bne     t0, t1, 39f
391: API_LIT api_j_version
    ld      a0, NodeApi_fork(s4)
    call    lantern_api_fork_name
    API_LIT api_p_version
    j       36f
39: API_LIT api_p_data
    j       36f
    /* the validator streams: {"execution_optimistic":…,"finalized":…,"data":[ */
38: API_LIT api_v_open
    ld      a0, (NodeEvent_api + 8)(s5)
    srli    a0, a0, 8
    andi    a0, a0, 1
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, (NodeEvent_api + 8)(s5)
    srli    a0, a0, 9
    andi    a0, a0, 1
    call    lantern_api_bool
    ld      t0, NodeApi_op(s4)              # getAttestationsRewards: ,"data":{"ideal_rewards":[
    li      t1, API_OP_GET_ATTESTATIONS_REWARDS
    bne     t0, t1, 381f
    API_LIT api_ar_open
    j       36f
381: API_LIT api_v_list
    j       36f
    /* the pending streams: {"version":"<fork>","execution_optimistic":…,"finalized":…,"data":[ */
392: API_LIT api_j_version
    ld      a0, NodeApi_fork(s4)
    call    lantern_api_fork_name
    API_LIT api_j_optimistic
    ld      a0, (NodeEvent_api + 8)(s5)
    srli    a0, a0, 8
    andi    a0, a0, 1
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, (NodeEvent_api + 8)(s5)
    srli    a0, a0, 9
    andi    a0, a0, 1
    call    lantern_api_bool
    API_LIT api_v_list
    j       36f
    /* {"version":"<fork>","execution_optimistic":…,"finalized":…,"data": */
35: ld      t0, NodeApi_op(s4)              # produceBlockV3: {"version":…,"execution_payload_blinded":false,…,"data":
    li      t1, API_OP_PRODUCE_BLOCK_V3
    bne     t0, t1, 351f
    API_LIT api_j_version
    ld      a0, NodeApi_fork(s4)
    call    lantern_api_fork_name
    ld      t0, NodeApi_flags(s4)           # blinded with API_STREAM_PRODUCE_BLINDED; produceBlockV4: included
    li      t1, API_STREAM_PRODUCE_V4
    and     t1, t0, t1
    bnez    t1, 3523f
    li      t1, API_STREAM_PRODUCE_BLINDED
    and     t0, t0, t1
    bnez    t0, 3521f
    API_LIT api_pb_head
    j       3522f
3521: API_LIT api_pb_head_true
    j       3522f
3523: li    t1, API_STREAM_PRODUCE_INCLUDED
    and     t0, t0, t1
    bnez    t0, 3524f
    API_LIT api_pi_head
    j       3522f
3524: API_LIT api_pi_head_true
3522: addi  a0, s4, NodeApi_root
    call    lantern_api_dec256
    API_LIT api_pb_block_value
    ld      a0, NodeApi_filter_slot(s4)
    call    lantern_api_wei
    API_LIT api_g_data
    j       36f
351: API_LIT api_j_version
    ld      a0, NodeApi_fork(s4)
    call    lantern_api_fork_name
    ld      t0, NodeApi_op(s4)              # getExecutionPayloadEnvelope: {"version":…,"data":
    li      t1, API_OP_GET_EXECUTION_PAYLOAD_ENVELOPE
    bne     t0, t1, 353f
    API_LIT api_g_data
    j       36f
353: API_LIT api_j_optimistic
    ld      a0, (NodeEvent_api + 8)(s5)
    srli    a0, a0, 8
    andi    a0, a0, 1
    call    lantern_api_bool
    API_LIT api_x_finalized
    ld      a0, (NodeEvent_api + 8)(s5)
    srli    a0, a0, 9
    andi    a0, a0, 1
    call    lantern_api_bool
    API_LIT api_j_data
36: ld      a1, (L + 48)(sp)            # state_a: the blob stream's versioned hashes
    ld      a2, (L + 56)(sp)            # builder scratch borrow
    call    lantern_api_stream_json
    li      t0, 3
    beq     a0, t0, 97f
    li      t0, 2
    beq     a0, t0, 96f
    ld      t0, (NodeEvent_api + 8)(s5)
    ori     t0, t0, API_STREAM_STARTED
    li      t1, -1                          # not whole: chunked, or for HTTP/1.0 no length and a close
    beqz    a0, 31f
    ori     t0, t0, API_STREAM_DONE         # whole: Content-Length
    ld      t1, (L + 24)(sp)
    sub     t1, s6, t1
    j       33f
31: andi    t2, t0, API_STREAM_HTTP10
    beqz    t2, 32f
    ori     t0, t0, API_STREAM_CLOSE
    j       33f
32: ori     t0, t0, API_STREAM_CHUNKED
33: sd      t0, (NodeEvent_api + 8)(s5)
    sd      t1, (L + 32)(sp)
    ld      t0, (L + 24)(sp)                # the body's bytes
    sub     t0, s6, t0
    sd      t0, (L + 16)(sp)
    li      s7, 0                           # the head's bytes: a pass that counts
    li      s6, 0
    ld      a0, (L + 32)(sp)
    call    lantern_api_stream_head
    add     a0, s10, s6                     # the body after the head, and a size line when chunked
    ld      t0, (NodeEvent_api + 8)(s5)
    andi    t0, t0, API_STREAM_CHUNKED
    beqz    t0, 34f
    addi    a0, a0, 6
34: ld      a1, (L + 24)(sp)
    ld      a2, (L + 16)(sp)
    add     t0, a0, a2
    sd      t0, (L + 24)(sp)                # now the body's end
    call    lantern_copy
    li      s7, 1                           # the head
    mv      s6, s10
    ld      s8, (L + 0)(sp)
    ld      a0, (L + 32)(sp)
    call    lantern_api_stream_head
    ld      t0, (NodeEvent_api + 8)(s5)
    andi    t0, t0, API_STREAM_CHUNKED
    beqz    t0, 37f
    ld      a0, (L + 16)(sp)                # chunked: the size line, then CRLF after the bytes
    mv      a1, s6
    call    lantern_api_hex4
    li      t0, 0x0d
    sb      t0, 4(s6)
    li      t0, 0x0a
    sb      t0, 5(s6)
    ld      s6, (L + 24)(sp)
    API_LIT api_crlf
    j       80f
37: ld      s6, (L + 24)(sp)
    j       80f
40: andi    t1, t0, API_STREAM_CHUNKED      # JSON, a later chunk; chunked: a size line, the bytes, CRLF
    beqz    t1, 45f
    addi    s6, s10, 6
    ld      s8, (L + 0)(sp)
    addi    s8, s8, -7
    ld      a1, (L + 48)(sp)
    ld      a2, (L + 56)(sp)            # builder scratch borrow
    call    lantern_api_stream_json
    li      t0, 3
    beq     a0, t0, 97f
    li      t0, 2
    beq     a0, t0, 96f
    sd      a0, (L + 32)(sp)
    sub     t0, s6, s10                     # no bytes: no chunk of them, the last chunk alone
    li      t1, 6
    bne     t0, t1, 41f
    mv      s6, s10
    ld      s8, (L + 0)(sp)
    beqz    a0, 80f
    API_LIT api_last_chunk
    j       44f
41: sub     a0, s6, s10
    addi    a0, a0, -6
    mv      a1, s10
    call    lantern_api_hex4
    li      t0, 0x0d
    sb      t0, 4(s10)
    li      t0, 0x0a
    sb      t0, 5(s10)
    ld      s8, (L + 0)(sp)
    API_LIT api_crlf
    ld      t0, (L + 32)(sp)
    beqz    t0, 80f
    API_LIT api_last_chunk
    j       44f
45: ld      a1, (L + 48)(sp)            # HTTP/1.0: the bytes alone
    ld      a2, (L + 56)(sp)            # builder scratch borrow
    call    lantern_api_stream_json
    li      t0, 3
    beq     a0, t0, 97f
    li      t0, 2
    beq     a0, t0, 96f
    beqz    a0, 80f
44: ld      t0, (NodeEvent_api + 8)(s5)
    ori     t0, t0, API_STREAM_DONE
    sd      t0, (NodeEvent_api + 8)(s5)
80: sub     t0, s6, s10                     # the chunk's ByteList; the event's size covers it
    addi    t1, t0, (24 + 7)
    andi    t1, t1, -8
    sd      t1, NodeEvent_api_bytes(s5)
    li      t2, 24
    sd      t2, (NodeEvent_api_bytes + 8)(s5)
    sd      t0, (NodeEvent_api_bytes + 16)(s5)
    addi    t2, t1, NodeEvent_api_bytes
    sd      t2, 0(s5)
    mv      a0, s6
    addi    a1, t1, -24
    sub     a1, a1, t0
    ZERO_SPAN a0, a1, (NODE_FORK_LOCALS + 88 + 96)
    li      a0, LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + 96)
95: li      t0, LANTERN_INVALID_SLOT        # a state at another slot
    j       94f
96: li      t0, LANTERN_INVALID_ENCODING    # bytes that are no encoding of the type
94: sd      t0, NodeEvent_result(s5)
    li      t0, NODE_EV_WORK_DONE_SIZE
    sd      t0, 0(s5)
    li      a0, LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + 96)
97: li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + 96)
98: li      a0, LANTERN_INVALID_EVENT
    LEAVE (NODE_FORK_LOCALS + 96)
END_FUNCTION lantern_node_api_chunk_run

# ---------------------------------------------------------------- The pools (beacon-api.md, node.md)

/*
 * (scratch a0, the ByteList a1 of a SingleAttestation, member a2) -> a0: the electra Attestation
 * of it as a ByteList at the end of scratch, at a1 (node.md, NODE_WORK_API_CHUNK, the pool
 * streams): aggregation_bits of the length member / 2^16 with the bit of the place member % 2^16,
 * data, signature, committee_bits with the bit of committee_index. a0 = 0; 1 for bytes of another
 * size, a place not below the length, a length above MAX_VALIDATORS_PER_COMMITTEE or a
 * committee_index not below MAX_COMMITTEES_PER_SLOT; 2 for a scratch without
 * NODE_POOL_ATTESTATION_ROOM bytes. Locals: the ByteList, the SingleAttestation, the committee
 * index, the place, the length.
 */
LOCAL_FUNCTION lantern_node_pool_attestation
    FRAME 48
    ld      t0, 16(a1)
    li      t1, 240
    bne     t0, t1, 81f
    ld      t0, 8(a1)
    add     t0, a1, t0
    ld      t1, 0(t0)
    li      t2, MAX_COMMITTEES_PER_SLOT
    bgeu    t1, t2, 81f
    slli    t2, a2, 48
    srli    t2, t2, 48
    srli    t3, a2, 16
    li      t4, MAX_VALIDATORS_PER_COMMITTEE
    bgtu    t3, t4, 81f
    bgeu    t2, t3, 81f
    ld      t4, 0(a0)
    li      t5, NODE_POOL_ATTESTATION_ROOM
    bltu    t4, t5, 82f
    add     t4, a0, t4
    sub     t4, t4, t5
    sd      t4, 0(sp)
    sd      t0, 8(sp)
    sd      t1, 16(sp)
    sd      t2, 24(sp)
    sd      t3, 32(sp)
    addi    a0, t4, 24
    li      a1, NODE_POOL_ATTESTATION_ROOM - 24
    ZERO_ALIGNED a0, a1, (8 + 48)
    ld      t4, 0(sp)                       # its head: size, offset 24, count
    li      t0, NODE_POOL_ATTESTATION_ROOM
    sd      t0, 0(t4)
    li      t0, 24
    sd      t0, 8(t4)
    ld      t0, 32(sp)
    srli    t0, t0, 3
    addi    t0, t0, NODE_POOL_ATTESTATION_FIXED + 1
    sd      t0, 16(t4)
    li      t0, NODE_POOL_ATTESTATION_FIXED # the offset of aggregation_bits, data and signature
    sw      t0, 24(t4)
    addi    a0, t4, 28
    ld      a1, 8(sp)
    addi    a1, a1, 16
    li      a2, 128 + 96
    call    lantern_copy
    ld      t4, 0(sp)
    ld      t1, 16(sp)                      # committee_bits
    srli    t0, t1, 3
    andi    t1, t1, 7
    li      t2, 1
    sll     t2, t2, t1
    add     t0, t4, t0
    sb      t2, (24 + 4 + 128 + 96)(t0)
    addi    t4, t4, 24 + NODE_POOL_ATTESTATION_FIXED    # aggregation_bits: the place, then the length's bit
    ld      t1, 24(sp)
    srli    t0, t1, 3
    andi    t1, t1, 7
    li      t2, 1
    sll     t2, t2, t1
    add     t0, t4, t0
    lbu     t3, 0(t0)
    or      t3, t3, t2
    sb      t3, 0(t0)
    ld      t1, 32(sp)
    srli    t0, t1, 3
    andi    t1, t1, 7
    li      t2, 1
    sll     t2, t2, t1
    add     t0, t4, t0
    lbu     t3, 0(t0)
    or      t3, t3, t2
    sb      t3, 0(t0)
    ld      a1, 0(sp)
    li      a0, 0
    UNFRAME 48
81: li      a0, 1
    UNFRAME 48
82: li      a0, 2
    UNFRAME 48
END_FUNCTION lantern_node_pool_attestation

/* a0 = the new id of a NODE_ACT_BYTES_PUT of the 8 bytes at a0. Locals: a ByteList head whose offset reaches them. */
LOCAL_FUNCTION lantern_node_api_put8
    FRAME 32
    sub     t0, a0, sp
    li      t1, 8
    sd      t1, 0(sp)
    sd      t0, 8(sp)
    sd      t1, 16(sp)
    mv      a0, sp
    call    lantern_node_put
    UNFRAME 32
END_FUNCTION lantern_node_api_put8

/* a0 = the gossip topic of the pool POST a0, or 0. Uses t0, t1. */
LOCAL_FUNCTION lantern_node_submit_topic
    UNWIND_END_PROLOGUE
    mv      t0, a0
    li      a0, GOSSIP_VOLUNTARY_EXIT
    li      t1, API_OP_SUBMIT_POOL_VOLUNTARY_EXIT
    beq     t0, t1, 9f
    li      a0, GOSSIP_PROPOSER_SLASHING
    li      t1, API_OP_SUBMIT_POOL_PROPOSER_SLASHINGS
    beq     t0, t1, 9f
    li      a0, GOSSIP_ATTESTER_SLASHING
    li      t1, API_OP_SUBMIT_POOL_ATTESTER_SLASHINGS_V2
    beq     t0, t1, 9f
    li      a0, GOSSIP_BLS_TO_EXECUTION_CHANGE
    li      t1, API_OP_SUBMIT_POOL_BLS_TO_EXECUTION_CHANGE
    beq     t0, t1, 9f
    li      a0, GOSSIP_BEACON_ATTESTATION
    li      t1, API_OP_SUBMIT_POOL_ATTESTATIONS_V2
    beq     t0, t1, 9f
    li      a0, GOSSIP_BEACON_AGGREGATE_AND_PROOF
    li      t1, API_OP_PUBLISH_AGGREGATE_AND_PROOFS_V2
    beq     t0, t1, 9f
    li      a0, GOSSIP_SYNC_COMMITTEE
    li      t1, API_OP_SUBMIT_POOL_SYNC_COMMITTEE_SIGNATURES
    beq     t0, t1, 9f
    li      a0, GOSSIP_SYNC_COMMITTEE_CONTRIBUTION_AND_PROOF
    li      t1, API_OP_PUBLISH_CONTRIBUTION_AND_PROOFS
    beq     t0, t1, 9f
    li      a0, GOSSIP_PAYLOAD_ATTESTATION_MESSAGE
    li      t1, API_OP_SUBMIT_PAYLOAD_ATTESTATION_MESSAGES
    beq     t0, t1, 9f
    li      a0, GOSSIP_EXECUTION_PAYLOAD_BID
    li      t1, API_OP_PUBLISH_EXECUTION_PAYLOAD_BID
    beq     t0, t1, 9f
    li      a0, GOSSIP_PROPOSER_PREFERENCES
    li      t1, API_OP_SUBMIT_PROPOSER_PREFERENCES
    beq     t0, t1, 9f
    li      a0, 0
9:  ret
END_FUNCTION lantern_node_submit_topic

/* a0 = the lantern_node_json kind of the pool operation of the gossip topic a0. Uses t0. */
LOCAL_FUNCTION lantern_node_pool_kind
    UNWIND_END_PROLOGUE
    li      t0, GOSSIP_BLS_TO_EXECUTION_CHANGE
    beq     a0, t0, 1f
    addi    a0, a0, -(GOSSIP_VOLUNTARY_EXIT - NODE_JSON_EXIT)
    ret
1:  li      a0, NODE_JSON_BLS_CHANGE
    ret
END_FUNCTION lantern_node_pool_kind
.if GOSSIP_PROPOSER_SLASHING - GOSSIP_VOLUNTARY_EXIT != NODE_JSON_PROPOSER_SLASHING - NODE_JSON_EXIT || GOSSIP_ATTESTER_SLASHING - GOSSIP_VOLUNTARY_EXIT != NODE_JSON_ATTESTER_SLASHING - NODE_JSON_EXIT
.error "node_pool_kind: the kinds follow the topics"
.endif

/*
 * a0 = the index of the first pool entry from the index a0 that the pool stream a1 answers
 * (node.md, NODE_EV_API): of its topic; for getPoolAttesterSlashingsV2 and getPoolAttestationsV2
 * of the type of its fork, for getPoolAttestationsV2 of its filters, for
 * getPoolPayloadAttestations of its slot filter, and for getProposerPreferences of its slot filter
 * and, with filter_index not 2^64 - 1, of the root of the stream's root; else 2^64 - 1. a1 = the
 * entry. s1 the node. Uses t0-t6, a7.
 */
LOCAL_FUNCTION lantern_node_pool_next
    UNWIND_END_PROLOGUE
    ld      t5, NodeApi_op(a1)
    li      t0, GOSSIP_VOLUNTARY_EXIT
    li      t1, API_OP_GET_POOL_VOLUNTARY_EXITS
    beq     t5, t1, 1f
    li      t0, GOSSIP_PROPOSER_SLASHING
    li      t1, API_OP_GET_POOL_PROPOSER_SLASHINGS
    beq     t5, t1, 1f
    li      t0, GOSSIP_ATTESTER_SLASHING
    li      t1, API_OP_GET_POOL_ATTESTER_SLASHINGS_V2
    beq     t5, t1, 1f
    li      t0, GOSSIP_BEACON_ATTESTATION
    li      t1, API_OP_GET_POOL_ATTESTATIONS_V2
    beq     t5, t1, 1f
    li      t1, API_OP_GET_AGGREGATED_ATTESTATION_V2
    beq     t5, t1, 1f
    li      t0, GOSSIP_SYNC_COMMITTEE
    li      t1, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    beq     t5, t1, 1f
    li      t0, GOSSIP_PAYLOAD_ATTESTATION_MESSAGE
    li      t1, API_OP_GET_POOL_PAYLOAD_ATTESTATIONS
    beq     t5, t1, 1f
    li      t0, GOSSIP_PROPOSER_PREFERENCES
    li      t1, API_OP_GET_PROPOSER_PREFERENCES
    beq     t5, t1, 1f
    li      t0, GOSSIP_BLS_TO_EXECUTION_CHANGE
1:  ld      t5, NodeApi_filter_slot(a1)
    ld      t6, NodeApi_filter_index(a1)
    ld      t4, NodeApi_fork(a1)
    li      t1, FORK_ELECTRA
    sltu    t4, t4, t1
    xori    t4, t4, 1
    PART    t1, t2, s1, Node_pool
    li      t3, NodePool__mem
    mul     t3, a0, t3
    add     t1, t1, t3
2:  bgeu    a0, t2, 8f
    ld      t3, NodePool_topic(t1)
    bne     t3, t0, 3f
    li      t3, GOSSIP_ATTESTER_SLASHING
    beq     t0, t3, 21f
    li      t3, GOSSIP_SYNC_COMMITTEE
    beq     t0, t3, 22f
    li      t3, GOSSIP_PAYLOAD_ATTESTATION_MESSAGE
    beq     t0, t3, 19f
    li      t3, GOSSIP_PROPOSER_PREFERENCES
    beq     t0, t3, 23f
    li      t3, GOSSIP_BEACON_ATTESTATION
    bne     t0, t3, 4f
19: li      a7, -1                          # an attestation, a payload attestation message: of the filters
    beq     t5, a7, 20f
    ld      t3, NodePool_slot(t1)
    bne     t3, t5, 3f
20: beq     t6, a7, 21f                     # a payload attestation message: filter_index 2^64 - 1, a fork from electra
    ld      t3, NodePool_index(t1)
    bne     t3, t6, 3f
21: ld      t3, NodePool_fork(t1)
    li      a7, FORK_ELECTRA
    sltu    t3, t3, a7
    xori    t3, t3, 1
    beq     t3, t4, 4f
3:  addi    t1, t1, NodePool__mem
    addi    a0, a0, 1
    j       2b
23: li      a7, -1                          # preferences: of the slot filter, and of the root with filter_index
    beq     t5, a7, 24f
    ld      t3, NodePool_slot(t1)
    bne     t3, t5, 3b
24: beq     t6, a7, 4f
    ld      t3, NodePool_root(t1)
    ld      t4, NodeApi_root(a1)
    bne     t3, t4, 3b
    ld      t3, (NodePool_root + 8)(t1)
    ld      t4, (NodeApi_root + 8)(a1)
    bne     t3, t4, 3b
    ld      t3, (NodePool_root + 16)(t1)
    ld      t4, (NodeApi_root + 16)(a1)
    bne     t3, t4, 3b
    ld      t3, (NodePool_root + 24)(t1)
    ld      t4, (NodeApi_root + 24)(a1)
    bne     t3, t4, 3b
    j       4f
22: ld      t3, NodePool_slot(t1)           # a sync message: of the slot, valid on the subnet
    bne     t3, t5, 3b
    ld      t3, NodePool_index(t1)
    srl     t3, t3, t6
    andi    t3, t3, 1
    beqz    t3, 3b
4:  mv      a1, t1
    ret
8:  li      a0, -1
    ret
END_FUNCTION lantern_node_pool_next

/*
 * (connection a0, route a1, flags a2, view a3): a stream of a pool GET (node.md, NODE_EV_API):
 * fork the store's (getProposerPreferences: at least FORK_GLOAS), the filters of
 * getPoolAttestationsV2, getPoolPayloadAttestations and getProposerPreferences (its dependent_root
 * in root, filter_index 0 with it); slot the
 * first entry it answers, data its bytes, sent its fork, member its member; data 0 with none.
 * flags: API_STREAM_CLOSE and API_STREAM_HTTP10. Locals: the connection, the route, the flags, the
 * fork, the entry's index and address.
 */
LOCAL_FUNCTION lantern_node_api_pool_stream
    FRAME 48
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    ld      t0, ApiView_fork(a3)
    sd      t0, 24(sp)
    call    lantern_node_api_new
    sd      a0, 32(sp)
    sd      a1, 40(sp)
    mv      a0, a1
    li      a1, NodeApi__mem
    ZERO_ALIGNED a0, a1, (8 + 48)
    ld      t0, 40(sp)
    ld      t1, 0(sp)
    sd      t1, NodeApi_connection(t0)
    ld      t1, 8(sp)
    ld      a1, ApiRoute_op(t1)
    sd      a1, NodeApi_op(t0)
    ld      t1, 16(sp)
    sd      t1, NodeApi_flags(t0)
    ld      a2, 24(sp)
    sd      a2, NodeApi_fork(t0)
    li      t2, -1                          # the filters: getPoolAttestationsV2's slot and committee_index
    li      t3, -1
    li      t4, API_OP_GET_POOL_ATTESTATIONS_V2
    beq     a1, t4, 4f
    li      t4, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    beq     a1, t4, 23f
    li      t4, API_OP_GET_POOL_PAYLOAD_ATTESTATIONS
    beq     a1, t4, 27f
    li      t4, API_OP_GET_PROPOSER_PREFERENCES
    beq     a1, t4, 30f
    li      t4, API_OP_GET_AGGREGATED_ATTESTATION_V2
    bne     a1, t4, 2f
    ld      t1, 8(sp)                       # getAggregatedAttestationV2: a fold, SSZ, attestation_data_root in cursor
    ld      t4, NodeApi_flags(t0)
    li      t5, API_STREAM_FOLD
    or      t4, t4, t5
    ld      t5, ApiRoute_response(t1)
    li      t6, API_TYPE_SSZ
    bne     t5, t6, 5f
    ori     t4, t4, API_STREAM_SSZ
5:  sd      t4, NodeApi_flags(t0)
    ld      t4, ApiRoute_root(t1)
    sd      t4, NodeApi_cursor(t0)
    ld      t4, (ApiRoute_root + 8)(t1)
    sd      t4, (NodeApi_cursor + 8)(t0)
    ld      t4, (ApiRoute_root + 16)(t1)
    sd      t4, (NodeApi_cursor + 16)(t0)
    ld      t4, (ApiRoute_root + 24)(t1)
    sd      t4, (NodeApi_cursor + 24)(t0)
4:  ld      t1, 8(sp)
    ld      t4, ApiRoute_present(t1)
    andi    t5, t4, (1 << API_PARAM_SLOT)
    beqz    t5, 3f
    ld      t2, ApiRoute_slot(t1)
3:  li      t5, (1 << API_PARAM_COMMITTEE_INDEX)
    and     t5, t4, t5
    beqz    t5, 2f
    ld      t3, ApiRoute_committee_index(t1)
2:  sd      t2, NodeApi_filter_slot(t0)
    sd      t3, NodeApi_filter_index(t0)
    li      a0, 0
    mv      a1, t0
    call    lantern_node_pool_next
    ld      t0, 40(sp)
    li      t1, -1
    beq     a0, t1, 1f
    sd      a0, NodeApi_slot(t0)
    ld      t1, NodePool_data_id(a1)
    sd      t1, NodeApi_data(t0)
    ld      t1, NodePool_fork(a1)
    sd      t1, NodeApi_sent(t0)
    ld      t1, NodePool_member(a1)
    sd      t1, NodeApi_member(t0)
6:  ld      a0, 32(sp)
    ld      a1, 40(sp)
    call    lantern_node_api_chunk_work
    li      a0, 0
    UNFRAME 48
1:  ld      t1, NodeApi_op(t0)              # none: the folds 404, and no stream
    li      t2, API_OP_GET_AGGREGATED_ATTESTATION_V2
    beq     t1, t2, 7f
    li      t2, API_OP_PRODUCE_SYNC_COMMITTEE_CONTRIBUTION
    bne     t1, t2, 6b
7:  mv      a0, t0
    call    lantern_node_api_end
    li      a0, 404
    UNFRAME 48
23: ld      t1, 8(sp)                       # produceSyncCommitteeContribution: a fold of slot and subcommittee_index,
    ld      t3, ApiRoute_subcommittee_index(t1)     # beacon_block_root in cursor, the head's post-state; 400, 500
    li      t4, SYNC_COMMITTEE_SUBNET_COUNT
    bgeu    t3, t4, 25f
    ld      t4, NodeApi_flags(t0)
    li      t5, API_STREAM_FOLD
    or      t4, t4, t5
    sd      t4, NodeApi_flags(t0)
    ld      t4, ApiRoute_root(t1)
    sd      t4, NodeApi_cursor(t0)
    ld      t4, (ApiRoute_root + 8)(t1)
    sd      t4, (NodeApi_cursor + 8)(t0)
    ld      t4, (ApiRoute_root + 16)(t1)
    sd      t4, (NodeApi_cursor + 16)(t0)
    ld      t4, (ApiRoute_root + 24)(t1)
    sd      t4, (NodeApi_cursor + 24)(t0)
    addi    a0, s1, Node_head_root
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 26f
    ld      t1, NodeBlock_state_id(a1)
    beqz    t1, 26f
    ld      t0, 40(sp)
    sd      t1, NodeApi_state(t0)
    ld      t1, 8(sp)
    ld      t2, ApiRoute_slot(t1)
    ld      t3, ApiRoute_subcommittee_index(t1)
    j       2b
27: ld      t1, 8(sp)                       # getPoolPayloadAttestations: a fold in passes of slot, the head's post-state,
    ld      t4, NodeApi_flags(t0)           # SSZ by Accept; 500
    li      t5, API_STREAM_FOLD
    or      t4, t4, t5
    ld      t5, ApiRoute_response(t1)
    li      t6, API_TYPE_SSZ
    bne     t5, t6, 28f
    ori     t4, t4, API_STREAM_SSZ
28: sd      t4, NodeApi_flags(t0)
    addi    a0, s1, Node_head_root
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 26f
    ld      t1, NodeBlock_state_id(a1)
    beqz    t1, 26f
    ld      t0, 40(sp)
    sd      t1, NodeApi_state(t0)
    ld      t1, 8(sp)
    li      t2, -1
    li      t3, -1
    ld      t4, ApiRoute_present(t1)
    andi    t5, t4, (1 << API_PARAM_SLOT)
    beqz    t5, 2b
    ld      t2, ApiRoute_slot(t1)
    j       2b
30: ld      t1, 8(sp)                       # getProposerPreferences: the fork at least gloas, SSZ by Accept,
    li      t4, FORK_GLOAS                  # the slot and the dependent_root filters
    bgeu    a2, t4, 31f
    sd      t4, NodeApi_fork(t0)
31: ld      t4, NodeApi_flags(t0)
    ld      t5, ApiRoute_response(t1)
    li      t6, API_TYPE_SSZ
    bne     t5, t6, 32f
    ori     t4, t4, API_STREAM_SSZ
    sd      t4, NodeApi_flags(t0)
32: ld      t4, ApiRoute_present(t1)
    andi    t5, t4, (1 << API_PARAM_SLOT)
    beqz    t5, 33f
    ld      t2, ApiRoute_slot(t1)
33: li      t5, (1 << API_PARAM_DEPENDENT_ROOT)
    and     t5, t4, t5
    beqz    t5, 2b
    li      t3, 0
    ld      t4, ApiRoute_root(t1)
    sd      t4, NodeApi_root(t0)
    ld      t4, (ApiRoute_root + 8)(t1)
    sd      t4, (NodeApi_root + 8)(t0)
    ld      t4, (ApiRoute_root + 16)(t1)
    sd      t4, (NodeApi_root + 16)(t0)
    ld      t4, (ApiRoute_root + 24)(t1)
    sd      t4, (NodeApi_root + 24)(t0)
    j       2b
25: ld      a0, 40(sp)
    call    lantern_node_api_end
    li      a0, 400
    UNFRAME 48
26: ld      a0, 40(sp)
    call    lantern_node_api_end
    li      a0, 500
    UNFRAME 48
END_FUNCTION lantern_node_api_pool_stream

/*
 * The item of the getBlockHeaders stream a0 at or after the position a1 (node.md, NODE_EV_API, an
 * item of getBlockHeaders): position 0 the Db's block of the query, i + 1 the NodeBlock at index i.
 * Its slot (the position), data, state, member (1 on the chain, + 2 optimistic, + 4 finalized) and
 * its root at byte 0 of cursor; a0 = 1, or 0 with data and state 0 for none. s1 the node, s2 the
 * store. s9 the entry, s3 the position, s4 the slot of the query or 2^64 - 1, s5 the address of its parent_root
 * or 0, s6 a slot or a NodeBlock entry, s7 the member. Locals: L a slot.
 */
LOCAL_FUNCTION lantern_node_headers_next
    ENTER 16
    mv      s9, a0
    mv      s3, a1
    ld      s4, NodeApi_filter_slot(s9)
    ld      t0, (NodeApi_cursor + 64)(s9)
    addi    s5, s9, NodeApi_cursor + 32
    bnez    t0, 1f
    li      s5, 0
1:  bnez    s3, 20f
    ld      t0, Node_flags(s1)              # position 0: with NODE_FLAG_DB, the Db's block of the query
    andi    t0, t0, NODE_FLAG_DB
    beqz    t0, 19f
    beqz    s5, 15f
    mv      a0, s5                          # with parent_root: its slot r, of the node's imported block on the chain, else of the Db
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 11f
    ld      t0, NodeBlock_status(a1)
    li      t1, NODE_BLOCK_IMPORTED
    bne     t0, t1, 11f
    mv      s6, a1
    mv      a0, a1
    call    lantern_node_api_on_chain
    beqz    a0, 19f
    ld      s6, NodeBlock_slot(s6)
    j       12f
11: ld      a0, Node_db(s1)
    add     a0, s1, a0
    mv      a1, s5
    addi    a2, sp, L
    call    lantern_db_find_root
    ld      s6, L(sp)
    li      t0, -1
    beq     s6, t0, 19f
12: addi    s6, s6, 1                       # the first slot above r whose block is in the Db, below the chain the node keeps
    bgtu    s6, s4, 19f                     # with slot: at most slot
    mv      a0, s6
    call    lantern_node_api_below
    li      t0, -1
    bne     a0, t0, 19f
    mv      a0, s6
    call    lantern_node_db_slot
    beqz    a0, 12b
    li      t0, -1
    beq     s4, t0, 16f
    bne     s6, s4, 19f
    j       16f
15: mv      s6, s4                          # slot alone: the Db's block of slot, below the chain the node keeps
    mv      a0, s6
    call    lantern_node_api_below
    li      t0, -1
    bne     a0, t0, 19f
    mv      a0, s6
    call    lantern_node_db_slot
    beqz    a0, 19f
16: addi    t0, s9, NodeApi_cursor          # the Db's block of slot s6: its DbSlot a0, the root at 0
    COPY32  t0, a0
    mv      a0, s6
    call    lantern_node_db_block
    sd      a0, NodeApi_data(s9)
    sd      zero, NodeApi_state(s9)
    sd      zero, NodeApi_slot(s9)
    mv      a0, s6
    call    lantern_node_api_final_block
    slli    s7, a0, 2
    ori     s7, s7, 1                       # on the chain, not optimistic
    sd      s7, NodeApi_member(s9)
    li      a0, 1
    LEAVE 16
19: li      s3, 1
20: PART    t0, t1, s1, Node_blocks         # the node's imported blocks from the index s3 - 1
    addi    t2, s3, -1
    bgeu    t2, t1, 29f
    li      t3, NodeBlock__mem
    mul     t2, t2, t3
    add     s6, t0, t2
    ld      t0, NodeBlock_status(s6)
    li      t1, NODE_BLOCK_IMPORTED
    bne     t0, t1, 28f
    li      t0, -1
    beq     s4, t0, 22f
    ld      t0, NodeBlock_slot(s6)
    bne     t0, s4, 28f
22: beqz    s5, 23f
    addi    t0, s6, NodeBlock_parent_root
    NE32    t0, s5, 28f
23: ld      a0, NodeBlock_data_id(s6)       # its bytes, else its Db record, else its post-state
    bnez    a0, 24f
    mv      a0, s6
    call    lantern_node_api_db_ref
24: sd      a0, NodeApi_data(s9)
    li      t0, 0
    bnez    a0, 25f
    ld      t0, NodeBlock_state_id(s6)
    beqz    t0, 28f                         # neither: left out
25: sd      t0, NodeApi_state(s9)
    sd      s3, NodeApi_slot(s9)
    addi    t0, s9, NodeApi_cursor
    COPY32  t0, s6
    ld      t0, NodeBlock_payload_status(s6)
    addi    t0, t0, -PAYLOAD_STATUS_NOT_VALIDATED
    seqz    s7, t0
    slli    s7, s7, 1
    mv      a0, s6
    call    lantern_node_api_on_chain
    or      s7, s7, a0
    beqz    a0, 26f
    ld      a0, NodeBlock_slot(s6)
    call    lantern_node_api_final_block
    slli    a0, a0, 2
    or      s7, s7, a0
26: sd      s7, NodeApi_member(s9)
    li      a0, 1
    LEAVE 16
28: addi    s3, s3, 1
    j       20b
29: sd      zero, NodeApi_data(s9)
    sd      zero, NodeApi_state(s9)
    li      a0, 0
    LEAVE 16
END_FUNCTION lantern_node_headers_next

/*
 * (connection a0, route a1, flags a2): the getBlockHeaders stream of the route's query (node.md,
 * NODE_EV_API): filter_slot its slot, the head's slot with neither slot nor parent_root, else
 * 2^64 - 1; its parent_root at byte 32 of cursor and 1 at byte 64; API_STREAM_OPTIMISTIC and
 * API_STREAM_FINALIZED of all its items; then its first item and a NODE_WORK_API_CHUNK. s1 the
 * node. Locals: the connection, the route then the items, the flags, the entry's index and address,
 * the position.
 */
LOCAL_FUNCTION lantern_node_api_headers_stream
    FRAME 48
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    call    lantern_node_api_new
    sd      a0, 24(sp)
    sd      a1, 32(sp)
    mv      a0, a1
    li      a1, NodeApi__mem
    ZERO_ALIGNED a0, a1, (8 + 48)
    ld      a1, 32(sp)
    ld      t0, 0(sp)
    sd      t0, NodeApi_connection(a1)
    li      t0, API_OP_GET_BLOCK_HEADERS
    sd      t0, NodeApi_op(a1)
    ld      t1, 8(sp)
    ld      t0, ApiRoute_present(t1)
    li      t2, 1 << API_PARAM_PARENT_ROOT
    and     t0, t0, t2
    beqz    t0, 1f
    addi    a0, a1, NodeApi_cursor + 32
    addi    t2, t1, ApiRoute_root
    COPY32  a0, t2
    ld      a1, 32(sp)
    li      t0, 1
    sd      t0, (NodeApi_cursor + 64)(a1)
    li      t0, -1
    sd      t0, NodeApi_filter_slot(a1)
    j       2f
1:  addi    a0, s1, Node_head_root          # neither: the head's slot
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 11f
    ld      t0, NodeBlock_slot(a1)
11: ld      a1, 32(sp)
    sd      t0, NodeApi_filter_slot(a1)
2:  ld      t1, 8(sp)
    ld      t0, ApiRoute_present(t1)
    andi    t0, t0, 1 << API_PARAM_SLOT
    beqz    t0, 3f
    ld      t0, ApiRoute_slot(t1)
    sd      t0, NodeApi_filter_slot(a1)
3:  ld      t0, 16(sp)                      # the flags of all items: optimistic of any, finalized of each, and of some
    ori     t0, t0, API_STREAM_FINALIZED
    sd      t0, NodeApi_flags(a1)
    sd      zero, 8(sp)
    sd      zero, 40(sp)
4:  ld      a0, 32(sp)
    ld      a1, 40(sp)
    call    lantern_node_headers_next
    ld      a1, 32(sp)
    beqz    a0, 5f
    ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    ld      t0, NodeApi_member(a1)
    ld      t1, NodeApi_flags(a1)
    andi    t2, t0, 2
    beqz    t2, 41f
    ori     t1, t1, API_STREAM_OPTIMISTIC
41: andi    t2, t0, 4
    bnez    t2, 42f
    andi    t1, t1, ~API_STREAM_FINALIZED
42: sd      t1, NodeApi_flags(a1)
    ld      t0, NodeApi_slot(a1)
    addi    t0, t0, 1
    sd      t0, 40(sp)
    j       4b
5:  ld      t0, 8(sp)
    bnez    t0, 6f
    ld      t1, NodeApi_flags(a1)
    andi    t1, t1, ~API_STREAM_FINALIZED
    sd      t1, NodeApi_flags(a1)
6:  ld      a0, 32(sp)                      # the first item
    li      a1, 0
    call    lantern_node_headers_next
    ld      a0, 24(sp)
    ld      a1, 32(sp)
    call    lantern_node_api_chunk_work
    UNFRAME 48
END_FUNCTION lantern_node_api_headers_stream

/*
 * a0 = the data of the sidecar of index a2 of the block of the root at a0 and the slot a1, as a
 * sidecar stream finds it (node.md): the NODE_BLOB_VALID entry's bytes, else with NODE_FLAG_DB the
 * NODE_DB_REF of the Db's record; 0 with none. s1 the node. Locals: the slot, the index.
 */
LOCAL_FUNCTION lantern_node_sidecar_of
    FRAME 80
    sd      a1, 0(sp)
    sd      a2, 8(sp)
    mv      a1, a2
    NODE_BLOB_LOOKUP 16
    beqz    a0, 1f
    ld      a0, NodeBlob_data_id(a0)
    UNFRAME 80
1:  ld      t0, Node_flags(s1)
    andi    t0, t0, NODE_FLAG_DB
    beqz    t0, 9f
    ld      a0, 0(sp)
    ld      a1, 8(sp)
    call    lantern_node_db_sidecar
    UNFRAME 80
9:  li      a0, 0
    UNFRAME 80
END_FUNCTION lantern_node_sidecar_of

/*
 * (connection a0, route a1, flags a2, view a3) -> a0: the blob stream of the block of the view
 * (node.md, NODE_EV_API, the blob stream): 0, or 404 for a fulu block of which the node holds a
 * column sidecar but not one of each of the first NUMBER_OF_COLUMNS / 2 columns. s1 the node.
 * Locals: the connection, the route, the flags, the view, the fork, the entry's index and address, a
 * column, the count of the first half's columns held, 1 with any held, a ByteList head (24).
 */
LOCAL_FUNCTION lantern_node_api_blob_stream
    FRAME (NODE_FORK_LOCALS + 112)
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    sd      a3, 24(sp)
    ld      a0, ApiView_head_slot(a3)
    addi    a1, s1, Node_config
    NODE_FORK 112
    sd      a0, 32(sp)
    sd      zero, 64(sp)
    sd      zero, 72(sp)
    li      t0, FORK_FULU
    bltu    a0, t0, 2f
    sd      zero, 56(sp)
1:  ld      a2, 56(sp)                      # fulu: the columns the node holds
    li      t0, NUMBER_OF_COLUMNS
    bgeu    a2, t0, 11f
    ld      t3, 24(sp)
    addi    a0, t3, ApiView_head_root
    ld      a1, ApiView_head_slot(t3)
    call    lantern_node_sidecar_of
    ld      a2, 56(sp)
    addi    t0, a2, 1
    sd      t0, 56(sp)
    beqz    a0, 1b
    li      t0, 1
    sd      t0, 72(sp)
    li      t0, NUMBER_OF_COLUMNS / 2
    bgeu    a2, t0, 1b
    ld      t0, 64(sp)
    addi    t0, t0, 1
    sd      t0, 64(sp)
    j       1b
11: ld      t0, 64(sp)
    li      t1, NUMBER_OF_COLUMNS / 2
    beq     t0, t1, 2f
    ld      t0, 72(sp)
    bnez    t0, 8f                          # some, but not each of the first half: 404
2:  call    lantern_node_api_new
    sd      a0, 40(sp)
    sd      a1, 48(sp)
    mv      a0, a1
    li      a1, NodeApi__mem
    ZERO_ALIGNED a0, a1, (NODE_FORK_LOCALS + 8 + 112)
    ld      a1, 48(sp)
    ld      t0, 0(sp)
    sd      t0, NodeApi_connection(a1)
    ld      t2, 8(sp)
    ld      t0, ApiRoute_op(t2)
    sd      t0, NodeApi_op(a1)
    ld      t0, 16(sp)                      # the answer flags, SSZ, and the block's values
    ld      t1, ApiRoute_response(t2)
    li      t3, API_TYPE_SSZ
    bne     t1, t3, 3f
    ori     t0, t0, API_STREAM_SSZ
3:  ld      t3, 24(sp)
    ld      t1, ApiView_is_optimistic(t3)
    beqz    t1, 31f
    ori     t0, t0, API_STREAM_OPTIMISTIC
31: LDQ     t1, t3, ApiView_head_finalized
    beqz    t1, 32f
    ori     t0, t0, API_STREAM_FINALIZED
32: sd      t0, NodeApi_flags(a1)
    ld      t0, 32(sp)
    sd      t0, NodeApi_fork(a1)
    ld      t0, ApiView_head_slot(t3)
    sd      t0, NodeApi_slot(a1)
    addi    t0, a1, NodeApi_root
    addi    t1, t3, ApiView_head_root
    COPY32  t0, t1
    ld      t2, 8(sp)                       # the versioned hashes: a BYTES_PUT of them, as the entry's state
    ld      t0, ApiRoute_present(t2)
    li      t1, 1 << API_PARAM_VERSIONED_HASHES
    and     t0, t0, t1
    beqz    t0, 5f
    PART    t0, t1, t2, ApiRoute_list
    slli    t1, t1, 5
    addi    t3, sp, 80                      # a ByteList head whose offset reaches the items
    sub     t0, t0, t3
    sd      t1, 0(t3)
    sd      t0, 8(t3)
    sd      t1, 16(t3)
    mv      a0, t3
    call    lantern_node_put
    ld      a1, 48(sp)
    sd      a0, NodeApi_state(a1)
    ld      t0, NodeApi_flags(a1)
    li      t1, API_STREAM_OWN_STATE
    or      t0, t0, t1
    sd      t0, NodeApi_flags(a1)
5:  ld      a1, 48(sp)                      # the first item
    ld      t0, 32(sp)
    li      t1, FORK_DENEB
    bltu    t0, t1, 7f
    li      t1, FORK_FULU
    bgeu    t0, t1, 6f
    li      t0, -1                          # deneb and electra: every sidecar
    sd      t0, NodeApi_filter_slot(a1)
    sd      t0, NodeApi_filter_index(a1)
    mv      a0, a1
    li      a1, 0
    call    lantern_node_sidecar_next
    j       7f
6:  ld      t0, 64(sp)                      # fulu: blob 0 and column 0 with the first half; else none
    li      t1, NUMBER_OF_COLUMNS / 2
    bne     t0, t1, 7f
    addi    a0, a1, NodeApi_root
    ld      a1, NodeApi_slot(a1)
    li      a2, 0
    call    lantern_node_sidecar_of
    ld      a1, 48(sp)
    sd      a0, NodeApi_data(a1)
7:  ld      a0, 40(sp)
    ld      a1, 48(sp)
    call    lantern_node_api_chunk_work
    li      a0, 0
    UNFRAME (NODE_FORK_LOCALS + 112)
8:  li      a0, 404
    UNFRAME (NODE_FORK_LOCALS + 112)
END_FUNCTION lantern_node_api_blob_stream

/*
 * The blob stream a0 after a chunk that ended its item (node.md, NODE_EV_API, the blob stream):
 * deneb and electra the sidecar from member + 1 on; fulu the next cell, of blob filter_slot + 1 and
 * column 0 after API_STREAM_BLOB_SKIP or the first half's last column, else of column member + 1,
 * with sent 0. API_STREAM_BLOB_SKIP clears. s1 the node. s9 the entry, s10 its flags.
 */
LOCAL_FUNCTION lantern_node_blob_advance
    ENTER 0
    mv      s9, a0
    ld      s10, NodeApi_flags(s9)
    li      t0, ~API_STREAM_BLOB_SKIP
    and     t0, s10, t0
    sd      t0, NodeApi_flags(s9)
    ld      t0, NodeApi_fork(s9)
    li      t1, FORK_FULU
    bgeu    t0, t1, 1f
    mv      a0, s9
    ld      a1, NodeApi_member(s9)
    addi    a1, a1, 1
    call    lantern_node_sidecar_next
    LEAVE 0
1:  ld      t0, NodeApi_member(s9)
    ld      t1, NodeApi_filter_slot(s9)
    addi    t0, t0, 1
    li      t2, API_STREAM_BLOB_SKIP
    and     t2, s10, t2
    bnez    t2, 2f
    li      t2, NUMBER_OF_COLUMNS / 2
    bltu    t0, t2, 3f
2:  addi    t1, t1, 1
    li      t0, 0
3:  sd      t0, NodeApi_member(s9)
    sd      t1, NodeApi_filter_slot(s9)
    sd      zero, NodeApi_sent(s9)
    addi    a0, s9, NodeApi_root
    ld      a1, NodeApi_slot(s9)
    mv      a2, t0
    call    lantern_node_sidecar_of
    sd      a0, NodeApi_data(s9)
    LEAVE 0
END_FUNCTION lantern_node_blob_advance

/*
 * a0 = 1 when kzg_commitment_to_versioned_hash of the 48-byte commitment at a0 (deneb
 * beacon-chain.md: VERSIONED_HASH_VERSION_KZG, then the last 31 bytes of its sha256) is one of the
 * Root items of the ByteList a1, else 0. Locals: the ByteList a1, a ByteList of the commitment
 * (72), the hash (32).
 */
LOCAL_FUNCTION lantern_api_blob_wanted
    FRAME 112
    sd      a1, 0(sp)
    li      t0, 72
    sd      t0, 8(sp)
    li      t0, 24
    sd      t0, 16(sp)
    li      t0, 48
    sd      t0, 24(sp)
    mv      a1, a0
    addi    a0, sp, 32
    li      a2, 48
    call    lantern_copy
    addi    a0, sp, 8
    addi    a1, sp, 80
    CALL_GLOBAL crypto_sha256
    li      t0, VERSIONED_HASH_VERSION_KZG
    sb      t0, 80(sp)
    ld      t2, 0(sp)                       # the items
    ld      t0, 8(t2)
    add     t0, t2, t0
    ld      t1, 16(t2)
    srli    t1, t1, 5
    addi    t2, sp, 80
1:  beqz    t1, 8f
    NE32    t0, t2, 2f
    li      a0, 1
    UNFRAME 112
2:  addi    t0, t0, 32
    addi    t1, t1, -1
    j       1b
8:  li      a0, 0
    UNFRAME 112
END_FUNCTION lantern_api_blob_wanted

/*
 * The blob stream's body, as lantern_api_stream_json (node.md, NODE_WORK_API_CHUNK, the blob stream): with
 * the sidecar s3 and the versioned hashes a1 (or 0), the bytes of its blob, or of its cell, from
 * sent (NodeEvent_api), as many as fit, as JSON in lower case hex; with s3 = 0, or a blob past the
 * last, ]} as JSON. a0 = 1 when the answer is whole, 0 when more is to come, 2 for bytes that are
 * no encoding. Locals: the hashes, the piece's bytes, their count, 1 at a blob's first piece, 1 at
 * its last, the offsets of column and kzg_commitments.
 */
LOCAL_FUNCTION lantern_api_blob_body
    FRAME 64
    sd      a1, 0(sp)
    beqz    s3, 90f
    ld      t0, 8(s3)                       # the sidecar's SSZ bytes, t2 of them
    add     t1, s3, t0
    ld      t2, 16(s3)
    ld      t0, NodeApi_fork(s4)
    li      t3, FORK_FULU
    bgeu    t0, t3, 20f
    li      t3, 8 + PUB_BLOB_BYTES + 48     # deneb and electra: index, blob, kzg_commitment, ...
    bltu    t2, t3, 92f
    addi    t0, t1, 8
    sd      t0, 8(sp)
    li      t0, PUB_BLOB_BYTES
    sd      t0, 16(sp)
    li      t0, 1
    sd      t0, 24(sp)
    sd      t0, 32(sp)
    ld      t0, NodeEvent_api(s5)           # at the blob's start, with hashes: its versioned hash
    bnez    t0, 30f
    ld      a1, 0(sp)
    beqz    a1, 30f
    li      t0, 8 + PUB_BLOB_BYTES
    add     a0, t1, t0
    call    lantern_api_blob_wanted
    bnez    a0, 30f
    j       88f
20: li      t3, PUB_COLUMN_FIXED            # fulu: a DataColumnSidecar; the offsets of column, kzg_commitments, kzg_proofs
    bltu    t2, t3, 92f
    lwu     t3, 8(t1)
    lwu     t4, 12(t1)
    lwu     t5, 16(t1)
    bgtu    t3, t4, 92f
    bgtu    t4, t5, 92f
    bgtu    t5, t2, 92f
    sd      t3, 40(sp)
    sd      t4, 48(sp)
    ld      t0, NodeApi_member(s4)
    ld      a2, NodeEvent_api(s5)
    or      t0, t0, a2
    bnez    t0, 22f
    sub     t0, t5, t4                      # at the blob's start: past the last commitment, the end
    li      a2, 48
    divu    t0, t0, a2
    ld      a3, NodeApi_filter_slot(s4)
    bgeu    a3, t0, 90f
    ld      a1, 0(sp)
    beqz    a1, 22f
    mul     t0, a3, a2                      # with hashes: the versioned hash of commitment b
    add     t0, t0, t4
    add     a0, t1, t0
    call    lantern_api_blob_wanted
    beqz    a0, 87f
    ld      t0, 8(s3)
    add     t1, s3, t0
22: ld      t3, 40(sp)                      # cell b of the column
    ld      t4, 48(sp)
    sub     t0, t4, t3
    li      a2, PUB_CELL_BYTES
    divu    t0, t0, a2
    ld      a3, NodeApi_filter_slot(s4)
    bgeu    a3, t0, 92f
    mul     t0, a3, a2
    add     t0, t0, t3
    add     t0, t1, t0
    sd      t0, 8(sp)
    sd      a2, 16(sp)
    ld      t0, NodeApi_member(s4)
    seqz    t2, t0
    sd      t2, 24(sp)
    addi    t0, t0, -(NUMBER_OF_COLUMNS / 2 - 1)
    seqz    t2, t0
    sd      t2, 32(sp)
30: ld      t0, (NodeEvent_api + 8)(s5)     # the piece from sent
    andi    t1, t0, API_STREAM_SSZ
    bnez    t1, 40f
    ld      t1, NodeEvent_api(s5)           # JSON: at a blob's start , and "0x
    bnez    t1, 32f
    ld      t1, 24(sp)
    beqz    t1, 32f
    sub     t1, s8, s6
    li      t2, 8
    bltu    t1, t2, 89f
    li      t1, API_STREAM_ITEMS
    and     t1, t0, t1
    beqz    t1, 31f
    API_LIT api_p_comma
31: API_LIT api_blob_open
32: ld      a1, 8(sp)                       # the hex of the bytes from sent, as many as fit before a "
    ld      a2, 16(sp)
    ld      t0, NodeEvent_api(s5)
    sub     a2, a2, t0
    sub     t1, s8, s6
    li      t2, 1
    bleu    t1, t2, 89f
    addi    t1, t1, -1
    srli    t1, t1, 1
    bleu    a2, t1, 321f
    mv      a2, t1
321: add    a1, a1, t0
    add     t0, t0, a2
    sd      t0, NodeEvent_api(s5)
    li      t3, 0x39
33: beqz    a2, 34f
    lbu     t0, 0(a1)
    addi    a1, a1, 1
    srli    t1, t0, 4
    andi    t2, t0, 15
    addi    t1, t1, 0x30
    bleu    t1, t3, 331f
    addi    t1, t1, 39
331: addi   t2, t2, 0x30
    bleu    t2, t3, 332f
    addi    t2, t2, 39
332: sb     t1, 0(s6)
    sb      t2, 1(s6)
    addi    s6, s6, 2
    addi    a2, a2, -1
    j       33b
34: ld      t0, NodeEvent_api(s5)           # the piece's end: " after a blob's last byte
    ld      t1, 16(sp)
    bne     t0, t1, 89f
    ld      t1, 32(sp)
    beqz    t1, 88f
    API_LIT api_quote
    j       86f
40: ld      a1, 8(sp)                       # SSZ: the bytes from sent, as many as fit
    ld      a2, 16(sp)
    ld      t0, NodeEvent_api(s5)
    sub     a2, a2, t0
    sub     t1, s8, s6
    bleu    a2, t1, 41f
    mv      a2, t1
41: add     a1, a1, t0
    add     t0, t0, a2
    sd      t0, NodeEvent_api(s5)
    mv      a0, s6
    add     s6, s6, a2
    call    lantern_copy
    ld      t0, NodeEvent_api(s5)
    ld      t1, 16(sp)
    bne     t0, t1, 89f
    ld      t1, 32(sp)
    beqz    t1, 88f
86: ld      t0, (NodeEvent_api + 8)(s5)     # a blob's end
    li      t1, API_STREAM_ITEMS
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
88: ld      t0, (NodeEvent_api + 8)(s5)     # the piece is done
    li      t1, API_STREAM_ITEM_DONE
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
89: li      a0, 0
    UNFRAME 64
87: ld      t0, (NodeEvent_api + 8)(s5)     # a blob not wanted: skip it
    li      t1, API_STREAM_ITEM_DONE | API_STREAM_BLOB_SKIP
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
    j       89b
90: ld      t0, (NodeEvent_api + 8)(s5)     # the end: ]} as JSON
    andi    t0, t0, API_STREAM_SSZ
    bnez    t0, 91f
    sub     t1, s8, s6
    li      t2, 2
    bltu    t1, t2, 89b
    API_LIT api_v_end
91: li      a0, 1
    UNFRAME 64
92: li      a0, 2
    UNFRAME 64
END_FUNCTION lantern_api_blob_body

/*
 * The sidecar of the sidecar stream a0 from the index a1 on (node.md, NODE_EV_API, a sidecar of a
 * sidecar stream): member, data, sent 0 and cursor zero; a0 = 1, or 0 with data 0 for none. s1 the
 * node. s9 the entry, s3 the index.
 */
LOCAL_FUNCTION lantern_node_sidecar_next
    ENTER 64
    mv      s9, a0
    mv      s3, a1
1:  li      t0, 128
    bgeu    s3, t0, 8f
    ld      t0, NodeApi_filter_slot(s9)
    mv      t1, s3
    li      t2, 64
    bltu    s3, t2, 2f
    ld      t0, NodeApi_filter_index(s9)
    addi    t1, s3, -64
2:  srl     t0, t0, t1
    andi    t0, t0, 1
    beqz    t0, 7f
    addi    a0, s9, NodeApi_root            # the node's NODE_BLOB_VALID entry, else the Db's record
    mv      a1, s3
    NODE_BLOB_LOOKUP L
    beqz    a0, 3f
    ld      a0, NodeBlob_data_id(a0)
    j       5f
3:  ld      t0, Node_flags(s1)
    andi    t0, t0, NODE_FLAG_DB
    beqz    t0, 7f
    ld      a0, NodeApi_slot(s9)
    mv      a1, s3
    call    lantern_node_db_sidecar
    beqz    a0, 7f
5:  sd      a0, NodeApi_data(s9)
    sd      s3, NodeApi_member(s9)
    sd      zero, NodeApi_sent(s9)
    addi    a0, s9, NodeApi_cursor
    li      a1, JSON_CURSOR_SIZE
    ZERO_ALIGNED a0, a1, (L)
    li      a0, 1
    LEAVE 64
7:  addi    s3, s3, 1
    j       1b
8:  sd      zero, NodeApi_data(s9)
    li      a0, 0
    LEAVE 64
END_FUNCTION lantern_node_sidecar_next

/*
 * (connection a0, route a1, flags a2, view a3) -> a0: the sidecar stream of the block of the view
 * (node.md, NODE_EV_API): 0, or 400 for a block whose slot's fork is not the operation's. s1 the
 * node. Locals: the connection, the route, the flags, the view, the fork, the entry's index and
 * address.
 */
LOCAL_FUNCTION lantern_node_api_sidecar_stream
    FRAME (NODE_FORK_LOCALS + 64)
    sd      a0, 0(sp)
    sd      a1, 8(sp)
    sd      a2, 16(sp)
    sd      a3, 24(sp)
    ld      a0, ApiView_head_slot(a3)
    addi    a1, s1, Node_config
    NODE_FORK 64
    sd      a0, 32(sp)
    ld      t0, 8(sp)
    ld      t0, ApiRoute_op(t0)
    li      t1, API_OP_GET_BLOB_SIDECARS
    bne     t0, t1, 1f
    li      t1, FORK_DENEB                  # getBlobSidecars: deneb and electra
    bltu    a0, t1, 8f
    li      t1, FORK_FULU
    bgeu    a0, t1, 8f
    j       2f
1:  li      t1, FORK_FULU                   # getDebugDataColumnSidecars: fulu and later
    bltu    a0, t1, 8f
2:  call    lantern_node_api_new
    sd      a0, 40(sp)
    sd      a1, 48(sp)
    mv      a0, a1
    li      a1, NodeApi__mem
    ZERO_ALIGNED a0, a1, (NODE_FORK_LOCALS + 8 + 64)
    ld      a1, 48(sp)
    ld      t0, 0(sp)
    sd      t0, NodeApi_connection(a1)
    ld      t2, 8(sp)
    ld      t0, ApiRoute_op(t2)
    sd      t0, NodeApi_op(a1)
    ld      t0, 16(sp)                      # the answer flags, SSZ, and the block's values
    ld      t1, ApiRoute_response(t2)
    li      t3, API_TYPE_SSZ
    bne     t1, t3, 3f
    ori     t0, t0, API_STREAM_SSZ
3:  ld      t3, 24(sp)
    ld      t1, ApiView_is_optimistic(t3)
    beqz    t1, 31f
    ori     t0, t0, API_STREAM_OPTIMISTIC
31: LDQ     t1, t3, ApiView_head_finalized
    beqz    t1, 32f
    ori     t0, t0, API_STREAM_FINALIZED
32: sd      t0, NodeApi_flags(a1)
    ld      t0, 32(sp)
    sd      t0, NodeApi_fork(a1)
    ld      t0, ApiView_head_slot(t3)
    sd      t0, NodeApi_slot(a1)
    addi    t0, a1, NodeApi_root
    addi    t1, t3, ApiView_head_root
    COPY32  t0, t1
    li      t4, -1                          # the indices: their bits, all with none
    li      t5, -1
    ld      t2, 8(sp)
    ld      t0, ApiRoute_present(t2)
    li      t1, 1 << API_PARAM_INDICES
    and     t0, t0, t1
    beqz    t0, 6f
    li      t4, 0
    li      t5, 0
    PART    a2, a3, t2, ApiRoute_list
5:  beqz    a3, 6f
    ld      t0, 0(a2)
    addi    a2, a2, 8
    addi    a3, a3, -1
    li      t1, 128
    bgeu    t0, t1, 5b
    li      t1, 1
    li      t3, 64
    bgeu    t0, t3, 51f
    sll     t1, t1, t0
    or      t4, t4, t1
    j       5b
51: addi    t0, t0, -64
    sll     t1, t1, t0
    or      t5, t5, t1
    j       5b
6:  sd      t4, NodeApi_filter_slot(a1)
    sd      t5, NodeApi_filter_index(a1)
    mv      a0, a1
    li      a1, 0
    call    lantern_node_sidecar_next
    ld      a0, 40(sp)
    ld      a1, 48(sp)
    call    lantern_node_api_chunk_work
    li      a0, 0
    UNFRAME (NODE_FORK_LOCALS + 64)
8:  li      a0, 400
    UNFRAME (NODE_FORK_LOCALS + 64)
END_FUNCTION lantern_node_api_sidecar_stream

/*
 * A sidecar stream's body, as lantern_api_stream_json (node.md, NODE_WORK_API_CHUNK, the sidecar streams):
 * with the bytes s3, as JSON the JSON of the sidecar from the cursor at NodeEvent_api + 16 by
 * lantern_node_json of the entry's fork and the kind of the operation, after , when API_STREAM_ITEMS
 * is set and the cursor is at its start; as SSZ its bytes from sent (NodeEvent_api), as many as fit;
 * at the sidecar's end API_STREAM_ITEMS and API_STREAM_ITEM_DONE in the event. With s3 = 0: ]} as
 * JSON, nothing as SSZ. a0 = 1 when the answer is whole, 0 when more is to come, 2 for bytes that
 * are no encoding.
 */
LOCAL_FUNCTION lantern_api_sidecar_body
    FRAME 0
    ld      t0, (NodeEvent_api + 8)(s5)
    bnez    s3, 1f
    andi    t1, t0, API_STREAM_SSZ
    bnez    t1, 9f
    API_LIT api_v_end
9:  li      a0, 1
    UNFRAME 0
1:  andi    t1, t0, API_STREAM_SSZ
    beqz    t1, 3f
    ld      t0, 8(s3)                       # SSZ: the bytes from sent, as many as fit
    add     a1, s3, t0
    ld      t1, 16(s3)
    ld      t2, NodeEvent_api(s5)
    sub     a2, t1, t2
    sub     t3, s8, s6
    bleu    a2, t3, 11f
    mv      a2, t3
11: add     a1, a1, t2
    add     t2, t2, a2
    sd      t2, NodeEvent_api(s5)
    mv      a0, s6
    add     s6, s6, a2
    call    lantern_copy
    ld      t2, NodeEvent_api(s5)
    ld      t1, 16(s3)
    bne     t2, t1, 2f
    ld      t0, (NodeEvent_api + 8)(s5)
    li      t1, API_STREAM_ITEMS | API_STREAM_ITEM_DONE
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
2:  li      a0, 0
    UNFRAME 0
3:  ld      t0, (NodeEvent_api + 16)(s5)    # JSON: the cursor's depth, 0 before the first byte
    bnez    t0, 4f
    ld      t0, (NodeEvent_api + 8)(s5)
    li      t1, API_STREAM_ITEMS
    and     t0, t0, t1
    beqz    t0, 4f
    API_LIT api_p_comma
4:  ld      t0, NodeApi_op(s4)
    li      a0, NODE_JSON_BLOB_SIDECAR
    li      t1, API_OP_GET_BLOB_SIDECARS
    beq     t0, t1, 5f
    li      a0, NODE_JSON_DATA_COLUMN_SIDECAR
5:  addi    t0, s5, NodeEvent_api_bytes     # the ByteList: its room to s8 - 1, its bytes to s6
    addi    t1, s8, -1
    sub     t1, t1, t0
    sd      t1, 0(t0)
    li      t1, 24
    sd      t1, 8(t0)
    sub     t1, s6, s10
    sd      t1, 16(t0)
    mv      a1, s3
    addi    a2, s5, (NodeEvent_api + 16)
    addi    a3, s5, NodeEvent_api_bytes
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_json
    ld      t0, (NodeEvent_api_bytes + 16)(s5)
    add     s6, s10, t0
    li      t0, LANTERN_JSON_MORE
    beq     a0, t0, 8f
    bnez    a0, 7f
    ld      t0, (NodeEvent_api + 8)(s5)
    li      t1, API_STREAM_ITEMS | API_STREAM_ITEM_DONE
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
8:  li      a0, 0
    UNFRAME 0
7:  li      a0, 2
    UNFRAME 0
END_FUNCTION lantern_api_sidecar_body

/*
 * The pool stream of the NodeApi entry a0 goes to its next entry after slot (node.md,
 * NODE_WORK_API_CHUNK): its slot, data, sent and member, a zero cursor; data 0 with none. Bytes it owned
 * get a NODE_ACT_BYTES_FREE, and API_STREAM_OWN clears. Locals: the entry, the old data, the flags.
 */
LOCAL_FUNCTION lantern_node_api_pool_advance
    FRAME 32
    sd      a0, 0(sp)
    ld      t0, NodeApi_data(a0)
    sd      t0, 8(sp)
    ld      t0, NodeApi_flags(a0)
    sd      t0, 16(sp)
    mv      a1, a0
    ld      t0, NodeApi_slot(a0)
    addi    a0, t0, 1
    call    lantern_node_pool_next
    ld      t0, 0(sp)
    li      t2, 0
    li      t1, -1
    beq     a0, t1, 1f
    sd      a0, NodeApi_slot(t0)
    ld      t1, NodePool_fork(a1)
    sd      t1, NodeApi_sent(t0)
    ld      t1, NodePool_member(a1)
    sd      t1, NodeApi_member(t0)
    ld      t2, NodePool_data_id(a1)
1:  sd      t2, NodeApi_data(t0)
    ld      t1, NodeApi_flags(t0)
    andi    t1, t1, ~API_STREAM_OWN
    sd      t1, NodeApi_flags(t0)
    li      t2, API_STREAM_FOLD             # API_STREAM_FOLD: the cursor holds the aggregate
    and     t2, t1, t2
    bnez    t2, 2f
    addi    a0, t0, NodeApi_cursor
    li      a1, JSON_CURSOR_SIZE
    ZERO_ALIGNED a0, a1, (8 + 32)
2:  ld      t0, 16(sp)                      # API_STREAM_OWN: the old bytes go
    andi    t0, t0, API_STREAM_OWN
    beqz    t0, 9f
    li      a0, NODE_ACT_BYTES_FREE
    ld      a1, 8(sp)
    li      a2, 0
    call    lantern_node_ids
9:  UNFRAME 32
END_FUNCTION lantern_node_api_pool_advance

/*
 * (scratch a0, data a1) -> a0: the pool entry's bytes data folded into the aggregate in the cursor
 * at NodeEvent_api + 16 of the event s5 (node.md, getAggregatedAttestationV2), s4 the entry: of
 * the fork in sent a SingleAttestation (place and length from member) or an Attestation (place its
 * bit, length that of its bits); with data of the root at byte 0, a place not taken, and the
 * length of the aggregate, its bit at byte 272 and its signature added at byte 176 by
 * crypto_bls_aggregate; the first gives the length (40), data (48) and signature; byte 32 counts
 * them. a0 = 0; 1 for bytes that are no attestation or a signature crypto_bls_aggregate rejects;
 * 2 for a short scratch. Locals: scratch, data, signature, length, place, the root (then the list).
 */
LOCAL_FUNCTION lantern_node_api_fold
    FRAME 80
    sd      a0, 0(sp)
    ld      t0, 8(a1)
    add     t0, a1, t0                      # the bytes and their count
    ld      t1, 16(a1)
    ld      t2, NodeApi_sent(s4)
    li      t3, FORK_ELECTRA
    bltu    t2, t3, 1f
    li      t3, 240                         # a SingleAttestation: data at 16, signature at 144
    bne     t1, t3, 71f
    addi    a2, t0, 16
    addi    a3, t0, 144
    ld      a4, NodeApi_member(s4)
    slli    a5, a4, 48
    srli    a5, a5, 48
    srli    a4, a4, 16
    j       3f
1:  li      t3, 228 + 1                     # an Attestation: offset 228, data at 4, signature at 132, its bits
    bltu    t1, t3, 71f
    li      t3, 228 + MAX_VALIDATORS_PER_COMMITTEE / 8 + 1
    bgtu    t1, t3, 71f
    lwu     t3, 0(t0)
    li      t4, 228
    bne     t3, t4, 71f
    addi    a2, t0, 4
    addi    a3, t0, 132
    addi    t5, t0, 228                     # the bits
    addi    t2, t1, -229                    # the last byte: its highest bit is the length's
    add     t3, t5, t2
    lbu     t3, 0(t3)
    beqz    t3, 71f
    li      t4, -1
5:  addi    t4, t4, 1
    srli    t3, t3, 1
    bnez    t3, 5b
    slli    a4, t2, 3
    add     a4, a4, t4
    li      a5, 0                           # the place: the first bit set
2:  bgeu    a5, a4, 71f
    srli    t3, a5, 3
    add     t3, t5, t3
    lbu     t3, 0(t3)
    andi    t4, a5, 7
    srl     t3, t3, t4
    andi    t3, t3, 1
    bnez    t3, 3f
    addi    a5, a5, 1
    j       2b
3:  li      t3, MAX_VALIDATORS_PER_COMMITTEE
    bgtu    a4, t3, 71f
    bgeu    a5, a4, 71f
    sd      a2, 8(sp)
    sd      a3, 16(sp)
    sd      a4, 24(sp)
    sd      a5, 32(sp)
    mv      a0, a2                          # the root of its data: that of the cursor, else not in the aggregate
    ld      a1, 0(sp)
    addi    a2, sp, 40
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_data_root
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 72f
    bnez    a0, 71f
    addi    t0, sp, 40
    addi    t1, s5, (NodeEvent_api + 16)
    NE32    t0, t1, 70f
    ld      a4, 24(sp)
    ld      t0, (NodeEvent_api + 16 + 32)(s5)
    bnez    t0, 4f
    sd      a4, (NodeEvent_api + 16 + 40)(s5)   # the first: its length, data and signature
    addi    a0, s5, (NodeEvent_api + 16 + 48)
    ld      a1, 8(sp)
    li      a2, 128
    call    lantern_copy
    addi    a0, s5, (NodeEvent_api + 16 + 176)
    ld      a1, 16(sp)
    li      a2, 96
    call    lantern_copy
    j       6f
4:  ld      t0, (NodeEvent_api + 16 + 40)(s5)   # a later one: the same length, a place not taken
    bne     t0, a4, 70f
    ld      a5, 32(sp)
    srli    t0, a5, 3
    add     t0, s5, t0
    lbu     t0, (NodeEvent_api + 16 + 272)(t0)
    andi    t1, a5, 7
    srl     t0, t0, t1
    andi    t0, t0, 1
    bnez    t0, 70f
    ld      a0, 0(sp)                       # the two signatures: a BlsSignatureList at the end of scratch
    ld      t0, 0(a0)
    li      t1, 24 + 2 * 96 + 8
    bltu    t0, t1, 72f
    addi    t0, t0, -(24 + 2 * 96)
    andi    t0, t0, -8
    add     t0, a0, t0
    sd      t0, 40(sp)
    li      t1, 24 + 2 * 96
    sd      t1, 0(t0)
    li      t1, 24
    sd      t1, 8(t0)
    li      t1, 2
    sd      t1, 16(t0)
    addi    a0, t0, 24
    addi    a1, s5, (NodeEvent_api + 16 + 176)
    li      a2, 96
    call    lantern_copy
    ld      a0, 40(sp)
    addi    a0, a0, 24 + 96
    ld      a1, 16(sp)
    li      a2, 96
    call    lantern_copy
    ld      a0, 40(sp)
    addi    a1, s5, (NodeEvent_api + 16 + 176)
    CALL_GLOBAL crypto_bls_aggregate
    bnez    a0, 71f
6:  ld      a5, 32(sp)                      # its place's bit; one more
    srli    t0, a5, 3
    add     t0, s5, t0
    lbu     t1, (NodeEvent_api + 16 + 272)(t0)
    andi    t2, a5, 7
    li      t3, 1
    sll     t3, t3, t2
    or      t1, t1, t3
    sb      t1, (NodeEvent_api + 16 + 272)(t0)
    ld      t0, (NodeEvent_api + 16 + 32)(s5)
    addi    t0, t0, 1
    sd      t0, (NodeEvent_api + 16 + 32)(s5)
70: li      a0, 0
    UNFRAME 80
71: li      a0, 1
    UNFRAME 80
72: li      a0, 2
    UNFRAME 80
END_FUNCTION lantern_node_api_fold
.if MAX_VALIDATORS_PER_COMMITTEE > 2048 || 48 + 128 + 96 + 2048 / 8 > JSON_CURSOR_SIZE
.error "node_api_fold: the aggregate's bits fit the cursor from byte 272"
.endif

.set API_SYNC_SUBCOMMITTEE_SIZE, SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT

/*
 * (scratch a0, data a1, state a2) -> a0: the pool entry's bytes data, a SyncCommitteeMessage,
 * folded into the contribution in the cursor at NodeEvent_api + 16 of the event s5 (node.md,
 * produceSyncCommitteeContribution), s4 the entry, state the head's post-state: with the
 * beacon_block_root at byte 0, and none of its places in the subcommittee filter_index
 * (lantern_node_sync_positions of the fork `fork`) set in the bits at byte 144, each of them is
 * set and its signature added at byte 48 once for each (crypto_bls_aggregate); byte 32 counts
 * them. a0 = 0; 1 for bytes of another size, no state, or a signature crypto_bls_aggregate
 * rejects; 2 for a short scratch. Locals: scratch, the state, the bytes, the places
 * (SYNC_COMMITTEE_SIZE / 8 bytes), the subcommittee's places, the place, the list.
 */
LOCAL_FUNCTION lantern_node_api_sync_fold
    FRAME 128
    sd      a0, 0(sp)
    ld      t0, 16(a1)
    li      t1, 144
    bne     t0, t1, 71f
    beqz    a2, 71f
    sd      a2, 8(sp)
    ld      t0, 8(a1)
    add     t0, a1, t0
    sd      t0, 16(sp)
    addi    t1, t0, 8                       # its beacon_block_root: the contribution's, else not in it
    addi    t2, s5, (NodeEvent_api + 16)
    NE32W   t1, t2, 70f
    ld      a0, 8(sp)                       # its places, for its slot
    ld      t0, 16(sp)
    ld      a1, 0(t0)
    ld      a2, 40(t0)
    addi    a3, sp, 32
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_sync_positions
    bnez    a0, 71f
    ld      t0, NodeApi_filter_index(s4)    # those of the subcommittee: none taken, one at least
    li      t1, API_SYNC_SUBCOMMITTEE_SIZE / 8
    mul     t0, t0, t1
    addi    t0, t0, 32
    add     t0, sp, t0
    sd      t0, 96(sp)
    addi    t2, s5, (NodeEvent_api + 16 + 144)
    li      t1, 0
    li      t3, 0
1:  li      t4, API_SYNC_SUBCOMMITTEE_SIZE / 8
    bgeu    t1, t4, 2f
    add     t4, t0, t1
    lbu     t4, 0(t4)
    add     t5, t2, t1
    lbu     t5, 0(t5)
    and     t5, t4, t5
    bnez    t5, 70f
    or      t3, t3, t4
    addi    t1, t1, 1
    j       1b
2:  beqz    t3, 70f
    sd      zero, 104(sp)
3:  ld      t1, 104(sp)                     # each place: its bit, its signature once more
    li      t0, API_SYNC_SUBCOMMITTEE_SIZE
    bgeu    t1, t0, 70f
    ld      t0, 96(sp)
    srli    t2, t1, 3
    add     t2, t0, t2
    lbu     t2, 0(t2)
    andi    t3, t1, 7
    srl     t2, t2, t3
    andi    t2, t2, 1
    beqz    t2, 6f
    srli    t2, t1, 3
    add     t2, s5, t2
    lbu     t4, (NodeEvent_api + 16 + 144)(t2)
    li      t5, 1
    sll     t5, t5, t3
    or      t4, t4, t5
    sb      t4, (NodeEvent_api + 16 + 144)(t2)
    ld      t0, (NodeEvent_api + 16 + 32)(s5)
    bnez    t0, 4f
    addi    a0, s5, (NodeEvent_api + 16 + 48)  # the first: its signature
    ld      a1, 16(sp)
    addi    a1, a1, 48
    li      a2, 96
    call    lantern_copy
    j       5f
4:  ld      a0, 0(sp)                       # else the two signatures: a BlsSignatureList at the end of scratch
    ld      t0, 0(a0)
    li      t1, 24 + 2 * 96 + 8
    bltu    t0, t1, 72f
    addi    t0, t0, -(24 + 2 * 96)
    andi    t0, t0, -8
    add     t0, a0, t0
    sd      t0, 112(sp)
    li      t1, 24 + 2 * 96
    sd      t1, 0(t0)
    li      t1, 24
    sd      t1, 8(t0)
    li      t1, 2
    sd      t1, 16(t0)
    addi    a0, t0, 24
    addi    a1, s5, (NodeEvent_api + 16 + 48)
    li      a2, 96
    call    lantern_copy
    ld      a0, 112(sp)
    addi    a0, a0, 24 + 96
    ld      a1, 16(sp)
    addi    a1, a1, 48
    li      a2, 96
    call    lantern_copy
    ld      a0, 112(sp)
    addi    a1, s5, (NodeEvent_api + 16 + 48)
    CALL_GLOBAL crypto_bls_aggregate
    bnez    a0, 71f
5:  ld      t0, (NodeEvent_api + 16 + 32)(s5)
    addi    t0, t0, 1
    sd      t0, (NodeEvent_api + 16 + 32)(s5)
6:  ld      t1, 104(sp)
    addi    t1, t1, 1
    sd      t1, 104(sp)
    j       3b
70: li      a0, 0
    UNFRAME 128
71: li      a0, 1
    UNFRAME 128
72: li      a0, 2
    UNFRAME 128
END_FUNCTION lantern_node_api_sync_fold
.if SYNC_COMMITTEE_SIZE / 8 > 64 || API_SYNC_SUBCOMMITTEE_SIZE % 8 || 144 + API_SYNC_SUBCOMMITTEE_SIZE / 8 > JSON_CURSOR_SIZE
.error "node_api_sync_fold: the places fit its locals, a subcommittee's places are whole bytes"
.endif

/*
 * (out a0) -> a0: the contribution in the cursor at NodeEvent_api + 16 of the event s5 as the SSZ
 * bytes of a SyncCommitteeContribution at out, a1 their count (node.md,
 * produceSyncCommitteeContribution): slot filter_slot, the beacon_block_root, subcommittee_index
 * filter_index of the entry s4, the bits, the signature. a0 = 0. Locals: out.
 */
LOCAL_FUNCTION lantern_node_api_contribution
    FRAME 16
    sd      a0, 0(sp)
    ld      t0, NodeApi_filter_slot(s4)
    sd      t0, 0(a0)
    addi    a0, a0, 8
    addi    a1, s5, (NodeEvent_api + 16)
    li      a2, 32
    call    lantern_copy
    ld      a0, 0(sp)
    ld      t0, NodeApi_filter_index(s4)
    sd      t0, 40(a0)
    addi    a0, a0, 48
    addi    a1, s5, (NodeEvent_api + 16 + 144)
    li      a2, API_SYNC_SUBCOMMITTEE_SIZE / 8
    call    lantern_copy
    ld      a0, 0(sp)
    addi    a0, a0, 48 + API_SYNC_SUBCOMMITTEE_SIZE / 8
    addi    a1, s5, (NodeEvent_api + 16 + 48)
    li      a2, 96
    call    lantern_copy
    li      a1, 48 + API_SYNC_SUBCOMMITTEE_SIZE / 8 + 96
    li      a0, 0
    UNFRAME 16
END_FUNCTION lantern_node_api_contribution

/*
 * (out a0) -> a0: the aggregate in the cursor at NodeEvent_api + 16 of the event s5 as the SSZ
 * bytes of the Attestation of the fork of the entry s4 at out, a1 their count (node.md,
 * getAggregatedAttestationV2): aggregation_bits of the cursor's length with its bits, data,
 * signature; from electra committee_bits with the bit of filter_index. a0 = 0; 1 for a committee
 * index not below MAX_COMMITTEES_PER_SLOT. Locals: out, the fixed part's size, the count.
 */
LOCAL_FUNCTION lantern_node_api_aggregate
    FRAME 32
    sd      a0, 0(sp)
    li      t0, 228                         # the fixed part: 228 bytes, from electra with committee_bits
    ld      t1, NodeApi_fork(s4)
    li      t2, FORK_ELECTRA
    bltu    t1, t2, 1f
    li      t0, NODE_POOL_ATTESTATION_FIXED
1:  sd      t0, 8(sp)
    ld      t1, (NodeEvent_api + 16 + 40)(s5)   # the bits' bytes, with the length's bit
    srli    t1, t1, 3
    add     a1, t0, t1
    addi    a1, a1, 1
    sd      a1, 16(sp)
    ZERO_SPAN a0, a1, (8 + 32)
    ld      a0, 0(sp)
    ld      t0, 8(sp)
    sw      t0, 0(a0)                       # the offset of aggregation_bits, data and signature
    addi    a0, a0, 4
    addi    a1, s5, (NodeEvent_api + 16 + 48)
    li      a2, 128 + 96
    call    lantern_copy
    ld      t0, 8(sp)
    li      t1, 228
    beq     t0, t1, 2f
    ld      t0, NodeApi_filter_index(s4)    # committee_bits
    li      t1, MAX_COMMITTEES_PER_SLOT
    bgeu    t0, t1, 71f
    ld      t1, 0(sp)
    srli    t2, t0, 3
    add     t1, t1, t2
    lbu     t2, 228(t1)
    andi    t3, t0, 7
    li      t4, 1
    sll     t4, t4, t3
    or      t2, t2, t4
    sb      t2, 228(t1)
2:  ld      a0, 0(sp)                       # the bits, then the length's bit
    ld      t0, 8(sp)
    add     a0, a0, t0
    addi    a1, s5, (NodeEvent_api + 16 + 272)
    ld      a2, (NodeEvent_api + 16 + 40)(s5)
    addi    a2, a2, 7
    srli    a2, a2, 3
    call    lantern_copy
    ld      t1, 0(sp)
    ld      t0, 8(sp)
    add     t1, t1, t0
    ld      t0, (NodeEvent_api + 16 + 40)(s5)
    srli    t2, t0, 3
    add     t1, t1, t2
    lbu     t2, 0(t1)
    andi    t3, t0, 7
    li      t4, 1
    sll     t4, t4, t3
    or      t2, t2, t4
    sb      t2, 0(t1)
    ld      a1, 16(sp)
    li      a0, 0
    UNFRAME 32
71: li      a0, 1
    UNFRAME 32
END_FUNCTION lantern_node_api_aggregate
.if NODE_API_FIRST_ROOM < API_HEAD_ROOM + NODE_POOL_ATTESTATION_FIXED + MAX_VALIDATORS_PER_COMMITTEE / 8 + 1
.error "node_api_aggregate: an Attestation of one committee fits the first chunk"
.endif

.set API_PTC_ITEM, PTC_SIZE / 8 + 42 + 96   # a PayloadAttestation's SSZ bytes
.set API_PTC_ITEM_ROOM, (24 + API_PTC_ITEM + 7) & ~7

/*
 * a0 = -1, 0 or 1 as the PayloadAttestationData at a0 is below, equal to or above that at a1
 * (node.md, getPoolPayloadAttestations): by slot, then the bytes of beacon_block_root, then
 * payload_present, then blob_data_available. A leaf; uses t0-t3.
 */
LOCAL_FUNCTION lantern_api_ptc_cmp
    UNWIND_END_PROLOGUE
    ld      t0, 32(a0)
    ld      t1, 32(a1)
    bne     t0, t1, 8f
    li      t2, 0
1:  add     t0, a0, t2
    lbu     t0, 0(t0)
    add     t1, a1, t2
    lbu     t1, 0(t1)
    bne     t0, t1, 8f
    addi    t2, t2, 1
    li      t3, 32
    bne     t2, t3, 2f
    li      t2, 40
2:  li      t3, 42
    bltu    t2, t3, 1b
    li      a0, 0
    ret
8:  sltu    a0, t1, t0
    sltu    t0, t0, t1
    sub     a0, a0, t0
    ret
END_FUNCTION lantern_api_ptc_cmp

/*
 * (scratch a0, data a1, state a2, node a3) -> a0: the pool entry's bytes data, a
 * PayloadAttestationMessage, in the pass of the getPoolPayloadAttestations stream s4 (node.md,
 * getPoolPayloadAttestations) in the cursor at NodeEvent_api + 16 of the event s5, state the head's
 * post-state. With get_ptc(state, data.slot) (lantern_node_ptc of the fork of the state's slot, the
 * node's config) at scratch + 8: an entry of a slot it does not give, or whose validator_index is at
 * no position of it, is left out. Else with the target at byte 0 (bit 0 of byte 48) and a data equal
 * to it (lantern_api_ptc_cmp): each position of its validator_index not set in the bits at byte 112
 * is set and its signature added at byte 176 once for each (crypto_bls_aggregate); byte 104 counts
 * them. With no target, or a data above it: the data becomes the next at byte 56 (bit 1 of byte 48)
 * when there is none or it is below the next. a0 = 0; 1 for bytes of another size, no state, or a
 * signature crypto_bls_aggregate rejects; 2 for a short scratch. Locals: scratch, the state, the
 * bytes, the node, the position, the list.
 */
LOCAL_FUNCTION lantern_node_api_ptc_fold
    FRAME (NODE_FORK_LOCALS + 48)
    sd      a0, 0(sp)
    sd      a2, 8(sp)
    sd      a3, 24(sp)
    ld      t0, 16(a1)
    li      t1, 146
    bne     t0, t1, 71f
    beqz    a2, 71f
    ld      t0, 0(a0)
    li      t1, 16 + 8 * PTC_SIZE + 24 + 2 * 96 + 8
    bltu    t0, t1, 72f
    ld      t0, 8(a1)
    add     t0, a1, t0
    sd      t0, 16(sp)
    ld      a0, NODE_STATE_SLOT(a2)         # get_ptc(state, data.slot) at scratch + 8
    addi    a1, a3, Node_config
    NODE_FORK 48
    mv      t6, a0
    ld      a0, 8(sp)
    ld      t0, 16(sp)
    ld      a1, 40(t0)
    ld      a2, 24(sp)
    addi    a2, a2, Node_config
    ld      a3, 0(sp)
    addi    a3, a3, 8
    FORK_CALL node_ptc
    bnez    a0, 70f
    ld      t0, 16(sp)                      # its validator_index at a position
    ld      t0, 0(t0)
    ld      t1, 0(sp)
    addi    t1, t1, 16
    li      t2, 0
    li      t3, PTC_SIZE
1:  ld      t4, 0(t1)
    beq     t4, t0, 2f
    addi    t1, t1, 8
    addi    t2, t2, 1
    bltu    t2, t3, 1b
    j       70f
2:  ld      t0, (NodeEvent_api + 16 + 48)(s5)
    andi    t0, t0, 1
    beqz    t0, 4f
    ld      a0, 16(sp)                      # the target: fold; below it: none
    addi    a0, a0, 8
    addi    a1, s5, (NodeEvent_api + 16)
    call    lantern_api_ptc_cmp
    beqz    a0, 5f
    bltz    a0, 70f
4:  ld      t0, (NodeEvent_api + 16 + 48)(s5)  # the next: the least data above the target
    andi    t0, t0, 2
    beqz    t0, 41f
    ld      a0, 16(sp)
    addi    a0, a0, 8
    addi    a1, s5, (NodeEvent_api + 16 + 56)
    call    lantern_api_ptc_cmp
    bgez    a0, 70f
41: addi    a0, s5, (NodeEvent_api + 16 + 56)
    ld      a1, 16(sp)
    addi    a1, a1, 8
    li      a2, 42
    call    lantern_copy
    ld      t0, (NodeEvent_api + 16 + 48)(s5)
    ori     t0, t0, 2
    sd      t0, (NodeEvent_api + 16 + 48)(s5)
    j       70f
5:  sd      zero, 32(sp)
6:  ld      t2, 32(sp)                      # each position of its validator_index: its bit, its signature once more
    li      t3, PTC_SIZE
    bgeu    t2, t3, 70f
    ld      t1, 0(sp)
    slli    t3, t2, 3
    add     t1, t1, t3
    ld      t1, 16(t1)
    ld      t0, 16(sp)
    ld      t0, 0(t0)
    bne     t1, t0, 9f
    srli    t3, t2, 3
    add     t3, s5, t3
    lbu     t4, (NodeEvent_api + 16 + 112)(t3)
    andi    t5, t2, 7
    srl     t6, t4, t5
    andi    t6, t6, 1
    bnez    t6, 9f
    li      t6, 1
    sll     t6, t6, t5
    or      t4, t4, t6
    sb      t4, (NodeEvent_api + 16 + 112)(t3)
    ld      t0, (NodeEvent_api + 16 + 104)(s5)
    bnez    t0, 7f
    addi    a0, s5, (NodeEvent_api + 16 + 176)  # the first: its signature
    ld      a1, 16(sp)
    addi    a1, a1, 50
    li      a2, 96
    call    lantern_copy
    j       8f
7:  ld      a0, 0(sp)                       # else the two signatures: a BlsSignatureList at the end of scratch
    ld      t0, 0(a0)
    addi    t0, t0, -(24 + 2 * 96)
    andi    t0, t0, -8
    add     t0, a0, t0
    sd      t0, 40(sp)
    li      t1, 24 + 2 * 96
    sd      t1, 0(t0)
    li      t1, 24
    sd      t1, 8(t0)
    li      t1, 2
    sd      t1, 16(t0)
    addi    a0, t0, 24
    addi    a1, s5, (NodeEvent_api + 16 + 176)
    li      a2, 96
    call    lantern_copy
    ld      a0, 40(sp)
    addi    a0, a0, 24 + 96
    ld      a1, 16(sp)
    addi    a1, a1, 50
    li      a2, 96
    call    lantern_copy
    ld      a0, 40(sp)
    addi    a1, s5, (NodeEvent_api + 16 + 176)
    CALL_GLOBAL crypto_bls_aggregate
    bnez    a0, 71f
8:  ld      t0, (NodeEvent_api + 16 + 104)(s5)
    addi    t0, t0, 1
    sd      t0, (NodeEvent_api + 16 + 104)(s5)
9:  ld      t0, 32(sp)
    addi    t0, t0, 1
    sd      t0, 32(sp)
    j       6b
70: li      a0, 0
    UNFRAME (NODE_FORK_LOCALS + 48)
71: li      a0, 1
    UNFRAME (NODE_FORK_LOCALS + 48)
72: li      a0, 2
    UNFRAME (NODE_FORK_LOCALS + 48)
END_FUNCTION lantern_node_api_ptc_fold
.if PTC_SIZE > 512 || PTC_SIZE % 8 || 112 + PTC_SIZE / 8 > 176 || 176 + 96 > JSON_CURSOR_SIZE
.error "node_api_ptc_fold: the bits and the signature fit the cursor"
.endif

/*
 * (scratch a0) -> a0, a1: the end of a pass of the getPoolPayloadAttestations stream s4 (node.md,
 * getPoolPayloadAttestations), the cursor at NodeEvent_api + 16 of the event s5 as
 * lantern_node_api_ptc_fold leaves it. With a count at byte 104: a1 = a ByteList at the end of
 * scratch, after a zero JsonCursor, of the SSZ bytes of a PayloadAttestation: the bits at byte 112,
 * the target at byte 0, the signature at byte 176; else a1 = 0. Then the next pass in the cursor:
 * the next at byte 56 the target with bit 0 of byte 48, or with none bit 2 of byte 48 (the last);
 * the rest of the fold zero. a0 = 0; 2 for a short scratch. Locals: scratch, the ByteList.
 */
LOCAL_FUNCTION lantern_node_api_ptc_pass
    FRAME 16
    sd      a0, 0(sp)
    sd      zero, 8(sp)
    ld      t0, (NodeEvent_api + 16 + 104)(s5)
    beqz    t0, 2f
    ld      t0, 0(a0)
    li      t1, JSON_CURSOR_SIZE + API_PTC_ITEM_ROOM
    bltu    t0, t1, 72f
    sub     t0, t0, t1
    sd      t0, 0(a0)
    add     a0, a0, t0
    li      a1, JSON_CURSOR_SIZE
    ZERO_SPAN a0, a1, (8 + 16)
    ld      a0, 0(sp)
    ld      t0, 0(a0)
    add     t0, a0, t0
    li      t1, JSON_CURSOR_SIZE
    add     t0, t0, t1
    sd      t0, 8(sp)
    li      t1, API_PTC_ITEM_ROOM
    sd      t1, 0(t0)
    li      t1, 24
    sd      t1, 8(t0)
    li      t1, API_PTC_ITEM
    sd      t1, 16(t0)
    addi    a0, t0, 24
    addi    a1, s5, (NodeEvent_api + 16 + 112)
    li      a2, PTC_SIZE / 8
    call    lantern_copy
    ld      a0, 8(sp)
    addi    a0, a0, 24 + PTC_SIZE / 8
    addi    a1, s5, (NodeEvent_api + 16)
    li      a2, 42
    call    lantern_copy
    ld      a0, 8(sp)
    addi    a0, a0, 24 + PTC_SIZE / 8 + 42
    addi    a1, s5, (NodeEvent_api + 16 + 176)
    li      a2, 96
    call    lantern_copy
2:  ld      t0, (NodeEvent_api + 16 + 48)(s5)  # the next pass
    andi    t0, t0, 2
    beqz    t0, 3f
    addi    a0, s5, (NodeEvent_api + 16)
    addi    a1, s5, (NodeEvent_api + 16 + 56)
    li      a2, 48
    call    lantern_copy
    li      t1, 1
    j       4f
3:  li      t1, 4
4:  sd      t1, (NodeEvent_api + 16 + 48)(s5)
    addi    a0, s5, (NodeEvent_api + 16 + 56)
    li      a1, 176 + 96 - 56
    ZERO_ALIGNED a0, a1, (8 + 16)
    li      a0, 0
    ld      a1, 8(sp)
    UNFRAME 16
72: li      a0, 2
    li      a1, 0
    UNFRAME 16
END_FUNCTION lantern_node_api_ptc_pass
.if JSON_CURSOR_SIZE % 8 || NODE_API_FIRST_ROOM < API_HEAD_ROOM + 32 + 1 + 64 + 2 * API_PTC_ITEM + 200 + 2 + 7
.error "node_api_ptc_pass: the cursor is whole words; a PayloadAttestation's JSON fits the first chunk"
.endif

/*
 * getPoolPayloadAttestations' answer, as lantern_api_stream_json (node.md,
 * getPoolPayloadAttestations): with the bytes s3 of a pass's PayloadAttestation
 * (lantern_node_api_ptc_pass), as SSZ its bytes; as JSON after , when API_STREAM_ITEMS is set, its
 * JSON by lantern_node_json of the fork of the entry with the JsonCursor before the bytes'
 * ByteList, then API_STREAM_ITEMS in the event. When the pass was the last (bit 2 of byte 48 of
 * the cursor at NodeEvent_api + 16), as JSON then ]}. a0 = 1 when the answer is whole, 0 when
 * more is to come, 2 for bytes that are no encoding, 3 for too little room.
 */
LOCAL_FUNCTION lantern_api_ptc_json
    FRAME 0
    beqz    s3, 5f
    ld      t0, (NodeEvent_api + 8)(s5)
    andi    t1, t0, API_STREAM_SSZ
    beqz    t1, 2f
    ld      a2, 16(s3)                      # SSZ: the bytes
    sub     t1, s8, s6
    bltu    t1, a2, 93f
    ld      a1, 8(s3)
    add     a1, s3, a1
    mv      a0, s6
    add     s6, s6, a2
    call    lantern_copy
    j       5f
2:  li      t1, API_STREAM_ITEMS
    and     t1, t0, t1
    beqz    t1, 3f
    API_LIT api_p_comma
3:  addi    t0, s5, NodeEvent_api_bytes     # the ByteList: its room to s8 - 1, its bytes to s6
    addi    t1, s8, -1
    sub     t1, t1, t0
    sd      t1, 0(t0)
    li      t1, 24
    sd      t1, 8(t0)
    sub     t1, s6, s10
    sd      t1, 16(t0)
    li      a0, NODE_JSON_PAYLOAD_ATTESTATION
    mv      a1, s3
    li      t1, JSON_CURSOR_SIZE
    sub     a2, s3, t1
    addi    a3, s5, NodeEvent_api_bytes
    ld      t6, NodeApi_fork(s4)
    FORK_CALL node_json
    ld      t0, (NodeEvent_api_bytes + 16)(s5)
    add     s6, s10, t0
    li      t0, LANTERN_JSON_MORE
    beq     a0, t0, 93f
    bnez    a0, 92f
    ld      t0, (NodeEvent_api + 8)(s5)
    li      t1, API_STREAM_ITEMS
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
5:  ld      t0, (NodeEvent_api + 16 + 48)(s5)
    andi    t0, t0, 4
    beqz    t0, 8f
    ld      t0, (NodeEvent_api + 8)(s5)
    andi    t0, t0, API_STREAM_SSZ
    bnez    t0, 6f
    API_LIT api_v_end
6:  li      a0, 1
    UNFRAME 0
8:  li      a0, 0
    UNFRAME 0
92: li      a0, 2
    UNFRAME 0
93: li      a0, 3
    UNFRAME 0
END_FUNCTION lantern_api_ptc_json

/*
 * A pool stream's JSON, as lantern_api_stream_json: with the bytes s3, the JSON of the pool entry from
 * the cursor at NodeEvent_api + 16, by lantern_node_json of the fork in sent (NodeEvent_api) and
 * the kind of the GET, after , when API_STREAM_ITEMS is set and the cursor is at its start; once
 * whole, API_STREAM_ITEMS and API_STREAM_ITEM_DONE in the event. With s3 = 0: ]}. As SSZ
 * (API_STREAM_SSZ): the bytes from the count in the cursor's first word on, as many as fit, the
 * count after them; with s3 = 0 none. a0 = 1 when the answer is whole, 0 when more is to come, 2
 * for bytes that are no encoding.
 */
LOCAL_FUNCTION lantern_api_pool_json
    FRAME 0
    ld      t0, (NodeEvent_api + 8)(s5)
    andi    t0, t0, API_STREAM_SSZ
    bnez    t0, 10f
    bnez    s3, 1f
    API_LIT api_v_end
    li      a0, 1
    UNFRAME 0
10: beqz    s3, 11f                         # SSZ: the bytes from the count on
    ld      t0, (NodeEvent_api + 16)(s5)
    ld      a2, 16(s3)
    sub     a2, a2, t0
    sub     t1, s8, s6
    bgeu    t1, a2, 12f
    mv      a2, t1
12: ld      a1, 8(s3)
    add     a1, s3, a1
    add     a1, a1, t0
    add     t0, t0, a2
    sd      t0, (NodeEvent_api + 16)(s5)
    mv      a0, s6
    add     s6, s6, a2
    call    lantern_copy
    ld      t0, (NodeEvent_api + 16)(s5)
    ld      t1, 16(s3)
    bne     t0, t1, 8f
    ld      t0, (NodeEvent_api + 8)(s5)     # whole: the entry is done
    li      t1, API_STREAM_ITEMS | API_STREAM_ITEM_DONE
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
    j       8f
11: li      a0, 1
    UNFRAME 0
1:  ld      t0, (NodeEvent_api + 16)(s5)    # the cursor's depth: 0 before the first byte
    bnez    t0, 2f
    ld      t0, (NodeEvent_api + 8)(s5)
    li      t1, API_STREAM_ITEMS
    and     t0, t0, t1
    beqz    t0, 2f
    API_LIT api_p_comma
2:  ld      t0, NodeApi_op(s4)              # the kind of the GET's operation
    li      a0, NODE_JSON_EXIT
    li      t1, API_OP_GET_POOL_VOLUNTARY_EXITS
    beq     t0, t1, 3f
    li      a0, NODE_JSON_PROPOSER_SLASHING
    li      t1, API_OP_GET_POOL_PROPOSER_SLASHINGS
    beq     t0, t1, 3f
    li      a0, NODE_JSON_ATTESTER_SLASHING
    li      t1, API_OP_GET_POOL_ATTESTER_SLASHINGS_V2
    beq     t0, t1, 3f
    li      a0, NODE_JSON_ATTESTATION
    li      t1, API_OP_GET_POOL_ATTESTATIONS_V2
    beq     t0, t1, 3f
    li      a0, NODE_JSON_PROPOSER_PREFERENCES
    li      t1, API_OP_GET_PROPOSER_PREFERENCES
    beq     t0, t1, 3f
    li      a0, NODE_JSON_BLS_CHANGE
3:  addi    t0, s5, NodeEvent_api_bytes     # the ByteList: its room to s8 - 1, its bytes to s6
    addi    t1, s8, -1
    sub     t1, t1, t0
    sd      t1, 0(t0)
    li      t1, 24
    sd      t1, 8(t0)
    sub     t1, s6, s10
    sd      t1, 16(t0)
    mv      a1, s3
    addi    a2, s5, (NodeEvent_api + 16)
    addi    a3, s5, NodeEvent_api_bytes
    ld      t6, NodeEvent_api(s5)
    FORK_CALL node_json
    ld      t0, (NodeEvent_api_bytes + 16)(s5)
    add     s6, s10, t0
    li      t0, LANTERN_JSON_MORE
    beq     a0, t0, 8f
    bnez    a0, 7f
    ld      t0, (NodeEvent_api + 8)(s5)     # whole: the entry is done
    li      t1, API_STREAM_ITEMS | API_STREAM_ITEM_DONE
    or      t0, t0, t1
    sd      t0, (NodeEvent_api + 8)(s5)
8:  li      a0, 0
    UNFRAME 0
7:  li      a0, 2
    UNFRAME 0
END_FUNCTION lantern_api_pool_json

/*
 * The failures of the event s4 of a NODE_WORK_API_SUBMIT: {"index":<i>,"message":"REJECT"} for
 * each record of LANTERN_GOSSIP_REJECT, with , between, then ]}. Locals: the record, its index,
 * the failures written.
 */
LOCAL_FUNCTION lantern_api_failures
    FRAME 32
    ld      t0, (NodeEvent_chunk + 8)(s4)
    addi    t1, s4, NodeEvent_chunk
    add     t0, t1, t0
    sd      t0, 0(sp)
    sd      zero, 8(sp)
    sd      zero, 16(sp)
1:  ld      t0, 8(sp)
    ld      t1, NodeEvent_index(s4)
    bgeu    t0, t1, 9f
    ld      t0, 0(sp)
    ld      t1, 0(t0)
    li      t2, LANTERN_GOSSIP_REJECT
    bne     t1, t2, 3f
    ld      t0, 16(sp)
    beqz    t0, 2f
    API_LIT api_p_comma
2:  API_LIT api_f_index
    ld      a0, 8(sp)
    call    lantern_api_dec
    API_LIT api_f_reject
    ld      t0, 16(sp)
    addi    t0, t0, 1
    sd      t0, 16(sp)
3:  ld      t0, 0(sp)                       # the next record: its code, its subnet, then its ByteList
    ld      t1, 16(t0)
    addi    t0, t0, 16
    add     t0, t0, t1
    sd      t0, 0(sp)
    ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
    j       1b
9:  API_LIT api_v_end
    UNFRAME 32
END_FUNCTION lantern_api_failures

/*
 * The failures of the local entry s4 of submitProposerPreferences (node.md, Local messages):
 * {"index":<i>,"message":"REJECT"} for each place i below NodeApi_records whose bit is set in
 * NodeApi_failures, with , between, then ]}. Locals: the place, the failures written.
 */
LOCAL_FUNCTION lantern_api_failure_bits
    FRAME 16
    sd      zero, 0(sp)
    sd      zero, 8(sp)
1:  ld      t0, 0(sp)
    ld      t1, NodeApi_records(s4)
    bgeu    t0, t1, 9f
    srli    t1, t0, 6
    slli    t1, t1, 3
    add     t1, s4, t1
    ld      t1, NodeApi_failures(t1)
    srl     t1, t1, t0
    andi    t1, t1, 1
    beqz    t1, 3f
    ld      t0, 8(sp)
    beqz    t0, 2f
    API_LIT api_p_comma
2:  API_LIT api_f_index
    ld      a0, 0(sp)
    call    lantern_api_dec
    API_LIT api_f_reject
    ld      t0, 8(sp)
    addi    t0, t0, 1
    sd      t0, 8(sp)
3:  ld      t0, 0(sp)
    addi    t0, t0, 1
    sd      t0, 0(sp)
    j       1b
9:  API_LIT api_v_end
    UNFRAME 16
END_FUNCTION lantern_api_failure_bits

/*
 * (connection a0, route a1, flags a2, request a3, view a4) -> a0: a pool POST (node.md,
 * NODE_EV_API): a NODE_ACT_BYTES_PUT of the body and a NODE_WORK_API_SUBMIT; 0 once queued, else
 * the status of the error to answer. Locals: the connection, the flags, the route, the view, the
 * head's post-state, a ByteList head whose offset reaches the body.
 */
LOCAL_FUNCTION lantern_node_api_submit
    FRAME 64
    sd      a0, 0(sp)
    sd      a2, 8(sp)
    sd      a1, 16(sp)
    sd      a4, 24(sp)
    ld      t0, ApiRoute_body(a1)           # an SSZ body: an answer flag
    li      t1, API_TYPE_SSZ
    bne     t0, t1, 11f
    ori     a2, a2, API_ANSWER_SSZ
    sd      a2, 8(sp)
11: ld      t0, ApiRoute_op(a1)             # payload attestation messages, a bid, preferences: the header's fork and the store's of gloas on
    li      t1, API_OP_SUBMIT_PAYLOAD_ATTESTATION_MESSAGES
    beq     t0, t1, 14f
    li      t1, API_OP_PUBLISH_EXECUTION_PAYLOAD_BID
    beq     t0, t1, 14f
    li      t1, API_OP_SUBMIT_PROPOSER_PREFERENCES
    bne     t0, t1, 13f
14:
    li      t2, FORK_GLOAS
    ld      t1, ApiRoute_consensus_version(a1)
    bltu    t1, t2, 80f
    ld      t1, ApiView_fork(a4)
    bgeu    t1, t2, 1f
    li      t1, API_OP_SUBMIT_PROPOSER_PREFERENCES  # preferences in the epoch before the gloas fork: of gloas
    bne     t0, t1, 80f
    ld      t0, ApiView_current_slot(a4)
    li      t1, SLOTS_PER_EPOCH
    divu    t0, t0, t1
    addi    t0, t0, 1
    LDQ     t1, s1, Node_config + CONFIG_GLOAS_FORK_EPOCH
    bltu    t0, t1, 80f
    j       1f
13: li      t1, API_OP_SUBMIT_POOL_ATTESTATIONS_V2   # the AttesterSlashing, attestation or aggregate type of the store's fork
    beq     t0, t1, 12f
    li      t1, API_OP_PUBLISH_AGGREGATE_AND_PROOFS_V2
    beq     t0, t1, 12f
    li      t1, API_OP_SUBMIT_POOL_ATTESTER_SLASHINGS_V2
    bne     t0, t1, 1f
12:
    li      t2, FORK_ELECTRA
    ld      t0, ApiRoute_consensus_version(a1)
    sltu    t0, t0, t2
    ld      t1, ApiView_fork(a4)
    sltu    t1, t1, t2
    bne     t0, t1, 80f
1:  ld      t0, (HttpRequest_body + 8)(a3)  # a body of no bytes: 400
    beqz    t0, 80f
    ld      t1, HttpRequest_body(a3)
    add     t1, a3, t1
    addi    t2, sp, 40
    sub     t1, t1, t2
    sd      t0, 40(sp)
    sd      t1, 48(sp)
    sd      t0, 56(sp)
    addi    a0, s1, Node_head_root          # the head's post-state, else 500
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 81f
    ld      t0, NodeBlock_state_id(a1)
    beqz    t0, 81f
    sd      t0, 32(sp)
    addi    a0, sp, 40
    call    lantern_node_put
    mv      a3, a0
    li      a0, NODE_WORK_API_SUBMIT
    ld      a1, 32(sp)
    li      a2, 0
    ld      a4, 0(sp)
    ld      t0, 16(sp)
    ld      a5, ApiRoute_op(t0)
    ld      t0, 8(sp)
    slli    t0, t0, 8
    or      a5, a5, t0
    ld      t0, 24(sp)
    ld      t0, ApiView_fork(t0)
    li      t1, FORK_GLOAS                  # the work's fork: the store's, but gloas for preferences before it
    bgeu    t0, t1, 2f
    ld      t2, 16(sp)
    ld      t2, ApiRoute_op(t2)
    li      t1, API_OP_SUBMIT_PROPOSER_PREFERENCES
    bne     t2, t1, 2f
    li      t0, FORK_GLOAS
2:  slli    t0, t0, 16
    or      a5, a5, t0
    call    lantern_node_work
    li      a0, 0
    UNFRAME 64
80: li      a0, 400
    UNFRAME 64
81: li      a0, 500
    UNFRAME 64
END_FUNCTION lantern_node_api_submit

/*
 * a0 = 0 when the NODE_EV_WORK_DONE a0 of a1 bytes of a valid NODE_WORK_API_SUBMIT holds its
 * records inside it (node.md): a ByteList at NodeEvent_chunk of offset 24, and NodeEvent_index
 * records in its bytes, each a code and a ByteList of offset 24 whose size is a multiple of 8;
 * else 1. Uses a1-a6.
 */
LOCAL_FUNCTION lantern_node_submit_check
    UNWIND_END_PROLOGUE
    li      a2, NodeEvent_chunk + 24
    bltu    a1, a2, 8f
    ld      a2, (NodeEvent_chunk + 8)(a0)
    li      a3, 24
    bne     a2, a3, 8f
    ld      a2, (NodeEvent_chunk + 16)(a0)
    addi    a3, a1, -(NodeEvent_chunk + 24)
    bgtu    a2, a3, 8f
    addi    a3, a0, NodeEvent_chunk + 24    # the first record, and the end
    add     a4, a3, a2
    ld      a5, NodeEvent_index(a0)
1:  beqz    a5, 7f
    sub     a6, a4, a3
    li      a2, 40
    bltu    a6, a2, 8f
    addi    a6, a6, -16
    ld      a2, 16(a3)                      # size, offset, count of its ByteList, after the code and the subnet
    bgtu    a2, a6, 8f
    li      a1, 24
    bltu    a2, a1, 8f
    andi    a6, a2, 7
    bnez    a6, 8f
    ld      a6, 24(a3)
    bne     a6, a1, 8f
    ld      a6, 32(a3)
    addi    a1, a2, -24
    bgtu    a6, a1, 8f
    addi    a3, a3, 16
    add     a3, a3, a2
    addi    a5, a5, -1
    j       1b
7:  li      a0, 0
    ret
8:  li      a0, 1
    ret
END_FUNCTION lantern_node_submit_check

/*
 * The ProposerPreparation at a0 (beacon-api.md, prepareBeaconProposer): the NodeProposer of its
 * validator_index takes its fee_recipient and the store s2's epoch + 3 as until_epoch; with none,
 * the first entry whose until_epoch is at most that epoch, else a new one when the part has room;
 * else none. Locals: the item, the epoch.
 */
LOCAL_FUNCTION lantern_node_proposer_put
    FRAME (16 + NODE_CURRENT_SLOT_BYTES)
    sd      a0, 0(sp)
    mv      a0, s2
    NODE_CURRENT_SLOT (16)
    li      t0, SLOTS_PER_EPOCH
    divu    a0, a0, t0
    sd      a0, 8(sp)
    ld      t5, 0(sp)
    ld      t5, 0(t5)                       # validator_index
    PART    t0, t1, s1, Node_proposers
    li      t2, 0
    li      t6, 0                           # the first free entry, or 0
1:  bgeu    t2, t1, 3f
    ld      t3, NodeProposer_validator_index(t0)
    beq     t3, t5, 5f
    bnez    t6, 2f
    ld      t3, NodeProposer_until_epoch(t0)
    bgtu    t3, a0, 2f
    ld      t3, NodeProposer_registered(t0)
    bnez    t3, 2f
    mv      t6, t0
2:  addi    t0, t0, NodeProposer__mem
    addi    t2, t2, 1
    j       1b
3:  mv      t0, t6                          # none of its index: a free entry, else a new one
    bnez    t0, 5f
    LDQ     t3, s1, Node_p2p_out            # the capacity: up to the next part
    LDQ     t4, s1, Node_proposers
    sub     t3, t3, t4
    li      t4, NodeProposer__mem
    divu    t3, t3, t4
    bgeu    t1, t3, 9f
    PART    t0, t2, s1, Node_proposers
    li      t4, NodeProposer__mem
    mul     t4, t1, t4
    add     t0, t0, t4
    addi    t1, t1, 1
    STQ     t1, s1, Node_proposers + 8
    sd      zero, NodeProposer_registered(t0)   # a new entry: no registration
5:  sd      t5, NodeProposer_validator_index(t0)
    ld      t1, 8(sp)
    addi    t1, t1, 3
    sd      t1, NodeProposer_until_epoch(t0)
    addi    a0, t0, NodeProposer_fee_recipient
    ld      a1, 0(sp)
    addi    a1, a1, 8
    li      a2, 20
    call    lantern_copy
9:  UNFRAME (16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_proposer_put

/*
 * (event a0, answer flags a1): the records of a valid NODE_WORK_API_SUBMIT of
 * publishExecutionPayloadBid or submitProposerPreferences (node.md, Local messages): a local
 * NodeApi entry that counts them, then each a NodeMessage of the topic whose handle has bit 63,
 * the entry's index from bit 32 and the record's place, on the gossip path of
 * lantern_node_message_run. No record: 200; more than NODE_LOCAL_PLACES, or past the room of the
 * messages: 500. s3 the event, s4 the record, s5 the entry, s7 the topic, s8 the entry's index,
 * s9 the answer flags. Locals: L the records left, L+8 the place, L+16 the message.
 */
LOCAL_FUNCTION lantern_node_api_local_start
    ENTER 32
    mv      s3, a0
    mv      s9, a1
    ld      a0, NodeAction_arg(s3)
    andi    a0, a0, 255
    call    lantern_node_submit_topic
    mv      s7, a0
    ld      t0, NodeEvent_index(s3)
    beqz    t0, 80f
    li      t1, NODE_LOCAL_PLACES
    bgtu    t0, t1, 81f
    LDQ     t1, s1, Node_blobs              # room for each message
    LDQ     t2, s1, Node_messages
    sub     t1, t1, t2
    li      t2, NodeMessage__mem
    divu    t1, t1, t2
    LDQ     t2, s1, Node_messages + 8
    sub     t1, t1, t2
    bgtu    t0, t1, 81f
    call    lantern_node_api_new
    mv      s8, a0
    mv      s5, a1
    mv      a0, s5
    li      a1, NodeApi__mem
    ZERO_ALIGNED a0, a1, (88 + 32)
    ld      t0, NodeAction_target(s3)
    sd      t0, NodeApi_connection(s5)
    ld      t0, NodeAction_arg(s3)
    andi    t1, t0, 255
    sd      t1, NodeApi_op(s5)
    srli    t1, t0, 8                       # the answer's flags: API_STREAM_CLOSE, API_STREAM_HTTP10
    andi    t1, t1, (API_STREAM_CLOSE | API_STREAM_HTTP10)
    ori     t1, t1, API_STREAM_BUSY
    sd      t1, NodeApi_flags(s5)
    srli    t1, t0, 16
    sd      t1, NodeApi_fork(s5)
    ld      t0, NodeEvent_index(s3)
    sd      t0, NodeApi_left(s5)
    sd      t0, NodeApi_records(s5)
    sd      t0, (L + 0)(sp)
    sd      zero, (L + 8)(sp)
    ld      t0, (NodeEvent_chunk + 8)(s3)
    addi    s4, s3, NodeEvent_chunk
    add     s4, s4, t0
1:  ld      t0, (L + 0)(sp)
    beqz    t0, 9f
    PART    a0, t1, s1, Node_messages       # the message
    li      t2, NodeMessage__mem
    mul     t2, t1, t2
    add     a0, a0, t2
    addi    t1, t1, 1
    STQ     t1, s1, Node_messages + 8
    sd      a0, (L + 16)(sp)
    li      a1, NodeMessage__mem
    ZERO_ALIGNED a0, a1, (88 + 32)
    ld      a0, (L + 16)(sp)
    ld      t0, (L + 8)(sp)
    slli    t1, s8, 32
    or      t0, t0, t1
    li      t1, 1
    slli    t1, t1, 63
    or      t0, t0, t1
    sd      t0, NodeMessage_handle(a0)
    sd      s7, NodeMessage_topic(a0)
    addi    a1, s4, 16
    call    lantern_node_message_bytes
    ld      a0, (L + 16)(sp)
    li      a1, LIBP2P_MSG_NEW
    call    lantern_node_message_run
    ld      t0, 16(s4)                      # the next record
    addi    s4, s4, 16
    add     s4, s4, t0
    ld      t0, (L + 0)(sp)
    addi    t0, t0, -1
    sd      t0, (L + 0)(sp)
    ld      t0, (L + 8)(sp)
    addi    t0, t0, 1
    sd      t0, (L + 8)(sp)
    j       1b
9:  LEAVE 32
80: ld      a0, NodeAction_target(s3)       # no record: 200
    li      a1, 0
    li      a2, 200
    li      a3, 0
    mv      a4, s9
    call    lantern_node_api_send
    LEAVE 32
81: ld      a0, NodeAction_target(s3)       # no room: 500
    li      a1, 0
    li      a2, 500
    li      a3, API_BODY_ERROR
    mv      a4, s9
    call    lantern_node_api_send
    LEAVE 32
END_FUNCTION lantern_node_api_local_start

/*
 * The result a1 (LIBP2P_ACCEPT, LIBP2P_IGNORE or LIBP2P_REJECT) of the local message of handle
 * a0 (node.md, Local messages): a REJECT sets the bit of its place in NodeApi_failures of its
 * entry; after the last record, the entry's answer, then its end: 200 with no failure; else 400,
 * an ErrorMessage for a bid, an IndexedErrorMessage of the places for preferences; with
 * API_STREAM_GONE no answer. A handle of no such entry or place changes nothing. Locals: the entry.
 */
LOCAL_FUNCTION lantern_node_api_local
    FRAME 16
    slli    t0, a0, 1                       # the entry
    srli    t0, t0, 33
    PART    t1, t2, s1, Node_api
    bgeu    t0, t2, 9f
    li      t3, NodeApi__mem
    mul     t0, t0, t3
    add     t1, t1, t0
    sd      t1, 0(sp)
    ld      t2, NodeApi_connection(t1)
    beqz    t2, 9f
    ld      t2, NodeApi_left(t1)
    beqz    t2, 9f
    slli    t0, a0, 32                      # the place
    srli    t0, t0, 32
    ld      t2, NodeApi_records(t1)
    bgeu    t0, t2, 9f
    li      t2, LIBP2P_REJECT
    bne     a1, t2, 1f
    srli    t2, t0, 6                       # a REJECT: its bit
    slli    t2, t2, 3
    add     t2, t1, t2
    ld      t3, NodeApi_failures(t2)
    li      t4, 1
    sll     t4, t4, t0
    or      t3, t3, t4
    sd      t3, NodeApi_failures(t2)
1:  ld      t2, NodeApi_left(t1)            # one record less; after the last, the answer
    addi    t2, t2, -1
    sd      t2, NodeApi_left(t1)
    bnez    t2, 9f
    ld      t2, NodeApi_flags(t1)
    andi    t2, t2, ~API_STREAM_BUSY
    sd      t2, NodeApi_flags(t1)
    andi    t3, t2, API_STREAM_GONE         # API_STREAM_GONE: no answer
    bnez    t3, 8f
    andi    a4, t2, API_R_CLOSE             # API_STREAM_CLOSE is API_R_CLOSE; HTTP/1.0 kept open says so
    bnez    a4, 2f
    andi    t3, t2, API_STREAM_HTTP10
    beqz    t3, 2f
    li      a4, API_R_KEEP
2:  ld      a0, NodeApi_connection(t1)
    li      a1, 0
    li      a2, 200
    li      a3, 0
    ld      t2, NodeApi_records(t1)         # a failure: 400
    addi    t2, t2, 63
    srli    t2, t2, 6
    addi    t3, t1, NodeApi_failures
3:  beqz    t2, 5f
    ld      t4, 0(t3)
    bnez    t4, 4f
    addi    t3, t3, 8
    addi    t2, t2, -1
    j       3b
4:  li      a2, 400
    li      a3, API_BODY_ERROR
    ld      t2, NodeApi_op(t1)
    li      t3, API_OP_SUBMIT_PROPOSER_PREFERENCES
    bne     t2, t3, 5f
    mv      a1, t1
    li      a3, API_OP_SUBMIT_PROPOSER_PREFERENCES
5:  call    lantern_node_api_send
8:  ld      a0, 0(sp)
    call    lantern_node_api_end
9:  UNFRAME 16
END_FUNCTION lantern_node_api_local

/*
 * The NODE_EV_WORK_DONE a0 of a NODE_WORK_API_SUBMIT (node.md, lantern_node_step): the body's
 * bytes go; each valid operation joins the pool, goes out on its topic with NODE_FLAG_SUBSCRIBED,
 * and an attester slashing or a PTC message to fork choice; then the answer to the connection. s1
 * the node, s2 the store, s6 the actions. s3 the event, s4 the record, s7 the records left, s8 the
 * failures, s9 the topic, s10 the new id. Locals: L 1 when the pool keeps it, L+8 the answer's
 * flags, L+16 a sync message's subnet.
 */
LOCAL_FUNCTION lantern_node_api_submit_done
    ENTER 32
    mv      s3, a0
    li      a0, NODE_ACT_BYTES_FREE
    ld      a1, NodeAction_data(s3)
    li      a2, 0
    call    lantern_node_ids
    ld      t0, NodeAction_arg(s3)          # the answer's flags: API_STREAM_CLOSE (1), API_STREAM_HTTP10 (2)
    srli    t0, t0, 8
    li      t1, API_R_CLOSE
    andi    t2, t0, API_STREAM_CLOSE
    bnez    t2, 1f
    li      t1, 0
    andi    t2, t0, API_STREAM_HTTP10
    beqz    t2, 1f
    li      t1, API_R_KEEP
1:  sd      t1, (L + 8)(sp)
    ld      a0, NodeAction_arg(s3)
    andi    a0, a0, 255
    call    lantern_node_submit_topic
    mv      s9, a0
    ld      t0, NodeEvent_result(s3)
    bnez    t0, 80f
    li      t0, GOSSIP_EXECUTION_PAYLOAD_BID    # a bid and preferences: local messages, answered after their checks
    beq     s9, t0, 13f
    li      t0, GOSSIP_PROPOSER_PREFERENCES
    bne     s9, t0, 14f
13: mv      a0, s3
    ld      a1, (L + 8)(sp)
    call    lantern_node_api_local_start
    LEAVE 32
14: li      s8, 0
    ld      s7, NodeEvent_index(s3)
    ld      t0, (NodeEvent_chunk + 8)(s3)
    addi    s4, s3, NodeEvent_chunk
    add     s4, s4, t0
2:  beqz    s7, 70f
    ld      t0, 0(s4)                       # its code
    li      t1, LANTERN_GOSSIP_REJECT
    bne     t0, t1, 21f
    addi    s8, s8, 1
21: bnez    t0, 6f
    beqz    s9, 40f                         # no topic: a subscription
    addi    a0, s4, 16                      # valid: its bytes to a new id, kept by the pool when it has room
    call    lantern_node_put
    mv      s10, a0
    mv      a0, s9                          # its event (node.md, The events), before its bytes go
    mv      a1, s10
    ld      a2, NodeAction_arg(s3)
    srli    a2, a2, 16
    call    lantern_node_op_event
    addi    t0, s9, -GOSSIP_BEACON_ATTESTATION  # the metrics (metrics.md): an attestation that goes out
    seqz    t0, t0
    LDQ     t1, s1, Node_metrics + NodeMetrics_attestations_published
    add     t1, t1, t0
    STQ     t1, s1, Node_metrics + NodeMetrics_attestations_published
    li      a4, 0                           # an attestation: its slot and committee index, its member
    li      a5, 0
    ld      a6, 8(s4)
    srli    a6, a6, 32
    li      t1, GOSSIP_PAYLOAD_ATTESTATION_MESSAGE  # a PTC message: its data.slot
    bne     s9, t1, 28f
    ld      t0, 24(s4)
    add     t0, s4, t0
    ld      a4, (16 + 40)(t0)
    li      a6, 0
    j       22f
28: li      t1, GOSSIP_SYNC_COMMITTEE       # a sync message: its slot, its subnets
    bne     s9, t1, 24f
    ld      t0, 24(s4)
    add     t0, s4, t0
    ld      a4, 16(t0)
    lwu     a5, 8(s4)
    li      a6, 0
    j       22f
24: li      t1, GOSSIP_BEACON_ATTESTATION
    bne     s9, t1, 22f
    ld      t0, 24(s4)
    add     t0, s4, t0
    addi    t0, t0, 16
    ld      t1, NodeAction_arg(s3)
    srli    t1, t1, 16
    li      t2, FORK_ELECTRA
    bgeu    t1, t2, 23f
    LDU64   a4, t0, 4, t1                   # Attestation: data.slot at 4, data.index at 12
    LDU64   a5, t0, 12, t1
    j       22f
23: ld      a4, 16(t0)                      # SingleAttestation: committee_index at 0, data.slot at 16
    ld      a5, 0(t0)
22: mv      a0, s9
    mv      a1, s10
    ld      a2, 32(s4)
    ld      a3, NodeAction_arg(s3)
    srli    a3, a3, 16
    call    lantern_node_pool_add
    sd      a0, (L + 0)(sp)
    ld      t0, Node_flags(s1)              # NODE_FLAG_SUBSCRIBED: out on its topic, an attestation on its subnet
    andi    t0, t0, NODE_FLAG_SUBSCRIBED
    beqz    t0, 3f
    li      t0, GOSSIP_SYNC_COMMITTEE
    beq     s9, t0, 25f
    mv      a0, s9
    addi    a1, s4, 16
    lwu     a2, 8(s4)
    call    lantern_node_publish
    j       3f
25: sd      zero, (L + 16)(sp)              # a sync message: on each of its subnets
26: ld      a2, (L + 16)(sp)
    li      t0, SYNC_COMMITTEE_SUBNET_COUNT
    bgeu    a2, t0, 3f
    lwu     t0, 8(s4)
    srl     t0, t0, a2
    andi    t0, t0, 1
    beqz    t0, 27f
    mv      a0, s9
    addi    a1, s4, 16
    call    lantern_node_publish
27: ld      t0, (L + 16)(sp)
    addi    t0, t0, 1
    sd      t0, (L + 16)(sp)
    j       26b
3:  li      t0, GOSSIP_PAYLOAD_ATTESTATION_MESSAGE  # a PTC message: on_payload_attestation_message with its block's post-state
    bne     s9, t0, 31f
    ld      t0, 24(s4)
    add     a0, s4, t0
    addi    a0, a0, 16 + 8
    call    lantern_node_post_state
    beqz    a0, 4f
    mv      a1, a0
    li      a0, NODE_WORK_PTC_MESSAGE
    li      a2, 0
    mv      a3, s10
    li      a4, 0
    li      a5, 0
    call    lantern_node_work
    j       6f
31: li      t0, GOSSIP_ATTESTER_SLASHING    # an attester slashing: on_attester_slashing with the justified root's state
    bne     s9, t0, 4f
    addi    a0, s2, Store_justified_checkpoint + 8
    call    lantern_node_find_block
    li      t0, -1
    beq     a0, t0, 4f
    ld      t0, NodeBlock_status(a1)
    li      t1, NODE_BLOCK_IMPORTED
    bne     t0, t1, 4f
    ld      a1, NodeBlock_state_id(a1)
    beqz    a1, 4f
    li      a0, NODE_WORK_ATTESTER_SLASHING
    li      a2, 0
    mv      a3, s10
    li      a4, 0
    li      a5, 0
    call    lantern_node_work
    j       6f
4:  ld      t0, (L + 0)(sp)                 # bytes no entry keeps and no work reads go
    bnez    t0, 6f
    li      a0, NODE_ACT_BYTES_FREE
    mv      a1, s10
    li      a2, 0
    call    lantern_node_ids
6:  ld      t0, 16(s4)
    addi    s4, s4, 16
    add     s4, s4, t0
    addi    s7, s7, -1
    j       2b
40: ld      t0, 24(s4)                      # a subscription: an aggregator's subnet kept to its slot, sync subnets to an epoch
    add     t0, s4, t0
    addi    t0, t0, 16
    ld      t1, NodeAction_arg(s3)
    andi    t1, t1, 255
    li      t2, API_OP_PREPARE_SYNC_COMMITTEE_SUBNETS
    beq     t1, t2, 42f
    li      t2, API_OP_PREPARE_BEACON_PROPOSER
    beq     t1, t2, 45f
    li      t2, API_OP_REGISTER_VALIDATOR
    beq     t1, t2, 46f
    lbu     t1, 32(t0)                      # is_aggregator: subnet_until of compute_subnet_for_attestation, the slot + 1 at least
    beqz    t1, 6b
    ld      t1, 24(t0)
    ld      t2, 16(t0)
    ld      t3, 8(t0)
    andi    t4, t1, SLOTS_PER_EPOCH - 1
    mul     t2, t2, t4
    add     t2, t2, t3
    andi    t2, t2, ATTESTATION_SUBNET_COUNT - 1
    addi    t1, t1, 1
    ADDQ    t3, s1, Node_subnet_until
    slli    t2, t2, 3
    add     t3, t3, t2
    ld      t4, 0(t3)
    bleu    t1, t4, 6b
    sd      t1, 0(t3)
    j       6b
42: lwu     t1, 12(t0)                      # until_epoch: sync_until of the subnet of each index, that epoch at least
    lwu     t2, 16(t0)
    slli    t2, t2, 32
    or      t1, t1, t2
    ld      t2, 32(s4)
    addi    t2, t2, -20
    addi    t3, t0, 20
    ADDQ    t4, s1, Node_sync_until
43: beqz    t2, 6b
    lwu     t5, 0(t3)
    lwu     t6, 4(t3)
    slli    t6, t6, 32
    or      t5, t5, t6
    li      t6, SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT
    divu    t5, t5, t6
    slli    t5, t5, 3
    add     t5, t4, t5
    ld      t6, 0(t5)
    bleu    t1, t6, 44f
    sd      t1, 0(t5)
44: addi    t3, t3, 8
    addi    t2, t2, -8
    j       43b
45: mv      a0, t0                          # a fee recipient: through the store's epoch + 2
    call    lantern_node_proposer_put
    j       6b
46: addi    a0, s4, 16                      # a registration: its validator's NodeProposer entry
    ld      a1, 8(s4)
    call    lantern_node_registration_put
    j       6b
70: ld      t0, NodeAction_arg(s3)          # registerValidator: the builder's call, then the answer
    andi    t0, t0, 255
    li      t1, API_OP_REGISTER_VALIDATOR
    bne     t0, t1, 701f
    call    lantern_node_builder_register
701: ld     a0, NodeAction_target(s3)       # the answer: 200, or 400 with the failures
    beqz    s8, 71f
    ld      t0, NodeAction_arg(s3)          # a list: the failures
    andi    t0, t0, 255
    li      t1, API_OP_SUBMIT_POOL_ATTESTATIONS_V2
    beq     t0, t1, 72f
    li      t1, API_OP_PUBLISH_AGGREGATE_AND_PROOFS_V2
    beq     t0, t1, 72f
    li      t1, API_OP_SUBMIT_POOL_SYNC_COMMITTEE_SIGNATURES
    beq     t0, t1, 72f
    li      t1, API_OP_PUBLISH_CONTRIBUTION_AND_PROOFS
    beq     t0, t1, 72f
    li      t1, API_OP_SUBMIT_PAYLOAD_ATTESTATION_MESSAGES
    beq     t0, t1, 72f
    li      t1, API_OP_SUBMIT_POOL_BLS_TO_EXECUTION_CHANGE
    bne     t0, t1, 80f
72: mv      a1, s3
    li      a2, 400
    li      a3, API_OP_SUBMIT_POOL_BLS_TO_EXECUTION_CHANGE
    ld      a4, (L + 8)(sp)
    call    lantern_node_api_send
    LEAVE 32
71: li      a1, 0
    li      a2, 200
    li      a3, 0
    ld      a4, (L + 8)(sp)
    call    lantern_node_api_send
    LEAVE 32
80: ld      a0, NodeAction_target(s3)
    li      a1, 0
    li      a2, 400
    li      a3, API_BODY_ERROR
    ld      a4, (L + 8)(sp)
    call    lantern_node_api_send
    LEAVE 32
END_FUNCTION lantern_node_api_submit_done

/*
 * The publish of the SSZ bytes of the ByteList a1 on the gossip topic a0 of the subnet a2 (node.md, the publish):
 * a LIBP2P_EVENT_PUBLISH at the end of p2p_out; none when it does not fit. Its data compresses in
 * place, its ByteList head in the 24 bytes before the data. s1 the node, s2 the store, s5 the
 * scratch. s3 the bytes, then the data's length; s4 the event, s7 the topic's length, s8 the
 * data's offset in the event, s9 the event's room. Locals: L a GossipTopic, L+24 the topic's
 * ByteList (24 + 128), L+176 a size, L+184 the message-id (24).
 */
LOCAL_FUNCTION lantern_node_publish
    ENTER (NODE_FORK_LOCALS + 208 + NODE_CURRENT_SLOT_BYTES)
    mv      s3, a1
    sd      a0, (L + GossipTopic_name)(sp)
    sd      a2, (L + GossipTopic_subnet_id)(sp)
    lwu     t0, Node_fork_digest(s1)
    sd      t0, (L + GossipTopic_fork_digest)(sp)
    li      t1, GOSSIP_PROPOSER_PREFERENCES  # proposer_preferences before gloas: next_digest, when not 0
    bne     a0, t1, 1f
    lwu     t1, Node_next_digest(s1)
    beqz    t1, 1f
    mv      a0, s2
    NODE_CURRENT_SLOT (L + 208)
    addi    a1, s1, Node_config
    NODE_FORK (L + (208 + NODE_CURRENT_SLOT_BYTES))
    li      t0, FORK_GLOAS
    bgeu    a0, t0, 1f
    lwu     t0, Node_next_digest(s1)
    sd      t0, (L + GossipTopic_fork_digest)(sp)
1:
    li      t0, 24 + 128
    sd      t0, (L + 24)(sp)
    li      t0, 24
    sd      t0, (L + 32)(sp)
    sd      zero, (L + 40)(sp)
    addi    a0, sp, L
    addi    a1, sp, L + 24
    call    lantern_gossip_topic
    bnez    a0, 9f
    ld      s7, (L + 40)(sp)
    addi    s8, s7, LIBP2P_EV_PUB_TOPIC + 7
    andi    s8, s8, -8
    mv      a0, s3
    addi    a1, sp, L + 176
    CALL_GLOBAL snappy_compress_size
    bnez    a0, 9f
    ld      t0, (L + 176)(sp)               # the room: the data's offset, then at most size - 24 bytes
    addi    t0, t0, -24
    add     t0, t0, s8
    addi    t0, t0, 7
    andi    s9, t0, -8
    mv      a0, s9
    call    lantern_node_out
    beqz    a0, 9f
    mv      s4, a0
    add     a2, s4, s8                      # the data's ByteList head before it: its room to the event's end
    addi    a2, a2, -24
    sub     t0, s9, s8
    addi    t0, t0, 24
    sd      t0, 0(a2)
    mv      a0, s3
    mv      a1, s5
    CALL_GLOBAL snappy_compress
    bnez    a0, 8f
    mv      a0, s2                          # the message-id: of the fork of the store's slot
    NODE_CURRENT_SLOT (L + 208)
    addi    a1, s1, Node_config
    NODE_FORK (L + (208 + NODE_CURRENT_SLOT_BYTES))
    mv      t6, a0
    addi    a0, sp, L + 24
    add     a1, s4, s8
    addi    a1, a1, -24
    addi    a2, s1, Node_config
    mv      a3, s5
    addi    a4, sp, L + 184
    FORK_CALL compute_message_id
    bnez    a0, 8f
    add     t0, s4, s8                      # the data's length; the event to its bytes
    ld      s3, -8(t0)
    add     t0, s8, s3
    addi    t0, t0, 7
    andi    t0, t0, -8
    ld      t1, Node_p2p_out(s1)
    add     t1, s1, t1
    ld      t2, 16(t1)
    sub     t2, t2, s9
    add     t2, t2, t0
    sd      t2, 16(t1)
    mv      s9, t0
    sd      t0, 0(s4)
    li      t0, LIBP2P_EVENT_PUBLISH
    sd      t0, 8(s4)
    li      t0, 20
    sd      t0, LIBP2P_EV_PUB_ID_LEN(s4)
    sd      zero, (LIBP2P_EV_PUB_ID + 16)(s4)
    sd      zero, (LIBP2P_EV_PUB_ID + 24)(s4)
    addi    a0, s4, LIBP2P_EV_PUB_ID
    addi    a1, sp, L + 184
    li      a2, 20
    call    lantern_copy
    sd      s7, LIBP2P_EV_PUB_TOPIC_LEN(s4)
    sd      s3, LIBP2P_EV_PUB_DATA_LEN(s4)
    addi    a0, s4, LIBP2P_EV_PUB_TOPIC
    addi    a1, sp, L + 48
    mv      a2, s7
    call    lantern_copy
    addi    a0, s4, LIBP2P_EV_PUB_TOPIC     # zero bytes after the topic and after the data
    add     a0, a0, s7
    addi    a1, s8, -LIBP2P_EV_PUB_TOPIC
    sub     a1, a1, s7
    ZERO_SPAN a0, a1, (NODE_FORK_LOCALS + NODE_CURRENT_SLOT_BYTES + 88 + 208)
    add     a0, s4, s8
    add     a0, a0, s3
    sub     a1, s9, s8
    sub     a1, a1, s3
    ZERO_SPAN a0, a1, (NODE_FORK_LOCALS + NODE_CURRENT_SLOT_BYTES + 88 + 208)
9:  LEAVE (NODE_FORK_LOCALS + 208 + NODE_CURRENT_SLOT_BYTES)
8:  ld      t1, Node_p2p_out(s1)            # no publish: the room goes back
    add     t1, s1, t1
    ld      t2, 16(t1)
    sub     t2, t2, s9
    sd      t2, 16(t1)
    LEAVE (NODE_FORK_LOCALS + 208 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_publish

/*
 * (text a0 to a1, kind a2, fork a3, fault a4, record a5, the event's end a6) -> a0: the JSON text
 * decoded by lantern_node_json_decode into the record a5 (s6 the scratch of
 * lantern_node_api_submit_run): code and subnet 0, then a ByteList of the SSZ bytes, its size to a multiple of 8;
 * a1 the next record. a0 = 0, 1 for a text that is no such value, 2 for too little room.
 * Locals: a ByteList head of the text, the record.
 */
LOCAL_FUNCTION lantern_node_submit_decode
    FRAME 32
    sd      a5, 24(sp)
    sub     a1, a1, a0
    sd      a1, 0(sp)
    sub     t0, a0, sp
    sd      t0, 8(sp)
    sd      a1, 16(sp)
    addi    t0, a5, 40
    bgtu    t0, a6, 8f
    sub     t0, a6, a5
    addi    t0, t0, -16
    sd      t0, 16(a5)
    mv      t6, a3
    mv      a0, a2
    mv      a1, sp
    mv      a2, s6
    addi    a3, a5, 16
    FORK_CALL node_json_decode
    li      t0, LANTERN_BUFFER_TOO_SMALL
    beq     a0, t0, 8f
    bnez    a0, 7f
    ld      a5, 24(sp)                      # its size: the bytes to a multiple of 8, zero after them
    ld      t1, 32(a5)
    addi    t0, t1, 24 + 7
    andi    t0, t0, -8
    sd      t0, 16(a5)
    sd      zero, 0(a5)
    sd      zero, 8(a5)
    addi    a0, a5, 40
    add     a0, a0, t1
    addi    a1, t0, -24
    sub     a1, a1, t1
    ZERO_SPAN a0, a1, (8 + 32)
    ld      a5, 24(sp)
    ld      t0, 16(a5)
    addi    a1, a5, 16
    add     a1, a1, t0
    li      a0, 0
    UNFRAME 32
7:  li      a0, 1
    UNFRAME 32
8:  li      a0, 2
    UNFRAME 32
END_FUNCTION lantern_node_submit_decode

/*
 * (bytes a0, length a1, record a5, the event's end a6) -> a0: the bytes as the record a5 of
 * lantern_node_api_submit_run: code and subnet 0, then a ByteList of them, its size to a multiple of 8;
 * a1 the next record. a0 = 0, or 2 for too little room. Locals: the record, its size, the length.
 */
LOCAL_FUNCTION lantern_node_submit_copy
    FRAME 32
    addi    t0, a1, 16 + 24 + 7
    andi    t0, t0, -8
    add     t1, a5, t0
    bgtu    t1, a6, 8f
    sd      a5, 0(sp)
    sd      t0, 8(sp)
    sd      a1, 16(sp)
    sd      zero, 0(a5)
    sd      zero, 8(a5)
    addi    t1, t0, -16
    sd      t1, 16(a5)
    li      t1, 24
    sd      t1, 24(a5)
    sd      a1, 32(a5)
    mv      a2, a1
    mv      a1, a0
    addi    a0, a5, 40
    call    lantern_copy
    ld      a5, 0(sp)
    ld      t1, 16(sp)
    addi    a0, a5, 40
    add     a0, a0, t1
    ld      a1, 8(sp)
    addi    a1, a1, -40
    sub     a1, a1, t1
    ZERO_SPAN a0, a1, (8 + 32)
    ld      a1, 0(sp)
    ld      t0, 8(sp)
    add     a1, a1, t0
    li      a0, 0
    UNFRAME 32
8:  li      a0, 2
    UNFRAME 32
END_FUNCTION lantern_node_submit_copy

/*
 * (node a0, store a1, seen a2, work a3, state_a a4, data a5, scratch a6, event a7, room t0) -> a0:
 * a NODE_WORK_API_SUBMIT of lantern_node_run (node.md): the operations of the body decoded as
 * records at NodeEvent_chunk of the event, then each checked by lantern_node_gossip of the fork
 * arg / 2^16 with seen. s1 node, s2 store, s3 work, s4 state_a, s5 data, s6 scratch, s7 the event,
 * s8 its end, s9 the next record, s10 the text's end, then the records left. Locals: L seen, L+8
 * the kind, L+16 the topic, L+24 the fork, L+32 the operations, L+40 1 for a list, L+48 where the
 * text goes on, L+56 an item's start, L+64 a NodeGossip, L+144 a JsonFault, L+272 a root, L+304
 * an index or an SSZ item's size, then a bid's NODE_BID_BYTES.
 */
LOCAL_FUNCTION lantern_node_api_submit_run
    ENTER 384
    mv      s1, a0
    mv      s2, a1
    sd      a2, (L + 0)(sp)
    mv      s3, a3
    mv      s4, a4
    mv      s5, a5
    mv      s6, a6
    mv      s7, a7
    add     s8, a7, t0
    ld      t0, NodeAction_arg(s3)          # the operation's kind and topic; the fork
    srli    t1, t0, 16
    li      t2, FORK_GLOAS
    bgtu    t1, t2, 98f
    sd      t1, (L + 24)(sp)
    andi    a0, t0, 255
    li      t2, API_OP_SUBMIT_POOL_BLS_TO_EXECUTION_CHANGE
    sub     t2, a0, t2
    seqz    t2, t2
    li      t3, API_OP_SUBMIT_POOL_ATTESTATIONS_V2
    sub     t3, a0, t3
    seqz    t3, t3
    or      t2, t2, t3
    li      t3, API_OP_PUBLISH_AGGREGATE_AND_PROOFS_V2
    sub     t3, a0, t3
    seqz    t3, t3
    or      t2, t2, t3
    li      t3, API_OP_SUBMIT_POOL_SYNC_COMMITTEE_SIGNATURES
    sub     t3, a0, t3
    seqz    t3, t3
    or      t2, t2, t3
    li      t3, API_OP_PUBLISH_CONTRIBUTION_AND_PROOFS
    sub     t3, a0, t3
    seqz    t3, t3
    or      t2, t2, t3
    li      t3, API_OP_PREPARE_BEACON_COMMITTEE_SUBNET
    sub     t3, a0, t3
    seqz    t3, t3
    or      t2, t2, t3
    li      t3, API_OP_PREPARE_SYNC_COMMITTEE_SUBNETS
    sub     t3, a0, t3
    seqz    t3, t3
    or      t2, t2, t3
    li      t3, API_OP_PREPARE_BEACON_PROPOSER
    sub     t3, a0, t3
    seqz    t3, t3
    or      t2, t2, t3
    li      t3, API_OP_REGISTER_VALIDATOR
    sub     t3, a0, t3
    seqz    t3, t3
    or      t2, t2, t3
    li      t3, API_OP_SUBMIT_PAYLOAD_ATTESTATION_MESSAGES
    sub     t3, a0, t3
    seqz    t3, t3
    or      t2, t2, t3
    li      t3, API_OP_SUBMIT_PROPOSER_PREFERENCES
    sub     t3, a0, t3
    seqz    t3, t3
    or      t2, t2, t3
    sd      t2, (L + 40)(sp)
    sd      a0, (L + 48)(sp)
    call    lantern_node_submit_topic
    sd      a0, (L + 16)(sp)
    bnez    a0, 17f
    ld      t1, (L + 48)(sp)                # no topic: a subscription's type, else no such work
    li      a0, NODE_JSON_COMMITTEE_SUBSCRIPTION
    li      t0, API_OP_PREPARE_BEACON_COMMITTEE_SUBNET
    beq     t1, t0, 13f
    li      a0, NODE_JSON_SYNC_SUBSCRIPTION
    li      t0, API_OP_PREPARE_SYNC_COMMITTEE_SUBNETS
    beq     t1, t0, 13f
    li      a0, NODE_JSON_PROPOSER_PREPARATION
    li      t0, API_OP_PREPARE_BEACON_PROPOSER
    beq     t1, t0, 13f
    li      a0, NODE_JSON_VALIDATOR_REGISTRATION
    li      t0, API_OP_REGISTER_VALIDATOR
    beq     t1, t0, 13f
    j       98f
17: ld      a0, (L + 16)(sp)
    li      t0, GOSSIP_BEACON_AGGREGATE_AND_PROOF   # an aggregate: SignedAggregateAndProof
    bne     a0, t0, 14f
    li      a0, NODE_JSON_AGGREGATE_AND_PROOF
    j       13f
14: li      t0, GOSSIP_SYNC_COMMITTEE       # a sync message: SyncCommitteeMessage
    bne     a0, t0, 16f
    li      a0, NODE_JSON_SYNC_COMMITTEE_MESSAGE
    j       13f
16: li      t0, GOSSIP_SYNC_COMMITTEE_CONTRIBUTION_AND_PROOF   # a contribution: SignedContributionAndProof
    bne     a0, t0, 15f
    li      a0, NODE_JSON_CONTRIBUTION_AND_PROOF
    j       13f
15: li      t0, GOSSIP_PAYLOAD_ATTESTATION_MESSAGE  # a PTC message: PayloadAttestationMessage
    bne     a0, t0, 19f
    li      a0, NODE_JSON_PAYLOAD_ATTESTATION_MESSAGE
    j       13f
19: li      t0, GOSSIP_EXECUTION_PAYLOAD_BID    # a bid: SignedExecutionPayloadBid
    bne     a0, t0, 191f
    li      a0, NODE_JSON_EXECUTION_PAYLOAD_BID
    j       13f
191: li     t0, GOSSIP_PROPOSER_PREFERENCES     # preferences: SignedProposerPreferences
    bne     a0, t0, 18f
    li      a0, NODE_JSON_PROPOSER_PREFERENCES
    j       13f
18: li      t0, GOSSIP_BEACON_ATTESTATION   # an attestation: of the fork's type
    bne     a0, t0, 12f
    ld      t0, (L + 24)(sp)
    li      t1, FORK_ELECTRA
    li      a0, NODE_JSON_ATTESTATION
    bltu    t0, t1, 13f
    li      a0, NODE_JSON_SINGLE_ATTESTATION
    j       13f
12: call    lantern_node_pool_kind
13: sd      a0, (L + 8)(sp)
    beqz    s4, 98f
    beqz    s5, 98f
    addi    t0, s7, NodeEvent_chunk         # the records' ByteList
    addi    t1, t0, 24
    bgtu    t1, s8, 97f
    sub     t2, s8, t0
    sd      t2, 0(t0)
    li      t2, 24
    sd      t2, 8(t0)
    sd      zero, 16(t0)
    mv      s9, t1
    sd      zero, (L + 32)(sp)
    ld      t0, 8(s5)                       # the text
    add     a0, s5, t0
    ld      t1, 16(s5)
    add     s10, a0, t1
    ld      t0, NodeAction_arg(s3)          # an SSZ body: the list's items
    srli    t0, t0, 8
    andi    t0, t0, API_ANSWER_SSZ
    bnez    t0, 40f
    ld      t0, (L + 40)(sp)
    bnez    t0, 20f
    mv      a1, s10                         # one operation: the whole text
    ld      a2, (L + 8)(sp)
    ld      a3, (L + 24)(sp)
    addi    a4, sp, L + 144
    mv      a5, s9
    mv      a6, s8
    call    lantern_node_submit_decode
    li      t0, 1
    beq     a0, t0, 90f
    bgtu    a0, t0, 97f
    mv      s9, a1
    li      t0, 1
    sd      t0, (L + 32)(sp)
    j       30f
20: ld      t0, (L + 16)(sp)                # a JSON array; of BLS changes from capella
    li      t1, GOSSIP_BLS_TO_EXECUTION_CHANGE
    bne     t0, t1, 201f
    ld      t0, (L + 24)(sp)
    li      t1, FORK_CAPELLA
    bltu    t0, t1, 90f
201:
    call    lantern_submit_ws
    bgeu    a0, s10, 90f
    lbu     t0, 0(a0)
    li      t1, '['
    bne     t0, t1, 90f
    addi    a0, a0, 1
    call    lantern_submit_ws
    bgeu    a0, s10, 90f
    lbu     t0, 0(a0)
    li      t1, ']'
    bne     t0, t1, 23f
    addi    a0, a0, 1
    j       28f
23: sd      a0, (L + 56)(sp)                # an item: to a , or ] outside strings, arrays and objects
    li      t2, 0
24: bgeu    a0, s10, 90f
    lbu     t0, 0(a0)
    li      t1, '"'
    bne     t0, t1, 25f
253: addi   a0, a0, 1
    bgeu    a0, s10, 90f
    lbu     t0, 0(a0)
    li      t1, '\\'
    bne     t0, t1, 252f
    addi    a0, a0, 1
    j       253b
252: li     t1, '"'
    bne     t0, t1, 253b
    addi    a0, a0, 1
    j       24b
25: li      t1, '{'
    beq     t0, t1, 251f
    li      t1, '['
    bne     t0, t1, 26f
251: addi   t2, t2, 1
    addi    a0, a0, 1
    j       24b
26: li      t1, '}'
    beq     t0, t1, 261f
    li      t1, ']'
    bne     t0, t1, 27f
261: beqz   t2, 271f
    addi    t2, t2, -1
    addi    a0, a0, 1
    j       24b
27: li      t1, ','
    bne     t0, t1, 272f
    beqz    t2, 271f
272: addi   a0, a0, 1
    j       24b
271: sd     a0, (L + 48)(sp)
    mv      a1, a0
    ld      a0, (L + 56)(sp)
    ld      a2, (L + 8)(sp)
    ld      a3, (L + 24)(sp)
    addi    a4, sp, L + 144
    mv      a5, s9
    mv      a6, s8
    call    lantern_node_submit_decode
    li      t0, 1
    beq     a0, t0, 90f
    bgtu    a0, t0, 97f
    mv      s9, a1
    ld      t0, (L + 32)(sp)
    addi    t0, t0, 1
    sd      t0, (L + 32)(sp)
    ld      a0, (L + 48)(sp)
    lbu     t0, 0(a0)
    addi    a0, a0, 1
    li      t1, ','
    beq     t0, t1, 23b
    li      t1, ']'
    bne     t0, t1, 90f
28: call    lantern_submit_ws                       # then only white space
    bne     a0, s10, 90f
    j       30f
40: sd      a0, (L + 48)(sp)                # SSZ: items of one size, at most the list's limit
    sub     t0, s10, a0
    li      t1, 180                         # registrations: SignedValidatorRegistrationV1
    li      t4, VALIDATOR_REGISTRY_LIMIT
    ld      t3, NodeAction_arg(s3)
    andi    t3, t3, 255
    li      t2, API_OP_REGISTER_VALIDATOR
    beq     t3, t2, 45f
    li      t1, 146                         # PTC messages: PayloadAttestationMessage
    li      t4, PTC_SIZE
    ld      t3, (L + 16)(sp)
    li      t2, GOSSIP_PAYLOAD_ATTESTATION_MESSAGE
    beq     t3, t2, 45f
    li      t1, 172                         # preferences: SignedProposerPreferences
    li      t4, (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH
    li      t2, GOSSIP_PROPOSER_PREFERENCES
    beq     t3, t2, 45f
    li      t2, GOSSIP_EXECUTION_PAYLOAD_BID    # a bid: the whole body, one item
    bne     t3, t2, 46f
    beqz    t0, 90f
    mv      a1, t0
    mv      a5, s9
    mv      a6, s8
    call    lantern_node_submit_copy
    bnez    a0, 97f
    mv      s9, a1
    li      t0, 1
    sd      t0, (L + 32)(sp)
    j       30f
46: li      t2, GOSSIP_BEACON_AGGREGATE_AND_PROOF
    beq     t3, t2, 42f
    ld      t3, (L + 24)(sp)
    li      t2, FORK_ELECTRA
    bltu    t3, t2, 42f
    li      t1, 240                         # attestations from electra: SingleAttestation
    li      t4, MAX_VALIDATORS_PER_COMMITTEE * MAX_COMMITTEES_PER_SLOT
45: divu    t2, t0, t1
    mul     t3, t2, t1
    bne     t3, t0, 90f
    bgtu    t2, t4, 90f
    sd      t2, (L + 56)(sp)
    sd      t1, (L + 304)(sp)
41: ld      t2, (L + 56)(sp)
    beqz    t2, 30f
    ld      a0, (L + 48)(sp)
    ld      a1, (L + 304)(sp)
    mv      a5, s9
    mv      a6, s8
    call    lantern_node_submit_copy
    bnez    a0, 97f
    mv      s9, a1
    ld      t0, (L + 48)(sp)
    ld      t1, (L + 304)(sp)
    add     t0, t0, t1
    sd      t0, (L + 48)(sp)
    ld      t0, (L + 56)(sp)
    addi    t0, t0, -1
    sd      t0, (L + 56)(sp)
    ld      t0, (L + 32)(sp)
    addi    t0, t0, 1
    sd      t0, (L + 32)(sp)
    j       41b
42: beqz    t0, 30f                         # before electra, and aggregates: the items of the 4-byte offsets, at most the list's limit
    li      t1, 4
    bltu    t0, t1, 90f
    lwu     t1, 0(a0)
    beqz    t1, 90f
    andi    t2, t1, 3
    bnez    t2, 90f
    bgtu    t1, t0, 90f
    srli    t1, t1, 2
    li      t4, MAX_COMMITTEES_PER_SLOT * TARGET_AGGREGATORS_PER_COMMITTEE
    ld      t3, (L + 16)(sp)
    li      t2, GOSSIP_BEACON_AGGREGATE_AND_PROOF
    beq     t3, t2, 421f
    li      t4, MAX_VALIDATORS_PER_COMMITTEE * MAX_COMMITTEES_PER_SLOT
421: bgtu   t1, t4, 90f
    sd      t1, (L + 304)(sp)
    sd      zero, (L + 56)(sp)
43: ld      t3, (L + 56)(sp)
    ld      t1, (L + 304)(sp)
    bgeu    t3, t1, 30f
    ld      a0, (L + 48)(sp)
    slli    t2, t3, 2
    add     t2, a0, t2
    lwu     t4, 0(t2)
    sub     t5, s10, a0
    addi    t3, t3, 1
    bgeu    t3, t1, 44f
    lwu     t5, 4(t2)
44: bgtu    t4, t5, 90f
    sub     t2, s10, a0
    bgtu    t5, t2, 90f
    add     a0, a0, t4
    sub     a1, t5, t4
    mv      a5, s9
    mv      a6, s8
    call    lantern_node_submit_copy
    bnez    a0, 97f
    mv      s9, a1
    ld      t0, (L + 56)(sp)
    addi    t0, t0, 1
    sd      t0, (L + 56)(sp)
    ld      t0, (L + 32)(sp)
    addi    t0, t0, 1
    sd      t0, (L + 32)(sp)
    j       43b
30: sub     t0, s9, s7                      # the records: their bytes, their count
    sd      t0, 0(s7)
    addi    t0, t0, -NodeEvent_chunk
    sd      t0, NodeEvent_chunk(s7)
    addi    t0, t0, -24
    sd      t0, (NodeEvent_chunk + 16)(s7)
    ld      t0, (L + 32)(sp)
    sd      t0, NodeEvent_index(s7)
    ld      t1, (L + 16)(sp)                # the subscriptions: their checks, no gossip validation
    beqz    t1, 50f
    li      t2, GOSSIP_EXECUTION_PAYLOAD_BID    # a bid and preferences: each a local message (node.md, Local messages)
    beq     t1, t2, 39f
    li      t2, GOSSIP_PROPOSER_PREFERENCES
    beq     t1, t2, 39f
    ld      t1, (L + 0)(sp)                 # seen has a key free for each operation, for a sync message one a subnet
    ld      t2, Seen_bits(t1)
    ld      t3, Seen_keys(t1)
    sub     t2, t2, t3
    srli    t2, t2, 5
    ld      t3, (Seen_keys + 8)(t1)
    sub     t2, t2, t3
    ld      t3, (L + 16)(sp)
    li      t4, GOSSIP_SYNC_COMMITTEE
    bne     t3, t4, 301f
    li      t4, SYNC_COMMITTEE_SUBNET_COUNT
    mul     t0, t0, t4
301: bltu   t2, t0, 97f
    ld      t0, (L + 0)(sp)                 # the NodeGossip of the operations
    sd      t0, (L + 64 + NodeGossip_seen)(sp)
    sd      s2, (L + 64 + NodeGossip_store)(sp)
    ld      t0, Node_time_ms(s1)
    sd      t0, (L + 64 + NodeGossip_time_ms)(sp)
    ld      t0, (L + 16)(sp)
    sd      t0, (L + 64 + NodeGossip_topic)(sp)
    sd      zero, (L + 64 + NodeGossip_subnet)(sp)
    sd      s4, (L + 64 + NodeGossip_head)(sp)
    sd      zero, (L + 64 + NodeGossip_proposer)(sp)
    sd      zero, (L + 64 + NodeGossip_justified)(sp)
    sd      zero, (L + 64 + NodeGossip_settings)(sp)
    addi    t0, s1, Node_config
    sd      t0, (L + 64 + NodeGossip_config)(sp)
    addi    s9, s7, NodeEvent_chunk + 24
    ld      s10, (L + 32)(sp)
31: beqz    s10, 39f
    sd      zero, 8(s9)                     # the subnet: 0, but an attestation's
    ld      t0, (L + 16)(sp)
    li      t1, GOSSIP_SYNC_COMMITTEE
    beq     t0, t1, 36f
    li      t1, GOSSIP_BEACON_ATTESTATION
    bne     t0, t1, 33f
    ld      t0, 32(s9)
    addi    t2, s9, 40
    ld      t1, (L + 24)(sp)
    li      t3, FORK_ELECTRA
    bltu    t1, t3, 32f
    li      t1, 240                         # a SingleAttestation: committee_index 0, data.slot 16, data.target.epoch 104
    bltu    t0, t1, 33f
    ld      t3, 0(t2)
    ld      t4, 16(t2)
    ld      t5, 104(t2)
    j       34f
32: li      t1, 228                         # an Attestation: data.slot 4, data.index 12, data.target.epoch 92
    bltu    t0, t1, 33f
    LDU64   t4, t2, 4, t1
    LDU64   t3, t2, 12, t1
    LDU64   t5, t2, 92, t1
34: sd      t3, (L + 48)(sp)
    sd      t4, (L + 56)(sp)
    sd      t5, (L + 272)(sp)
    mv      a0, s4
    addi    a1, sp, L + 272
    LDQ     a2, s1, Node_config + CONFIG_COMMITTEE_CACHE
    mv      a3, s6
    addi    a4, sp, L + 304
    ld      t6, (L + 24)(sp)
    FORK_CALL get_committee_count_per_slot
    bnez    a0, 33f
    ld      t0, (L + 304)(sp)               # compute_subnet_for_attestation
    ld      t4, (L + 56)(sp)
    andi    t4, t4, SLOTS_PER_EPOCH - 1
    mul     t0, t0, t4
    ld      t3, (L + 48)(sp)
    add     t0, t0, t3
    LDQ     t1, s1, Node_config + CONFIG_ATTESTATION_SUBNET_COUNT
    beqz    t1, 33f
    remu    t0, t0, t1
    sd      t0, 8(s9)
33: ld      t0, 8(s9)
    sd      t0, (L + 64 + NodeGossip_subnet)(sp)
    ld      t6, (L + 24)(sp)
    addi    t0, sp, L + 64                  # the NodeGossip: each input its own argument
    addi    t1, sp, L + 272
    addi    t2, sp, L + 304
    addi    sp, sp, -48                     # the ninth to thirteenth arguments: data, scratch, result, root, index
    addi    t3, s9, 16
    sd      t3, 0(sp)
    sd      s6, 8(sp)
    sd      s9, 16(sp)
    sd      t1, 24(sp)
    sd      t2, 32(sp)
    ld      a0, NodeGossip_seen(t0)
    ld      a1, NodeGossip_store(t0)
    addi    a2, t0, NodeGossip_time_ms
    ld      a3, NodeGossip_head(t0)
    ld      a4, NodeGossip_proposer(t0)
    ld      a5, NodeGossip_justified(t0)
    ld      a6, NodeGossip_settings(t0)
    ld      a7, NodeGossip_config(t0)
    FORK_CALL node_gossip
    addi    sp, sp, 48
    bnez    a0, 99f
    ld      t0, (L + 16)(sp)                # a valid attestation: its member, 2^32 times, with the subnet
    li      t1, GOSSIP_BEACON_ATTESTATION
    bne     t0, t1, 35f
    ld      t0, 0(s9)
    bnez    t0, 35f
    ld      t0, (L + 272 + 16)(sp)
    slli    t0, t0, 32
    ld      t1, 8(s9)
    or      t1, t1, t0
    sd      t1, 8(s9)
35: ld      t0, 16(s9)
    addi    s9, s9, 16
    add     s9, s9, t0
    addi    s10, s10, -1
    j       31b
36: li      a1, 0                           # a sync message: its check on each subnet of compute_subnets_for_sync_committee
    li      a2, -1
    ld      t0, 32(s9)
    li      t1, 144
    bne     t0, t1, 361f
    ld      a1, 40(s9)                      # slot
    ld      a2, (40 + 40)(s9)               # validator_index
361: mv     a0, s4
    addi    a3, sp, L + 48
    ld      t6, (L + 24)(sp)
    FORK_CALL node_sync_subnets
    bnez    a0, 99f
    sd      zero, (L + 144)(sp)             # the valid subnets, a reject, the subnet
    sd      zero, (L + 152)(sp)
    sd      zero, (L + 160)(sp)
    ld      t0, (L + 48)(sp)
    bnez    t0, 37f
    li      t0, 1                           # none: the check on subnet 0, which it fails
    sd      t0, (L + 48)(sp)
37: ld      t1, (L + 160)(sp)
    li      t0, SYNC_COMMITTEE_SUBNET_COUNT
    bgeu    t1, t0, 38f
    ld      t0, (L + 48)(sp)
    srl     t0, t0, t1
    andi    t0, t0, 1
    beqz    t0, 371f
    sd      t1, (L + 64 + NodeGossip_subnet)(sp)
    ld      t6, (L + 24)(sp)
    addi    t0, sp, L + 64                  # the NodeGossip: each input its own argument
    addi    t1, sp, L + 272
    addi    t2, sp, L + 304
    addi    sp, sp, -48                     # the ninth to thirteenth arguments: data, scratch, result, root, index
    addi    t3, s9, 16
    sd      t3, 0(sp)
    sd      s6, 8(sp)
    sd      s9, 16(sp)
    sd      t1, 24(sp)
    sd      t2, 32(sp)
    ld      a0, NodeGossip_seen(t0)
    ld      a1, NodeGossip_store(t0)
    addi    a2, t0, NodeGossip_time_ms
    ld      a3, NodeGossip_head(t0)
    ld      a4, NodeGossip_proposer(t0)
    ld      a5, NodeGossip_justified(t0)
    ld      a6, NodeGossip_settings(t0)
    ld      a7, NodeGossip_config(t0)
    FORK_CALL node_gossip
    addi    sp, sp, 48
    bnez    a0, 99f
    ld      t0, 0(s9)
    ld      t1, (L + 160)(sp)
    bnez    t0, 372f
    ld      t2, (L + 144)(sp)               # valid: its bit
    li      t3, 1
    sll     t3, t3, t1
    or      t2, t2, t3
    sd      t2, (L + 144)(sp)
    j       371f
372: li     t2, LANTERN_GOSSIP_REJECT
    bne     t0, t2, 371f
    sd      t0, (L + 152)(sp)
371: ld     t1, (L + 160)(sp)
    addi    t1, t1, 1
    sd      t1, (L + 160)(sp)
    j       37b
38: ld      t0, (L + 144)(sp)               # valid on a subnet; else a reject; else the last code
    sd      t0, 8(s9)
    beqz    t0, 381f
    sd      zero, 0(s9)
    j       35b
381: ld     t0, (L + 152)(sp)
    beqz    t0, 35b
    sd      t0, 0(s9)
    j       35b
39: li      a0, LANTERN_OK
    LEAVE 384
50: addi    s9, s7, NodeEvent_chunk + 24    # each subscription valid, else the result LANTERN_INVALID_ENCODING
    ld      s10, (L + 32)(sp)
    ld      t2, NodeAction_arg(s3)          # registrations: 180 bytes each, IGNORE until found eligible
    andi    t2, t2, 255
    li      t3, API_OP_REGISTER_VALIDATOR
    beq     t2, t3, 60f
51: beqz    s10, 39b
    sd      zero, 0(s9)
    sd      zero, 8(s9)
    ld      t0, 32(s9)
    addi    t1, s9, 40
    ld      t2, NodeAction_arg(s3)
    andi    t2, t2, 255
    li      t3, API_OP_PREPARE_SYNC_COMMITTEE_SUBNETS
    beq     t2, t3, 53f
    li      t3, API_OP_PREPARE_BEACON_PROPOSER
    bne     t2, t3, 55f
    li      t3, 28                          # ProposerPreparation: its 28 bytes
    bne     t0, t3, 90f
    j       54f
55: li      t3, 33                          # BeaconCommitteeSubscription: committees_at_slot 1 to MAX_COMMITTEES_PER_SLOT, committee_index below it
    bne     t0, t3, 90f
    ld      t4, 16(t1)
    beqz    t4, 90f
    li      t3, MAX_COMMITTEES_PER_SLOT
    bgtu    t4, t3, 90f
    ld      t5, 8(t1)
    bgeu    t5, t4, 90f
    j       54f
53: li      t3, 20                          # SyncCommitteeSubscription: offset 20, indices below SYNC_COMMITTEE_SIZE
    bltu    t0, t3, 90f
    lwu     t4, 8(t1)
    bne     t4, t3, 90f
    addi    t0, t0, -20
    andi    t4, t0, 7
    bnez    t4, 90f
    addi    t1, t1, 20
    li      t3, SYNC_COMMITTEE_SIZE
52: beqz    t0, 54f
    lwu     t4, 0(t1)
    lwu     t5, 4(t1)
    slli    t5, t5, 32
    or      t4, t4, t5
    bgeu    t4, t3, 90f
    addi    t1, t1, 8
    addi    t0, t0, -8
    j       52b
54: ld      t0, 16(s9)
    addi    s9, s9, 16
    add     s9, s9, t0
    addi    s10, s10, -1
    j       51b
60: mv      t0, s9
    mv      t1, s10
61: beqz    t1, 62f
    ld      t2, 32(t0)
    li      t3, 180
    bne     t2, t3, 90f
    li      t2, LANTERN_GOSSIP_IGNORE
    sd      t2, 0(t0)
    sd      zero, 8(t0)
    ld      t2, 16(t0)
    addi    t0, t0, 16
    add     t0, t0, t2
    addi    t1, t1, -1
    j       61b
62: beqz    s10, 39b
    mv      a0, s4                          # one scan of the state's validators
    mv      a1, s9
    mv      a2, s10
    mv      a3, s6
    call    lantern_node_registrations_find
    bnez    a0, 97f
    j       39b
90: li      t0, LANTERN_INVALID_ENCODING    # a body that is no such text
    sd      t0, NodeEvent_result(s7)
    li      t0, NODE_EV_WORK_DONE_SIZE
    sd      t0, 0(s7)
    li      a0, LANTERN_OK
    LEAVE 384
97: li      a0, LANTERN_BUFFER_TOO_SMALL
    LEAVE 384
98: li      a0, LANTERN_INVALID_EVENT
99: LEAVE 384
END_FUNCTION lantern_node_api_submit_run

/* a0 = a0 past the JSON white space (space, tab, LF, CR) before s10. Uses t0, t1. */
LOCAL_FUNCTION lantern_submit_ws
    UNWIND_END_PROLOGUE
1:  bgeu    a0, s10, 9f
    lbu     t0, 0(a0)
    li      t1, ' '
    beq     t0, t1, 2f
    li      t1, 9
    beq     t0, t1, 2f
    li      t1, 10
    beq     t0, t1, 2f
    li      t1, 13
    bne     t0, t1, 9f
2:  addi    a0, a0, 1
    j       1b
9:  ret
END_FUNCTION lantern_submit_ws

    RODATA
    .p2align 3
node_api_rooms:                             # the room of each text of an ApiIdentity, then 0
    .quad 64, 512, 128, 128, 56, 0
