/*
 * The node core, ARM64: in the common object. Requirements: docs/reference/node.md.
 */

.set NODE_ROOT_ENTRY, 120               /* lantern_node_step: a flag, then the root of a BLOCK event, its bid's NODE_BID_BYTES and commitments' count (gloas) */
/* tmp is a 16-byte output. Retry consumes both words directly.
 * The other callers test whether the combined missing mask is zero. */
.macro NODE_COLUMNS_LOOKUP tmp, flag
    mov     x1, x0
    ldr     x0, [x19, #Node_blobs]
    add     x0, x19, x0
    add     x2, x19, #Node_blobs
    add     x3, sp, #\tmp
    bl      lantern_node_columns_held
    ldp     x11, x17, [sp, #\tmp]
    .if \flag
    orr     x0, x11, x17
    cmp     x0, #0
    cset    x0, eq
    .endif
.endm

/* Reuse 64 bytes of caller workspace for the 56-byte query and output.
 * Resolve a nonzero row number against the borrowed NodeBlob array. */
.macro NODE_BLOB_LOOKUP tmp
    ldp     x9, x10, [x0]
    stp     x9, x10, [sp, #\tmp]
    ldp     x9, x10, [x0, #16]
    stp     x9, x10, [sp, #(\tmp + 16)]
    str     x1, [sp, #(\tmp + 48)]
    ldp     x0, x9, [x19, #Node_blobs]
    mov     x10, #NodeBlob__mem
    stp     x9, x10, [sp, #(\tmp + 32)]
    add     x0, x19, x0
    add     x1, sp, #\tmp
    add     x2, sp, #(\tmp + 56)
    bl      lantern_node_blob_held
    ldr     x0, [sp, #(\tmp + 56)]
    ldr     x9, [x19, #Node_blobs]
    mov     x10, #NodeBlob__mem
    sub     x11, x0, #1
    madd    x9, x11, x10, x9
    cmp     x0, #0
    add     x9, x19, x9
    csel    x0, x9, xzr, ne
.endm

/* reg = the node x19's ByteList of the libp2p events it queued. */
.macro P2P_OUT reg
    ldr     \reg, [x19, #Node_p2p_out]
    add     \reg, x19, \reg
.endm

.set NODE_BLOB_HEADER, 8 + 32 * FIELD_ELEMENTS_PER_BLOB + 48 + 48   /* the signed_block_header in a BlobSidecar's SSZ bytes */
.set NODE_BLOB_BYTES, NODE_BLOB_HEADER + 208 + 32 * KZG_COMMITMENT_INCLUSION_PROOF_DEPTH  /* the SSZ size of a BlobSidecar */
.set NODE_COLUMN_HEADER, 20             /* the signed_block_header in a DataColumnSidecar's SSZ bytes */
.set NODE_COLUMN_FIXED, NODE_COLUMN_HEADER + 208 + 32 * KZG_COMMITMENTS_INCLUSION_PROOF_DEPTH  /* the least SSZ size of a DataColumnSidecar */
.set NODE_COLUMN_BYTES, NODE_COLUMN_FIXED + MAX_BLOB_COMMITMENTS_PER_BLOCK * (BYTES_PER_FIELD_ELEMENT * FIELD_ELEMENTS_PER_CELL + 96)  /* the most */
.set NODE_METADATA_V3, 25               /* the SSZ size of a MetaData v3 */
.set NODE_CUSTODY_LIST, LIST_FIXED + 8 * 128    /* an IndexList of 128 custody groups */
.if NUMBER_OF_COLUMNS > 128
.error "Node_columns and NodePeer_custody hold 128 columns"
.endif

/* Both supported presets have a power-of-two epoch length. */
.if SLOTS_PER_EPOCH == 32
.set NODE_FORK_EPOCH_SHIFT, 5
.elseif SLOTS_PER_EPOCH == 8
.set NODE_FORK_EPOCH_SHIFT, 3
.else
.error "unsupported SLOTS_PER_EPOCH for lantern_node_fork"
.endif

/* (slot, schedule, out): write the fork number and return status. */
LOCAL_FUNCTION lantern_node_fork
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    lsr     x9, x9, #NODE_FORK_EPOCH_SHIFT
    mov     x10, #CONFIG_GLOAS_FORK_EPOCH
1:  cbz     x10, 2f
    ldr     x11, [x1, x10]
    cmp     x9, x11
    b.hs    2f
    sub     x10, x10, #16
    b       1b
2:  lsr     x10, x10, #4
    str     x10, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_fork

/* The caller supplies a contiguous table and a three-word query
 * (handle, count, stride). The output index occupies the following word.
 * Event and notice reuse the 48-byte current-slot temporary between calls.
 * Form an entry address only after ruling out the missing-index sentinel. */
.macro NODE_LOOKUP lookup, part, width, slot, miss
    str     x0, [sp, #(\slot)]
    PART    x0, x9, x19, \part
    str     x9, [sp, #(\slot + 8)]
    .if \part == Node_streams
    ldr     x9, [x19, #Node_stream_bytes]
    .else
    mov     x9, #\width
    .endif
    str     x9, [sp, #(\slot + 16)]
    add     x1, sp, #(\slot)
    add     x2, sp, #(\slot + 24)
    bl      \lookup
    ldr     x0, [sp, #(\slot + 24)]
    cmn     x0, #1
    b.eq    \miss
    ldr     x9, [sp, #(\slot + 16)]
    ldr     x1, [x19, #(\part)]
    madd    x1, x9, x0, x1
    add     x1, x19, x1
.endm

/* The three Node tables store the handle in the first word of each entry. */
.if NodePeer_handle | NodeMessage_handle | NodeStream_handle
.error "Node handle offset changed"
.endif
.macro NODE_FIND_HANDLE
    mov     x9, #0
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    cmp     x10, x11
    b.eq    3f
    ldr     x10, [x1, #16]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
.endm

/* Select the operation fork from the validation fork and topic. */
LOCAL_FUNCTION lantern_node_op_fork
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    mov     x11, #FORK_GLOAS
    cmp     x11, x9
    csel    x11, x9, x11, lo
    mov     x12, #GOSSIP_PROPOSER_PREFERENCES
    cmp     x10, x12
    csel    x9, x11, x9, eq
    str     x9, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_op_fork

/*
 * (node, store, head, data, scratch, entry): node.md. The inputs of the signature check of a
 * beacon_attestation message of the SSZ bytes data, by the node_attestation_sig of the fork of the store's
 * slot when head's slot is of that fork. x19 node, x20 store, x21 head, x22 data, x23 scratch, x24 entry.
 */
FUNCTION lantern_node_sig_input
    ENTER (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x22, x3
    mov     x23, x4
    mov     x24, x5
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 0)
    add     x1, x19, #Node_config
    NODE_FORK (L + (0 + NODE_CURRENT_SLOT_BYTES))
    mov     x25, x0
    ldr     x0, [x21, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + (0 + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x25
    b.ne    5f
    mov     x15, x25
    mov     x0, x21
    mov     x1, x22
    mov     x2, x23
    mov     x3, x24
    FORK_CALL node_attestation_sig
    LEAVE (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
5:  mov     x0, #LANTERN_OK                 /* a head of another fork: none */
    mov     x1, #0
    LEAVE (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_sig_input

/* (time_view, slot): read the Store clock and write the projected slot. */
LOCAL_FUNCTION lantern_node_store_slot
    UNWIND_END_PROLOGUE
    mov     x14, #0
    ldr     x9, [x0, #StoreTimeView_time_ms]
    ldr     x10, [x0, #StoreTimeView_genesis_time_ms]
    subs    x9, x9, x10
    b.lo    3f
    ldr     x10, [x0, #StoreTimeView_slot_duration_ms]
    cbz     x10, 3f
    mov     x11, #0
    mov     x12, #64
    /* Consume one numerator bit and append one quotient bit each round. */
1:  lsr     x13, x9, #63
    lsl     x9, x9, #1
    lsl     x11, x11, #1
    add     x11, x11, x13
    lsl     x14, x14, #1
    cmp     x11, x10
    b.lo    2f
    sub     x11, x11, x10
    add     x14, x14, #1
2:  subs    x12, x12, #1
    b.ne    1b
3:  str     x14, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_store_slot

/* x12 += the room x0 field times width; to 9f on overflow. Uses x10, x11, x13. */
.macro NODE_SIZE_ADD field, width
    ldr     x10, [x0, #NodeRoom_\field]
    mov     x11, #(\width)
    umulh   x13, x10, x11
    cbnz    x13, 9f
    mul     x10, x10, x11
    adds    x12, x12, x10
    b.cs    9f
.endm

/* (room, size): NODE_FIXED + the room of each part. Uses x9-x13. */
FUNCTION lantern_node_size
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #NodeRoom_request_bytes]       /* the bytes of a stream */
    lsr     x10, x9, #32
    cbnz    x10, 9f
    add     x9, x9, #(NodeStream__fixed + 7)
    and     x9, x9, #~7
    ldr     x10, [x0, #NodeRoom_streams]
    umulh   x13, x10, x9
    cbnz    x13, 9f
    mul     x12, x10, x9
    ldr     x9, [x0, #NodeRoom_response_bytes]      /* the bytes of a NodeResponse */
    lsr     x10, x9, #32
    cbnz    x10, 9f
    add     x9, x9, #(NodeResponse__fixed + 7)
    and     x9, x9, #~7
    ldr     x10, [x0, #NodeRoom_responses]
    umulh   x13, x10, x9
    cbnz    x13, 9f
    mul     x10, x10, x9
    adds    x12, x12, x10
    b.cs    9f
    NODE_SIZE_ADD blocks, NodeBlock__mem
    NODE_SIZE_ADD checkpoints, NodeCheckpoint__mem
    NODE_SIZE_ADD pow_blocks, POW_BLOCK_BYTES
    NODE_SIZE_ADD peers, NodePeer__mem
    NODE_SIZE_ADD messages, NodeMessage__mem
    NODE_SIZE_ADD blobs, NodeBlob__mem
    NODE_SIZE_ADD api_streams, NodeApi__mem
    NODE_SIZE_ADD pool, NodePool__mem
    NODE_SIZE_ADD proposers, NodeProposer__mem
    NODE_SIZE_ADD eth1_blocks, Eth1Block__mem
    NODE_SIZE_ADD eth1_deposits, Eth1Deposit__mem + 32 + Eth1Count__mem   /* the deposits, their leaves and counts */
    ldr     x10, [x0, #NodeRoom_p2p_out] /* a ByteList */
    adds    x10, x10, #(24 + 7)
    b.cs    9f
    and     x10, x10, #~7
    adds    x12, x12, x10
    b.cs    9f
    ldr     x10, [x0, #NodeRoom_engine_bytes]   /* a ByteList */
    adds    x10, x10, #(24 + 7)
    b.cs    9f
    and     x10, x10, #~7
    adds    x12, x12, x10
    b.cs    9f
    ldr     x10, [x0, #NodeRoom_db_roots]   /* the Db: DB_FIXED, its slots, a power of two of roots */
    cbz     x10, 9f
    sub     x11, x10, #1
    tst     x10, x11
    b.ne    9f
    lsr     x11, x10, #61
    cbnz    x11, 9f
    lsl     x10, x10, #3
    adds    x12, x12, x10
    b.cs    9f
    ldr     x10, [x0, #NodeRoom_db_slots]
    mov     x11, #DbSlot__mem
    umulh   x13, x10, x11
    cbnz    x13, 9f
    mul     x10, x10, x11
    adds    x12, x12, x10
    b.cs    9f
    adds    x12, x12, #DB_FIXED
    b.cs    9f
    MOVQ    x10, NODE_FIXED
    adds    x12, x12, x10
    b.cs    9f
    str     x12, [x1]
    mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_node_size

/* Advance the part offset in x9 by the requested count times its stride. */
.macro NODE_PART part, field, width
    str     x9, [x2, #Node_\part]
    str     xzr, [x2, #(Node_\part + 8)]
    ldr     x10, [x0, #NodeRoom_\field]
    mov     x11, #(\width)
    madd    x9, x10, x11, x9
.endm

/* NodeRoom, checked size word, Node. Check capacity before the first write. */
LOCAL_FUNCTION lantern_node_layout
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    ldr     x10, [x2]
    cmp     x10, x9
    b.lo    8f
    ldr     x12, [x0, #NodeRoom_request_bytes]
    add     x12, x12, #(NodeStream__fixed + 7)
    and     x12, x12, #~7
    str     x12, [x2, #Node_stream_bytes]
    mov     x9, #NODE_FIXED
    NODE_PART blocks, blocks, NodeBlock__mem
    NODE_PART checkpoints, checkpoints, NodeCheckpoint__mem
    NODE_PART pow_blocks, pow_blocks, POW_BLOCK_BYTES
    NODE_PART peers, peers, NodePeer__mem
    str     x9, [x2, #Node_streams]
    str     xzr, [x2, #(Node_streams + 8)]
    ldr     x10, [x0, #NodeRoom_streams]
    madd    x9, x10, x12, x9
    NODE_PART messages, messages, NodeMessage__mem
    NODE_PART blobs, blobs, NodeBlob__mem
    NODE_PART api, api_streams, NodeApi__mem
    NODE_PART pool, pool, NodePool__mem
    NODE_PART proposers, proposers, NodeProposer__mem
    str     x9, [x2, #Node_p2p_out]         /* one ByteList, empty */
    mov     x10, #1
    str     x10, [x2, #(Node_p2p_out + 8)]
    ldr     x10, [x0, #NodeRoom_p2p_out]
    add     x10, x10, #(24 + 7)
    and     x10, x10, #~7
    add     x11, x2, x9
    mov     x12, #24
    str     x10, [x11]
    str     x12, [x11, #8]
    str     xzr, [x11, #16]
    add     x9, x9, x10
    str     x9, [x2, #Node_engine_in]       /* one ByteList, empty */
    mov     x10, #1
    str     x10, [x2, #(Node_engine_in + 8)]
    ldr     x10, [x0, #NodeRoom_engine_bytes]
    add     x10, x10, #(24 + 7)
    and     x10, x10, #~7
    add     x11, x2, x9
    str     x10, [x11]
    str     x12, [x11, #8]
    str     xzr, [x11, #16]
    add     x9, x9, x10
    str     x9, [x2, #Node_db]              /* one Db, its size set */
    mov     x10, #1
    str     x10, [x2, #(Node_db + 8)]
    ldr     x10, [x0, #NodeRoom_db_slots]
    mov     x11, #DbSlot__mem
    mul     x10, x10, x11
    ldr     x11, [x0, #NodeRoom_db_roots]
    add     x10, x10, x11, lsl #3
    add     x10, x10, #DB_FIXED
    add     x11, x2, x9
    str     x10, [x11]
    add     x9, x9, x10
    NODE_PART eth1_blocks, eth1_blocks, Eth1Block__mem
    NODE_PART eth1_deposits, eth1_deposits, Eth1Deposit__mem
    NODE_PART eth1_leaves, eth1_deposits, 32
    NODE_PART eth1_counts, eth1_deposits, Eth1Count__mem
    ldr     x12, [x0, #NodeRoom_response_bytes]  /* the NodeResponse entries, each free with an empty list */
    add     x12, x12, #(NodeResponse__fixed + 7)
    and     x12, x12, #~7
    str     x12, [x2, #(Node_response_bytes)]
    str     x9, [x2, #(Node_responses)]
    ldr     x10, [x0, #NodeRoom_responses]
    str     x10, [x2, #(Node_responses + 8)]
1:  cbz     x10, 2f
    add     x11, x2, x9
    str     xzr, [x11]
    str     xzr, [x11, #8]
    str     xzr, [x11, #16]
    str     xzr, [x11, #24]
    add     x9, x9, x12
    sub     x10, x10, #1
    b       1b
2:  mov     x0, #0
    ret
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
END_FUNCTION lantern_node_layout

/*
 * (room, config, anchor, flags, node): a node whose one block is the anchor, imported, with
 * post-state id 1, and whose one checkpoint is (anchor epoch, anchor root) at state id 1.
 * x19 room, x20 config, x21 anchor, x22 anchor slot, x23 flags, x24 node. Locals: L the size.
 */
FUNCTION lantern_node_init
    ENTER (NODE_FORK_LOCALS + 16 + 16)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    ldr     x22, [x21, #NodeAnchor_slot]
    ldr     x23, [x3]
    mov     x24, x4
    add     x1, sp, #L
    bl      lantern_node_size
    cbnz    x0, 9f
    ldr     x9, [x24]
    ldr     x10, [sp, #L]
    cmp     x9, x10
    b.lo    8f
    ldr     x9, [x19, #NodeRoom_blocks]     /* room for the anchor */
    cbz     x9, 8f
    ldr     x9, [x19, #NodeRoom_checkpoints]
    cbz     x9, 8f
    add     x0, x24, #8                     /* the fixed fields: zero, then set */
    MOVQ    x1, NODE_FIXED - 8
    ZERO_ALIGNED x0, x1, (L + 16)
    mov     x9, #3                          /* 1 the anchor state, 2 the light client store */
    str     x9, [x24, #Node_next_id]
    mov     x9, #1
    str     x9, [x24, #Node_anchor_state_id]
    str     x23, [x24, #Node_flags]
    str     x22, [x24, #Node_earliest_slot]
    STQ     x22, x24, Node_base_slot        /* the base state: the anchor's post-state, at its slot */
    mov     x9, #-1                         /* the archive: no state record yet; with NODE_FLAG_DB, the anchor's archive_slots */
    STQ     x9, x24, Node_archive_slot
    STQ     x9, x24, Node_archive_first
    STQ     x9, x24, Node_archive_segment
    tbz     x23, #7, 1701f
    ldr     x9, [x21, #NodeAnchor_archive_slots]
    STQ     x9, x24, Node_archive_slots
1701:
    add     x9, x24, #Node_head_root
    COPY32  x9, x21
    ADDQ    x9, x24, Node_event_head        /* the events: the anchor's head and finalized epoch */
    COPY32  x9, x21
    STQ     x22, x24, Node_event_slot
    mov     x9, #SLOTS_PER_EPOCH
    udiv    x9, x22, x9
    STQ     x9, x24, Node_event_epoch
    add     x9, x24, #Node_genesis_validators_root
    add     x10, x21, #NodeAnchor_genesis_validators_root
    COPY32  x9, x10
    add     x9, x24, #Node_node_id
    add     x10, x21, #NodeAnchor_node_id
    COPY32  x9, x10
    add     x0, x24, #Node_config
    mov     x1, x20
    MOVQ    x2, CONFIG_SIZE
    bl      lantern_copy
    mov     x0, x22                         /* envelope_slot: the anchor's slot, + 1 for a gloas anchor after genesis */
    mov     x1, x20
    NODE_FORK (L + (16 + 16))
    cmp     x0, #FORK_GLOAS
    cset    x9, hs
    cmp     x22, #0
    csel    x9, xzr, x9, eq
    add     x9, x22, x9
    STQ     x9, x24, Node_envelope_slot
    LDQ     x10, x20, CONFIG_CUSTODY_REQUIREMENT  /* custody_count: the higher of CUSTODY_REQUIREMENT and the anchor's, at most every group */
    ldr     x12, [x21, #NodeAnchor_custody_count]
    cmp     x12, x10
    csel    x10, x12, x10, hi
    LDQ     x11, x20, CONFIG_NUMBER_OF_CUSTODY_GROUPS
    cmp     x10, x11
    csel    x10, x11, x10, hi
    tst     x23, #NODE_FLAG_SUPERNODE       /* a supernode: every group */
    csel    x10, x11, x10, ne
    STQ     x10, x24, Node_custody_count
    ldr     x12, [x21, #NodeAnchor_custody_slot]
    STQ     x12, x24, Node_custody_slot
    mov     x12, #1                         /* the head is due at the first step */
    STQ     x12, x24, Node_head_due
    LDQ     x9, x20, CONFIG_SAMPLES_PER_SLOT  /* the columns: of max(SAMPLES_PER_SLOT, the custody group count) groups */
    cmp     x9, x10
    csel    x1, x9, x10, hs
    add     x0, x21, #NodeAnchor_node_id
    mov     x2, x20
    add     x3, x24, #Node_columns
    bl      lantern_node_custody_columns
    cbnz    x0, 9f
    tbz     x23, #4, 1f                     /* NODE_FLAG_ENGINE: the secret, the host, the first id */
    ldr     x2, [x21, #NodeAnchor_engine_host_len]
    cmp     x2, #NODE_ENGINE_HOST_MAX
    b.hi    7f
    str     x2, [x24, #Node_engine_host_len]
    add     x0, x24, #Node_engine_host
    add     x1, x21, #NodeAnchor_engine_host
    bl      lantern_copy
    add     x9, x24, #Node_jwt_secret
    add     x10, x21, #NodeAnchor_jwt_secret
    COPY32  x9, x10
    mov     x9, #1
    str     x9, [x24, #Node_engine_id]
    orr     x9, x23, #NODE_FLAG_FCU         /* the anchor's head goes to the engine first */
    str     x9, [x24, #Node_flags]
1:  tbz     x23, #11, 16f                   /* NODE_FLAG_BUILDER: the builder's host */
    ldr     x2, [x21, #NodeAnchor_builder_host_len]
    cmp     x2, #NODE_ENGINE_HOST_MAX
    b.hi    7f
    STQ     x2, x24, Node_builder_host_len
    ADDQ    x0, x24, Node_builder_host
    add     x1, x21, #NodeAnchor_builder_host
    bl      lantern_copy
16: mov     x0, x19
    add     x1, sp, #L
    mov     x2, x24
    bl      lantern_node_layout
    cbnz    x0, 9f
    PART    x9, x10, x24, Node_blocks       /* the anchor block */
    mov     x0, x9
    mov     x1, #NodeBlock__mem
    ZERO_ALIGNED x0, x1, (L + 16)
    PART    x9, x10, x24, Node_blocks
    COPY32  x9, x21
    str     x22, [x9, #NodeBlock_slot]
    mov     x10, #1
    str     x10, [x9, #NodeBlock_state_id]
    mov     x10, #NODE_BLOCK_IMPORTED
    str     x10, [x9, #NodeBlock_status]
    mov     x10, #1
    str     x10, [x9, #NodeBlock_data_available]
    mov     x10, #1
    str     x10, [x24, #(Node_blocks + 8)]
    PART    x9, x10, x24, Node_checkpoints  /* the anchor checkpoint */
    mov     x10, #SLOTS_PER_EPOCH
    udiv    x10, x22, x10
    str     x10, [x9, #NodeCheckpoint_epoch]
    add     x10, x9, #NodeCheckpoint_root
    COPY32  x10, x21
    mov     x10, #1
    str     x10, [x9, #NodeCheckpoint_state_id]
    str     x10, [x24, #(Node_checkpoints + 8)]
    ldr     x10, [x21, #NodeAnchor_history_slot]    /* the Db: from the segment of history_slot, the anchor, or the backfill's target; its archive after the anchor */
    cmp     x10, x22
    csel    x10, x10, x22, lo
    LDQ     x11, x20, CONFIG_MIN_VALIDATOR_WITHDRAWABILITY_DELAY   /* compute_min_epochs_for_block_requests */
    LDQ     x12, x20, CONFIG_CHURN_LIMIT_QUOTIENT
    adds    x11, x11, x12, lsr #1
    csinv   x11, x11, xzr, cc
    mov     x12, #SLOTS_PER_EPOCH
    udiv    x13, x22, x12
    subs    x13, x13, x11
    csel    x13, xzr, x13, lo
    mul     x13, x13, x12
    cmp     x10, x13
    csel    x10, x10, x13, lo
    MOVQ    x9, DB_SEGMENT_SLOTS - 1
    bic     x9, x10, x9
    str     x9, [sp, #L]
    add     x0, x19, #NodeRoom_db_slots
    add     x1, sp, #L
    ldr     x2, [x24, #Node_db]
    add     x2, x24, x2
    bl      lantern_db_init
    cbnz    x0, 9f
    ldr     x9, [sp, #L]                    /* the Db's first slot: no sidecar dropped yet */
    str     x9, [x24, #Node_sidecar_floor]
    add     x9, x22, #1
    str     x9, [x24, #Node_db_next_slot]
    mov     x9, #-1
    str     x9, [x24, #Node_db_block_segment]
    str     x9, [x24, #Node_db_sidecar_segment]
    str     x9, [x24, #Node_backfill_segment]       /* the backfill: from the anchor's block down */
    str     x9, [x24, #Node_backfill_sidecar_segment]
    str     x9, [x24, #Node_backfill_start]
    add     x9, x22, #1
    str     x9, [x24, #Node_backfill_slot]
    str     x9, [x24, #Node_backfill_next]
    add     x9, x24, #Node_backfill_root
    COPY32  x9, x21
    mov     x0, #LANTERN_OK
9:  LEAVE (NODE_FORK_LOCALS + 16 + 16)
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + 16 + 16)
7:  mov     x0, #LANTERN_INVALID_EVENT
    LEAVE (NODE_FORK_LOCALS + 16 + 16)
END_FUNCTION lantern_node_init

/* The node x21 gets the entries of the part at ref of the node x19, of width bytes each. */
.macro NODE_COPY_PART ref, width
    PART    x1, x2, x19, \ref
    str     x2, [x21, #((\ref) + 8)]
    mov     x9, #(\width)
    mul     x2, x2, x9
    ldr     x9, [x21, #(\ref)]
    add     x0, x21, x9
    bl      lantern_copy
.endm

/* Branch to 8f when the room x20 field is below the entries of the part at ref of the node x19. Uses x9, x10. */
.macro NODE_COPY_ROOM field, ref
    ldr     x9, [x20, #NodeRoom_\field]
    ldr     x10, [x19, #((\ref) + 8)]
    cmp     x9, x10
    b.lo    8f
.endm

/*
 * (node, room, out): the node in out, with the capacities of room. x19 node, x20 room, x21 out,
 * x22 a stream or NodeResponse, x23 those left, x24 the old stride. Locals: L the size.
 */
FUNCTION lantern_node_copy
    ENTER 16
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x0, x20
    add     x1, sp, #L
    bl      lantern_node_size
    cbnz    x0, 9f
    ldr     x9, [x21]
    ldr     x10, [sp, #L]
    cmp     x9, x10
    b.lo    8f
    NODE_COPY_ROOM blocks, Node_blocks      /* each capacity holds the entries */
    NODE_COPY_ROOM checkpoints, Node_checkpoints
    NODE_COPY_ROOM pow_blocks, Node_pow_blocks
    NODE_COPY_ROOM peers, Node_peers
    NODE_COPY_ROOM streams, Node_streams
    NODE_COPY_ROOM messages, Node_messages
    NODE_COPY_ROOM blobs, Node_blobs
    NODE_COPY_ROOM api_streams, Node_api
    NODE_COPY_ROOM pool, Node_pool
    NODE_COPY_ROOM proposers, Node_proposers
    NODE_COPY_ROOM eth1_blocks, Node_eth1_blocks
    NODE_COPY_ROOM eth1_deposits, Node_eth1_deposits
    NODE_COPY_ROOM eth1_deposits, Node_eth1_counts
    NODE_COPY_ROOM responses, Node_responses
    ldr     x9, [x20, #NodeRoom_p2p_out]    /* the queued bytes fit */
    ldr     x10, [x19, #Node_p2p_out]
    add     x10, x19, x10
    ldr     x10, [x10, #16]
    cmp     x9, x10
    b.lo    8f
    ldr     x9, [x20, #NodeRoom_engine_bytes]   /* the execution engine's bytes fit */
    ldr     x10, [x19, #Node_engine_in]
    add     x10, x19, x10
    ldr     x10, [x10, #16]
    cmp     x9, x10
    b.lo    8f
    ldr     x9, [x20, #NodeRoom_response_bytes] /* a NodeResponse's bytes fit */
    add     x9, x9, #(NodeResponse__fixed + 7)
    and     x9, x9, #~7
    LDQ     x10, x19, Node_response_bytes
    cmp     x9, x10
    b.lo    8f
    ldr     x24, [x19, #Node_stream_bytes]  /* a stream's request bytes fit */
    ldr     x9, [x20, #NodeRoom_request_bytes]
    add     x9, x9, #(NodeStream__fixed + 7)
    and     x9, x9, #~7
    cmp     x9, x24
    b.lo    8f
    add     x0, x21, #8                     /* the fixed fields */
    add     x1, x19, #8
    MOVQ    x2, NODE_FIXED - 8
    bl      lantern_copy
    mov     x0, x20
    add     x1, sp, #L
    mov     x2, x21
    bl      lantern_node_layout
    cbnz    x0, 9f
    ldr     x0, [x19, #Node_db]             /* the Db, at its new room */
    add     x0, x19, x0
    add     x1, x20, #NodeRoom_db_slots
    ldr     x2, [x21, #Node_db]
    add     x2, x21, x2
    bl      lantern_db_copy
    cbnz    x0, 8f
    NODE_COPY_PART Node_blocks, NodeBlock__mem      /* the entries of each part */
    NODE_COPY_PART Node_checkpoints, NodeCheckpoint__mem
    NODE_COPY_PART Node_pow_blocks, POW_BLOCK_BYTES
    NODE_COPY_PART Node_peers, NodePeer__mem
    NODE_COPY_PART Node_messages, NodeMessage__mem
    NODE_COPY_PART Node_blobs, NodeBlob__mem
    NODE_COPY_PART Node_api, NodeApi__mem
    NODE_COPY_PART Node_pool, NodePool__mem
    NODE_COPY_PART Node_proposers, NodeProposer__mem
    NODE_COPY_PART Node_eth1_blocks, Eth1Block__mem
    NODE_COPY_PART Node_eth1_deposits, Eth1Deposit__mem
    NODE_COPY_PART Node_eth1_leaves, 32
    NODE_COPY_PART Node_eth1_counts, Eth1Count__mem
    ldr     x1, [x19, #Node_p2p_out]        /* the queued bytes */
    add     x1, x19, x1
    ldr     x2, [x1, #16]
    ldr     x0, [x21, #Node_p2p_out]
    add     x0, x21, x0
    str     x2, [x0, #16]
    add     x0, x0, #24
    add     x1, x1, #24
    bl      lantern_copy
    ldr     x1, [x19, #Node_engine_in]      /* the execution engine's bytes */
    add     x1, x19, x1
    ldr     x2, [x1, #16]
    ldr     x0, [x21, #Node_engine_in]
    add     x0, x21, x0
    str     x2, [x0, #16]
    add     x0, x0, #24
    add     x1, x1, #24
    bl      lantern_copy
    PART    x22, x23, x19, Node_streams     /* each stream, with the request room of the new stride */
    str     x23, [x21, #(Node_streams + 8)]
    ldr     x25, [x21, #Node_streams]
    add     x25, x21, x25
1:  cbz     x23, 2f
    mov     x0, x25
    mov     x1, x22
    mov     x2, x24
    bl      lantern_copy
    ldr     x9, [x21, #Node_stream_bytes]
    sub     x10, x9, #NodeStream_list
    str     x10, [x25, #NodeStream_list]
    add     x25, x25, x9
    add     x22, x22, x24
    sub     x23, x23, #1
    b       1b
2:  PART    x22, x23, x19, Node_responses   /* each NodeResponse, with the room of the new stride */
    LDQ     x24, x19, Node_response_bytes
    LDQ     x25, x21, Node_responses
    add     x25, x21, x25
3:  cbz     x23, 4f
    mov     x0, x25
    mov     x1, x22
    ldr     x2, [x22, #(NodeResponse_list + 16)]
    add     x2, x2, #NodeResponse__fixed
    bl      lantern_copy
    LDQ     x9, x21, Node_response_bytes
    sub     x10, x9, #NodeResponse_list
    str     x10, [x25, #NodeResponse_list]
    add     x25, x25, x9
    add     x22, x22, x24
    sub     x23, x23, #1
    b       3b
4:  mov     x0, #LANTERN_OK
9:  LEAVE 16
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 16
END_FUNCTION lantern_node_copy

/*
 * The step's helpers read the node from x19, the store from x20, the scratch from x23 and the
 * actions from x24. An action is added at the end of the actions' bytes, whose room the step
 * checks first.
 */

/* x0 = a new action of kind x0 and x1 bytes, its size and kind written. Uses x9-x11. */
LOCAL_FUNCTION lantern_node_act
    UNWIND_END_PROLOGUE
    ldp     x9, x10, [x24, #8]
    add     x11, x24, x9
    add     x11, x11, x10
    add     x10, x10, x1
    str     x10, [x24, #16]
    stp     x1, x0, [x11]
    mov     x0, x11
    ret
END_FUNCTION lantern_node_act

/* x0 = a new BufferId. Uses x9. */
LOCAL_FUNCTION lantern_node_new_id
    UNWIND_END_PROLOGUE
    ldr     x0, [x19, #Node_next_id]
    add     x9, x0, #1
    str     x9, [x19, #Node_next_id]
    ret
END_FUNCTION lantern_node_new_id

/* x0 = the index of the block whose root is at x0, or 2^64 - 1; x1 = its entry. Uses x9-x15. */
LOCAL_FUNCTION lantern_node_find_block
    UNWIND_END_PROLOGUE
    PART    x9, x10, x19, Node_blocks
    mov     x11, #0
1:  cmp     x11, x10
    b.hs    3f
    ldp     x12, x13, [x9]
    ldp     x14, x15, [x0]
    cmp     x12, x14
    ccmp    x13, x15, #0, eq
    b.ne    2f
    ldp     x12, x13, [x9, #16]
    ldp     x14, x15, [x0, #16]
    cmp     x12, x14
    ccmp    x13, x15, #0, eq
    b.eq    4f
2:  add     x9, x9, #NodeBlock__mem
    add     x11, x11, #1
    b       1b
3:  mov     x0, #-1
    ret
4:  mov     x0, x11
    mov     x1, x9
    ret
END_FUNCTION lantern_node_find_block

/* x0 = the index of the checkpoint (epoch x0, root at x1), or 2^64 - 1; x1 = its entry. Uses x9-x16. */
LOCAL_FUNCTION lantern_node_find_checkpoint
    UNWIND_END_PROLOGUE
    PART    x9, x10, x19, Node_checkpoints
    mov     x11, #0
1:  cmp     x11, x10
    b.hs    3f
    ldr     x12, [x9, #NodeCheckpoint_epoch]
    cmp     x12, x0
    b.ne    2f
    ldp     x12, x13, [x9, #NodeCheckpoint_root]
    ldp     x14, x15, [x1]
    cmp     x12, x14
    ccmp    x13, x15, #0, eq
    b.ne    2f
    ldp     x12, x13, [x9, #(NodeCheckpoint_root + 16)]
    ldp     x14, x15, [x1, #16]
    cmp     x12, x14
    ccmp    x13, x15, #0, eq
    b.eq    4f
2:  add     x9, x9, #NodeCheckpoint__mem
    add     x11, x11, #1
    b       1b
3:  mov     x0, #-1
    ret
4:  mov     x0, x11
    mov     x1, x9
    ret
END_FUNCTION lantern_node_find_checkpoint

/* x0 = a WORK action: kind x0, state_a x1, state_b x2, data x3, target x4, arg x5; state_c 0. */
LOCAL_FUNCTION lantern_node_work
    FRAME 48
    cmp     x0, #NODE_WORK_BLOCK_ATTESTATION     /* a block's vote: event_votes takes 1 more */
    ccmp    x0, #NODE_WORK_BLOCK_SLASHING, #4, ne
    b.ne    1f
    LDQ     x9, x19, Node_event_votes
    add     x9, x9, #1
    STQ     x9, x19, Node_event_votes
1:  stp     x0, x1, [sp, #16]
    stp     x2, x3, [sp, #32]
    stp     x4, x5, [sp, #48]
    mov     x0, #NODE_ACT_WORK
    mov     x1, #NODE_ACT_WORK_SIZE
    bl      lantern_node_act
    ldp     x9, x10, [sp, #16]
    stp     x9, x10, [x0, #NodeAction_work_kind]
    ldp     x9, x10, [sp, #32]
    str     x9, [x0, #NodeAction_state_b]
    str     xzr, [x0, #NodeAction_state_c]
    str     x10, [x0, #NodeAction_data]
    ldp     x9, x10, [sp, #48]
    stp     x9, x10, [x0, #NodeAction_target]
    UNFRAME 48
END_FUNCTION lantern_node_work

/*
 * An action of kind x0 with the two ids x1 and x2 (STATE_COPY: source, new; the FREE kinds: x1).
 * A BYTES_FREE of bytes a NodeApi entry sends goes to the entry instead: API_STREAM_OWN; so does a
 * STATE_FREE of the state a validator stream reads: API_STREAM_OWN_STATE. A STATE_FREE of the base
 * state is none.
 */
LOCAL_FUNCTION lantern_node_ids
    FRAME 32
    stp     x1, x2, [sp, #16]
    cmp     x0, #NODE_ACT_STATE_FREE
    b.ne    5f
    ldr     x9, [x19, #Node_anchor_state_id]    /* the base state stays for the node's life */
    cmp     x1, x9
    b.ne    40f
    UNFRAME 32
40: PART    x9, x10, x19, Node_api
4:  cbz     x10, 3f
    ldr     x11, [x9, #NodeApi_connection]
    cbz     x11, 41f
    ldr     x12, [x9, #NodeApi_state]
    cmp     x12, x1
    b.ne    41f
    ldr     x11, [x9, #NodeApi_flags]
    tbnz    x11, #12, 41f                   /* API_STREAM_OWN_STATE: its own state already */
    orr     x11, x11, #API_STREAM_OWN_STATE
    str     x11, [x9, #NodeApi_flags]
    UNFRAME 32
41: add     x9, x9, #NodeApi__mem
    sub     x10, x10, #1
    b       4b
5:  cmp     x0, #NODE_ACT_BYTES_FREE
    b.ne    3f
    PART    x9, x10, x19, Node_pool         /* bytes a pool entry keeps stay */
6:  cbz     x10, 7f
    ldr     x11, [x9, #NodePool_topic]
    cbz     x11, 61f
    ldr     x11, [x9, #NodePool_data_id]
    cmp     x11, x1
    b.ne    61f
    UNFRAME 32
61: add     x9, x9, #NodePool__mem
    sub     x10, x10, #1
    b       6b
7:  PART    x9, x10, x19, Node_api
1:  cbz     x10, 3f
    ldr     x11, [x9, #NodeApi_connection]
    cbz     x11, 2f
    ldp     x11, x12, [x9, #NodeApi_flags]  /* flags, data */
    ldr     x13, [x9, #NodeApi_op]          /* a produceBlockV3 in its folds: the pool bytes of its fold in flight */
    cmp     x13, #API_OP_PRODUCE_BLOCK_V3
    b.ne    11f
    ldr     x13, [x9, #NodeApi_member]
    cmp     x13, #NODE_PRODUCE_FOLD
    b.ne    2f
    ldr     x13, [x9, #NodeApi_root]
    cmp     x13, x1
    b.ne    2f
    orr     x11, x11, #API_STREAM_PRODUCE_OWN
    str     x11, [x9, #NodeApi_flags]
    UNFRAME 32
11: cmp     x12, x1
    b.ne    2f
    tbnz    x11, #3, 2f                     /* API_STREAM_OWN: its own bytes already */
    orr     x11, x11, #API_STREAM_OWN
    str     x11, [x9, #NodeApi_flags]
    UNFRAME 32
2:  add     x9, x9, #NodeApi__mem
    sub     x10, x10, #1
    b       1b
3:
    mov     x1, #32
    bl      lantern_node_act
    ldp     x9, x10, [sp, #16]
    stp     x9, x10, [x0, #16]
    UNFRAME 32
END_FUNCTION lantern_node_ids

/* ------------------------------------------------------------ the pool (node.md) */

/*
 * x0 = 1 when the bytes x1 (x2 bytes) of the topic x0, of the fork x3, join the pool: a
 * voluntary_exit, proposer_slashing, attester_slashing, bls_to_execution_change, beacon_attestation
 * (with its slot x4, committee index x5 and member x6), sync_committee, payload_attestation_message
 * (its slot x4), execution_payload_bid (its slot x4 and value x5) or proposer_preferences (its
 * proposal_slot x4 and the dependent_root at x7), in the first free entry, for an attestation, a
 * sync message, a PTC message, a bid or preferences one below 3/4 of the pool's capacity; else 0.
 * Uses x9-x14.
 */
LOCAL_FUNCTION lantern_node_pool_add
    UNWIND_END_PROLOGUE
    cmp     x0, #GOSSIP_VOLUNTARY_EXIT
    ccmp    x0, #GOSSIP_PROPOSER_SLASHING, #4, ne
    ccmp    x0, #GOSSIP_ATTESTER_SLASHING, #4, ne
    ccmp    x0, #GOSSIP_BLS_TO_EXECUTION_CHANGE, #4, ne
    ccmp    x0, #GOSSIP_BEACON_ATTESTATION, #4, ne
    ccmp    x0, #GOSSIP_SYNC_COMMITTEE, #4, ne
    ccmp    x0, #GOSSIP_PAYLOAD_ATTESTATION_MESSAGE, #4, ne
    ccmp    x0, #GOSSIP_EXECUTION_PAYLOAD_BID, #4, ne
    ccmp    x0, #GOSSIP_PROPOSER_PREFERENCES, #4, ne
    b.ne    8f
    LDQ     x12, x19, Node_proposers        /* the capacity: up to the next part; for an attestation, a sync message, a PTC message, a bid or preferences 3/4 of it */
    LDQ     x13, x19, Node_pool
    sub     x12, x12, x13
    mov     x13, #NodePool__mem
    udiv    x14, x12, x13
    cmp     x0, #GOSSIP_BEACON_ATTESTATION
    ccmp    x0, #GOSSIP_SYNC_COMMITTEE, #4, ne
    ccmp    x0, #GOSSIP_PAYLOAD_ATTESTATION_MESSAGE, #4, ne
    ccmp    x0, #GOSSIP_EXECUTION_PAYLOAD_BID, #4, ne
    ccmp    x0, #GOSSIP_PROPOSER_PREFERENCES, #4, ne
    b.ne    11f
    add     x14, x14, x14, lsl #1
    lsr     x14, x14, #2
11: PART    x9, x10, x19, Node_pool
    mov     x11, #0
1:  cmp     x11, x10
    b.hs    2f
    cmp     x11, x14
    b.hs    8f
    ldr     x12, [x9, #NodePool_topic]
    cbz     x12, 3f
    add     x9, x9, #NodePool__mem
    add     x11, x11, #1
    b       1b
2:  cmp     x10, x14                        /* past the count: one more within the capacity */
    b.hs    8f
    add     x10, x10, #1
    STQ     x10, x19, Node_pool + 8
3:  str     x0, [x9, #NodePool_topic]
    mov     x12, #NODE_POOL_KEPT
    str     x12, [x9, #NodePool_state]
    str     x1, [x9, #NodePool_data_id]
    str     x2, [x9, #NodePool_length]
    str     x3, [x9, #NodePool_fork]
    stp     xzr, xzr, [x9, #NodePool_root]  /* the root: preferences' dependent_root; else zero */
    stp     xzr, xzr, [x9, #(NodePool_root + 16)]
    cmp     x0, #GOSSIP_PROPOSER_PREFERENCES
    b.ne    4f
    ldp     x12, x13, [x7]
    stp     x12, x13, [x9, #NodePool_root]
    ldp     x12, x13, [x7, #16]
    stp     x12, x13, [x9, #(NodePool_root + 16)]
4:  cmp     x0, #GOSSIP_BEACON_ATTESTATION  /* an attestation's, a sync message's, a PTC message's, a bid's or preferences' slot, index and member; else 0 */
    ccmp    x0, #GOSSIP_SYNC_COMMITTEE, #4, ne
    ccmp    x0, #GOSSIP_PAYLOAD_ATTESTATION_MESSAGE, #4, ne
    ccmp    x0, #GOSSIP_EXECUTION_PAYLOAD_BID, #4, ne
    ccmp    x0, #GOSSIP_PROPOSER_PREFERENCES, #4, ne
    csel    x12, x4, xzr, eq
    str     x12, [x9, #NodePool_slot]
    csel    x12, x5, xzr, eq
    str     x12, [x9, #NodePool_index]
    csel    x12, x6, xzr, eq
    str     x12, [x9, #NodePool_member]
    mov     x0, #1
    ret
8:  mov     x0, #0
    ret
END_FUNCTION lantern_node_pool_add

/* Drop a selected slot, trim the free suffix and return the old data ID.
 * The caller owns delivery of the BYTES_FREE action. */
LOCAL_FUNCTION lantern_node_pool_drop
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    mov     x10, #NodePool__mem
    madd    x11, x9, x10, x2
    ldr     x12, [x11, #NodePool_data_id]
    str     xzr, [x11, #NodePool_topic]
    ldr     x13, [x1]
1:  sub     x9, x13, #1
    madd    x11, x9, x10, x2
    ldr     x11, [x11, #NodePool_topic]
    cbnz    x11, 2f
    mov     x13, x9
    cbnz    x13, 1b
2:  str     x13, [x1]
    str     x12, [x3]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_pool_drop

/*
 * At a new head, each attestation of the pool whose slot's epoch + 1 is below the epoch of
 * the store x20's slot goes, each sync committee message and PTC message whose slot + 1 is below
 * that slot, and each bid and preferences whose slot is below it; then each other entry in NODE_POOL_KEPT gets a
 * NODE_WORK_POOL_CHECK with the head's post-state x0, and takes NODE_POOL_CHECKING; with x0 = 0,
 * none. Locals: the state, the index, the epoch, the slot.
 */
LOCAL_FUNCTION lantern_node_pool_checks
    FRAME (32 + NODE_CURRENT_SLOT_BYTES)
    str     x0, [sp, #16]
    mov     x0, x20
    NODE_CURRENT_SLOT (16 + 32)
    str     x0, [sp, #40]
    mov     x10, #SLOTS_PER_EPOCH
    udiv    x9, x0, x10
    str     x9, [sp, #32]
    mov     x9, #0
5:  str     x9, [sp, #24]
    PART    x10, x11, x19, Node_pool
    cmp     x9, x11
    b.hs    6f
    mov     x12, #NodePool__mem
    madd    x0, x9, x12, x10
    ldr     x12, [x0, #NodePool_topic]
    cmp     x12, #GOSSIP_EXECUTION_PAYLOAD_BID  /* a bid or preferences: its slot below the store's slot */
    ccmp    x12, #GOSSIP_PROPOSER_PREFERENCES, #4, ne
    b.ne    72f
    ldr     x12, [x0, #NodePool_slot]
    b       73f
72: cmp     x12, #GOSSIP_SYNC_COMMITTEE     /* a sync message or a PTC message: its slot + 1 below the store's slot */
    ccmp    x12, #GOSSIP_PAYLOAD_ATTESTATION_MESSAGE, #4, ne
    b.ne    71f
    ldr     x12, [x0, #NodePool_slot]
    add     x12, x12, #1
73: ldr     x13, [sp, #40]
    cmp     x12, x13
    b.hs    7f
    b       750f
71: cmp     x12, #GOSSIP_BEACON_ATTESTATION
    b.ne    7f
    ldr     x12, [x0, #NodePool_slot]
    mov     x13, #SLOTS_PER_EPOCH
    udiv    x12, x12, x13
    add     x12, x12, #1
    ldr     x13, [sp, #32]
    cmp     x12, x13
    b.hs    7f
750: add     x0, sp, #24
    ADDQ    x1, x19, (Node_pool + 8)
    LDQ     x2, x19, Node_pool
    add     x2, x19, x2
    add     x3, sp, #(48)
    bl      lantern_node_pool_drop
    cbnz    x0, 7f
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [sp, #(48)]
    mov     x2, #0
    bl      lantern_node_ids
7:  ldr     x9, [sp, #24]
    add     x9, x9, #1
    b       5b
6:  ldr     x0, [sp, #16]
    cbz     x0, 9f
    mov     x9, #0
1:  str     x9, [sp, #24]
    PART    x10, x11, x19, Node_pool
    cmp     x9, x11
    b.hs    9f
    mov     x12, #NodePool__mem
    madd    x10, x9, x12, x10
    ldr     x12, [x10, #NodePool_topic]
    cbz     x12, 2f
    cmp     x12, #GOSSIP_BEACON_ATTESTATION
    b.eq    2f
    cmp     x12, #GOSSIP_SYNC_COMMITTEE
    b.eq    2f
    cmp     x12, #GOSSIP_PAYLOAD_ATTESTATION_MESSAGE
    b.eq    2f
    cmp     x12, #GOSSIP_EXECUTION_PAYLOAD_BID
    b.eq    2f
    cmp     x12, #GOSSIP_PROPOSER_PREFERENCES
    b.eq    2f
    ldr     x12, [x10, #NodePool_state]
    cmp     x12, #NODE_POOL_KEPT
    b.ne    2f
    mov     x12, #NODE_POOL_CHECKING
    str     x12, [x10, #NodePool_state]
    mov     x0, #NODE_WORK_POOL_CHECK
    ldr     x1, [sp, #16]
    mov     x2, #0
    ldr     x3, [x10, #NodePool_data_id]
    mov     x4, x9
    ldr     x5, [x10, #NodePool_topic]
    bl      lantern_node_work
2:  ldr     x9, [sp, #24]
    add     x9, x9, #1
    b       1b
9:  UNFRAME (32 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_pool_checks

/* Resolve a pool check against the selected entry. Only a live matching
 * work may promote the state or request removal. */
.if NODE_POOL_CHECKING != 2 || NODE_POOL_KEPT != 1
    .error "pool state transition requires CHECKING 2 and KEPT 1"
.endif
LOCAL_FUNCTION lantern_node_pool_check_done
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #NodeAction_data]
    ldr     x10, [x1, #NodePool_data_id]
    mov     x12, #1
    cmp     x9, x10
    csel    x12, x12, xzr, eq
    ldr     x9, [x1, #NodePool_topic]
    cmp     x9, #0
    csel    x12, xzr, x12, eq
    ldr     x11, [x1, #NodePool_state]
    cmp     x11, #NODE_POOL_CHECKING
    csel    x12, x12, xzr, eq
    ldr     x9, [x0, #NodeEvent_result]
    cmp     x9, #0
    csel    x13, x12, xzr, eq
    sub     x12, x12, x13
    sub     x11, x11, x13
    str     x11, [x1, #NodePool_state]
    str     x12, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_pool_check_done

/* x0 = the slot of the block of the store's finalized root, or 2^64 - 1 when the node keeps none. Uses x9-x15. */
LOCAL_FUNCTION lantern_node_f_slot
    FRAME 0
    add     x0, x20, #(Store_finalized_checkpoint + 8)
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    1f
    ldr     x0, [x1, #NodeBlock_slot]
    UNFRAME 0
1:  mov     x0, #-1
    UNFRAME 0
END_FUNCTION lantern_node_f_slot

/*
 * x0 = the post-state again of the imported block entry x0 above F's slot, or 0 (node.md):
 * the path up to its nearest ancestor with a post-state, a copy of that post-state, then for each
 * block of the path from the ancestor's child, in slot order, the copy across the fork boundaries
 * to its slot and a REPLAY work; the block takes the copy as its post-state. The path is a list at
 * the end of scratch, at most 8 bytes for each NodeBlock entry. x21 the block, x22 the list, x25
 * its count, x26 the copy, x27 the ancestor's post-state, x28 the copy's slot. Locals: L the
 * scratch size, L+8 an entry.
 */
LOCAL_FUNCTION lantern_node_rebuild
    ENTER 16
    mov     x21, x0
    ldr     x9, [x23]
    str     x9, [sp, #L]
    ldr     x10, [x19, #(Node_blocks + 8)]
    lsl     x10, x10, #3
    subs    x11, x9, x10
    b.lo    8f
    str     x11, [x23]
    add     x22, x23, x11
    mov     x25, #0
    mov     x0, x21
1:  ldr     x9, [x0, #NodeBlock_data_id]    /* each block of the path keeps its bytes */
    cbz     x9, 7f
    ldr     x10, [x19, #(Node_blocks + 8)]
    cmp     x25, x10
    b.hs    7f
    str     x0, [x22, x25, lsl #3]
    add     x25, x25, #1
    add     x0, x0, #NodeBlock_parent_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    7f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    7f
    ldr     x27, [x1, #NodeBlock_state_id]
    mov     x0, x1
    cbz     x27, 1b
    ldr     x28, [x1, #NodeBlock_slot]      /* the ancestor: a copy of its post-state */
    bl      lantern_node_new_id
    mov     x26, x0
    mov     x0, #NODE_ACT_STATE_COPY
    mov     x1, x27
    mov     x2, x26
    bl      lantern_node_ids
2:  cbz     x25, 3f                         /* each block, from the ancestor's child */
    sub     x25, x25, #1
    ldr     x9, [x22, x25, lsl #3]
    str     x9, [sp, #(L + 8)]
    mov     x0, x26
    mov     x1, x27
    mov     x2, x28
    ldr     x3, [x9, #NodeBlock_slot]
    bl      lantern_node_cross
    mov     x26, x0
    ldr     x9, [sp, #(L + 8)]
    ldr     x28, [x9, #NodeBlock_slot]
    mov     x0, #NODE_WORK_REPLAY
    mov     x1, x26
    mov     x2, #0
    ldr     x3, [x9, #NodeBlock_data_id]
    mov     x4, #0
    mov     x5, #0
    bl      lantern_node_work
    b       2b
3:  str     x26, [x21, #NodeBlock_state_id]
    ldr     x9, [sp, #L]
    str     x9, [x23]
    mov     x0, x26
    LEAVE 16
7:  ldr     x9, [sp, #L]
    str     x9, [x23]
8:  mov     x0, #0
    LEAVE 16
END_FUNCTION lantern_node_rebuild

/*
 * The post-states the node can rebuild go (node.md): each imported block above F's slot with
 * a post-state, other than the head and the justified root, whose slot is not the first of its
 * epoch and is NODE_STATE_KEEP_SLOTS or more before the store's (with NODE_FLAG_FEW_STATES, any
 * slot), with an imported child and every imported child of its epoch: a STATE_FREE, and
 * state_id 0. Then a head with no post-state above
 * F's slot gets it again. x21 the entry, x22 the entries left, x25 the store's slot, x26 F's slot,
 * x27 a child, x28 the children of its epoch. Locals: L the entries left to look at.
 */
LOCAL_FUNCTION lantern_node_shed
    ENTER (16 + NODE_CURRENT_SLOT_BYTES)
    bl      lantern_node_f_slot
    mov     x26, x0
    cmn     x26, #1
    b.eq    9f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 16)
    mov     x25, x0
    PART    x21, x22, x19, Node_blocks
1:  cbz     x22, 7f
    ldr     x9, [x21, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    6f
    ldr     x9, [x21, #NodeBlock_state_id]
    cbz     x9, 6f
    ldr     x10, [x21, #NodeBlock_slot]
    cmp     x10, x26
    b.ls    6f
    tst     x10, #(SLOTS_PER_EPOCH - 1)     /* the first slot of its epoch: it stays */
    b.eq    6f
    ldr     x9, [x19, #Node_flags]          /* NODE_FLAG_FEW_STATES: no rule of the last slots */
    tbnz    x9, #8, 11f
    add     x11, x10, #NODE_STATE_KEEP_SLOTS
    cmp     x11, x25
    b.hs    6f
11: add     x15, x19, #Node_head_root
    NE32    x21, x15, 2f
    b       6f
2:  add     x15, x20, #(Store_justified_checkpoint + 8)
    NE32    x21, x15, 3f
    b       6f
3:  PART    x27, x9, x19, Node_blocks       /* its imported children: one at least, all of its epoch */
    str     x9, [sp, #L]
    mov     x28, #0
4:  ldr     x9, [sp, #L]
    cbz     x9, 5f
    sub     x9, x9, #1
    str     x9, [sp, #L]
    ldr     x9, [x27, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    41f
    add     x14, x27, #NodeBlock_parent_root
    NE32    x14, x21, 41f
    add     x28, x28, #1
    ldr     x9, [x27, #NodeBlock_slot]
    ldr     x10, [x21, #NodeBlock_slot]
    mov     x11, #SLOTS_PER_EPOCH
    udiv    x9, x9, x11
    udiv    x10, x10, x11
    cmp     x9, x10
    b.ne    6f
41: add     x27, x27, #NodeBlock__mem
    b       4b
5:  cbz     x28, 6f
    mov     x0, #NODE_ACT_STATE_FREE
    ldr     x1, [x21, #NodeBlock_state_id]
    mov     x2, #0
    bl      lantern_node_ids
    str     xzr, [x21, #NodeBlock_state_id]
6:  add     x21, x21, #NodeBlock__mem
    sub     x22, x22, #1
    b       1b
7:  add     x0, x19, #Node_head_root        /* a head with no post-state above F's slot: it again */
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    9f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    9f
    ldr     x9, [x1, #NodeBlock_state_id]
    cbnz    x9, 9f
    ldr     x9, [x1, #NodeBlock_slot]
    cmp     x9, x26
    b.ls    9f
    mov     x0, x1
    bl      lantern_node_rebuild
9:  LEAVE (16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_shed

/* The first nonzero proposer ID with a matching key, and independently
 * the first unused record or 2. The handler owns copy and free actions. */
LOCAL_FUNCTION lantern_node_gossip_state
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x11, [x0, #8]
    cmp     x9, #0
    csel    x11, x11, xzr, eq
    ldr     x9, [x0, #16]
    ldr     x10, [x0, #24]
    cmp     x9, #0
    csel    x10, x10, xzr, eq
    cmp     x11, #0
    csel    x11, x10, x11, eq
    mov     x10, #2
    mov     x12, #1
    ldr     x9, [x0, #40]
    cmp     x9, #0
    csel    x10, x12, x10, eq
    ldr     x9, [x0, #32]
    cmp     x9, #0
    csel    x10, xzr, x10, eq
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_gossip_state

/* Consume one use from the first matching nonzero proposer state.
 * Return an unmatched ID for the caller to release, or zero. */
.if NODE_GOSSIP_STATES != 2 || NodeGossipState__mem != 56
    .error "gossip release expects two 56-byte entries"
.endif
LOCAL_FUNCTION lantern_node_gossip_state_done
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x1, #NodeGossipState_state]
    ldr     x11, [x1, #NodeGossipState_uses]
    subs    x12, x11, #1
    csel    x12, x11, x12, lo
    cmp     x9, #0
    csel    x12, x11, x12, eq
    cmp     x9, x10
    csel    x12, x12, x11, eq
    csel    x9, xzr, x9, eq
    str     x12, [x1, #NodeGossipState_uses]
    ldr     x10, [x1, #(NodeGossipState__mem + NodeGossipState_state)]
    ldr     x11, [x1, #(NodeGossipState__mem + NodeGossipState_uses)]
    subs    x12, x11, #1
    csel    x12, x11, x12, lo
    cmp     x9, #0
    csel    x12, x11, x12, eq
    cmp     x9, x10
    csel    x12, x12, x11, eq
    csel    x9, xzr, x9, eq
    str     x12, [x1, #(NodeGossipState__mem + NodeGossipState_uses)]
    str     x9, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_gossip_state_done

/*
 * x0 = the post-state of the block whose root is at x0, imported, or 0; x1 its NodeBlock entry, or
 * 0 (node.md, the gossip states): its post-state, or above F's slot that post-state again
 * (lantern_node_rebuild). x21 the entry.
 */
LOCAL_FUNCTION lantern_node_post_state
    ENTER 0
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    8f
    mov     x21, x1
    ldr     x9, [x21, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    8f
    ldr     x0, [x21, #NodeBlock_state_id]
    cbnz    x0, 9f
    bl      lantern_node_f_slot
    ldr     x9, [x21, #NodeBlock_slot]
    cmp     x9, x0
    b.ls    7f
    mov     x0, x21
    bl      lantern_node_rebuild
    b       9f
7:  mov     x0, #0
    b       9f
8:  mov     x0, #0
    mov     x21, #0
9:  mov     x1, x21
    LEAVE 0
END_FUNCTION lantern_node_post_state

/* Select both unused proposer states at least two slots old.
 * The guard on the current slot prevents subtraction from wrapping into
 * an eligible slot at genesis. Zero IDs leave the entries alone. */
.if NODE_GOSSIP_STATES != 2 || NodeGossipState__mem != 56
.error "unexpected gossip cache layout"
.endif
LOCAL_FUNCTION lantern_node_gossip_shed
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x11, [x0, #24]
    ldr     x10, [x0, #48]
    cmp     x9, #2
    csel    x11, x11, xzr, hs
    csel    x10, x10, xzr, hs
    sub     x9, x9, #2
    ldr     x12, [x0, #8]
    cmp     x9, x12
    csel    x11, x11, xzr, hs
    ldr     x12, [x0, #16]
    cmp     x12, #0
    csel    x11, x11, xzr, eq
    ldr     x12, [x0, #32]
    cmp     x9, x12
    csel    x10, x10, xzr, hs
    ldr     x12, [x0, #40]
    cmp     x12, #0
    csel    x10, x10, xzr, eq
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_gossip_shed

/*
 * The copy x0 of the state of id x1, at slot x2, crosses each fork boundary up to the fork of
 * slot x3 (node.md): for each, a SLOTS work to the next fork's first slot when the copy is before
 * it, a copy of the state x1 as the upgrade's buffer, an UPGRADE work and a STATE_FREE of the copy
 * before. x0 = the id of the last copy. x21 the copy's slot, x22 the upgrade's buffer, x25 the
 * copy, x26 the state x1, x27 the fork, x28 the last fork.
 */
LOCAL_FUNCTION lantern_node_cross
    ENTER NODE_FORK_LOCALS
    mov     x25, x0
    mov     x26, x1
    mov     x21, x2
    mov     x28, x3
    mov     x0, x21
    add     x1, x19, #Node_config
    NODE_FORK L
    mov     x27, x0
    mov     x0, x28
    add     x1, x19, #Node_config
    NODE_FORK L
    mov     x28, x0
1:  cmp     x27, x28
    b.hs    9f
    add     x27, x27, #1
    add     x9, x19, #Node_config           /* the next fork's first slot */
    add     x9, x9, x27, lsl #4
    ldr     x9, [x9]
    mov     x10, #SLOTS_PER_EPOCH
    mul     x9, x9, x10
    cmp     x21, x9
    b.hs    2f
    mov     x21, x9
    mov     x0, #NODE_WORK_SLOTS
    mov     x1, x25
    mov     x2, #0
    mov     x3, #0
    mov     x4, #0
    mov     x5, x21
    bl      lantern_node_work
2:  bl      lantern_node_new_id                     /* the upgrade's buffer: a copy of the state */
    mov     x22, x0
    mov     x0, #NODE_ACT_STATE_COPY
    mov     x1, x26
    mov     x2, x22
    bl      lantern_node_ids
    mov     x0, #NODE_WORK_UPGRADE
    mov     x1, x25
    mov     x2, x22
    mov     x3, #0
    mov     x4, #0
    mov     x5, x27
    bl      lantern_node_work
    mov     x0, #NODE_ACT_STATE_FREE
    mov     x1, x25
    mov     x2, #0
    bl      lantern_node_ids
    mov     x25, x22
    b       1b
9:  mov     x0, x25
    LEAVE NODE_FORK_LOCALS
END_FUNCTION lantern_node_cross

/*
 * The state id of the checkpoint state of (epoch x0, root at x1), or 0 when the root's
 * block has no post-state: a new checkpoint is a copy of that post-state, across the forks to
 * the epoch's, and a TARGET_STATE work. x21 epoch, x22 root, x25 the new id, x26 the root's slot.
 */
LOCAL_FUNCTION lantern_node_checkpoint_state
    ENTER 16
    mov     x21, x0
    mov     x22, x1
    bl      lantern_node_find_checkpoint
    cmn     x0, #1
    b.eq    1f
    ldr     x0, [x1, #NodeCheckpoint_state_id]
    LEAVE 16
1:  mov     x0, x22                         /* the root's block, imported */
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    9f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    9f
    ldr     x9, [x1, #NodeBlock_state_id]   /* no post-state: above F's slot, rebuilt first; an ancestor of F keeps none */
    cbnz    x9, 2f
    mov     x26, x1
    bl      lantern_node_f_slot
    ldr     x9, [x26, #NodeBlock_slot]
    cmp     x9, x0
    b.ls    9f
    mov     x0, x26
    bl      lantern_node_rebuild
    cbz     x0, 9f
    mov     x1, x26
2:  ldr     x23, [x1, #NodeBlock_state_id]
    ldr     x26, [x1, #NodeBlock_slot]
    bl      lantern_node_new_id
    mov     x25, x0
    mov     x0, #NODE_ACT_STATE_COPY
    mov     x1, x23
    mov     x2, x25
    bl      lantern_node_ids
    mov     x0, x25                         /* across the forks to the epoch's first slot */
    mov     x1, x23
    mov     x2, x26
    mov     x3, #SLOTS_PER_EPOCH
    mul     x3, x21, x3
    bl      lantern_node_cross
    mov     x25, x0
    mov     x0, x19
    add     x1, sp, #L
    bl      lantern_node_new_checkpoint             /* the entry */
    ldr     x10, [sp, #L]
    ldr     x9, [x19, #Node_checkpoints]
    add     x9, x19, x9
    mov     x11, #NodeCheckpoint__mem
    madd    x9, x10, x11, x9
    str     x21, [x9, #NodeCheckpoint_epoch]
    add     x12, x9, #NodeCheckpoint_root
    COPY32  x12, x22
    str     x25, [x9, #NodeCheckpoint_state_id]
    mov     x0, #NODE_WORK_TARGET_STATE
    mov     x1, x25
    mov     x2, #0
    mov     x3, #0
    mov     x4, x10
    mov     x5, x21
    bl      lantern_node_work
    mov     x0, x25
    LEAVE 16
9:  mov     x0, #0
    LEAVE 16
END_FUNCTION lantern_node_checkpoint_state

/* A JUSTIFIED_STATE work for store.justified_checkpoint, unless one is queued. */
LOCAL_FUNCTION lantern_node_justified
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    and     x11, x9, #NODE_FLAG_JUSTIFIED_PENDING
    cmp     x11, #0
    csel    x10, x10, xzr, eq
    orr     x11, x9, #NODE_FLAG_JUSTIFIED_PENDING
    cmp     x10, #0
    csel    x11, x9, x11, eq
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_justified

/* Both callers have 32 dead local bytes here. Check the pending bit before
 * resolving the checkpoint, since resolution can enqueue work of its own. */
.macro NODE_JUSTIFIED
    ldr     x9, [x19, #Node_flags]
    tbnz    x9, #1, 992f
    ldr     x0, [x20, #Store_justified_checkpoint]      /* a Checkpoint: the epoch, then the root at 8 */
    add     x1, x20, #(Store_justified_checkpoint + 8)
    bl      lantern_node_checkpoint_state
    ldr     x9, [x19, #Node_flags]
    stp     x9, x0, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 16)
    bl      lantern_node_justified
    cbnz    x0, 992f
    ldr     x1, [sp, #(L + 24)]
    cbz     x1, 992f
    mov     x0, #NODE_WORK_JUSTIFIED_STATE
    mov     x2, #0
    mov     x3, #0
    mov     x4, #0
    mov     x5, #0
    bl      lantern_node_work
    ldr     x9, [sp, #(L + 16)]
    str     x9, [x19, #Node_flags]
992:
.endm

/*
 * The import of the block of index x0 when its parent has a post-state; a block whose parent
 * is invalid becomes invalid. With NODE_FLAG_ENGINE a block of bellatrix to fulu takes
 * NODE_BLOCK_PAYLOAD instead: its import waits for engine_newPayload. A gloas block has no
 * payload; when it builds on its parent's full payload (is_parent_node_full: its
 * parent_block_hash is the parent node's block_hash) and that payload is not verified, it stays
 * NODE_BLOCK_WAITING until the parent's envelope is imported. x21 index, x22 entry.
 */
LOCAL_FUNCTION lantern_node_try_import
    ENTER NODE_FORK_LOCALS
    mov     x21, x0
    PART    x22, x9, x19, Node_blocks
    mov     x9, #NodeBlock__mem
    madd    x22, x21, x9, x22
    add     x0, x22, #NodeBlock_parent_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    9f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_INVALID
    b.eq    8f
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    9f
    ldr     x9, [x1, #NodeBlock_state_id]   /* no post-state: above F's slot, rebuilt at the import; else an ancestor of F, no descendant of it */
    cbnz    x9, 2f
    ldr     x26, [x1, #NodeBlock_slot]
    bl      lantern_node_f_slot
    cmp     x26, x0
    b.ls    8f
2:  ldr     x0, [x22, #NodeBlock_slot]
    add     x1, x19, #Node_config
    NODE_FORK L
    cmp     x0, #FORK_GLOAS
    b.lo    3f
    add     x0, x22, #NodeBlock_parent_root /* gloas: a full parent's payload verified first */
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    1f
    add     x14, x1, #BlockNode_block_hash
    add     x15, x22, #NodeBlock_parent_block_hash
    NE32    x14, x15, 1f
    ldr     x9, [x1, #BlockNode_payload_verified]
    cbnz    x9, 1f
    LEAVE NODE_FORK_LOCALS
3:  ldr     x9, [x19, #Node_flags]
    tbz     x9, #4, 1f                      /* NODE_FLAG_ENGINE */
    cmp     x0, #FORK_BELLATRIX
    b.lo    1f
    mov     x9, #NODE_BLOCK_PAYLOAD
    str     x9, [x22, #NodeBlock_status]
    ldr     x9, [x22, #NodeBlock_slot]      /* its engine_newPayload from its slot: on_block delays a block of a later slot */
    str     x9, [x22, #NodeBlock_retry]
    LEAVE NODE_FORK_LOCALS
1:  ldr     x9, [x19, #Node_flags]          /* VALID, or NOT_VALIDATED with NODE_FLAG_OPTIMISTIC */
    tst     x9, #NODE_FLAG_OPTIMISTIC
    mov     x1, #PAYLOAD_STATUS_VALID
    mov     x9, #PAYLOAD_STATUS_NOT_VALIDATED
    csel    x1, x9, x1, ne
    mov     x0, x21
    bl      lantern_node_import_now
    LEAVE NODE_FORK_LOCALS
8:  mov     x9, #NODE_BLOCK_INVALID
    str     x9, [x22, #NodeBlock_status]
9:  LEAVE NODE_FORK_LOCALS
END_FUNCTION lantern_node_try_import

/*
 * The import of the block of index x0, whose parent is imported, with the payload status x1:
 * a copy of the parent's post-state, across the forks to the block's, and an IMPORT_BLOCK work.
 * x21 index, x22 entry, x23 the parent's state id, x26 the parent's slot.
 */
LOCAL_FUNCTION lantern_node_import_now
    ENTER (0 + NODE_CURRENT_SLOT_BYTES)
    mov     x21, x0
    PART    x22, x9, x19, Node_blocks
    mov     x9, #NodeBlock__mem
    madd    x22, x21, x9, x22
    str     x1, [x22, #NodeBlock_payload_status]
    mov     x0, x20                         /* a slot after the store's: it waits for a tick of its slot (lantern_node_early) */
    NODE_CURRENT_SLOT (L + 0)
    ldr     x9, [x22, #NodeBlock_slot]
    cmp     x0, x9
    b.hs    1f
    mov     x9, #NODE_BLOCK_WAITING
    str     x9, [x22, #NodeBlock_status]
    LEAVE (0 + NODE_CURRENT_SLOT_BYTES)
1:  add     x0, x22, #NodeBlock_parent_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    9f
    ldr     x9, [x1, #NodeBlock_state_id]   /* no post-state above F's slot: rebuilt first, while x23 is the scratch */
    cbnz    x9, 2f
    mov     x26, x1
    bl      lantern_node_f_slot
    ldr     x9, [x26, #NodeBlock_slot]
    cmp     x9, x0
    b.ls    8f
    mov     x0, x26
    bl      lantern_node_rebuild
    cbz     x0, 8f
    mov     x1, x26
2:  ldr     x23, [x1, #NodeBlock_state_id]
    ldr     x26, [x1, #NodeBlock_slot]
    bl      lantern_node_new_id
    str     x0, [x22, #NodeBlock_state_id]
    mov     x2, x0
    mov     x0, #NODE_ACT_STATE_COPY
    mov     x1, x23
    bl      lantern_node_ids
    ldr     x0, [x22, #NodeBlock_state_id]  /* across the forks from the parent's slot to the block's */
    mov     x1, x23
    mov     x2, x26
    ldr     x3, [x22, #NodeBlock_slot]
    bl      lantern_node_cross
    str     x0, [x22, #NodeBlock_state_id]
    mov     x9, #NODE_BLOCK_IMPORTING
    str     x9, [x22, #NodeBlock_status]
    mov     x0, #NODE_WORK_IMPORT_BLOCK
    ldr     x1, [x22, #NodeBlock_state_id]
    mov     x2, #0
    ldr     x3, [x22, #NodeBlock_data_id]
    mov     x4, x21
    mov     x5, #0
    bl      lantern_node_work
9:  LEAVE (0 + NODE_CURRENT_SLOT_BYTES)
8:  mov     x9, #NODE_BLOCK_INVALID         /* its parent is an ancestor of the finalized block */
    str     x9, [x22, #NodeBlock_status]
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [x22, #NodeBlock_data_id]
    mov     x2, #0
    bl      lantern_node_ids
    str     xzr, [x22, #NodeBlock_data_id]
    LEAVE (0 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_import_now

/* Matched ENVELOPE. Return the waiting status and event availability
 * for an eligible first envelope, or two zeros to ignore it. */
LOCAL_FUNCTION lantern_node_envelope_event
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x12, [x0, #8]
    ldr     x11, [x0, #16]
    ldr     x10, [x0, #24]
    cmp     x11, #FORK_GLOAS
    mov     x11, #NODE_ENVELOPE_WAITING
    csel    x11, x11, xzr, hs
    cmp     x9, #NODE_BLOCK_INVALID
    csel    x11, xzr, x11, eq
    cmp     x12, #0
    csel    x11, x11, xzr, eq
    cmp     x11, #0
    csel    x10, xzr, x10, eq
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_envelope_event

/* A validated gossip envelope can join an imported block with an
 * empty envelope slot. Missing columns defer the new envelope. */
LOCAL_FUNCTION lantern_node_envelope_gossip
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x12, [x0, #8]
    ldr     x11, [x0, #16]
    ldr     x10, [x0, #24]
    cmp     x9, #NODE_BLOCK_IMPORTED
    mov     x9, #NODE_ENVELOPE_WAITING
    csel    x9, x9, xzr, eq
    cmp     x12, #0
    csel    x9, x9, xzr, eq
    cmp     x11, #0
    csel    x10, x9, x10, eq
    mov     x11, #NODE_ENVELOPE_BLOBS
    cmp     x9, #0
    csel    x11, xzr, x11, eq
    cmp     x10, #0
    csel    x10, xzr, x9, eq
    csel    x11, x11, x9, eq
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_envelope_gossip

/*
 * The envelope of the block of index x0, if NODE_ENVELOPE_WAITING and its block imported: with
 * NODE_FLAG_ENGINE NODE_ENVELOPE_PAYLOAD, its engine_newPayload from the block's slot; else its
 * import, VALID or NOT_VALIDATED with NODE_FLAG_OPTIMISTIC. x21 index, x22 entry.
 */
LOCAL_FUNCTION lantern_node_envelope_go
    ENTER 32
    mov     x21, x0
    PART    x22, x9, x19, Node_blocks
    cmp     x21, x9
    b.hs    9f
    mov     x9, #NodeBlock__mem
    madd    x22, x21, x9, x22
    ldr     x9, [x22, #NodeBlock_envelope_status]
    cmp     x9, #NODE_ENVELOPE_WAITING
    b.ne    9f
    ldr     x9, [x22, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    9f
    ldr     x9, [x22, #NodeBlock_state_id]
    cbz     x9, 9f
    ldr     x9, [x19, #Node_flags]
    tbz     x9, #4, 1f                      /* NODE_FLAG_ENGINE */
    mov     x9, #NODE_ENVELOPE_PAYLOAD
    str     x9, [x22, #NodeBlock_envelope_status]
    ldr     x9, [x22, #NodeBlock_slot]
    str     x9, [x22, #NodeBlock_retry]
    LEAVE 32
1:  ldr     x9, [x19, #Node_flags]
    tst     x9, #NODE_FLAG_OPTIMISTIC
    mov     x1, #PAYLOAD_STATUS_VALID
    mov     x9, #PAYLOAD_STATUS_NOT_VALIDATED
    csel    x1, x9, x1, ne
    mov     x0, x21
    str     x1, [sp, #L]
    str     x0, [sp, #(L + 8)]
    add     x0, sp, #L
    add     x1, x22, #NodeBlock_state_id
    add     x2, sp, #(L + 16)
    bl      lantern_node_envelope_import
    cbnz    x0, 971f
    mov     x0, #NODE_WORK_IMPORT_ENVELOPE
    ldr     x1, [sp, #(L + 16)]
    mov     x2, #0
    ldr     x3, [sp, #(L + 24)]
    ldr     x4, [sp, #(L + 8)]
    ldr     x5, [sp, #L]
    bl      lantern_node_work
971:
9:  LEAVE 32
END_FUNCTION lantern_node_envelope_go

/* Install the payload decision, mark the envelope importing and return
 * the state and envelope IDs for the caller's IMPORT_ENVELOPE work. */
LOCAL_FUNCTION lantern_node_envelope_import
    ldr     x9, [x0]
    ldr     x10, [x1]
    ldr     x11, [x1, #136]
    mov     x12, #NODE_ENVELOPE_IMPORTING
    str     x9, [x1, #40]
    str     x12, [x1, #144]
    str     x10, [x2]
    str     x11, [x2, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_envelope_import

/* Preserve the root across import calls. Reload the table and count on each suffix. */
.macro NODE_IMPORT_CHILDREN
    ldp     x9, x10, [x22]
    stp     x9, x10, [sp, #L]
    ldp     x9, x10, [x22, #16]
    stp     x9, x10, [sp, #(L + 16)]
    mov     x9, #NodeBlock__mem
    mov     x10, #NODE_BLOCK_WAITING
    stp     x9, x10, [sp, #(L + 40)]
    mov     x25, #0
775:
    ldp     x9, x10, [x19, #Node_blocks]
    subs    x10, x10, x25
    b.ls    776f
    str     x10, [sp, #(L + 32)]
    add     x0, x19, x9
    mov     x11, #NodeBlock__mem
    madd    x0, x25, x11, x0
    add     x0, x0, #NodeBlock_parent_root
    add     x1, sp, #L
    add     x2, sp, #(L + 56)
    bl      lantern_node_children
    cbnz    x0, 776f
    ldr     x0, [sp, #(L + 56)]
    cmn     x0, #1
    b.eq    776f
    add     x0, x0, x25
    add     x25, x0, #1
    bl      lantern_node_try_import
    b       775b
776:
.endm

/*
 * The IMPORT_ENVELOPE of the block of index x0 is done with the result x1: if
 * NODE_ENVELOPE_IMPORTING, valid makes it NODE_ENVELOPE_IMPORTED and tries the waiting children
 * of the block (lantern_node_try_import); else lantern_node_envelope_drop. x21 index, x22 entry.
 */
LOCAL_FUNCTION lantern_node_envelope_done
    ENTER 64
    mov     x21, x0
    PART    x22, x9, x19, Node_blocks
    cmp     x21, x9
    b.hs    9f
    mov     x9, #NodeBlock__mem
    madd    x22, x21, x9, x22
    ldr     x9, [x22, #NodeBlock_envelope_status]
    cmp     x9, #NODE_ENVELOPE_IMPORTING
    b.ne    9f
    cbnz    x1, 8f
    mov     x9, #NODE_ENVELOPE_IMPORTED
    str     x9, [x22, #NodeBlock_envelope_status]
    mov     x0, #API_TOPIC_EXECUTION_PAYLOAD
    str     x0, [sp, #L]
    bl      lantern_node_api_subscribed
    cbz     x0, 973f
    add     x0, sp, #L
    add     x1, x22, #NodeBlock_payload_status
    add     x2, sp, #(L + 8)
    bl      lantern_node_envelope_import_event
    cbnz    x0, 973f
    mov     x0, #NODE_WORK_API_EVENT
    mov     x1, #0
    mov     x2, #0
    ldr     x3, [sp, #(L + 8)]
    mov     x4, #0
    ldr     x5, [sp, #(L + 16)]
    bl      lantern_node_work
973:
    mov     x0, #API_TOPIC_EXECUTION_PAYLOAD_AVAILABLE
    str     x0, [sp, #L]
    bl      lantern_node_api_subscribed
    cbz     x0, 973f
    add     x0, sp, #L
    add     x1, x22, #NodeBlock_payload_status
    add     x2, sp, #(L + 8)
    bl      lantern_node_envelope_import_event
    cbnz    x0, 973f
    mov     x0, #NODE_WORK_API_EVENT
    mov     x1, #0
    mov     x2, #0
    ldr     x3, [sp, #(L + 8)]
    mov     x4, #0
    ldr     x5, [sp, #(L + 16)]
    bl      lantern_node_work
973:
    NODE_IMPORT_CHILDREN
    LEAVE 64
8:  mov     x0, x22
    add     x0, x0, #NodeBlock_envelope_id
    add     x1, sp, #L
    bl      lantern_node_envelope_drop
    cbnz    x0, 974f
    ldr     x1, [sp, #L]
    cbz     x1, 974f
    mov     x0, #NODE_ACT_BYTES_FREE
    mov     x2, #0
    bl      lantern_node_ids
974:
9:  LEAVE 64
END_FUNCTION lantern_node_envelope_done

/* Encode data and arg for an imported envelope event. The caller checks
 * the topic subscription and consumes the pair only on success. */
LOCAL_FUNCTION lantern_node_envelope_import_event
    ldr     x9, [x0]
    ldr     x10, [x1]
    ldr     x11, [x1, #96]
    mov     x12, #512
    orr     x12, x9, x12
    cmp     x10, #PAYLOAD_STATUS_NOT_VALIDATED
    csel    x9, x12, x9, eq
    str     x11, [x2]
    str     x9, [x2, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_envelope_import_event

/* Reject an existing envelope. Return its detached byte ID for the caller to free. */
LOCAL_FUNCTION lantern_node_envelope_drop
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    mov     x11, #NODE_ENVELOPE_INVALID
    cmp     x10, #0
    csel    x12, xzr, x9, eq
    csel    x9, x9, xzr, eq
    csel    x11, xzr, x11, eq
    str     x12, [x1]
    str     x9, [x0]
    str     x11, [x0, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_envelope_drop

/* Select a PTC work kind and post-state from the message length and the
 * block metadata. A zero kind means the caller must drop the message. */
LOCAL_FUNCTION lantern_node_ptc_event
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    ldr     x11, [x0, #16]
    cmp     x9, #146
    csel    x10, x10, xzr, eq
    cmp     x11, #NODE_BLOCK_IMPORTED
    csel    x10, x10, xzr, eq
    mov     x11, #NODE_WORK_PTC_MESSAGE
    cmp     x10, #0
    csel    x11, xzr, x11, eq
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_ptc_event

/* x0 = the index of the store's node whose root is at x0, or 2^64 - 1; x1 = its entry. Uses x9-x15. */
LOCAL_FUNCTION lantern_node_store_find
    UNWIND_END_PROLOGUE
    PART    x9, x10, x20, Store_blocks
    mov     x11, #0
1:  cmp     x11, x10
    b.hs    3f
    ldp     x12, x13, [x9]
    ldp     x14, x15, [x0]
    cmp     x12, x14
    ccmp    x13, x15, #0, eq
    b.ne    2f
    ldp     x12, x13, [x9, #16]
    ldp     x14, x15, [x0, #16]
    cmp     x12, x14
    ccmp    x13, x15, #0, eq
    b.eq    4f
2:  add     x9, x9, #BlockNode__mem
    add     x11, x11, #1
    b       1b
3:  mov     x0, #-1
    ret
4:  mov     x0, x11
    mov     x1, x9
    ret
END_FUNCTION lantern_node_store_find

/*
 * With NODE_FLAG_ENGINE, the next engine call when none is in flight and the store's slot is
 * at least engine_wait: a NEW_PAYLOAD work for the first block in NODE_BLOCK_PAYLOAD whose retry
 * is at most the slot, else, with the slot at least fcu_wait, a preparation or with NODE_FLAG_FCU
 * from bellatrix on a FORKCHOICE work. x21 an entry, x22 the count, x25 the slot, x26 the index.
 */
LOCAL_FUNCTION lantern_node_engine_next
    ENTER (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
    ldr     x9, [x19, #Node_flags]
    tbz     x9, #4, 9f
    ldr     x9, [x19, #Node_engine_method]
    cbnz    x9, 9f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 0)
    mov     x25, x0
    ldr     x9, [x19, #Node_engine_wait]
    cmp     x25, x9
    b.lo    9f
    bl      lantern_node_produce_engine             /* a produceBlockV3 waiting for its payload goes first */
    cbnz    x0, 9f
    PART    x21, x22, x19, Node_blocks
    mov     x26, #0
1:  cmp     x26, x22
    b.hs    3f
    ldr     x9, [x21, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_PAYLOAD
    b.eq    11f
    ldr     x9, [x21, #NodeBlock_envelope_status]   /* gloas: an envelope's payload */
    cmp     x9, #NODE_ENVELOPE_PAYLOAD
    b.ne    2f
    ldr     x9, [x21, #NodeBlock_retry]
    cmp     x9, x25
    b.hi    2f
    mov     x9, #NODE_ENVELOPE_EXECUTING
    str     x9, [x21, #NodeBlock_envelope_status]
    ldr     x1, [x21, #NodeBlock_state_id]  /* a: the block's post-state, for its bid */
    ldr     x3, [x21, #NodeBlock_envelope_id]
    b       12f
11: ldr     x9, [x21, #NodeBlock_retry]
    cmp     x9, x25
    b.hi    2f
    mov     x9, #NODE_BLOCK_EXECUTING
    str     x9, [x21, #NodeBlock_status]
    mov     x1, #0
    ldr     x3, [x21, #NodeBlock_data_id]
12: mov     x9, #ENGINE_METHOD_NEW_PAYLOAD
    str     x9, [x19, #Node_engine_method]
    str     x26, [x19, #Node_engine_target]
    ldr     x5, [x19, #Node_engine_id]
    add     x9, x5, #1
    str     x9, [x19, #Node_engine_id]
    mov     x0, #NODE_WORK_NEW_PAYLOAD
    mov     x2, #0
    mov     x4, x26
    bl      lantern_node_work
    LEAVE (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
2:  add     x21, x21, #NodeBlock__mem
    add     x26, x26, #1
    b       1b
3:  LDQ     x9, x19, Node_fcu_wait      /* after a failed forkchoiceUpdated, the next waits for fcu_wait */
    cmp     x25, x9
    b.lo    50f
    bl      lantern_node_prepare                    /* a payload's preparation, when it is due */
    cbnz    x0, 9f
    ldr     x9, [x19, #Node_flags]
    tbz     x9, #5, 50f                     /* NODE_FLAG_FCU */
    mov     x0, x25
    add     x1, x19, #Node_config
    NODE_FORK (L + (0 + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_BELLATRIX
    b.lo    50f
    ldr     x9, [x19, #Node_flags]
    bic     x9, x9, #NODE_FLAG_FCU
    str     x9, [x19, #Node_flags]
    mov     x9, #ENGINE_METHOD_FORKCHOICE_UPDATED
    str     x9, [x19, #Node_engine_method]
    str     xzr, [x19, #Node_engine_target]
    ldr     x5, [x19, #Node_engine_id]
    add     x9, x5, #1
    str     x9, [x19, #Node_engine_id]
    mov     x0, #NODE_WORK_FORKCHOICE
    mov     x1, #0
    mov     x2, #0
    mov     x3, #0
    mov     x4, #0
    bl      lantern_node_work
    LEAVE (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
50: bl      lantern_node_eth1_next                  /* then the eth1 follower's call */
9:  LEAVE (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_engine_next

/*
 * With the store's slot x25, the preparation of a payload for slot x25 + 1 when it is due
 * (node.md, Payload preparation): a copy of the head's post-state at that slot, a PREPARE_PAYLOAD
 * work of it with the next engine id, and the copy's STATE_FREE. x0 = 1 when it went, else 0.
 * x21 the head's entry, x22 the copy, x26 the slot, x27 the copy's slot, x28 a fork.
 */
LOCAL_FUNCTION lantern_node_prepare
    ENTER (NODE_FORK_LOCALS + 32)
    add     x26, x25, #1
    mov     x0, x26
    add     x1, x19, #Node_config
    NODE_FORK (L + 32)
    mov     x28, x0
    cmp     x0, #FORK_BELLATRIX
    b.lo    8f
    mov     x9, #SLOTS_PER_EPOCH            /* a proposers entry past the store's epoch */
    udiv    x10, x25, x9
    PART    x11, x12, x19, Node_proposers
1:  cbz     x12, 8f
    ldr     x13, [x11, #NodeProposer_until_epoch]
    cmp     x13, x10
    b.hi    2f
    add     x11, x11, #NodeProposer__mem
    sub     x12, x12, #1
    b       1b
2:  add     x0, x19, #Node_head_root        /* the head's block, with its post-state */
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    8f
    mov     x21, x1
    ldr     x9, [x21, #NodeBlock_state_id]
    cbz     x9, 8f
    ldr     x9, [x21, #NodeBlock_slot]      /* a head of the slot, or the slot's attestation due time */
    cmp     x9, x25
    b.eq    3f
    mov     x0, x25                         /* a slot of gloas: ATTESTATION_DUE_BPS_GLOAS (gloas fork-choice.md) */
    add     x1, x19, #Node_config
    NODE_FORK (L + 32)
    LDQ     x11, x19, Node_config + CONFIG_ATTESTATION_DUE_BPS
    cmp     x0, #FORK_GLOAS
    b.lo    31f
    LDQ     x11, x19, Node_config + CONFIG_ATTESTATION_DUE_BPS_GLOAS
31: LDQ     x9, x19, Node_config + CONFIG_SLOT_DURATION_MS
    mul     x10, x25, x9
    mul     x11, x9, x11
    mov     x12, #(BASIS_POINTS / 2)        /* get_attestation_due_ms(), rounded to the nearest ms */
    add     x11, x11, x12
    mov     x12, #BASIS_POINTS
    udiv    x11, x11, x12
    add     x10, x10, x11
    ldr     x12, [x20, #Store_genesis_time_ms]
    add     x10, x10, x12
    ldr     x9, [x19, #Node_time_ms]
    cmp     x9, x10
    b.lo    8f
3:  LDQ     x9, x19, Node_payload_slot      /* not this slot on this head yet */
    cmp     x9, x26
    b.ne    4f
    ADDQ    x9, x19, Node_payload_root
    add     x10, x19, #Node_head_root
    ldp     x11, x12, [x9]
    ldp     x13, x14, [x10]
    cmp     x11, x13
    ccmp    x12, x14, #0, eq
    b.ne    4f
    ldp     x11, x12, [x9, #16]
    ldp     x13, x14, [x10, #16]
    cmp     x11, x13
    ccmp    x12, x14, #0, eq
    b.ne    4f
    cmp     x28, #FORK_GLOAS                /* gloas: a ready payload whose payload_full build_on_full no longer gives */
    b.lo    8f
    LDQ     x9, x19, Node_payload_status
    cmp     x9, #NODE_PAYLOAD_READY
    b.ne    8f
    add     x0, x19, #Node_head_root
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    8f
    LDQ     x9, x19, Node_head_status
    stp     x0, x9, [sp, #L]
    str     x26, [sp, #(L + 16)]
    mov     x0, x20
    add     x1, sp, #L
    add     x2, sp, #(L + 16)
    CALL_GLOBAL lantern_gloas_node_build_on_full
    LDQ     x9, x19, Node_payload_full
    cmp     x0, x9
    b.eq    8f
4:  mov     x0, x26
    mov     x1, #0
    bl      lantern_node_prepare_go
    LEAVE (NODE_FORK_LOCALS + 32)
8:  mov     x0, #0
    LEAVE (NODE_FORK_LOCALS + 32)
END_FUNCTION lantern_node_prepare

/*
 * With no engine call in flight, the call of the first produceBlockV3 entry in
 * NODE_PRODUCE_PAYLOAD (node.md, Block production): a GET_PAYLOAD of payload_id when the payload
 * of its slot on the head is NODE_PAYLOAD_READY; else a forced preparation of its slot, once (a
 * second that ends with no payloadId: 500). x0 = 1 when a call went. x21 an entry, x22 its index,
 * x26 the count.
 */
LOCAL_FUNCTION lantern_node_produce_engine
    ENTER 16
    PART    x21, x26, x19, Node_api
    mov     x22, #0
1:  cmp     x22, x26
    b.hs    8f
    ldr     x9, [x21, #NodeApi_connection]
    cbz     x9, 2f
    ldr     x9, [x21, #NodeApi_op]
    cmp     x9, #API_OP_PRODUCE_BLOCK_V3
    b.ne    2f
    ldr     x9, [x21, #NodeApi_member]
    cmp     x9, #NODE_PRODUCE_PAYLOAD
    b.eq    3f
2:  add     x21, x21, #NodeApi__mem
    add     x22, x22, #1
    b       1b
3:  LDQ     x9, x19, Node_payload_slot      /* the payload of its slot on the head */
    ldr     x10, [x21, #NodeApi_slot]
    cmp     x9, x10
    b.ne    6f
    ADDQ    x9, x19, Node_payload_root
    add     x10, x19, #Node_head_root
    ldp     x11, x12, [x9]
    ldp     x13, x14, [x10]
    cmp     x11, x13
    ccmp    x12, x14, #0, eq
    b.ne    6f
    ldp     x11, x12, [x9, #16]
    ldp     x13, x14, [x10, #16]
    cmp     x11, x13
    ccmp    x12, x14, #0, eq
    b.ne    6f
    LDQ     x9, x19, Node_payload_status
    cmp     x9, #NODE_PAYLOAD_READY
    b.ne    5f
    ldr     x9, [x21, #NodeApi_flags]       /* produceBlockV4 before its own preparation: payload_full as build_on_full gives it */
    tbz     x9, #21, 4f                     /* API_STREAM_PRODUCE_V4 */
    tbnz    x9, #17, 4f                     /* API_STREAM_PRODUCE_FORCED */
    add     x0, x19, #Node_head_root
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    4f
    LDQ     x9, x19, Node_head_status
    stp     x0, x9, [sp, #L]
    mov     x0, x20
    add     x1, sp, #L
    add     x2, x21, #NodeApi_slot
    CALL_GLOBAL lantern_gloas_node_build_on_full
    LDQ     x9, x19, Node_payload_full
    cmp     x0, x9
    b.eq    4f
    b       6f
5:  ldr     x9, [x21, #NodeApi_flags]       /* no payloadId: a preparation of its own, else 500 */
    tbz     x9, #17, 6f                     /* API_STREAM_PRODUCE_FORCED */
    mov     x0, x21
    mov     x1, #500
    bl      lantern_node_produce_fail
    mov     x0, #0
    LEAVE 16
4:  ldr     x9, [x21, #NodeApi_flags]       /* busy with its getPayload */
    orr     x9, x9, #API_STREAM_BUSY
    str     x9, [x21, #NodeApi_flags]
    mov     x9, #ENGINE_METHOD_GET_PAYLOAD
    str     x9, [x19, #Node_engine_method]
    str     x22, [x19, #Node_engine_target]
    ldr     x5, [x19, #Node_engine_id]
    add     x9, x5, #1
    str     x9, [x19, #Node_engine_id]
    mov     x0, #NODE_WORK_GET_PAYLOAD
    mov     x1, #0
    mov     x2, #0
    mov     x3, #0
    mov     x4, x22
    bl      lantern_node_work
    mov     x0, #1
    LEAVE 16
6:  ldr     x9, [x21, #NodeApi_flags]
    orr     x9, x9, #API_STREAM_PRODUCE_FORCED
    str     x9, [x21, #NodeApi_flags]
    ldr     x0, [x21, #NodeApi_slot]
    mov     x1, #1
    bl      lantern_node_prepare_go
    cbnz    x0, 7f
    mov     x0, x21
    mov     x1, #500
    bl      lantern_node_produce_fail
    mov     x0, #0
    LEAVE 16
7:  mov     x0, #1
    LEAVE 16
8:  mov     x0, #0
    LEAVE 16
END_FUNCTION lantern_node_produce_engine

/*
 * The preparation of a payload for slot x0 on the head (node.md, Payload preparation), forced
 * with x1 = 1 (a fee recipient of zero bytes when the proposer has none): a copy of the head's
 * post-state at that slot, a PREPARE_PAYLOAD work of it with the next engine id and x1 as its
 * target (+ 2 with a payload_attributes entry; gloas: + 4 with the head's payload status FULL, its
 * envelope the work's data), and the copy's STATE_FREE; it is the call in flight. x0 = 1 when it went, 0 with no head
 * post-state. x21 the head's entry, x22 the copy, x25 forced, x26 the slot, x27 the copy's slot,
 * x28 a fork.
 */
LOCAL_FUNCTION lantern_node_prepare_go
    ENTER NODE_FORK_LOCALS
    mov     x26, x0
    mov     x25, x1
    add     x0, x19, #Node_head_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    8f
    mov     x21, x1
    ldr     x9, [x21, #NodeBlock_state_id]
    cbz     x9, 8f
    STQ     x26, x19, Node_payload_slot
    ADDQ    x0, x19, Node_payload_root
    add     x1, x19, #Node_head_root
    bl      lantern_copy_root
    mov     x9, #NODE_PAYLOAD_PREPARING
    STQ     x9, x19, Node_payload_status
    mov     x9, #ENGINE_METHOD_FORKCHOICE_UPDATED
    str     x9, [x19, #Node_engine_method]
    mov     x9, #1
    str     x9, [x19, #Node_engine_target]
    bl      lantern_node_new_id                     /* the copy, across the fork boundaries to the slot */
    mov     x22, x0
    mov     x2, x0
    mov     x0, #NODE_ACT_STATE_COPY
    ldr     x1, [x21, #NodeBlock_state_id]
    bl      lantern_node_ids
    mov     x0, x22
    ldr     x1, [x21, #NodeBlock_state_id]
    ldr     x2, [x21, #NodeBlock_slot]
    mov     x3, x26
    bl      lantern_node_cross
    mov     x22, x0
    ldr     x27, [x21, #NodeBlock_slot]     /* its slot: the first of the slot's fork, when it crossed one */
    mov     x0, x27
    add     x1, x19, #Node_config
    NODE_FORK L
    mov     x28, x0
    mov     x0, x26
    add     x1, x19, #Node_config
    NODE_FORK L
    cmp     x0, x28
    b.ls    5f
    add     x9, x19, #Node_config
    add     x9, x9, x0, lsl #4
    ldr     x9, [x9]
    mov     x10, #SLOTS_PER_EPOCH
    mul     x9, x9, x10
    cmp     x9, x27
    csel    x27, x9, x27, hi
5:  cmp     x26, x27
    b.ls    6f
    mov     x0, #NODE_WORK_SLOTS
    mov     x1, x22
    mov     x2, #0
    mov     x3, #0
    mov     x4, #0
    mov     x5, x26
    bl      lantern_node_work
6:  mov     x0, #API_TOPIC_PAYLOAD_ATTRIBUTES  /* target: 1 forced, + 2 with an entry of payload_attributes */
    bl      lantern_node_api_subscribed
    orr     x25, x25, x0, lsl #1
    mov     x3, #0                          /* gloas: + 4 with the head's payload status FULL, its envelope the data */
    LDQ     x9, x19, Node_head_status
    cmp     x9, #PAYLOAD_STATUS_FULL
    b.ne    7f
    orr     x25, x25, #4
    ldr     x3, [x21, #NodeBlock_envelope_id]
7:  ldr     x5, [x19, #Node_engine_id]      /* the work, of the call's id */
    add     x9, x5, #1
    str     x9, [x19, #Node_engine_id]
    mov     x0, #NODE_WORK_PREPARE_PAYLOAD
    mov     x1, x22
    mov     x2, #0
    mov     x4, x25
    bl      lantern_node_work
    mov     x0, #NODE_ACT_STATE_FREE
    mov     x1, x22
    mov     x2, #0
    bl      lantern_node_ids
    mov     x0, #1
    LEAVE NODE_FORK_LOCALS
8:  mov     x0, #0
    LEAVE NODE_FORK_LOCALS
END_FUNCTION lantern_node_prepare_go

/* In node_run the current-slot workspace is dead at these calls. Save the
 * BlockNode and full flag there, then replace the pointer with the fork
 * of this block's own slot. NODE_FORK preserves the output on ARM and RV.
 */
.macro NODE_EL_HASH
    stp     x0, x1, [sp, #(L + 224)]
    ldr     x0, [x0, #BlockNode_slot]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    ldr     x9, [sp, #(L + 224)]
    str     x0, [sp, #(L + 224)]
    mov     x0, x9
    add     x1, sp, #(L + 224)
    bl      lantern_node_el_hash
.endm

/* (BlockNode prefix, {fork, full}, hash) -> status. */
LOCAL_FUNCTION lantern_node_el_hash
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    ldr     x10, [x1, #8]
    sub     x9, x9, #FORK_GLOAS
    orr     x9, x9, x10
    add     x11, x0, #BlockNode_block_hash
    cbnz    x9, 1f
    add     x11, x0, #BlockNode_parent_block_hash
1:
    ldr     x9, [x11, #0]
    str     x9, [x2, #0]
    ldr     x9, [x11, #8]
    str     x9, [x2, #8]
    ldr     x9, [x11, #16]
    str     x9, [x2, #16]
    ldr     x9, [x11, #24]
    str     x9, [x2, #24]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_el_hash

/* Search the slot column for the first waiting block at or before the current slot. */
LOCAL_FUNCTION lantern_node_early
    UNWIND_END_PROLOGUE
    mov     x9, #0
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    cmp     x11, x10
    cset    x10, lo
    ldr     x11, [x0, #(NodeBlock_status - NodeBlock_slot)]
    mov     x12, #NODE_BLOCK_WAITING
    eor     x11, x11, x12
    orr     x10, x10, x11
    cmp     x10, xzr
    b.eq    3f
    ldr     x10, [x1, #16]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_early

/* Find the first row in a suffix with matching parent root and status. */
LOCAL_FUNCTION lantern_node_children
    UNWIND_END_PROLOGUE
    mov     x9, #0
1:  ldr     x10, [x1, #32]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    eor     x10, x10, x11
    ldr     x11, [x0, #8]
    ldr     x12, [x1, #8]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #16]
    ldr     x12, [x1, #16]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #24]
    ldr     x12, [x1, #24]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #56]
    ldr     x12, [x1, #48]
    eor     x11, x11, x12
    orr     x10, x10, x11
    cmp     x10, xzr
    b.eq    3f
    ldr     x10, [x1, #40]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_children

/* Reserve the first free block or append one. Clear it and publish its index through out. */
LOCAL_FUNCTION lantern_node_new_block
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #Node_blocks]
    add     x9, x0, x9
    ldr     x10, [x0, #(Node_blocks + 8)]
    mov     x11, #0
1:  cmp     x11, x10
    b.eq    2f
    ldr     x12, [x9, #NodeBlock_status]
    sub     x12, x12, #NODE_BLOCK_FREE
    cbz     x12, 3f
    add     x9, x9, #NodeBlock__mem
    add     x11, x11, #1
    b       1b
2:  add     x10, x10, #1
    str     x10, [x0, #(Node_blocks + 8)]
3:  .irp    off,0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240
    str     xzr, [x9, #\off]
    .endr
    str     x11, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_new_block

/* x0 = the index, x1 = the zeroed entry, of a NODE_BLOB_FREE sidecar or a new one at the end. Uses x9, x10. */
LOCAL_FUNCTION lantern_node_new_blob
    UNWIND_END_PROLOGUE
    PART    x1, x9, x19, Node_blobs
    mov     x0, #0
1:  cmp     x0, x9
    b.hs    2f
    ldr     x10, [x1, #NodeBlob_status]
    cmp     x10, #NODE_BLOB_FREE
    b.eq    3f
    add     x1, x1, #NodeBlob__mem
    add     x0, x0, #1
    b       1b
2:  add     x9, x9, #1
    str     x9, [x19, #(Node_blobs + 8)]
3:  stp     xzr, xzr, [x1]
    stp     xzr, xzr, [x1, #16]
    stp     xzr, xzr, [x1, #32]
    stp     xzr, xzr, [x1, #48]
    ret
END_FUNCTION lantern_node_new_blob

/* Reserve and clear the first free or next checkpoint. Write its index through argument 2. */
LOCAL_FUNCTION lantern_node_new_checkpoint
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #Node_checkpoints]
    add     x9, x0, x9
    ldr     x10, [x0, #(Node_checkpoints + 8)]
    mov     x11, #0
1:  cmp     x11, x10
    b.eq    2f
    ldr     x12, [x9, #NodeCheckpoint_epoch]
    add     x12, x12, #1
    cbz     x12, 3f
    add     x9, x9, #NodeCheckpoint__mem
    add     x11, x11, #1
    b       1b
2:  add     x10, x10, #1
    str     x10, [x0, #(Node_checkpoints + 8)]
3:  str     xzr, [x9]
    str     xzr, [x9, #8]
    str     xzr, [x9, #16]
    str     xzr, [x9, #24]
    str     xzr, [x9, #32]
    str     xzr, [x9, #40]
    str     x11, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_new_checkpoint

/* NodeStream table, count and stride view, BufferId word, out flag.
 * Only SERVE and SERVING own a list of pending IDs. Skip its consumed prefix.
 * Count starts eight bytes into Node_streams, stride is Node_stream_bytes. */
LOCAL_FUNCTION lantern_node_serving
    UNWIND_END_PROLOGUE
    mov     x9, #0
    ldr     x10, [x2]
    cbz     x10, 9f
1:  ldr     x11, [x1]
    cmp     x9, x11
    b.hs    9f
    ldr     x11, [x0, #NodeStream_state]
    sub     x11, x11, #NODE_STREAM_SERVE
    cmp     x11, #2
    b.hs    4f
    ldr     x12, [x0, #NodeStream_next]
    ldr     x13, [x0, #(NodeStream_list + 16)]
    lsr     x13, x13, #3
    add     x14, x0, #NodeStream_request
3:  cmp     x12, x13
    b.hs    4f
    ldr     x11, [x14, x12, lsl #3]
    cmp     x11, x10
    b.eq    8f
    add     x12, x12, #1
    b       3b
4:  ldr     x11, [x1, #(Node_stream_bytes - Node_streams - 8)]
    add     x0, x0, x11
    add     x9, x9, #1
    b       1b
8:  mov     x9, #1
    b       10f
9:  mov     x9, #0
10: str     x9, [x3]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_serving

/* (table, layout, entry, out) -> status. Test the data ID before the envelope ID.
 * Both searches complete with LANTERN_OK and initialize the entire output word. */
LOCAL_FUNCTION lantern_node_entry_serving
    FRAME 32
    str     x0, [sp, #16]
    str     x1, [sp, #24]
    str     x2, [sp, #32]
    str     x3, [sp, #40]
    add     x2, x2, #NodeBlock_data_id
    bl      lantern_node_serving
    ldr     x3, [sp, #40]
    ldr     x9, [x3]
    cbnz    x9, 9f
    ldr     x0, [sp, #16]
    ldr     x1, [sp, #24]
    ldr     x2, [sp, #32]
    add     x2, x2, #NodeBlock_envelope_id
    bl      lantern_node_serving
9:  UNFRAME 32
END_FUNCTION lantern_node_entry_serving

/*
 * At a new finalized epoch of the store, lantern_store_prune; then the node keeps the
 * finalized block, the blocks of the store, and the bytes and sidecars of the finalized block's
 * ancestors. Their states go, and so do the other branches, the invalid and waiting blocks at or
 * below the finalized slot, and the checkpoints below the finalized epoch. Bytes a stream sends
 * stay until a later prune. x21 the finalized block, x22 its slot, x25 i, x26 an entry.
 */
LOCAL_FUNCTION lantern_node_prune
    ENTER 16
    ldr     x9, [x20, #Store_finalized_checkpoint]
    ldr     x10, [x19, #Node_pruned_epoch]
    cmp     x9, x10
    b.ls    99f
    mov     x0, x20
    mov     x1, x23
    bl      lantern_store_prune
    mov     x9, #1                          /* the store changed: the head is due */
    STQ     x9, x19, Node_head_due
    cbnz    x0, 99f
    ldr     x9, [x20, #Store_finalized_checkpoint]
    str     x9, [x19, #Node_pruned_epoch]
    add     x0, x20, #(Store_finalized_checkpoint + 8)
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    99f
    mov     x21, x1
    ldr     x22, [x21, #NodeBlock_slot]
    ldr     x9, [x21, #NodeBlock_status]    /* F with no post-state: it again first, while its ancestors keep theirs */
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    5f
    ldr     x9, [x21, #NodeBlock_state_id]
    cbnz    x9, 5f
    mov     x0, x21
    bl      lantern_node_rebuild
5:  add     x0, x21, #NodeBlock_parent_root /* its ancestors: their states go */
1:  bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    2f
    mov     x26, x1
    ldr     x9, [x26, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    2f
    ldr     x1, [x26, #NodeBlock_state_id]     /* each, through those with none */
    cbz     x1, 4f
    mov     x0, #NODE_ACT_STATE_FREE
    mov     x2, #0
    bl      lantern_node_ids
    str     xzr, [x26, #NodeBlock_state_id]
4:  add     x0, x26, #NodeBlock_parent_root
    b       1b
2:  mov     x0, x21                         /* with NODE_FLAG_DB, the archive */
    bl      lantern_node_archive
    mov     x25, #0                         /* each other block */
3:  ldr     x9, [x19, #(Node_blocks + 8)]
    cmp     x25, x9
    b.hs    20f
    PART    x26, x9, x19, Node_blocks
    mov     x9, #NodeBlock__mem
    madd    x26, x25, x9, x26
    cmp     x26, x21
    b.eq    19f
    ldr     x9, [x26, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    10f
    ldr     x9, [x26, #NodeBlock_state_id]
    cbnz    x9, 12f
    ldr     x9, [x26, #NodeBlock_slot]      /* none above the finalized slot: a descendant, or another branch */
    cmp     x9, x22
    b.hi    12f
    ldr     x9, [x19, #Node_flags]          /* an ancestor: its bytes stay, but those in the Db go */
    tst     x9, #NODE_FLAG_DB
    b.eq    19f
    ldr     x9, [x26, #NodeBlock_slot]
    ldr     x10, [x19, #Node_db_next_slot]
    cmp     x9, x10
    b.hs    19f
    mov     x0, x26
    mov     x2, x0
    ldr     x0, [x19, #Node_streams]
    add     x0, x19, x0
    add     x1, x19, #(Node_streams + 8)
    add     x3, sp, #L
    bl      lantern_node_entry_serving
    ldr     x0, [sp, #L]
    cbnz    x0, 19f
    b       15f
12: mov     x0, x26
    bl      lantern_node_store_find                 /* a descendant: in the store */
    cmn     x0, #1
    b.ne    19f
    mov     x0, x26                         /* another branch: its state and bytes go */
    mov     x2, x0
    ldr     x0, [x19, #Node_streams]
    add     x0, x19, x0
    add     x1, x19, #(Node_streams + 8)
    add     x3, sp, #L
    bl      lantern_node_entry_serving
    ldr     x0, [sp, #L]
    cbnz    x0, 19f
    ldr     x1, [x26, #NodeBlock_state_id]
    cbz     x1, 15f
    mov     x0, #NODE_ACT_STATE_FREE
    mov     x2, #0
    bl      lantern_node_ids
    b       15f
10: cmp     x9, #NODE_BLOCK_INVALID         /* invalid or waiting, at or below the finalized slot */
    b.eq    11f
    cmp     x9, #NODE_BLOCK_WAITING
    b.eq    11f
    cmp     x9, #NODE_BLOCK_BLOBS
    b.eq    11f
    cmp     x9, #NODE_BLOCK_PAYLOAD
    b.ne    19f
11: ldr     x9, [x26, #NodeBlock_slot]
    cmp     x9, x22
    b.hi    19f
    mov     x0, x26
    mov     x2, x0
    ldr     x0, [x19, #Node_streams]
    add     x0, x19, x0
    add     x1, x19, #(Node_streams + 8)
    add     x3, sp, #L
    bl      lantern_node_entry_serving
    ldr     x0, [sp, #L]
    cbnz    x0, 19f
15: ldr     x1, [x26, #NodeBlock_data_id]   /* the bytes go, and the entry is free */
    cbz     x1, 16f
    mov     x0, #NODE_ACT_BYTES_FREE
    mov     x2, #0
    bl      lantern_node_ids
16: mov     x9, #-1
    stp     x9, x9, [x26]
    stp     x9, x9, [x26, #16]
    stp     x9, x9, [x26, #32]
    stp     x9, x9, [x26, #48]
    str     x9, [x26, #NodeBlock_slot]
    stp     xzr, xzr, [x26, #NodeBlock_data_id]
    mov     x9, #NODE_BLOCK_FREE
    str     x9, [x26, #NodeBlock_status]
    mov     x0, x26
    add     x0, x0, #NodeBlock_envelope_id
    add     x1, sp, #L
    bl      lantern_node_free_envelope
    cbnz    x0, 984f
    ldr     x1, [sp, #L]
    cbz     x1, 984f
    mov     x0, #NODE_ACT_BYTES_FREE
    mov     x2, #0
    bl      lantern_node_ids
984:
19: add     x25, x25, #1
    b       3b
20: mov     x25, #0                         /* each sidecar at or below the finalized slot and of no kept block */
21: ldr     x9, [x19, #(Node_blobs + 8)]
    cmp     x25, x9
    b.hs    30f
    PART    x26, x9, x19, Node_blobs
    mov     x9, #NodeBlob__mem
    madd    x26, x25, x9, x26
    ldr     x9, [x26, #NodeBlob_status]
    cmp     x9, #NODE_BLOB_VALID
    b.ne    29f
    ldr     x9, [x26, #NodeBlob_slot]
    cmp     x9, x22
    b.hi    29f
    mov     x0, x26
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    25f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_BACKFILL        /* of a block of the backfill: it stays for it */
    b.eq    29f
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    25f
    ldr     x9, [x19, #Node_flags]          /* of a kept block: but those in the Db go */
    tst     x9, #NODE_FLAG_DB
    b.eq    29f
    ldr     x9, [x26, #NodeBlob_slot]
    ldr     x10, [x19, #Node_db_next_slot]
    cmp     x9, x10
    b.hs    29f
25: add     x2, x26, #NodeBlob_data_id
    ldr     x0, [x19, #Node_streams]
    add     x0, x19, x0
    add     x1, x19, #(Node_streams + 8)
    add     x3, sp, #L
    bl      lantern_node_serving
    ldr     x0, [sp, #L]
    cbnz    x0, 29f
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [x26, #NodeBlob_data_id]
    mov     x2, #0
    bl      lantern_node_ids
26: mov     x9, #-1
    stp     x9, x9, [x26]
    stp     x9, x9, [x26, #16]
    str     x9, [x26, #NodeBlob_slot]
    str     xzr, [x26, #NodeBlob_data_id]
    mov     x9, #NODE_BLOB_FREE
    str     x9, [x26, #NodeBlob_status]
29: add     x25, x25, #1
    b       21b
30: mov     x25, #0                         /* each checkpoint below the finalized epoch: its state goes; the anchor's goes with the anchor block */
31: ldr     x9, [x19, #(Node_checkpoints + 8)]
    cmp     x25, x9
    b.hs    99f
    PART    x26, x9, x19, Node_checkpoints
    mov     x9, #NodeCheckpoint__mem
    madd    x26, x25, x9, x26
    ldr     x9, [x26, #NodeCheckpoint_epoch]
    ldr     x10, [x20, #Store_finalized_checkpoint]
    cmp     x9, x10
    b.hs    39f
    ldr     x1, [x26, #NodeCheckpoint_state_id]
    ldr     x9, [x19, #Node_anchor_state_id]
    cmp     x1, x9
    b.eq    32f
    cbz     x1, 32f
    mov     x0, #NODE_ACT_STATE_FREE
    mov     x2, #0
    bl      lantern_node_ids
32: mov     x9, #-1
    str     x9, [x26, #NodeCheckpoint_epoch]
    stp     x9, x9, [x26, #NodeCheckpoint_root]
    stp     x9, x9, [x26, #(NodeCheckpoint_root + 16)]
    str     xzr, [x26, #NodeCheckpoint_state_id]
39: add     x25, x25, #1
    b       31b
99: LEAVE 16
END_FUNCTION lantern_node_prune

/* dst = the DbSlot of slot slot in the node's Db; to fail outside first_slot to end_slot. Uses x9-x11. */
.macro DB_SLOT dst, slot, fail
    ldr     x9, [x19, #Node_db]
    add     x9, x19, x9
    ldr     x10, [x9, #Db_end_slot]
    cmp     \slot, x10
    b.hs    \fail
    ldr     x10, [x9, #Db_first_slot]
    subs    x10, \slot, x10
    b.lo    \fail
    ldr     x11, [x9, #Db_slots]
    add     x9, x9, x11
    mov     x11, #DbSlot__mem
    madd    \dst, x10, x11, x9
.endm

/* x0 = the DbSlot of slot x0 in the node's Db when it holds a block of that slot, else 0. Uses x9-x13. */
LOCAL_FUNCTION lantern_node_db_slot
    UNWIND_END_PROLOGUE
    mov     x12, x0
    DB_SLOT x13, x12, 9f
    ldr     x9, [x13, #DbSlot_block]
    cbz     x9, 9f
    mov     x0, x13
    ret
9:  mov     x0, #0
    ret
END_FUNCTION lantern_node_db_slot

/* x0 = the NODE_DB_REF of the Db record of the block of slot x0, or 0. Uses x9-x13. */
LOCAL_FUNCTION lantern_node_db_block
    UNWIND_END_PROLOGUE
    mov     x12, x0
    DB_SLOT x13, x12, 9f
    ldr     x9, [x13, #DbSlot_block]
    cbz     x9, 9f
    sub     x9, x9, #1
    lsr     x10, x12, #DB_SEGMENT_SHIFT
    orr     x0, x9, x10, lsl #NODE_DB_SEGMENT_SHIFT
    orr     x0, x0, #NODE_DB_REF
    ret
9:  mov     x0, #0
    ret
END_FUNCTION lantern_node_db_block

/* (db, slot, out) writes the Gloas envelope record ID, or zero for a miss. */
LOCAL_FUNCTION lantern_node_db_envelope
    UNWIND_END_PROLOGUE
    mov     x9, #0
    ldr     x10, [x1]
    ldr     x11, [x0, #Db_first_slot]
    cmp     x10, x11
    b.lo    9f
    ldr     x12, [x0, #Db_end_slot]
    cmp     x10, x12
    b.hs    9f
    sub     x12, x10, x11
    mov     x13, #DbSlot__mem
    mul     x12, x12, x13
    ldr     x11, [x0, #Db_slots]
    add     x11, x0, x11
    add     x11, x11, x12
    ldr     x9, [x11, #DbSlot_envelope]
    cbz     x9, 9f
    sub     x9, x9, #1
    lsr     x10, x10, #DB_SEGMENT_SHIFT
    lsl     x10, x10, #NODE_DB_SEGMENT_SHIFT
    orr     x9, x9, x10
    mov     x11, #1
    lsl     x11, x11, #63
    orr     x9, x9, x11
9:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_db_envelope

/*
 * x0 = the NODE_DB_REF of the Db record of the sidecar of index x1 of slot x0, or 0: at the
 * slot's first sidecar record, plus its size times the slot's indices below x1. Uses x9-x15.
 */
LOCAL_FUNCTION lantern_node_db_sidecar
    UNWIND_END_PROLOGUE
    mov     x12, x0
    cmp     x1, #DB_SIDECAR_INDICES
    b.hs    9f
    DB_SLOT x13, x12, 9f
    ldp     x9, x10, [x13, #DbSlot_indices]
    cmp     x1, #64
    b.hs    1f
    mov     x14, #1
    lsl     x14, x14, x1
    tst     x9, x14
    b.eq    9f
    sub     x14, x14, #1
    and     x9, x9, x14
    mov     x10, #0
    b       2f
1:  sub     x15, x1, #64
    mov     x14, #1
    lsl     x14, x14, x15
    tst     x10, x14
    b.eq    9f
    sub     x14, x14, #1
    and     x10, x10, x14
2:  mov     x15, #0                         /* the indices below it */
3:  cbz     x9, 4f
    sub     x14, x9, #1
    and     x9, x9, x14
    add     x15, x15, #1
    b       3b
4:  cbz     x10, 5f
    sub     x14, x10, #1
    and     x10, x10, x14
    add     x15, x15, #1
    b       4b
5:  ldr     x9, [x13, #DbSlot_sidecars]
    sub     x9, x9, #1
    ldr     x10, [x13, #DbSlot_sidecar_end]
    sub     x10, x10, x9
    ldr     x11, [x13, #DbSlot_sidecar_count]
    udiv    x10, x10, x11
    madd    x9, x15, x10, x9
    lsr     x10, x12, #DB_SEGMENT_SHIFT
    orr     x0, x9, x10, lsl #NODE_DB_SEGMENT_SHIFT
    orr     x0, x0, #NODE_DB_REF
    orr     x0, x0, #NODE_DB_SIDECARS
    ret
9:  mov     x0, #0
    ret
END_FUNCTION lantern_node_db_sidecar

/*
 * The replay's base among the Db's state records (node.md, the replay) for the slot x0: x0 =
 * the highest slot at or below it with a state record, from archive_first and above base_slot
 * when that is at most x0, x1 = its DbSlot's state; x0 = 2^64 - 1 with none. Uses x9-x15.
 */
LOCAL_FUNCTION lantern_node_archive_base
    UNWIND_END_PROLOGUE
    LDQ     x14, x19, Node_archive_first
    cmn     x14, #1
    b.eq    9f
    LDQ     x15, x19, Node_base_slot
    cmp     x15, x0
    b.hi    1f
    add     x15, x15, #1
    cmp     x14, x15
    csel    x14, x15, x14, lo
1:  ldr     x9, [x19, #Node_db]             /* inside the Db's slots */
    add     x9, x19, x9
    ldp     x10, x11, [x9, #Db_first_slot]
    cmp     x14, x10
    csel    x14, x10, x14, lo
    cbz     x11, 9f
    sub     x11, x11, #1
    mov     x12, x0
    cmp     x12, x11
    csel    x12, x11, x12, hi
2:  cmp     x12, x14
    b.lo    9f
    DB_SLOT x13, x12, 9f
    ldr     x1, [x13, #DbSlot_state]
    cbz     x1, 3f
    mov     x0, x12
    ret
3:  cbz     x12, 9f
    sub     x12, x12, #1
    b       2b
9:  mov     x0, #-1
    ret
END_FUNCTION lantern_node_archive_base

/* Fill the 104-byte state archive payload after reserving the action header. */
LOCAL_FUNCTION lantern_node_archive_queue
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    ldr     x11, [x0, #16]
    ldr     x12, [x0, #24]
    str     x10, [x1]
    lsr     x10, x9, #DB_SEGMENT_SHIFT
    cmp     x10, x11
    csel    x12, x12, xzr, eq
    str     x10, [x1, #8]
    str     x12, [x1, #16]
    mov     x10, #DB_STATE
    mov     x11, #DB_STATE_DIFF
    cmp     x12, #0
    csel    x10, x10, x11, eq
    str     x10, [x1, #24]
    str     x9, [x1, #32]
    mov     x10, #0
    str     x10, [x1, #40]
    ldr     x9, [x0, #32]
    str     x9, [x1, #48]
    ldr     x9, [x0, #40]
    str     x9, [x1, #56]
    ldr     x9, [x0, #48]
    str     x9, [x1, #64]
    ldr     x9, [x0, #56]
    str     x9, [x1, #72]
    str     x10, [x1, #80]
    str     x10, [x1, #88]
    str     x10, [x1, #96]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_archive_queue

/* After db_add accepts the record, publish the slot, earliest slot,
 * segment, end offset and cleared busy flag as one archive cursor. */
LOCAL_FUNCTION lantern_node_archive_done
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    ldr     x11, [x0, #16]
    ldr     x12, [x0, #24]
    cmp     x9, x10
    csel    x10, x9, x10, lo
    lsr     x13, x9, #DB_SEGMENT_SHIFT
    add     x12, x12, #(DbRecord__mem + 7)
    and     x12, x12, #~7
    add     x11, x11, x12
    mov     x12, #0
    str     x9, [x1]
    str     x10, [x1, #8]
    str     x13, [x1, #16]
    str     x11, [x1, #24]
    str     x12, [x1, #32]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_archive_done

/*
 * NODE_WORK_ARCHIVE_LOAD (node.md): (state x0, the full record's bytes x1 or 0, the record's
 * bytes x2, scratch x3, node x4): x0 = LANTERN_VALID, LANTERN_INVALID_ENCODING, or
 * LANTERN_BUFFER_TOO_SMALL with nothing changed. x20 the state, x21 the bytes, x22 scratch, x23
 * its size, x24 the node. Locals: L the patch's size.
 */
LOCAL_FUNCTION lantern_node_run_archive
    ENTER (NODE_FORK_LOCALS + 16)
    mov     x20, x0
    mov     x21, x2
    mov     x22, x3
    ldr     x23, [x22]
    mov     x24, x4
    cbz     x1, 2f
    ldr     x9, [x21, #16]                  /* a diff: the patch at the end of the scratch */
    cmp     x9, #8
    b.lo    7f
    ldr     x10, [x21, #8]
    ldr     x9, [x21, x10]
    adds    x9, x9, #(24 + 7)
    b.cs    7f
    and     x9, x9, #~7
    adds    x10, x9, #64
    b.cs    8f
    cmp     x10, x23
    b.hi    8f
    sub     x10, x23, x9
    str     x10, [x22]
    add     x2, x22, x10
    str     x9, [x2]
    mov     x0, x1
    mov     x1, x21
    add     x3, sp, #L
    mov     x21, x2
    bl      lantern_db_state_patch
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8f
    cbnz    x0, 7f
2:  ldr     x9, [x21, #16]                  /* the state's slot at bytes 40 to 47: its fork */
    cmp     x9, #48
    b.lo    7f
    ldr     x10, [x21, #8]
    add     x10, x21, x10
    ldr     x0, [x10, #40]
    add     x1, x24, #Node_config
    NODE_FORK (L + 16)
    mov     x15, x0
    mov     x0, x21
    ADDRESS x1, node_upgrade_room
    mov     x2, x22
    mov     x3, x20
    FORK_CALL node_archive_state
    str     x23, [x22]
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    9f
    mov     x9, #LANTERN_VALID
    mov     x10, #LANTERN_INVALID_ENCODING
    cmp     x0, #LANTERN_OK
    csel    x0, x9, x10, eq
9:  LEAVE (NODE_FORK_LOCALS + 16)
8:  str     x23, [x22]
    mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + 16)
7:  str     x23, [x22]
    mov     x0, #LANTERN_INVALID_ENCODING
    LEAVE (NODE_FORK_LOCALS + 16)
END_FUNCTION lantern_node_run_archive

/* Append a 128-byte DB_APPEND to the action list. The caller reserves
 * the space and lends five inputs (id, segment, sidecars, offset, record). */
LOCAL_FUNCTION lantern_node_db_append
    UNWIND_END_PROLOGUE
    ldr     x11, [x0, #8]
    add     x11, x0, x11
    ldr     x10, [x0, #16]
    add     x11, x11, x10
    add     x10, x10, #NODE_ACT_DB_APPEND_SIZE
    str     x10, [x0, #16]
    mov     x9, #NODE_ACT_DB_APPEND_SIZE
    str     x9, [x11]
    mov     x9, #NODE_ACT_DB_APPEND
    str     x9, [x11, #8]
    ldr     x9, [x1, #0]
    str     x9, [x11, #16]
    ldr     x9, [x2, #0]
    str     x9, [x11, #24]
    ldr     x9, [x3, #0]
    str     x9, [x11, #32]
    ldr     x9, [x4, #0]
    str     x9, [x11, #40]
    ldr     x9, [x5, #0]
    str     x9, [x11, #48]
    ldr     x9, [x5, #8]
    str     x9, [x11, #56]
    ldr     x9, [x5, #16]
    str     x9, [x11, #64]
    ldr     x9, [x5, #24]
    str     x9, [x11, #72]
    ldr     x9, [x5, #32]
    str     x9, [x11, #80]
    ldr     x9, [x5, #40]
    str     x9, [x11, #88]
    ldr     x9, [x5, #48]
    str     x9, [x11, #96]
    ldr     x9, [x5, #56]
    str     x9, [x11, #104]
    ldr     x9, [x5, #64]
    str     x9, [x11, #112]
    ldr     x9, [x5, #72]
    str     x9, [x11, #120]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_db_append

/* Look up the block segment's end. Pointers in order give the requested
 * number, current pair, backfill pair and result. A current match takes priority.
 */
LOCAL_FUNCTION lantern_node_seg_end
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x2]
    ldr     x11, [x2, #8]
    mov     x12, #0
    cmp     x9, x10
    csel    x12, x11, x12, eq
    ldr     x10, [x1]
    ldr     x11, [x1, #8]
    cmp     x9, x10
    csel    x12, x11, x12, eq
    str     x12, [x3]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_seg_end

/* Return the old data ID and reset the 96-byte lookup prefix. */
.if NodeBlock_slot != 64 || NodeBlock_data_id != 72 || NodeBlock_state_id != 80 || NodeBlock_status != 88
.error "NodeBlock prefix layout"
.endif
LOCAL_FUNCTION lantern_node_free_block
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #NodeBlock_data_id]
    str     x9, [x1]
    mov     x9, #-1
    .irp off,0,8,16,24,32,40,48,56,NodeBlock_slot
    str     x9, [x0, #\off]
    .endr
    mov     x9, #0
    str     x9, [x0, #NodeBlock_data_id]
    str     x9, [x0, #NodeBlock_state_id]
    mov     x9, #NODE_BLOCK_FREE
    str     x9, [x0, #NodeBlock_status]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_free_block

/* Detach a 24-byte envelope descriptor and return its former ID.
 * The caller immediately transfers any nonzero ID to lantern_node_ids. */
.if NodeBlock_envelope_status != NodeBlock_envelope_id + 8 || NodeBlock_envelope_length != NodeBlock_envelope_id + 16
.error "NodeBlock envelope layout"
.endif
LOCAL_FUNCTION lantern_node_free_envelope
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    str     x9, [x1]
    mov     x9, #0
    str     x9, [x0]
    str     x9, [x0, #8]
    str     x9, [x0, #16]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_free_envelope

/*
 * With NODE_FLAG_DB, the backfill's blocks join the Db (node.md): while a block in
 * NODE_BLOCK_BACKFILL has the root backfill_root and a slot below backfill_slot, its record at the
 * end of the segment of its slot and a DB_APPEND; backfill_slot and backfill_root follow; the entry is free. Then, with no backfill stream and no block in NODE_BLOCK_BF_CHECKING,
 * the blocks left in NODE_BLOCK_BACKFILL go, and the last request is weighed. x21 an entry, x22 the entries left, x26 the block,
 * x27 its segment, x28 one in NODE_BLOCK_BF_CHECKING. Locals: L a DbRecord (80), L+80 the offset.
 */
/* The record at L is dead here. Return both IDs through that word in order. */
.macro RELEASE_BACKFILL_BLOCK block
    mov     x0, \block
    add     x1, sp, #L
    bl      lantern_node_free_block
    cbnz    x0, 984f
    ldr     x1, [sp, #L]
    cbz     x1, 984f
    mov     x0, #NODE_ACT_BYTES_FREE
    mov     x2, #0
    bl      lantern_node_ids
984:
    add     x0, \block, #NodeBlock_envelope_id
    add     x1, sp, #L
    bl      lantern_node_free_envelope
    cbnz    x0, 984f
    ldr     x1, [sp, #L]
    cbz     x1, 984f
    mov     x0, #NODE_ACT_BYTES_FREE
    mov     x2, #0
    bl      lantern_node_ids
984:
.endm

/* Reuse the slot wrapper's dead save words for the lookback and result.
 * On an unrepresentable lookback serve from genesis. */
.macro NODE_SERVE_SLOT off
    mov     x0, x20
    NODE_CURRENT_SLOT \off
    add     x1, x19, #Node_config
    NODE_FORK (\off + NODE_CURRENT_SLOT_BYTES)
    mov     x15, x0
    add     x0, x19, #Node_config
    add     x1, sp, #(\off + 8)
    FORK_CALL compute_min_epochs_for_block_requests
    cbz     x0, 993f
    mov     x9, #-1
    str     x9, [sp, #(\off + 8)]
993:
    add     x0, sp, #\off
    add     x1, sp, #(\off + 8)
    add     x2, sp, #(\off + 16)
    bl      lantern_node_serve_slot
    cbnz    x0, 994f
    ldr     x0, [sp, #(\off + 16)]
    b       995f
994: mov    x0, #0
995:
.endm

LOCAL_FUNCTION lantern_node_backfill_link
    ENTER 112
    ldr     x9, [x19, #Node_flags]
    tst     x9, #NODE_FLAG_DB
    b.eq    99f
1:  PART    x21, x22, x19, Node_blocks      /* the next block of the chain */
2:  cbz     x22, 20f
    ldr     x9, [x21, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_BACKFILL
    b.ne    3f
    ldr     x9, [x21, #NodeBlock_slot]
    ldr     x10, [x19, #Node_backfill_slot]
    cmp     x9, x10
    b.hs    3f
    add     x9, x19, #Node_backfill_root
    NE32    x21, x9, 3f
    b       4f
3:  add     x21, x21, #NodeBlock__mem
    sub     x22, x22, #1
    b       2b
4:  mov     x26, x21
    mov     x0, x26                         /* its sidecars first: else it waits, and the link ends */
    bl      lantern_node_lacks_sidecars
    cbnz    x0, 20f
    mov     x10, #DB_BLOCK                  /* its record */
    ldr     x11, [x26, #NodeBlock_slot]
    stp     x10, x11, [sp, #L]
    str     xzr, [sp, #(L + 16)]
    add     x9, sp, #(L + 24)
    COPY32  x9, x26
    ldr     x9, [x26, #NodeBlock_length]
    add     x10, x9, #24
    mov     x11, #24
    stp     x10, x11, [sp, #(L + 56)]
    str     x9, [sp, #(L + 72)]
    ldr     x27, [x26, #NodeBlock_slot]
    lsr     x27, x27, #DB_SEGMENT_SHIFT
    mov     x0, x27
    str     x0, [sp, #(L + 96)]
    add     x0, sp, #(L + 96)
    add     x1, x19, #Node_db_block_segment
    add     x2, x19, #Node_backfill_segment
    add     x3, sp, #(L + 80)
    bl      lantern_node_seg_end
    ldr     x0, [x19, #Node_db]
    add     x0, x19, x0
    add     x1, sp, #L
    add     x2, sp, #(L + 80)
    bl      lantern_db_add
    cbnz    x0, 99f                         /* no room, or refused: until the next step */
    str     xzr, [sp, #(L + 104)]
    mov     x0, x24
    add     x1, x26, #NodeBlock_data_id
    add     x2, sp, #(L + 96)
    add     x3, sp, #(L + 104)
    add     x4, sp, #(L + 80)
    add     x5, sp, #L
    bl      lantern_node_db_append
    ldr     x9, [sp, #(L + 72)]             /* the segment's new end, for each writer of it */
    add     x9, x9, #(DbRecord__mem + 7)
    and     x9, x9, #~7
    ldr     x10, [sp, #(L + 80)]
    add     x10, x10, x9
    str     x27, [x19, #Node_backfill_segment]
    str     x10, [x19, #Node_backfill_end]
    ldr     x11, [x19, #Node_db_block_segment]
    cmp     x11, x27
    b.ne    5f
    str     x10, [x19, #Node_db_block_end]
5:  mov     x0, x26                         /* its sidecars */
    mov     x1, #1
    bl      lantern_node_db_sidecars
    ldr     x9, [x26, #NodeBlock_slot]
    str     x9, [x19, #Node_backfill_slot]
    ldr     x10, [x19, #Node_earliest_slot]
    cmp     x9, x10
    csel    x9, x9, x10, lo
    str     x9, [x19, #Node_earliest_slot]
    add     x9, x19, #Node_backfill_root
    add     x10, x26, #NodeBlock_parent_root
    COPY32  x9, x10
    RELEASE_BACKFILL_BLOCK x26
    b       1b
20: ldr     x9, [x19, #Node_backfill_handle] /* no stream and no check left: the rest are of no chain */
    cbnz    x9, 99f
    PART    x21, x22, x19, Node_blocks
21: cbz     x22, 22f
    ldr     x9, [x21, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_BF_CHECKING
    b.eq    99f
    add     x21, x21, #NodeBlock__mem
    sub     x22, x22, #1
    b       21b
22: PART    x21, x22, x19, Node_blobs       /* and no sidecar check below backfill_slot */
    ldr     x10, [x19, #Node_backfill_slot]
221: cbz    x22, 23f
    ldr     x9, [x21, #NodeBlob_status]
    cmp     x9, #NODE_BLOB_VERIFYING
    b.ne    222f
    ldr     x9, [x21, #NodeBlob_slot]
    cmp     x9, x10
    b.lo    99f
222: add    x21, x21, #NodeBlob__mem
    sub     x22, x22, #1
    b       221b
23: ldr     x21, [x19, #(Node_streams + 8)] /* and no sidecar request of the node open */
    ldr     x22, [x19, #Node_streams]
    add     x22, x19, x22
231: cbz    x21, 232f
    ldr     x9, [x22, #NodeStream_state]
    cmp     x9, #NODE_STREAM_OPENING
    b.lo    233f
    ldr     x9, [x22, #NodeStream_method]
    cmp     x9, #REQRESP_BLOB_SIDECARS_BY_RANGE
    ccmp    x9, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE, #4, ne
    b.eq    99f
233: ldr    x9, [x19, #Node_stream_bytes]
    add     x22, x22, x9
    sub     x21, x21, #1
    b       231b
232: PART   x21, x22, x19, Node_blocks
24: cbz     x22, 26f
    ldr     x9, [x21, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_BACKFILL
    b.ne    25f
    RELEASE_BACKFILL_BLOCK x21
25: add     x21, x21, #NodeBlock__mem
    sub     x22, x22, #1
    b       24b
26: ldr     x9, [x19, #Node_backfill_start] /* the last request, weighed */
    cmn     x9, #1
    b.eq    99f
    ldr     x10, [x19, #Node_backfill_slot]
    ldr     x11, [x19, #Node_backfill_next]
    cmp     x10, x11
    b.hs    27f
    str     x10, [x19, #Node_backfill_next] /* blocks joined: on from the lowest */
    b       29f
27: ldr     x12, [x19, #Node_backfill_got]
    cbnz    x12, 28f
    NODE_SERVE_SLOT (L + 32)    /* no block in the range: the range below */
    ldr     x9, [x19, #Node_backfill_start]
    cmp     x9, x0
    b.ls    28f
    str     x9, [x19, #Node_backfill_next]
    b       29f
28: ldr     x10, [x19, #Node_backfill_slot] /* else again later, from the next peer */
    str     x10, [x19, #Node_backfill_next]
    ldr     x9, [x19, #Node_time_ms]
    MOVQ    x10, NODE_STATUS_MS
    add     x9, x9, x10
    str     x9, [x19, #Node_backfill_ms]
    ldr     x9, [x19, #Node_backfill_peer]
    add     x9, x9, #1
    str     x9, [x19, #Node_backfill_peer]
29: mov     x9, #-1
    str     x9, [x19, #Node_backfill_start]
99: LEAVE 112
END_FUNCTION lantern_node_backfill_link

/*
 * With NODE_FLAG_DB, after the sync's requests: the backfill's BeaconBlocksByRange (node.md) of the
 * slots below backfill_next, to a peer from backfill_peer on, when no request is open or unweighed,
 * from backfill_ms on, while backfill_next is above the target and the streams part has room for
 * three entries. x20 the store. x21 the peers part, x22 the peers, x24 the index, x25 the target,
 * then a peer, x26 the start slot, x27 the first index, x28 the peers checked. Locals: L the
 * request (24), L+24 the index, L+32 the fork, L+40 the pass: 1 for peers of any earliest_slot.
 */
LOCAL_FUNCTION lantern_node_backfill_ask
    ENTER (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
    ldr     x9, [x19, #Node_flags]
    tst     x9, #NODE_FLAG_DB
    b.eq    99f
    ldr     x9, [x19, #Node_backfill_handle]
    cbnz    x9, 99f
    ldr     x9, [x19, #Node_backfill_start]
    cmn     x9, #1
    b.ne    99f
    add     x13, x19, #Node_backfill_root
    ldp     x9, x10, [x13]
    ldp     x11, x12, [x13, #16]
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x9, x9, x11
    cbz     x9, 99f
    ldr     x9, [x19, #Node_backfill_ms]
    ldr     x10, [x19, #Node_time_ms]
    cmp     x10, x9
    b.lo    99f
    ldr     x11, [x19, #(Node_streams + 8)] /* room for it and two more */
    ldr     x12, [x19, #Node_messages]
    ldr     x13, [x19, #Node_streams]
    sub     x12, x12, x13
    ldr     x13, [x19, #Node_stream_bytes]
    udiv    x12, x12, x13
    add     x11, x11, #3
    cmp     x11, x12
    b.hi    99f
    NODE_SERVE_SLOT (L + 48)    /* the target */
    mov     x25, x0
    ldr     x9, [x19, #Node_backfill_next]
    cmp     x9, x25
    b.ls    99f
    subs    x26, x9, #NODE_SYNC_BATCH
    csel    x26, xzr, x26, lo
    cmp     x26, x25
    csel    x26, x25, x26, lo
    PART    x21, x22, x19, Node_peers       /* the first peer from backfill_peer */
    cbz     x22, 99f
    ldr     x27, [x19, #Node_backfill_peer]
    udiv    x9, x27, x22
    msub    x27, x9, x22, x27
    mov     x28, #0
    str     xzr, [sp, #(L + 40)]            /* first the peers whose earliest_slot is at most the start */
4:  cmp     x28, x22
    b.lo    40f
    ldr     x9, [sp, #(L + 40)]             /* with none, a peer of any earliest_slot */
    cbnz    x9, 99f
    mov     x9, #1
    str     x9, [sp, #(L + 40)]
    mov     x28, #0
40: add     x10, x27, x28
    udiv    x9, x10, x22
    msub    x10, x9, x22, x10
    str     x10, [sp, #(L + 24)]
    mov     x9, #NodePeer__mem
    madd    x25, x10, x9, x21
    add     x28, x28, #1
    ldr     x9, [x25, #NodePeer_flags]
    tbz     x9, #0, 4b                      /* NODE_PEER_STATUS */
    ldr     x9, [x25, #NodePeer_fork_digest]
    ldr     x10, [x19, #Node_fork_digest]
    cmp     x9, x10
    b.ne    4b
    ldr     x9, [x25, #NodePeer_earliest_slot]
    ldr     x10, [sp, #(L + 40)]
    cmp     x9, x26
    ccmp    x10, #0, #0, hi                 /* above the start in the first pass: the next peer */
    b.eq    4b
    ldr     x9, [x25, #NodePeer_flags]      /* from fulu, its MetaData read: its custody */
    tst     x9, #NODE_PEER_METADATA
    b.ne    41f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 48)
    add     x1, x19, #Node_config
    NODE_FORK (L + (48 + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_FULU
    b.hs    4b
41:
    ldr     x9, [x19, #Node_backfill_next]  /* start, count, step 1 */
    sub     x9, x9, x26
    stp     x26, x9, [sp, #L]
    mov     x9, #1
    str     x9, [sp, #(L + 16)]
    mov     x0, x20                         /* the fork of the store's slot: the sidecar requests of the range first */
    NODE_CURRENT_SLOT (L + 48)
    add     x1, x19, #Node_config
    NODE_FORK (L + (48 + NODE_CURRENT_SLOT_BYTES))
    str     x0, [sp, #(L + 32)]
    mov     x3, x0
    mov     x0, x25
    ldp     x1, x2, [sp, #L]
    add     x4, x19, #Node_columns
    bl      lantern_node_sidecar_ask
    cbnz    x0, 99f
    mov     x1, #1                          /* version 2 from altair on */
    ldr     x9, [sp, #(L + 32)]
    cmp     x9, #FORK_ALTAIR
    cinc    x1, x1, hs
    mov     x0, #REQRESP_BEACON_BLOCKS_BY_RANGE
    ldr     x2, [x25, #NodePeer_handle]
    add     x3, sp, #L
    mov     x4, #24
    bl      lantern_node_open
    cbz     x0, 99f
    ldr     x9, [x0, #NodeStream_handle]
    str     x9, [x19, #Node_backfill_handle]
    str     x26, [x19, #Node_backfill_start]
    str     xzr, [x19, #Node_backfill_got]
    ldr     x9, [sp, #(L + 24)]
    str     x9, [x19, #Node_backfill_peer]
99: LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_backfill_ask

/* SSZ body list. The query gives displacement 0 or 4 and the index.
 * Return count, ByteList-relative offset and length in the separate output.
 * A failed read returns all ones without publishing any word. */
LOCAL_FUNCTION lantern_node_body_item
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #16]
    ldr     x10, [x0, #8]
    cmp     x9, #184
    b.lo    9f
    add     x12, x0, x10
    ldr     w11, [x12]
    cmp     x9, x11
    b.lo    9f
    sub     x9, x9, x11
    cmp     x9, #88
    b.lo    9f
    add     x10, x10, x11
    add     x12, x0, x10
    ldr     w11, [x12, #80]
    cmp     x9, x11
    b.lo    9f
    add     x10, x10, x11
    sub     x9, x9, x11
    cmp     x9, #216
    b.lo    9f
    ldr     x13, [x1]
    add     x12, x0, x10
    add     x12, x12, x13
    ldr     w14, [x12, #204]
    ldr     w11, [x12, #208]
    cmp     x11, x14
    b.lo    9f
    cmp     x9, x11
    b.lo    9f
    sub     x9, x11, x14
    add     x10, x10, x14
    cbz     x9, 7f
    cmp     x9, #4
    b.lo    9f
    add     x12, x0, x10
    ldr     w11, [x12]
    cmp     x9, x11
    b.lo    9f
    lsr     x14, x11, #2
    cbz     x14, 9f
    add     x13, x14, x14
    add     x13, x13, x13
    cmp     x13, x11
    b.lo    9f
    ldr     x13, [x1, #8]
    cmp     x13, x14
    b.hs    8f
    add     x12, x12, x13
    add     x12, x12, x13
    add     x12, x12, x13
    add     x12, x12, x13
    ldr     w11, [x12]
    add     x13, x13, #1
    add     x15, x9, xzr
    cmp     x13, x14
    b.hs    1f
    ldr     w15, [x12, #4]
1:  cmp     x15, x11
    b.lo    9f
    cmp     x9, x15
    b.lo    9f
    add     x10, x10, x11
    sub     x9, x15, x11
    b       2f
7:  mov     x14, #0
8:  mov     x10, #0
    mov     x9, #0
2:  str     x14, [x2]
    str     x10, [x2, #8]
    str     x9, [x2, #16]
    mov     x0, #0
    ret
9:  mov     x0, #-1
    ret
END_FUNCTION lantern_node_body_item

/* Event view at NodeEvent_root. Write the two work budgets in queue order. */
LOCAL_FUNCTION lantern_node_votes
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #32]
    ldr     x10, [x0]
    mov     x11, #MAX_ATTESTATIONS
    cmp     x9, #MAX_ATTESTATIONS
    csel    x11, x9, x11, lo
    mov     x12, #MAX_ATTESTER_SLASHINGS
    cmp     x10, #MAX_ATTESTER_SLASHINGS
    csel    x10, x10, x12, lo
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_votes

/* (bytes, out) -> status. On success publish the aggregate's offset from
 * the ByteList base and its length. Reject out-of-range SSZ offsets before
 * using them. The caller validates the selected bytes separately. */
LOCAL_FUNCTION lantern_node_aggregate
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #16]
    ldr     x10, [x0, #8]
    cmp     x9, #4
    b.lo    9f
    add     x12, x0, x10
    ldr     w11, [x12]
    cmp     x11, x9
    b.hi    9f
    sub     x9, x9, x11
    cmp     x9, #12
    b.lo    9f
    add     x10, x10, x11
    add     x12, x0, x10
    ldr     w11, [x12, #8]
    cmp     x11, x9
    b.hi    9f
    add     x10, x10, x11
    sub     x9, x9, x11
    str     x10, [x1]
    str     x9, [x1, #8]
    mov     x0, #0
    ret
9:  mov     x0, #-1
    ret
END_FUNCTION lantern_node_aggregate

/* Find the first queued vote through the last completed slot. */
LOCAL_FUNCTION lantern_node_vote_due
    UNWIND_END_PROLOGUE
    mov     x9, #0
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0, #8]
    ldr     x11, [x1]
    cmp     x11, x10
    cset    x10, lo
    ldr     x11, [x0]
    mov     x12, #NODE_MESSAGE_VOTE
    eor     x11, x11, x12
    orr     x10, x10, x11
    cmp     x10, xzr
    b.eq    3f
    ldr     x10, [x1, #16]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_vote_due

/* Look up the sidecar segment's end. Pointers in order give the requested
 * number, current pair, backfill pair and result. A current match takes priority.
 */
LOCAL_FUNCTION lantern_node_side_end
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x2]
    ldr     x11, [x2, #8]
    mov     x12, #0
    cmp     x9, x10
    csel    x12, x11, x12, eq
    ldr     x10, [x1]
    ldr     x11, [x1, #8]
    cmp     x9, x10
    csel    x12, x11, x12, eq
    str     x12, [x3]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_side_end

/*
 * Each NODE_BLOB_VALID sidecar of the block entry x0, by index, to the Db (node.md): its record at
 * the end of the sidecar segment of the block's slot and a DB_APPEND; the writer x1 (0 the archive,
 * 1 the backfill) takes that segment, and each end of it the record's end; its bytes and entry go
 * unless a stream sends them. A record lantern_db_add refuses stays for the prune. x26 the block,
 * x27 the index, x28 its slot. Locals: L a DbRecord (80), L+80 the offset, L+88 the sidecar, L+96
 * the writer, L+104 the segment.
 */
LOCAL_FUNCTION lantern_node_db_sidecars
    ENTER (NODE_FORK_LOCALS + 112)
    mov     x26, x0
    ldr     x28, [x26, #NodeBlock_slot]
    str     x1, [sp, #(L + 96)]
    ldr     x9, [x19, #Node_sidecar_floor]  /* below sidecar_floor: no record */
    cmp     x28, x9
    b.lo    9f
    mov     x27, #0
4:  cmp     x27, #DB_SIDECAR_INDICES
    b.hs    9f
    mov     x0, x26
    mov     x1, x27
    NODE_BLOB_LOOKUP L
    cbz     x0, 19f
    str     x0, [sp, #(L + 88)]
    mov     x0, x28                         /* a column sidecar from fulu on, else a blob sidecar */
    add     x1, x19, #Node_config
    NODE_FORK (L + 112)
    mov     x10, #DB_BLOB_SIDECAR
    mov     x11, #DB_COLUMN_SIDECAR
    cmp     x0, #FORK_FULU
    csel    x10, x11, x10, hs
    stp     x10, x28, [sp, #L]
    str     x27, [sp, #(L + 16)]
    ldr     x12, [sp, #(L + 88)]
    ldr     x9, [x12, #NodeBlob_length]
    add     x10, x9, #24
    mov     x11, #24
    stp     x10, x11, [sp, #(L + 56)]
    str     x9, [sp, #(L + 72)]
    lsr     x0, x28, #DB_SEGMENT_SHIFT      /* its segment, and its offset at the segment's end */
    str     x0, [sp, #(L + 104)]
    add     x0, sp, #(L + 104)
    add     x1, x19, #Node_db_sidecar_segment
    add     x2, x19, #Node_backfill_sidecar_segment
    add     x3, sp, #(L + 80)
    bl      lantern_node_side_end
    ldr     x0, [x19, #Node_db]
    add     x0, x19, x0
    add     x1, sp, #L
    add     x2, sp, #(L + 80)
    bl      lantern_db_add
    cbnz    x0, 19f                         /* refused: the entry stays for the prune */
    mov     x9, #1
    str     x9, [sp, #(L + 112)]
    mov     x0, x24
    ldr     x12, [sp, #(L + 88)]
    add     x1, x12, #NodeBlob_data_id
    add     x2, sp, #(L + 104)
    add     x3, sp, #(L + 112)
    add     x4, sp, #(L + 80)
    add     x5, sp, #L
    bl      lantern_node_db_append
    ldr     x9, [sp, #(L + 72)]             /* the segment's new end: the writer's segment, each end of it */
    add     x9, x9, #(DbRecord__mem + 7)
    and     x9, x9, #~7
    ldr     x10, [sp, #(L + 80)]
    add     x10, x10, x9
    ldr     x9, [sp, #(L + 104)]
    ldr     x11, [sp, #(L + 96)]
    mov     x12, #Node_db_sidecar_segment
    mov     x13, #Node_backfill_sidecar_segment
    cmp     x11, #0
    csel    x12, x13, x12, ne
    str     x9, [x19, x12]
    ldr     x11, [x19, #Node_db_sidecar_segment]
    cmp     x11, x9
    b.ne    1f
    str     x10, [x19, #Node_db_sidecar_end]
1:  ldr     x11, [x19, #Node_backfill_sidecar_segment]
    cmp     x11, x9
    b.ne    2f
    str     x10, [x19, #Node_backfill_sidecar_end]
2:  ldr     x12, [sp, #(L + 88)]            /* its bytes and entry go, unless a stream sends them */
    add     x2, x12, #NodeBlob_data_id
    ldr     x0, [x19, #Node_streams]
    add     x0, x19, x0
    add     x1, x19, #(Node_streams + 8)
    add     x3, sp, #L
    bl      lantern_node_serving
    ldr     x0, [sp, #L]
    cbnz    x0, 19f
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x12, [sp, #(L + 88)]
    ldr     x1, [x12, #NodeBlob_data_id]
    mov     x2, #0
    bl      lantern_node_ids
    ldr     x12, [sp, #(L + 88)]
    mov     x9, #-1
    stp     x9, x9, [x12]
    stp     x9, x9, [x12, #16]
    str     x9, [x12, #NodeBlob_slot]
    str     xzr, [x12, #NodeBlob_data_id]
    mov     x9, #NODE_BLOB_FREE
    str     x9, [x12, #NodeBlob_status]
19: add     x27, x27, #1
    b       4b
9:  LEAVE (NODE_FORK_LOCALS + 112)
END_FUNCTION lantern_node_db_sidecars

/* Snapshot the slot in the caller. Reuse the first restored spill
 * word for the result, separate from all three input words. */
.macro NODE_SIDECAR_WINDOW off, epochs, fork
    mov     x0, x20
    NODE_CURRENT_SLOT \off
    add     x0, sp, #\off
    add     x1, x19, #(Node_config + \epochs)
    add     x2, x19, #(Node_config + 16 * \fork)
    add     x3, sp, #(\off + 8)
    bl      lantern_node_window
    ldr     x0, [sp, #(\off + 8)]
.endm

/*
 * With NODE_FLAG_DB, the sidecars the node no longer serves go (node.md): the drop slot, the first
 * slot of the earlier of the blob window's and the column window's first epochs, at most the Db's
 * end_slot, down to a multiple of DB_SEGMENT_SLOTS, at most 16 segments above sidecar_floor; a
 * DB_DROP of each sidecar segment below it from sidecar_floor's, lantern_db_drop_sidecars, and
 * sidecar_floor takes it. x21 the drop slot, x22 sidecar_floor, x25 a segment. Locals: L the slot.
 */
LOCAL_FUNCTION lantern_node_drop_sidecars
    ENTER (16 + NODE_CURRENT_SLOT_BYTES)
    ldr     x9, [x19, #Node_flags]
    tst     x9, #NODE_FLAG_DB
    b.eq    9f
    NODE_SIDECAR_WINDOW (L + 16), CONFIG_MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS, FORK_DENEB
    mov     x21, x0
    NODE_SIDECAR_WINDOW (L + 16), CONFIG_MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS, FORK_FULU
    cmp     x0, x21
    csel    x21, x0, x21, lo
    mov     x9, #SLOTS_PER_EPOCH
    umulh   x10, x21, x9
    mul     x21, x21, x9
    cbz     x10, 1f
    mov     x21, #-1
1:  ldr     x10, [x19, #Node_db]
    add     x10, x19, x10
    ldr     x11, [x10, #Db_end_slot]
    cmp     x21, x11
    csel    x21, x21, x11, lo
    MOVQ    x9, DB_SEGMENT_SLOTS - 1
    bic     x21, x21, x9
    ldr     x22, [x19, #Node_sidecar_floor]
    cmp     x21, x22
    b.ls    9f
    MOVQ    x9, 16 * DB_SEGMENT_SLOTS       /* at most 16 segments a step */
    add     x10, x22, x9
    cmp     x21, x10
    csel    x21, x21, x10, lo
    lsr     x25, x22, #DB_SEGMENT_SHIFT
2:  lsl     x9, x25, #DB_SEGMENT_SHIFT      /* each sidecar segment below the drop slot */
    cmp     x9, x21
    b.hs    3f
    mov     x0, #NODE_ACT_DB_DROP
    mov     x1, #NODE_ACT_DB_DROP_SIZE
    bl      lantern_node_act
    mov     x9, #1
    stp     x25, x9, [x0, #16]
    add     x25, x25, #1
    b       2b
3:  str     x21, [sp, #L]
    ldr     x0, [x19, #Node_db]
    add     x0, x19, x0
    add     x1, sp, #L
    bl      lantern_db_drop_sidecars
    str     x21, [x19, #Node_sidecar_floor]
    lsr     x9, x21, #DB_SEGMENT_SHIFT      /* a writer's segment below it: none */
    mov     x11, #-1
    ldr     x10, [x19, #Node_db_sidecar_segment]
    cmp     x10, x9
    b.hs    4f
    str     x11, [x19, #Node_db_sidecar_segment]
4:  ldr     x10, [x19, #Node_backfill_sidecar_segment]
    cmp     x10, x9
    b.hs    9f
    str     x11, [x19, #Node_backfill_sidecar_segment]
9:  LEAVE (16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_drop_sidecars

/* Preserve the entry's root pointer across selection. Deliver only
 * an eligible record to the ordinary database writer. */
.macro NODE_ARCHIVE_ENVELOPE
    str     x0, [sp, #(L + 32)]
    add     x2, sp, #L
    bl      lantern_node_db_envelope_put
    cbnz    x0, 773f
    ldr     x0, [sp, #L]
    cbz     x0, 773f
    ldr     x1, [sp, #(L + 8)]
    ldr     x2, [sp, #(L + 16)]
    ldr     x3, [sp, #(L + 24)]
    ldr     x4, [sp, #(L + 32)]
    bl      lantern_node_db_put
773:
.endm

/*
 * With NODE_FLAG_DB, the canonical blocks from db_next_slot to the finalized block x0 and
 * their sidecars go to the Db, in slot order: a record of each in the index and in a DB_APPEND
 * action, then their bytes and entries go, but the finalized block's entry and envelope, and
 * the entries a stream sends. Gloas: first the envelope of the first block's parent (the former
 * finalized block), then the envelope of each block after its record, when the next block builds
 * on its payload. A block record the Db refuses stops the archive until a later prune. x21 the
 * finalized block, x22 the chain (an entry address for each, at the end of scratch), x25 its
 * count, x26 a block, x27 an index, x28 the slot. Locals: L+80 an offset, L+88 a sidecar entry.
 */
LOCAL_FUNCTION lantern_node_archive
    ENTER 96
    ldr     x9, [x19, #Node_flags]
    tst     x9, #NODE_FLAG_DB
    b.eq    99f
    mov     x21, x0
    ldr     x9, [x23]                       /* the chain at the end of scratch */
    ldr     x10, [x19, #(Node_blocks + 8)]
    sub     x9, x9, x10, lsl #3
    add     x22, x23, x9
    mov     x25, #0
    mov     x26, x21                        /* from the finalized block down to db_next_slot */
1:  ldr     x9, [x26, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    2f
    ldr     x9, [x26, #NodeBlock_slot]
    ldr     x10, [x19, #Node_db_next_slot]
    cmp     x9, x10
    b.lo    2f
    str     x26, [x22, x25, lsl #3]
    add     x25, x25, #1
    ldr     x9, [x19, #(Node_blocks + 8)]
    cmp     x25, x9
    b.hs    2f
    add     x0, x26, #NodeBlock_parent_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    2f
    mov     x26, x1
    b       1b
2:  cbz     x25, 99f                        /* the former finalized block's envelope, in the Db with its block */
    sub     x9, x25, #1
    ldr     x26, [x22, x9, lsl #3]
    add     x0, x26, #NodeBlock_parent_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    5f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    5f
    ldr     x9, [x1, #NodeBlock_slot]
    ldr     x10, [x19, #Node_db_next_slot]
    cmp     x9, x10
    b.hs    5f
    mov     x0, x1
    mov     x1, x26
    NODE_ARCHIVE_ENVELOPE
5:  cbz     x25, 99f                        /* then from the lowest slot */
    sub     x25, x25, #1
    ldr     x26, [x22, x25, lsl #3]
    ldr     x28, [x26, #NodeBlock_slot]
    ldr     x9, [x26, #NodeBlock_data_id]
    cbz     x9, 30f                         /* no bytes: the anchor */
    ldr     x0, [x19, #Node_db]             /* a block the Db holds already, as after a restart: no record */
    add     x0, x19, x0
    mov     x1, x26
    add     x2, sp, #(L + 80)
    bl      lantern_db_find_root
    ldr     x9, [sp, #(L + 80)]
    cmn     x9, #1
    b.ne    40f
    mov     x0, #DB_BLOCK                   /* the block's record */
    ldr     x1, [x26, #NodeBlock_data_id]
    ldr     x2, [x26, #NodeBlock_length]
    mov     x3, x28
    mov     x4, x26
    bl      lantern_node_db_put
    cbnz    x0, 99f
    cbz     x25, 42f                        /* its envelope, when the next block builds on its payload */
    sub     x9, x25, #1
    ldr     x1, [x22, x9, lsl #3]
    mov     x0, x26
    NODE_ARCHIVE_ENVELOPE
42: mov     x0, x26                         /* each sidecar the node holds, by index */
    mov     x1, #0
    bl      lantern_node_db_sidecars
20: cmp     x26, x21                        /* the finalized block: its state and bytes to the shell, for a restart */
    b.ne    21f
    mov     x0, #NODE_ACT_DB_STATE
    mov     x1, #NODE_ACT_DB_STATE_SIZE
    bl      lantern_node_act
    ldr     x9, [x26, #NodeBlock_state_id]
    ldr     x10, [x26, #NodeBlock_data_id]
    stp     x9, x10, [x0, #16]
    str     x28, [x0, #32]
    LDQ     x9, x19, Node_custody_count
    LDQ     x10, x19, Node_custody_slot
    stp     x9, x10, [x0, #40]
    /* Reserve a state action only on the first eligible finalized slot in a new interval. */
    LDQ     x9, x19, Node_archive_slots
    cbz     x9, 21f
    ldr     x10, [x26, #NodeBlock_state_id]
    cbz     x10, 21f
    LDQ     x10, x19, Node_archive_busy
    cbnz    x10, 21f
    LDQ     x10, x19, Node_archive_slot
    cmn     x10, #1
    b.eq    815f
    udiv    x11, x28, x9
    udiv    x12, x10, x9
    cmp     x11, x12
    b.ls    21f
815:mov     x0, #NODE_ACT_DB_ARCHIVE
    mov     x1, #NODE_ACT_DB_ARCHIVE_SIZE
    bl      lantern_node_act
    add     x1, x0, #16
    ldr     x9, [x26, #NodeBlock_state_id]
    stp     x28, x9, [sp, #L]
    LDQ     x9, x19, Node_archive_segment
    LDQ     x10, x19, Node_archive_end
    stp     x9, x10, [sp, #(L + 16)]
    add     x9, sp, #(L + 32)
    COPY32  x9, x26
    add     x0, sp, #L
    bl      lantern_node_archive_queue
    mov     x9, #1
    STQ     x9, x19, Node_archive_busy
21: mov     x0, x26                         /* the block's bytes go, unless a stream sends them or its envelope */
    mov     x2, x0
    ldr     x0, [x19, #Node_streams]
    add     x0, x19, x0
    add     x1, x19, #(Node_streams + 8)
    add     x3, sp, #L
    bl      lantern_node_entry_serving
    ldr     x0, [sp, #L]
    cbnz    x0, 30f
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [x26, #NodeBlock_data_id]
    mov     x2, #0
    bl      lantern_node_ids
    str     xzr, [x26, #NodeBlock_data_id]
    cmp     x26, x21                        /* and its envelope and entry, but the finalized block's */
    b.eq    30f
    mov     x0, x26
    add     x0, x0, #NodeBlock_envelope_id
    add     x1, sp, #L
    bl      lantern_node_free_envelope
    cbnz    x0, 984f
    ldr     x1, [sp, #L]
    cbz     x1, 984f
    mov     x0, #NODE_ACT_BYTES_FREE
    mov     x2, #0
    bl      lantern_node_ids
984:
    mov     x9, #-1
    stp     x9, x9, [x26]
    stp     x9, x9, [x26, #16]
    stp     x9, x9, [x26, #32]
    stp     x9, x9, [x26, #48]
    str     x9, [x26, #NodeBlock_slot]
    stp     xzr, xzr, [x26, #NodeBlock_data_id]
    mov     x9, #NODE_BLOCK_FREE
    str     x9, [x26, #NodeBlock_status]
30: add     x9, x28, #1
    str     x9, [x19, #Node_db_next_slot]
    b       5b
40: mov     x27, #0                         /* in the Db: the sidecars the node holds of it go */
41: cmp     x27, #DB_SIDECAR_INDICES
    b.hs    20b
    mov     x0, x26
    mov     x1, x27
    NODE_BLOB_LOOKUP L
    add     x27, x27, #1
    cbz     x0, 41b
    str     x0, [sp, #(L + 88)]
    add     x2, x0, #NodeBlob_data_id
    ldr     x0, [x19, #Node_streams]
    add     x0, x19, x0
    add     x1, x19, #(Node_streams + 8)
    add     x3, sp, #L
    bl      lantern_node_serving
    ldr     x0, [sp, #L]
    cbnz    x0, 41b
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x12, [sp, #(L + 88)]
    ldr     x1, [x12, #NodeBlob_data_id]
    mov     x2, #0
    bl      lantern_node_ids
    ldr     x12, [sp, #(L + 88)]
    mov     x9, #-1
    stp     x9, x9, [x12]
    stp     x9, x9, [x12, #16]
    str     x9, [x12, #NodeBlob_slot]
    str     xzr, [x12, #NodeBlob_data_id]
    mov     x9, #NODE_BLOB_FREE
    str     x9, [x12, #NodeBlob_status]
    b       41b
99: LEAVE 96
END_FUNCTION lantern_node_archive

/*
 * A record of kind x0 (DB_BLOCK, DB_ENVELOPE) for the BufferId x1 of x2 bytes, slot x3, root at
 * x4, at the end of the block segment of its slot: lantern_db_add and a DB_APPEND; db_block_end,
 * and backfill_end of the same segment, follow. x0 = LANTERN_OK, or the status of lantern_db_add.
 * Locals: L a DbRecord, L+80 the offset, L+88 the BufferId.
 */
LOCAL_FUNCTION lantern_node_db_put
    ENTER 112
    stp     x0, x3, [sp, #L]
    str     xzr, [sp, #(L + 16)]
    add     x9, sp, #(L + 24)
    COPY32  x9, x4
    add     x10, x2, #24
    mov     x11, #24
    stp     x10, x11, [sp, #(L + 56)]
    str     x2, [sp, #(L + 72)]
    str     x1, [sp, #(L + 88)]
    lsr     x9, x3, #DB_SEGMENT_SHIFT       /* its segment, and its offset at the segment's end */
    ldr     x10, [x19, #Node_db_block_segment]
    cmp     x9, x10
    b.eq    1f
    mov     x0, x9
    str     x0, [sp, #(L + 96)]
    add     x0, sp, #(L + 96)
    add     x1, x19, #Node_db_block_segment
    add     x2, x19, #Node_backfill_segment
    add     x3, sp, #(L + 80)
    bl      lantern_node_seg_end
    ldr     x9, [sp, #(L + 96)]
    ldr     x0, [sp, #(L + 80)]
    str     x9, [x19, #Node_db_block_segment]
    str     x0, [x19, #Node_db_block_end]
1:  ldr     x9, [x19, #Node_db_block_end]
    str     x9, [sp, #(L + 80)]
    ldr     x0, [x19, #Node_db]
    add     x0, x19, x0
    add     x1, sp, #L
    add     x2, sp, #(L + 80)
    bl      lantern_db_add
    cbnz    x0, 9f
    str     xzr, [sp, #(L + 104)]
    mov     x0, x24
    add     x1, sp, #(L + 88)
    add     x2, x19, #Node_db_block_segment
    add     x3, sp, #(L + 104)
    add     x4, sp, #(L + 80)
    add     x5, sp, #L
    bl      lantern_node_db_append
    ldr     x9, [sp, #(L + 72)]
    add     x9, x9, #(DbRecord__mem + 7)
    and     x9, x9, #~7
    ldr     x10, [x19, #Node_db_block_end]
    add     x10, x10, x9
    str     x10, [x19, #Node_db_block_end]
    ldr     x11, [x19, #Node_backfill_segment]  /* the backfill's end too, of the same segment */
    ldr     x12, [x19, #Node_db_block_segment]
    cmp     x11, x12
    b.ne    2f
    str     x10, [x19, #Node_backfill_end]
2:  mov     x0, #LANTERN_OK
9:  LEAVE 112
END_FUNCTION lantern_node_db_put

/* Two public NodeBlock entries and a four-word output.
 * Kind zero skips the write. Otherwise the remaining fields carry
 * the envelope ID, byte length and block slot. */
.if NODE_ENVELOPE_IMPORTED != DB_ENVELOPE
.error "envelope status and database record kind differ"
.endif
LOCAL_FUNCTION lantern_node_db_envelope_put
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #NodeBlock_envelope_status]
    mov     x12, #NODE_ENVELOPE_IMPORTED
    eor     x9, x9, x12
    ldr     x10, [x0, #(NodeBlock_block_hash + 0)]
    ldr     x11, [x1, #(NodeBlock_parent_block_hash + 0)]
    eor     x10, x10, x11
    orr     x9, x9, x10
    ldr     x10, [x0, #(NodeBlock_block_hash + 8)]
    ldr     x11, [x1, #(NodeBlock_parent_block_hash + 8)]
    eor     x10, x10, x11
    orr     x9, x9, x10
    ldr     x10, [x0, #(NodeBlock_block_hash + 16)]
    ldr     x11, [x1, #(NodeBlock_parent_block_hash + 16)]
    eor     x10, x10, x11
    orr     x9, x9, x10
    ldr     x10, [x0, #(NodeBlock_block_hash + 24)]
    ldr     x11, [x1, #(NodeBlock_parent_block_hash + 24)]
    eor     x10, x10, x11
    orr     x9, x9, x10
    cmp     x9, #0
    csel    x12, x12, xzr, eq
    ldr     x9, [x0, #NodeBlock_envelope_id]
    ldr     x10, [x0, #NodeBlock_envelope_length]
    ldr     x11, [x0, #NodeBlock_slot]
    str     x12, [x2]
    str     x9, [x2, #8]
    str     x10, [x2, #16]
    str     x11, [x2, #24]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_db_envelope_put

/*
 * (node, segment, sidecars, bytes, valid): lantern_db_scan of a segment's bytes into the node's
 * Db; then the segment is the one of its kind to append to, at valid, unless the current one is
 * higher; db_next_slot is at least the Db's end_slot, and earliest_slot the Db's first block when
 * that is lower. x19 node, x20 sidecars, x21 segment, x22 valid.
 */
FUNCTION lantern_node_db_scan
    ENTER 0
    mov     x19, x0
    ldr     x21, [x1]
    ldr     x20, [x2]
    mov     x22, x4
    mov     x23, x3
    ldr     x0, [x19, #Node_db]
    add     x0, x19, x0
    bl      lantern_db_scan
    cbnz    x0, 9f
    cmp     x20, #2
    b.eq    20f
    cbz     x20, 10f                        /* a sidecar segment: the backfill's, when it has none */
    ldr     x9, [x19, #Node_backfill_sidecar_segment]
    cmn     x9, #1
    b.ne    1f
    str     x21, [x19, #Node_backfill_sidecar_segment]
    ldr     x9, [x22]
    str     x9, [x19, #Node_backfill_sidecar_end]
    b       1f
10:                                         /* a block segment: the backfill's, when it has none; its lowest block */
    ldr     x9, [x19, #Node_backfill_segment]
    cmn     x9, #1
    b.ne    11f
    str     x21, [x19, #Node_backfill_segment]
    ldr     x9, [x22]
    str     x9, [x19, #Node_backfill_end]
11: ldr     x9, [x23, #8]
    add     x9, x23, x9
    ldr     x10, [x22]
    add     x10, x9, x10                    /* the end of the records added */
12: add     x11, x9, #DbRecord__mem
    cmp     x11, x10
    b.hi    1f
    ldr     x11, [x9, #DbRecord_slot]
    ldr     x12, [x9, #DbRecord_kind]
    cmp     x12, #DB_ENVELOPE
    b.eq    14f
    ldr     x12, [x19, #Node_backfill_slot]
    cmp     x11, x12
    b.hs    13f
    str     x11, [x19, #Node_backfill_slot]
    str     x11, [x19, #Node_backfill_next]
    add     x12, x19, #Node_backfill_root
    add     x13, x9, #(DbRecord__mem + 116)
    COPY32  x12, x13
13: ldr     x11, [x9, #DbRecord_length]
    add     x11, x11, #(DbRecord__mem + 7)
    and     x11, x11, #~7
    add     x9, x9, x11
    b       12b
14: LDQ     x12, x19, Node_envelope_slot    /* an envelope: envelope_slot its slot when lower */
    cmp     x11, x12
    b.hs    13b
    STQ     x11, x19, Node_envelope_slot
    b       13b
1:
    mov     x9, #Node_db_block_segment
    mov     x10, #Node_db_sidecar_segment
    cmp     x20, #0
    csel    x9, x10, x9, ne
    ldr     x10, [x19, x9]
    cmn     x10, #1
    b.eq    1f
    cmp     x21, x10
    b.lo    2f
1:  str     x21, [x19, x9]
    ldr     x10, [x22]
    add     x9, x9, #8
    str     x10, [x19, x9]
2:  ldr     x9, [x19, #Node_db]
    add     x9, x19, x9
    ldr     x10, [x9, #Db_end_slot]
    ldr     x11, [x19, #Node_db_next_slot]
    cmp     x10, x11
    csel    x10, x10, x11, hi
    str     x10, [x19, #Node_db_next_slot]
    ldr     x10, [x9, #Db_first_slot]       /* the first block below earliest_slot */
    ldr     x11, [x19, #Node_earliest_slot]
    ldr     x12, [x9, #Db_end_slot]
    cmp     x11, x12
    csel    x11, x11, x12, lo
    ldr     x13, [x9, #Db_slots]
    add     x13, x9, x13
3:  cmp     x10, x11
    b.hs    8f
    ldr     x14, [x13, #DbSlot_block]
    cbnz    x14, 4f
    add     x13, x13, #DbSlot__mem
    add     x10, x10, #1
    b       3b
4:  str     x10, [x19, #Node_earliest_slot]
8:  mov     x0, #LANTERN_OK
9:  LEAVE 0
20: LDQ     x9, x19, Node_archive_segment   /* a state segment: the archive's, unless it has a higher one; its records' slots */
    cmn     x9, #1
    b.eq    21f
    cmp     x21, x9
    b.lo    22f
21: STQ     x21, x19, Node_archive_segment
    ldr     x9, [x22]
    STQ     x9, x19, Node_archive_end
22: ldr     x9, [x23, #8]
    add     x9, x23, x9
    ldr     x10, [x22]
    add     x10, x9, x10
23: add     x11, x9, #DbRecord__mem
    cmp     x11, x10
    b.hi    8b
    ldr     x11, [x9, #DbRecord_slot]
    LDQ     x12, x19, Node_archive_slot
    cmn     x12, #1
    b.eq    24f
    cmp     x11, x12
    b.ls    25f
24: STQ     x11, x19, Node_archive_slot
25: LDQ     x12, x19, Node_archive_first
    cmp     x11, x12
    b.hs    26f
    STQ     x11, x19, Node_archive_first
26: ldr     x11, [x9, #DbRecord_length]
    add     x11, x11, #(DbRecord__mem + 7)
    and     x11, x11, #~7
    add     x9, x9, x11
    b       23b
END_FUNCTION lantern_node_db_scan

/* A BYTES_PUT action of the ByteList x0 with a new id: x0 = the id. x21 the ByteList, x22 the id. */
LOCAL_FUNCTION lantern_node_put
    ENTER 0
    mov     x21, x0
    bl      lantern_node_new_id
    mov     x22, x0
    ldr     x9, [x21, #16]                  /* the header, 16 id, then a ByteList: size, offset 24, count, bytes */
    add     x1, x9, #(48 + 7)
    and     x1, x1, #~7
    mov     x0, #NODE_ACT_BYTES_PUT
    bl      lantern_node_act
    str     x22, [x0, #16]
    ldr     x9, [x0]
    sub     x9, x9, #24
    mov     x10, #24
    ldr     x11, [x21, #16]
    stp     x9, x10, [x0, #24]
    str     x11, [x0, #40]
    add     x0, x0, #48
    ldr     x9, [x21, #8]
    add     x1, x21, x9
    mov     x2, x11
    bl      lantern_copy
    mov     x0, x22
    LEAVE 0
END_FUNCTION lantern_node_put

/* Search the valid blob rows by block root and index. The result is
 * one plus the matching row number, or zero for a missing sidecar. */
LOCAL_FUNCTION lantern_node_blob_held
    UNWIND_END_PROLOGUE
    mov     x9, #0
    mov     x13, #0
1:  ldr     x10, [x1, #32]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    eor     x10, x10, x11
    ldr     x11, [x0, #8]
    ldr     x12, [x1, #8]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #16]
    ldr     x12, [x1, #16]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #24]
    ldr     x12, [x1, #24]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #NodeBlob_index]
    ldr     x12, [x1, #48]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #56]
    mov     x12, #NODE_BLOB_VALID
    eor     x11, x11, x12
    orr     x10, x10, x11
    cbnz    x10, 3f
    add     x13, x9, #1
3:  ldr     x10, [x1, #40]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  str     x13, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_blob_held

/* NodeBlob table, root, {requested count, table length}, out flag.
 * Accumulate valid indices into a bitmap. Fold the high index bits into the
 * difference so the ISA's masked shift cannot turn index 64 into index 0.
 * Only the requested low bits participate in the final comparison. */
LOCAL_FUNCTION lantern_node_blobs_held
    UNWIND_END_PROLOGUE
    mov     x9, #0
    mov     x14, #0
1:  ldr     x10, [x2, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    eor     x10, x10, x11
    ldr     x11, [x0, #8]
    ldr     x12, [x1, #8]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #16]
    ldr     x12, [x1, #16]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #24]
    ldr     x12, [x1, #24]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #NodeBlob_status]
    mov     x12, #NODE_BLOB_VALID
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x13, [x0, #NodeBlob_index]
    lsr     x11, x13, #6
    orr     x10, x10, x11
    cmp     x10, xzr
    cset    x11, eq
    lsl     x11, x11, x13
    orr     x14, x14, x11
    add     x0, x0, #NodeBlob__mem
    add     x9, x9, #1
    b       1b
2:  ldr     x10, [x2]
    mov     x11, #64
    sub     x11, x11, x10
    mov     x12, #-1
    lsr     x12, x12, x11
    and     x14, x14, x12
    cmp     x14, x12
    cset    x9, eq
    str     x9, [x3]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_blobs_held

/* x0 = 1 when the node x19 samples the column x0, else 0. A leaf; uses x9, x10. */
LOCAL_FUNCTION lantern_node_sampled
    UNWIND_END_PROLOGUE
    cmp     x0, #128
    b.hs    1f
    lsr     x9, x0, #3
    add     x9, x9, #Node_columns
    ldrb    w9, [x19, x9]
    and     x10, x0, #7
    lsr     x9, x9, x10
    and     x0, x9, #1
    ret
1:  mov     x0, #0
    ret
END_FUNCTION lantern_node_sampled

/* Count the sampled columns in two u64 words and write the count to out. */
LOCAL_FUNCTION lantern_node_column_count
    UNWIND_END_PROLOGUE
    mov     x11, #0
    ldr     x9, [x0]
1:  cbz     x9, 2f
    sub     x10, x9, #1
    and     x9, x9, x10
    add     x11, x11, #1
    b       1b
2:  ldr     x9, [x0, #8]
3:  cbz     x9, 4f
    sub     x10, x9, #1
    and     x9, x9, x10
    add     x11, x11, #1
    b       3b
4:  str     x11, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_column_count

/* Return the two words of the node's sample mask missing valid sidecars.
 * Inputs are the NodeBlob array, block root and Node slice starting at Node_blobs. */
LOCAL_FUNCTION lantern_node_columns_held
    UNWIND_END_PROLOGUE
    mov     x9, #0
    mov     x14, #0
    mov     x15, #0
1:  ldr     x10, [x2, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    eor     x10, x10, x11
    ldr     x11, [x0, #8]
    ldr     x12, [x1, #8]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #16]
    ldr     x12, [x1, #16]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #24]
    ldr     x12, [x1, #24]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #NodeBlob_status]
    mov     x12, #NODE_BLOB_VALID
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x13, [x0, #NodeBlob_index]
    lsr     x11, x13, #6
    orr     x12, x10, x11
    cmp     x12, xzr
    cset    x12, eq
    lsl     x12, x12, x13
    orr     x14, x14, x12
    mov     x12, #1
    eor     x11, x11, x12
    orr     x10, x10, x11
    cmp     x10, xzr
    cset    x11, eq
    lsl     x11, x11, x13
    orr     x15, x15, x11
    add     x0, x0, #NodeBlob__mem
    add     x9, x9, #1
    b       1b
2:  ldr     x10, [x2, #(Node_columns - Node_blobs)]
    ldr     x11, [x2, #(Node_columns - Node_blobs + 8)]
    mov     x12, #-1
    eor     x14, x14, x12
    eor     x15, x15, x12
    and     x14, x14, x10
    and     x15, x15, x11
    str     x14, [x3]
    str     x15, [x3, #8]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_columns_held

/* Read the current slot, window length and fork epoch. Store the first epoch. */
LOCAL_FUNCTION lantern_node_window
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x1]
    ldr     x11, [x2]
.if SLOTS_PER_EPOCH == 32
    lsr     x9, x9, #5
.elseif SLOTS_PER_EPOCH == 8
    lsr     x9, x9, #3
.else
.error "unsupported sidecar window preset"
.endif
    subs    x9, x9, x10
    csel    x9, x9, xzr, hs
    cmp     x9, x11
    csel    x9, x9, x11, hs
    str     x9, [x3]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_window

/*
 * The columns of the groups of get_custody_groups(the NodeID at x0, x1 groups) of the config
 * x2, as bits in the 16 bytes at x3: x0 = 0, or LANTERN_INVALID_CUSTODY_GROUP and no bits (a count
 * above NUMBER_OF_CUSTODY_GROUPS or 128). x19 config, x20 out, x21 a group, x22 the groups left,
 * x23 NUMBER_OF_CUSTODY_GROUPS. An IndexList at sp; locals: LO the count.
 */
.set NODE_CUSTODY_OUT, NODE_CUSTODY_LIST + 8
LOCAL_FUNCTION lantern_node_custody_columns
    ENTER_OUT 16, NODE_CUSTODY_OUT
    mov     x19, x2
    mov     x20, x3
    stp     xzr, xzr, [x20]
    str     x1, [sp, #(NODE_CUSTODY_OUT + L)]
    cmp     x1, #128
    b.hi    8f
    MOVQ    x9, NODE_CUSTODY_LIST
    str     x9, [sp]
    add     x1, sp, #(NODE_CUSTODY_OUT + L)
    mov     x2, x19
    mov     x3, sp
    CALL_GLOBAL lantern_fulu_get_custody_groups
    cbnz    x0, 8f
    ldr     x22, [sp, #16]
    add     x21, sp, #LIST_FIXED
    ldr     x23, [x19, #CONFIG_NUMBER_OF_CUSTODY_GROUPS]
1:  cbz     x22, 9f
    ldr     x11, [x21], #8                  /* a group g: the columns N * i + g, i below NUMBER_OF_COLUMNS // N */
    MOVQ    x12, NUMBER_OF_COLUMNS
    udiv    x12, x12, x23
2:  cbz     x12, 3f
    lsr     x13, x11, #3
    ldrb    w14, [x20, x13]
    and     x15, x11, #7
    mov     x16, #1
    lsl     x16, x16, x15
    orr     x14, x14, x16
    strb    w14, [x20, x13]
    add     x11, x11, x23
    sub     x12, x12, #1
    b       2b
3:  sub     x22, x22, #1
    b       1b
9:  mov     x0, #LANTERN_OK
    LEAVE_OUT 16, NODE_CUSTODY_OUT
8:  stp     xzr, xzr, [x20]
    mov     x0, #LANTERN_INVALID_CUSTODY_GROUP
    LEAVE_OUT 16, NODE_CUSTODY_OUT
END_FUNCTION lantern_node_custody_columns

/*
 * The peer x0 takes NODE_PEER_METADATA, and as custody the columns of the groups of
 * get_custody_groups(its node ID, x1 groups) when its peer ID holds a secp256k1 key that
 * decompresses; else no custody. x21 the peer, x22 the count. Locals: L the point (64), L+64 a
 * ByteList of the point (88), L+152 the digest (32), L+184 the NodeID (32).
 */
LOCAL_FUNCTION lantern_node_peer_custody
    ENTER 224
    mov     x21, x0
    mov     x22, x1
    ldr     x9, [x21, #NodePeer_flags]
    orr     x9, x9, #NODE_PEER_METADATA
    str     x9, [x21, #NodePeer_flags]
    stp     xzr, xzr, [x21, #NodePeer_custody]
    ldr     x9, [x21, #NodePeer_id_len]     /* 0x00 0x25 0x08 0x02 0x12 0x21, then the key */
    cmp     x9, #39
    b.ne    9f
    ldr     x9, [x21, #NodePeer_id]
    and     x9, x9, #0xffffffffffff
    MOVQ    x10, 0x211202082500
    cmp     x9, x10
    b.ne    9f
    add     x0, x21, #(NodePeer_id + 6)
    add     x1, sp, #L
    CALL_GLOBAL crypto_secp256k1_decompress
    cbnz    x0, 9f
    mov     x9, #(24 + 64)                  /* keccak256(x || y) */
    mov     x10, #24
    stp     x9, x10, [sp, #(L + 64)]
    mov     x9, #64
    str     x9, [sp, #(L + 80)]
    add     x0, sp, #(L + 88)
    add     x1, sp, #L
    mov     x2, #64
    bl      lantern_copy
    add     x0, sp, #(L + 64)
    add     x1, sp, #(L + 152)
    CALL_GLOBAL crypto_keccak256
    cbnz    x0, 9f
    add     x10, sp, #(L + 152)             /* the NodeID: the digest's bytes in reverse order */
    add     x11, sp, #(L + 184 + 31)
    mov     x9, #32
1:  ldrb    w12, [x10], #1
    strb    w12, [x11], #-1
    subs    x9, x9, #1
    b.ne    1b
    add     x0, sp, #(L + 184)
    mov     x1, x22
    add     x2, x19, #Node_config
    add     x3, x21, #NodePeer_custody
    bl      lantern_node_custody_columns
9:  LEAVE 224
END_FUNCTION lantern_node_peer_custody

/* Peer room from the node header. Write capacity, open room and usage. */
LOCAL_FUNCTION lantern_node_peer_room
    UNWIND_END_PROLOGUE
    ldr     x2, [x0, #Node_streams]
    ldr     x3, [x0, #Node_peers]
    sub     x2, x2, x3
    mov     x3, #NodePeer__mem
    udiv    x2, x2, x3
    lsr     x3, x2, #NODE_PEER_SPARE_SHIFT
    sub     x3, x2, x3
    ldr     x4, [x0, #(Node_peers + 8)]
    ldr     x5, [x0, #Node_dialing]
    add     x4, x4, x5
    str     x2, [x1]
    str     x3, [x1, #8]
    str     x4, [x1, #16]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_peer_room

/* Test the peer status and slot window. A head plus one epoch beyond
 * UINT64_MAX covers every remaining slot. Write the flag to out. */
LOCAL_FUNCTION lantern_node_peer_serves
    UNWIND_END_PROLOGUE
    mov     x11, #0
    ldr     x9, [x0, #NodePeer_flags]
    tbz     x9, #0, 9f
    ldr     x1, [x1]
    ldr     x9, [x0, #NodePeer_earliest_slot]
    cmp     x1, x9
    b.lo    9f
    ldr     x9, [x0, #NodePeer_head_slot]
    adds    x9, x9, #SLOTS_PER_EPOCH
    b.cs    8f
    cmp     x9, x1
    b.lo    9f
8:  mov     x11, #1
9:  str     x11, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_peer_serves

.if NODE_COLUMN_PEERS - 2
.error "node_short_columns counts to 2 with two masks"
.endif
/* Fold one peer's custody into a 64-column half. A second serving
 * peer removes the bit from short. A third cannot put it back. */
LOCAL_FUNCTION lantern_node_short_columns
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    ldr     x11, [x0, #16]
    orr     x12, x9, x10
    and     x9, x9, x10
    and     x9, x9, x11
    eor     x10, x11, x9
    str     x12, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_short_columns

/* From Fulu, fold both halves for peers with metadata serving the current
 * slot. Reuse the clock and fork scratch for saved registers and masks. */
.macro SHORT_COLUMNS area
    mov     x0, x20
    NODE_CURRENT_SLOT ((L + \area) + 16)
    str     x0, [sp, #(L + \area)]
    add     x1, x19, #Node_config
    NODE_FORK ((L + \area) + (16 + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_FULU
    b.lo    985f
    stp     x21, x22, [sp, #((L + \area) + 16)]
    str     x25, [sp, #((L + \area) + 32)]
    mov     x25, #0
    mov     x26, #0
    ldp     x27, x28, [x19, #Node_columns]
    PART    x21, x22, x19, Node_peers
981:  cbz     x22, 982f
    ldr     x9, [x21, #NodePeer_flags]
    tst     x9, #NODE_PEER_METADATA
    b.eq    983f
    mov     x0, x21
    add     x1, sp, #(L + \area)
    add     x2, sp, #((L + \area) + 8)
    bl      lantern_node_peer_serves
    cbnz    x0, 987f
    ldr     x0, [sp, #((L + \area) + 8)]
    cbz     x0, 983f
    ldr     x9, [x21, #(NodePeer_custody + 0)]
    stp     x25, x9, [sp, #((L + \area) + 40)]
    str     x27, [sp, #((L + \area) + 56)]
    add     x0, sp, #((L + \area) + 40)
    add     x1, sp, #((L + \area) + 64)
    bl      lantern_node_short_columns
    cbnz    x0, 987f
    ldp     x25, x27, [sp, #((L + \area) + 64)]
    ldr     x9, [x21, #(NodePeer_custody + 8)]
    stp     x26, x9, [sp, #((L + \area) + 40)]
    str     x28, [sp, #((L + \area) + 56)]
    add     x0, sp, #((L + \area) + 40)
    add     x1, sp, #((L + \area) + 64)
    bl      lantern_node_short_columns
    cbnz    x0, 987f
    ldp     x26, x28, [sp, #((L + \area) + 64)]
983:  add     x21, x21, #NodePeer__mem
    sub     x22, x22, #1
    b       981b
982:  mov     x0, x27
    mov     x1, x28
    b       986f
987:
    mov     x0, #0
    mov     x1, #0
986:  ldp     x21, x22, [sp, #((L + \area) + 16)]
    ldr     x25, [sp, #((L + \area) + 32)]
    b       984f
985:
    mov     x0, #0
    mov     x1, #0
984:
.endm

/* x0 = 1 when the block entry x0 needs blobs or columns it does not hold (node.md), else 0. x22 the entry, x25 its blob count. */
LOCAL_FUNCTION lantern_node_lacks_sidecars
    ENTER (NODE_FORK_LOCALS + NODE_CURRENT_SLOT_BYTES)
    mov     x22, x0
    ldr     x25, [x22, #NodeBlock_blobs]
    cbz     x25, 5f
    ldr     x0, [x22, #NodeBlock_slot]
    add     x1, x19, #Node_config
    NODE_FORK (L + NODE_CURRENT_SLOT_BYTES)
    cmp     x0, #FORK_FULU
    b.hs    6f
    cmp     x25, #NODE_BLOB_MAX
    b.hi    5f
    cmp     x0, #FORK_DENEB
    b.eq    1f
    cmp     x0, #FORK_ELECTRA
    b.ne    5f
    LDQ     x9, x19, Node_config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA
    b       2f
1:  LDQ     x9, x19, Node_config + CONFIG_MAX_BLOBS_PER_BLOCK
2:  cmp     x25, x9
    b.hi    5f
    NODE_SIDECAR_WINDOW (L + 0), CONFIG_MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS, FORK_DENEB
    ldr     x9, [x22, #NodeBlock_slot]
    mov     x10, #SLOTS_PER_EPOCH
    udiv    x9, x9, x10
    cmp     x9, x0
    b.lo    5f
    PART    x0, x10, x19, Node_blobs
    mov     x1, x22
    stp     x25, x10, [sp, #L]
    add     x2, sp, #L
    add     x3, sp, #(L + 16)
    bl      lantern_node_blobs_held
    ldr     x0, [sp, #(L + 16)]
    cbnz    x0, 5f
4:  mov     x0, #1
    LEAVE (NODE_FORK_LOCALS + NODE_CURRENT_SLOT_BYTES)
6:  NODE_SIDECAR_WINDOW (L + 0), CONFIG_MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS, FORK_FULU
    ldr     x9, [x22, #NodeBlock_slot]
    mov     x10, #SLOTS_PER_EPOCH
    udiv    x9, x9, x10
    cmp     x9, x0
    b.lo    5f
    mov     x0, x22
    NODE_COLUMNS_LOOKUP L, 1
    cbz     x0, 4b
5:  mov     x0, #0
    LEAVE (NODE_FORK_LOCALS + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_lacks_sidecars

/* The fork and missing-sidecar flag determine the block's next status
 * and availability. Gloas blocks defer the sidecar check to the envelope. */
LOCAL_FUNCTION lantern_node_await
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    cmp     x9, #FORK_GLOAS
    csel    x10, x10, xzr, lo
    mov     x11, #NODE_BLOCK_BLOBS
    mov     x9, #NODE_BLOCK_WAITING
    cmp     x10, #0
    csel    x11, x9, x11, eq
    csel    x9, x9, xzr, eq
    str     x11, [x1]
    str     x9, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_await

/* Resolve the block, reuse the fork scratch after the lookup, and import
 * only after a successful transition to the available state. */
.macro NODE_AWAIT off
    str     x0, [sp, #(\off + 24)]
    ldr     x2, [x19, #Node_blocks]
    add     x2, x19, x2
    mov     x9, #NodeBlock__mem
    madd    x2, x0, x9, x2
    ldr     x0, [x2, #NodeBlock_slot]
    add     x1, x19, #Node_config
    NODE_FORK \off
    str     x0, [sp, #\off]
    str     xzr, [sp, #(\off + 8)]
    cmp     x0, #FORK_GLOAS
    b.hs    6975f
    mov     x0, x2
    bl      lantern_node_lacks_sidecars
    str     x0, [sp, #(\off + 8)]
6975:
    add     x0, sp, #\off
    ldr     x1, [sp, #(\off + 16)]
    add     x1, x1, #NodeBlock_status
    bl      lantern_node_await
    cbnz    x0, 6976f
    ldr     x9, [sp, #(\off + 16)]
    ldr     x9, [x9, #NodeBlock_data_available]
    cbz     x9, 6976f
    ldr     x0, [sp, #(\off + 24)]
    bl      lantern_node_try_import
6976:
.endm

/*
 * The engine call in flight failed: an engine_newPayload's block takes NODE_BLOCK_PAYLOAD with
 * retry the store's slot + 1, an engine_forkchoiceUpdated sets NODE_FLAG_FCU again; fcu_wait for a
 * forkchoiceUpdated, else engine_wait, becomes the slot + 1, and the call ends. x21 the slot + 1.
 */
LOCAL_FUNCTION lantern_node_engine_failed
    ENTER (0 + NODE_CURRENT_SLOT_BYTES)
    ldr     x9, [x19, #Node_engine_method]  /* an eth1 call: the follower waits for the next head poll */
    cmp     x9, #ENGINE_METHOD_ETH_BLOCK
    ccmp    x9, #ENGINE_METHOD_ETH_LOGS, #4, ne
    b.ne    10f
    str     xzr, [x19, #Node_engine_method]
    ldr     x9, [x19, #Node_time_ms]
    STQ     x9, x19, Node_eth1_head_ms
    LEAVE (0 + NODE_CURRENT_SLOT_BYTES)
10: mov     x0, x20
    NODE_CURRENT_SLOT (L + 0)
    add     x21, x0, #1
    ldr     x9, [x19, #Node_engine_method]
    cmp     x9, #ENGINE_METHOD_FORKCHOICE_UPDATED
    b.ne    12f
    STQ     x21, x19, Node_fcu_wait         /* a forkchoiceUpdated: only the next forkchoiceUpdated waits */
    b       13f
12: str     x21, [x19, #Node_engine_wait]
13: ldr     x9, [x19, #Node_engine_method]
    str     xzr, [x19, #Node_engine_method]
    cmp     x9, #ENGINE_METHOD_FORKCHOICE_UPDATED
    b.ne    1f
    ldr     x9, [x19, #Node_flags]
    orr     x9, x9, #NODE_FLAG_FCU
    str     x9, [x19, #Node_flags]
    ldr     x9, [x19, #Node_engine_target]  /* a preparation's: again */
    cbz     x9, 9f
    STQ     xzr, x19, Node_payload_slot
    STQ     xzr, x19, Node_payload_status
    LEAVE (0 + NODE_CURRENT_SLOT_BYTES)
1:  cmp     x9, #ENGINE_METHOD_GET_PAYLOAD  /* a getPayload's entry: 500 */
    b.ne    2f
    ldr     x0, [x19, #Node_engine_target]
    PART    x9, x10, x19, Node_api
    cmp     x0, x10
    b.hs    972f
    mov     x10, #NodeApi__mem
    madd    x22, x0, x10, x9
    mov     x0, x22
    add     x1, sp, #L
    bl      lantern_node_produce_fail_at
    cbnz    x0, 972f
    ldr     x1, [sp, #L]
    cbz     x1, 972f
    mov     x0, x22
    bl      lantern_node_produce_fail
972:
    LEAVE (0 + NODE_CURRENT_SLOT_BYTES)
2:  cmp     x9, #ENGINE_METHOD_NEW_PAYLOAD
    b.ne    9f
    ldr     x0, [x19, #Node_engine_target]
    PART    x1, x9, x19, Node_blocks
    cmp     x0, x9
    b.hs    9f
    mov     x9, #NodeBlock__mem
    madd    x1, x0, x9, x1
    add     x0, sp, #(L + 0)
    bl      lantern_node_payload_retry
9:  LEAVE (0 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_engine_failed

/* Decide whether this selected API entry is still waiting for its
 * produceBlockV3 payload. Return the HTTP failure code or zero. */
LOCAL_FUNCTION lantern_node_produce_fail_at
    mov     x12, #500
    ldr     x9, [x0, #NodeApi_connection]
    cmp     x9, #0
    csel    x12, xzr, x12, eq
    ldr     x9, [x0, #NodeApi_op]
    cmp     x9, #API_OP_PRODUCE_BLOCK_V3
    csel    x12, x12, xzr, eq
    ldr     x9, [x0, #NodeApi_member]
    cmp     x9, #NODE_PRODUCE_PAYLOAD
    csel    x12, x12, xzr, eq
    str     x12, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_produce_fail_at

/*
 * The engine_getPayload body x0 (a ByteList in scratch x23, which stays short) with its
 * EngineResponse x1, for the produceBlockV3 entry at engine_target in NODE_PRODUCE_PAYLOAD: its
 * result decoded by lantern_node_payload_result into a BYTES_PUT action, whose id the entry keeps
 * as filter_index before its fold; a result that does not decode: 500, and the action goes. x21
 * the body, x22 the entry, x25 the action, x26 its size. Locals: L a JsonFault (128).
 */
LOCAL_FUNCTION lantern_node_produce_payload
    ENTER (NODE_FORK_LOCALS + 128)
    mov     x21, x0
    ldr     x9, [x19, #Node_engine_target]
    PART    x22, x10, x19, Node_api
    cmp     x9, x10
    b.hs    9f
    mov     x10, #NodeApi__mem
    madd    x22, x9, x10, x22
    ldr     x9, [x22, #NodeApi_connection]
    cbz     x9, 9f
    ldr     x9, [x22, #NodeApi_op]
    cmp     x9, #API_OP_PRODUCE_BLOCK_V3
    b.ne    9f
    ldr     x9, [x22, #NodeApi_member]
    cmp     x9, #NODE_PRODUCE_PAYLOAD
    b.ne    9f
    ldr     x9, [x22, #NodeApi_flags]       /* its call is done; the connection closed meanwhile: the entry ends */
    and     x9, x9, #~API_STREAM_BUSY
    str     x9, [x22, #NodeApi_flags]
    tbz     x9, #5, 1f                      /* API_STREAM_GONE */
    mov     x0, x22
    bl      lantern_node_produce_release
    mov     x0, x22
    bl      lantern_node_api_end
    LEAVE (NODE_FORK_LOCALS + 128)
1:  ldr     x9, [x1, #EngineResponse_result_offset]     /* the body becomes the result's bytes */
    ldr     x10, [x1, #EngineResponse_result_length]
    ldr     x11, [x21, #8]
    add     x11, x11, x9
    stp     x11, x10, [x21, #8]
    add     x26, x10, #(48 + 1024 + 7)      /* the action: room for the SSZ bytes, at most the text's + 1024 */
    and     x26, x26, #~7
    mov     x0, #NODE_ACT_BYTES_PUT
    mov     x1, x26
    bl      lantern_node_act
    mov     x25, x0
    bl      lantern_node_new_id
    str     x0, [x25, #16]
    sub     x9, x26, #24
    mov     x10, #24
    stp     x9, x10, [x25, #24]
    str     xzr, [x25, #40]
    ldr     x0, [x22, #NodeApi_slot]
    add     x1, x19, #Node_config
    NODE_FORK (L + 128)
    mov     x15, x0
    mov     x0, x21
    mov     x1, x23
    add     x2, x25, #24
    add     x3, sp, #L
    FORK_CALL_BELLATRIX node_payload_result
    cbnz    x0, 8f
    ldr     x9, [x25, #16]                  /* the entry keeps the result, then folds */
    str     x9, [x22, #NodeApi_filter_index]
    mov     x9, #NODE_PRODUCE_FOLD
    str     x9, [x22, #NodeApi_member]
    str     xzr, [x22, #NodeApi_filter_slot]
    mov     x0, x22
    bl      lantern_node_produce_next
    LEAVE (NODE_FORK_LOCALS + 128)
8:  ldr     x9, [x24, #16]                  /* no result: the action goes, and 500 */
    sub     x9, x9, x26
    str     x9, [x24, #16]
    mov     x0, x22
    mov     x1, #500
    bl      lantern_node_produce_fail
9:  LEAVE (NODE_FORK_LOCALS + 128)
END_FUNCTION lantern_node_produce_payload

/* (current slot, NodeBlock) -> status. Retry the executing block before its envelope. */
LOCAL_FUNCTION lantern_node_payload_retry
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #NodeBlock_status]
    sub     x9, x9, #NODE_BLOCK_EXECUTING
    cbnz    x9, 1f
    mov     x9, #NODE_BLOCK_PAYLOAD
    str     x9, [x1, #NodeBlock_status]
    ldr     x9, [x0]
    add     x9, x9, #1
    str     x9, [x1, #NodeBlock_retry]
    mov     x0, #LANTERN_OK
    ret
1:  ldr     x9, [x1, #NodeBlock_envelope_status]
    sub     x9, x9, #NODE_ENVELOPE_EXECUTING
    cbnz    x9, 2f
    mov     x9, #NODE_ENVELOPE_PAYLOAD
    str     x9, [x1, #NodeBlock_envelope_status]
    ldr     x9, [x0]
    add     x9, x9, #1
    str     x9, [x1, #NodeBlock_retry]
2:  mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_payload_retry

/*
 * latestValidHash (optimistic-sync.md) from the store's node x0: up its chain by parent, each
 * node whose block_hash is not the hash at x1 gets store_payload_status INVALIDATED, until the
 * node with that hash; a zero hash stops at the first zero block_hash. With x1 0 (null), or a hash
 * the chain does not have, only the node x2 (2^64 - 1 for none) gets it. x21 start, x22 the hash,
 * x25 a node, x26 the node x2. Locals: L a node, L+8 a status, L+16 a result.
 */
LOCAL_FUNCTION lantern_node_lvh
    ENTER 32
    mov     x21, x0
    mov     x22, x1
    mov     x26, x2
    cbz     x22, 5f
    mov     x25, x21                        /* the node of the hash, up the chain */
1:  PART    x9, x10, x20, Store_blocks
    cmp     x25, x10
    b.hs    5f
    mov     x11, #BlockNode__mem
    madd    x9, x25, x11, x9
    ldp     x12, x13, [x9, #BlockNode_block_hash]
    ldp     x14, x15, [x22]
    cmp     x12, x14
    ccmp    x13, x15, #0, eq
    b.ne    2f
    ldp     x12, x13, [x9, #(BlockNode_block_hash + 16)]
    ldp     x14, x15, [x22, #16]
    cmp     x12, x14
    ccmp    x13, x15, #0, eq
    b.eq    3f
2:  ldr     x25, [x9, #BlockNode_parent]
    b       1b
3:  cmp     x21, x25                        /* found at x25: each node from x21 below it */
    b.eq    9f
    str     x21, [sp, #L]
    mov     x9, #PAYLOAD_STATUS_INVALIDATED
    str     x9, [sp, #(L + 8)]
    mov     x0, x20
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    add     x3, sp, #(L + 16)
    bl      lantern_store_payload_status
    mov     x9, #1                          /* the store changed: the head is due */
    STQ     x9, x19, Node_head_due
    PART    x9, x10, x20, Store_blocks
    mov     x11, #BlockNode__mem
    madd    x9, x21, x11, x9
    ldr     x21, [x9, #BlockNode_parent]
    b       3b
5:  cmn     x26, #1                         /* null, or not found: the node in question */
    b.eq    9f
    str     x26, [sp, #L]
    mov     x9, #PAYLOAD_STATUS_INVALIDATED
    str     x9, [sp, #(L + 8)]
    mov     x0, x20
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    add     x3, sp, #(L + 16)
    bl      lantern_store_payload_status
    mov     x9, #1                          /* the store changed: the head is due */
    STQ     x9, x19, Node_head_due
9:  LEAVE 32
END_FUNCTION lantern_node_lvh

/*
 * The bytes of engine_in: a whole HTTP response of the call in flight ends it. x21 engine_in,
 * x22 the method, x25 the scratch size, restored on return, x26 the body's ByteList, x27 a block
 * entry. Locals: L an HttpResponse (16), L+16 eof, L+24 the method, L+32 an EngineResponse (112),
 * L+144 a status, L+152 a result.
 */
LOCAL_FUNCTION lantern_node_engine_read
    ENTER (160 + NODE_CURRENT_SLOT_BYTES)
    ldr     x21, [x19, #Node_engine_in]
    add     x21, x19, x21
    ldr     x22, [x19, #Node_engine_method]
    cbz     x22, 8f                         /* no call in flight: the bytes go */
    ldr     x25, [x23]
    ldr     x9, [x21, #16]                  /* the body's ByteList at the end of scratch, as long as the bytes */
    add     x9, x9, #(24 + 7)
    and     x9, x9, #~7
    subs    x10, x25, x9
    b.lo    7f
    str     x10, [x23]
    add     x26, x23, x10
    mov     x11, #24
    stp     x9, x11, [x26]
    str     xzr, [x26, #16]
    str     xzr, [sp, #(L + 16)]
    mov     x0, x21
    add     x1, sp, #(L + 16)
    mov     x2, x26
    add     x3, sp, #L
    bl      lantern_http_parse_response
    cmp     x0, #LANTERN_HTTP_MORE
    b.eq    6f
    cbnz    x0, 7f
    ldr     x9, [x19, #Node_flags]          /* a whole response: the engine is online */
    bic     x9, x9, #NODE_FLAG_EL_OFFLINE
    str     x9, [x19, #Node_flags]
    ldr     x9, [sp, #L]                    /* HttpResponse status */
    cmp     x9, #200
    b.ne    70f
    str     x22, [sp, #(L + 24)]
    mov     x0, x26
    add     x1, sp, #(L + 24)
    add     x2, sp, #(L + 32)
    bl      lantern_engine_parse_response
    cbnz    x0, 70f
    ldr     x9, [sp, #(L + 32 + EngineResponse_error)]
    cbnz    x9, 70f
    ldr     x9, [sp, #(L + 32 + EngineResponse_id)]
    ldr     x10, [x19, #Node_engine_id]
    sub     x10, x10, #1
    cmp     x9, x10
    b.ne    70f
    mov     x0, x21
    add     x1, sp, #(L + 8)
    bl      lantern_node_engine_consume
    cmp     x22, #ENGINE_METHOD_ETH_BLOCK   /* the eth1 follower's calls: their result, with the body still in scratch */
    ccmp    x22, #ENGINE_METHOD_ETH_LOGS, #4, ne
    b.ne    43f
    mov     x0, x26
    add     x1, sp, #(L + 32)
    bl      lantern_node_eth1_answer
    str     x25, [x23]
    str     xzr, [x19, #Node_engine_method]
    b       9f
43: cmp     x22, #ENGINE_METHOD_GET_PAYLOAD /* engine_getPayload: its result, decoded with the body still in scratch */
    b.ne    44f
    mov     x0, x26
    add     x1, sp, #(L + 32)
    bl      lantern_node_produce_payload
    str     x25, [x23]
    str     xzr, [x19, #Node_engine_method]
    b       9f
44: str     x25, [x23]
    str     xzr, [x19, #Node_engine_method] /* the call ends */
    ldr     x9, [sp, #(L + 32 + EngineResponse_status)]
    cmp     x22, #ENGINE_METHOD_NEW_PAYLOAD
    b.ne    40f
    ldr     x0, [x19, #Node_engine_target]  /* engine_newPayload: its block */
    PART    x27, x10, x19, Node_blocks
    cmp     x0, x10
    b.hs    9f
    mov     x10, #NodeBlock__mem
    madd    x27, x0, x10, x27
    ldr     x10, [x27, #NodeBlock_status]
    cmp     x10, #NODE_BLOCK_EXECUTING
    b.ne    45f
    cmp     x9, #ENGINE_STATUS_VALID
    b.ne    20f
    mov     x1, #PAYLOAD_STATUS_VALID       /* VALID: the import */
    bl      lantern_node_import_now
    b       9f
45: ldr     x10, [x27, #NodeBlock_envelope_status]  /* gloas: its envelope's payload */
    cmp     x10, #NODE_ENVELOPE_EXECUTING
    b.ne    9f
    mov     x1, #PAYLOAD_STATUS_VALID       /* VALID: the import; SYNCING, ACCEPTED: an optimistic import */
    cmp     x9, #ENGINE_STATUS_VALID
    b.eq    46f
    mov     x1, #PAYLOAD_STATUS_NOT_VALIDATED
    cmp     x9, #ENGINE_STATUS_SYNCING
    ccmp    x9, #ENGINE_STATUS_ACCEPTED, #4, ne
    b.eq    46f
    mov     x0, x27                         /* INVALID, INVALID_BLOCK_HASH: the envelope is rejected */
    add     x0, x0, #NodeBlock_envelope_id
    add     x1, sp, #L
    bl      lantern_node_envelope_drop
    cbnz    x0, 974f
    ldr     x1, [sp, #L]
    cbz     x1, 974f
    mov     x0, #NODE_ACT_BYTES_FREE
    mov     x2, #0
    bl      lantern_node_ids
974:
    b       9f
46: str     x1, [sp, #L]
    str     x0, [sp, #(L + 8)]
    add     x0, sp, #L
    add     x1, x27, #NodeBlock_state_id
    add     x2, sp, #(L + 16)
    bl      lantern_node_envelope_import
    cbnz    x0, 971f
    mov     x0, #NODE_WORK_IMPORT_ENVELOPE
    ldr     x1, [sp, #(L + 16)]
    mov     x2, #0
    ldr     x3, [sp, #(L + 24)]
    ldr     x4, [sp, #(L + 8)]
    ldr     x5, [sp, #L]
    bl      lantern_node_work
971:
    b       9f
20: cmp     x9, #ENGINE_STATUS_SYNCING
    ccmp    x9, #ENGINE_STATUS_ACCEPTED, #4, ne
    b.ne    30f
    add     x0, x27, #NodeBlock_parent_root /* SYNCING, ACCEPTED: optimistic when a candidate */
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    21f
    ldp     x10, x11, [x1, #BlockNode_block_hash]
    ldp     x12, x13, [x1, #(BlockNode_block_hash + 16)]
    orr     x10, x10, x11
    orr     x12, x12, x13
    orr     x10, x10, x12
    cbnz    x10, 22f
21: mov     x0, x20
    NODE_CURRENT_SLOT (L + 160)
    ldr     x10, [x27, #NodeBlock_slot]
    add     x10, x10, #SAFE_SLOTS_TO_IMPORT_OPTIMISTICALLY
    cmp     x10, x0
    b.ls    22f
    ldr     x0, [x19, #Node_engine_target]  /* no candidate: again in a later slot */
    PART    x1, x9, x19, Node_blocks
    cmp     x0, x9
    b.hs    9f
    mov     x9, #NodeBlock__mem
    madd    x1, x0, x9, x1
    add     x0, sp, #(L + 160)
    bl      lantern_node_payload_retry
    b       9f
22: ldr     x0, [x19, #Node_engine_target]
    mov     x1, #PAYLOAD_STATUS_NOT_VALIDATED
    bl      lantern_node_import_now
    b       9f
30: mov     x10, #NODE_BLOCK_INVALID        /* INVALID, INVALID_BLOCK_HASH: the block is invalid, latestValidHash from its parent */
    str     x10, [x27, #NodeBlock_status]
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [x27, #NodeBlock_data_id]
    mov     x2, #0
    bl      lantern_node_ids
    str     xzr, [x27, #NodeBlock_data_id]
    add     x0, x27, #NodeBlock_parent_root
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    9f
    ldr     x9, [sp, #(L + 32 + EngineResponse_has_latest_valid_hash)]
    add     x1, sp, #(L + 32 + EngineResponse_latest_valid_hash)
    cmp     x9, #0
    csel    x1, xzr, x1, eq
    mov     x2, #-1
    bl      lantern_node_lvh
    b       9f
40: ldr     x10, [x19, #Node_engine_target]  /* engine_forkchoiceUpdated of a preparation: its payloadId */
    cbz     x10, 42f
    ldr     x10, [sp, #(L + 32 + EngineResponse_has_payload_id)]
    mov     x11, #NODE_PAYLOAD_NONE
    cbz     x10, 43f
    ldr     x12, [sp, #(L + 32 + EngineResponse_payload_id)]
    STQ     x12, x19, Node_payload_id
    mov     x11, #NODE_PAYLOAD_READY
43: STQ     x11, x19, Node_payload_status
42: add     x0, x19, #Node_head_root        /* engine_forkchoiceUpdated: of the head */
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    9f
    mov     x27, x0
    ldr     x9, [sp, #(L + 32 + EngineResponse_status)]
    cmp     x9, #ENGINE_STATUS_VALID
    b.ne    41f
    str     x27, [sp, #(L + 144)]
    mov     x9, #PAYLOAD_STATUS_VALID
    str     x9, [sp, #(L + 152)]
    mov     x0, x20
    add     x1, sp, #(L + 144)
    add     x2, sp, #(L + 152)
    add     x3, sp, #(L + 16)
    bl      lantern_store_payload_status
    mov     x9, #1                          /* the store changed: the head is due */
    STQ     x9, x19, Node_head_due
    b       9f
41: cmp     x9, #ENGINE_STATUS_INVALID
    ccmp    x9, #ENGINE_STATUS_INVALID_BLOCK_HASH, #4, ne
    b.ne    9f
    ldr     x9, [sp, #(L + 32 + EngineResponse_has_latest_valid_hash)]
    add     x1, sp, #(L + 32 + EngineResponse_latest_valid_hash)
    cmp     x9, #0
    csel    x1, xzr, x1, eq
    mov     x0, x27
    mov     x2, x27
    bl      lantern_node_lvh
9:  LEAVE (160 + NODE_CURRENT_SLOT_BYTES)
6:  str     x25, [x23]                      /* part of a response: more bytes */
    LEAVE (160 + NODE_CURRENT_SLOT_BYTES)
70: mov     x0, x21                         /* a failed call, its response read */
    add     x1, sp, #(L + 8)
    bl      lantern_node_engine_consume
7:  str     x25, [x23]
    bl      lantern_node_engine_failed
8:  ldr     x21, [x19, #Node_engine_in]     /* the bytes left go */
    add     x21, x19, x21
    str     xzr, [x21, #16]
    LEAVE (160 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_engine_read

/* Consume a prefix of engine bytes and slide the remaining bytes forward. */
LOCAL_FUNCTION lantern_node_engine_consume
    UNWIND_END_PROLOGUE
    ldr     x10, [x1]
    ldr     x9, [x0, #16]
    sub     x9, x9, x10
    str     x9, [x0, #16]
    cbz     x9, 4f
    add     x2, x0, #16
    add     x0, x0, #24
    add     x0, x0, x10
3:  ldrb    w12, [x0]
    strb    w12, [x2, #8]
    add     x0, x0, #1
    add     x2, x2, #1
    sub     x9, x9, #1
    cbnz    x9, 3b
4:  mov     x0, #0
    ret
END_FUNCTION lantern_node_engine_consume

/*
 * A blob of the root at x0 became NODE_BLOB_VALID: the block of that root in NODE_BLOCK_BLOBS waits
 * for its blobs again; a gloas envelope of that root in NODE_ENVELOPE_BLOBS goes on when the node
 * holds every sampled column of the root (lantern_node_envelope_go, data_available 1). Locals: the
 * root, the index, the entry.
 */
LOCAL_FUNCTION lantern_node_blob_added
    FRAME 32
    str     x0, [sp, #16]
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    9f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_BLOBS
    b.ne    1f
    NODE_AWAIT 16
    b       9f
1:  ldr     x9, [x1, #NodeBlock_envelope_status]
    cmp     x9, #NODE_ENVELOPE_BLOBS
    b.ne    9f
    stp     x0, x1, [sp, #32]
    ldr     x0, [sp, #16]
    NODE_COLUMNS_LOOKUP 16, 1
    cbz     x0, 9f
    ldr     x1, [sp, #40]
    mov     x9, #1
    str     x9, [x1, #NodeBlock_data_available]
    mov     x9, #NODE_ENVELOPE_WAITING
    str     x9, [x1, #NodeBlock_envelope_status]
    ldr     x0, [sp, #32]
    bl      lantern_node_envelope_go
9:  UNFRAME 32
END_FUNCTION lantern_node_blob_added

/*
 * Compare the previous head and the ancestor reached at or below its slot.
 * Increment the u64 reorg counter on a root change, including wraparound.
 */
LOCAL_FUNCTION lantern_node_reorg_count
    ldr     x9, [x0]
    ldr     x11, [x1]
    eor     x9, x9, x11
    ldr     x10, [x0, #8]
    ldr     x11, [x1, #8]
    eor     x10, x10, x11
    orr     x9, x9, x10
    ldr     x10, [x0, #16]
    ldr     x11, [x1, #16]
    eor     x10, x10, x11
    orr     x9, x9, x10
    ldr     x10, [x0, #24]
    ldr     x11, [x1, #24]
    eor     x10, x10, x11
    orr     x9, x9, x10
    ldr     x12, [x2]
    add     x13, x12, #1
    cmp     x9, #0
    csel    x12, x12, x13, eq
    str     x12, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_reorg_count

/*
 * The head: the root of get_head of the fork of the store's slot into the node, or a JUSTIFIED_STATE
 * work; gloas: the head node's payload status into head_status. A new root or payload status makes a
 * forkchoiceUpdated due with NODE_FLAG_ENGINE. Locals: L the node (16 bytes).
 */
LOCAL_FUNCTION lantern_node_head
    ENTER (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 16)
    LDQ     x9, x19, Node_head_due          /* only when the store changed: a work wrote it, or a new slot */
    cbnz    x9, 11f
    LDQ     x9, x19, Node_head_slot
    cmp     x9, x0
    b.eq    9f
11: STQ     xzr, x19, Node_head_due
    STQ     x0, x19, Node_head_slot
    add     x1, x19, #Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    str     xzr, [sp, #(L + 8)]             /* the payload status: 0 before gloas */
    mov     x0, x20
    mov     x1, x23
    add     x2, sp, #L
    FORK_CALL get_head
    cbz     x0, 1f
    mov     x9, #1                          /* no head: again at the next step */
    STQ     x9, x19, Node_head_due
    cmp     x0, #LANTERN_NEED_JUSTIFIED_STATE
    b.ne    9f
    NODE_JUSTIFIED
    LEAVE (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
1:  ldr     x11, [sp, #(L + 8)]          /* gloas: a new payload status of the head makes a forkchoiceUpdated due */
    LDQ     x12, x19, Node_head_status
    STQ     x11, x19, Node_head_status
    cmp     x11, x12
    b.eq    10f
    ldr     x11, [x19, #Node_flags]
    tst     x11, #NODE_FLAG_ENGINE
    b.eq    10f
    orr     x11, x11, #NODE_FLAG_FCU
    str     x11, [x19, #Node_flags]
    STQ     xzr, x19, Node_fcu_wait
10: ldr     x9, [sp, #L]
    PART    x10, x11, x20, Store_blocks
    cmp     x9, x11
    b.hs    9f
    mov     x11, #BlockNode__mem
    madd    x10, x9, x11, x10
    add     x9, x19, #Node_head_root
    ldp     x11, x12, [x9]                  /* a new head: the reorg count; with NODE_FLAG_ENGINE, a forkchoiceUpdated is due */
    ldp     x13, x14, [x10]
    cmp     x11, x13
    ccmp    x12, x14, #0, eq
    b.ne    2f
    ldp     x11, x12, [x9, #16]
    ldp     x13, x14, [x10, #16]
    cmp     x11, x13
    ccmp    x12, x14, #0, eq
    b.eq    3f
2:  str     x10, [sp, #(L + 8)]
    add     x0, x19, #Node_head_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    83f
    ldr     x9, [x1, #NodeBlock_slot]
    str     x9, [sp, #L]
    ldr     x0, [sp, #(L + 8)]
81: bl      lantern_node_find_block                 /* the new head's chain down to the old head's slot */
    cmn     x0, #1
    b.eq    83f
    ldr     x9, [x1, #NodeBlock_slot]
    ldr     x10, [sp, #L]
    cmp     x9, x10
    b.ls    82f
    add     x0, x1, #NodeBlock_parent_root
    b       81b
82: add     x0, x19, #Node_head_root
    ADDQ    x2, x19, Node_metrics + NodeMetrics_reorgs
    bl      lantern_node_reorg_count
83:
    ldr     x10, [sp, #(L + 8)]
    add     x9, x19, #Node_head_root
    ldr     x11, [x19, #Node_flags]
    tst     x11, #NODE_FLAG_ENGINE
    b.eq    3f
    orr     x11, x11, #NODE_FLAG_FCU
    str     x11, [x19, #Node_flags]
    STQ     xzr, x19, Node_fcu_wait
3:  COPY32  x9, x10
9:  LEAVE (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_head

/*
 * The event x0. x21 the event; x28 the root entry of the step's first pass for a BLOCK
 * event. Locals: L+32 a result, L+40 the index.
 */
LOCAL_FUNCTION lantern_node_event
    ENTER (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
    mov     x21, x0
    ldr     x9, [x21, #8]
    cmp     x9, #NODE_EV_TICK
    b.ne    10f
    ldr     x9, [x19, #Node_time_ms]        /* TICK: the time before it, for lantern_node_early */
    str     x9, [sp, #(L + 40)]
    ldr     x9, [x21, #16]                  /* on_tick of the fork of the new slot */
    str     x9, [x19, #Node_time_ms]
    ldr     x10, [x20, #Store_genesis_time_ms]
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    LDQ     x10, x20, Store_config + CONFIG_SLOT_DURATION_MS
    mov     x0, #0
    cbz     x10, 1f
    udiv    x0, x9, x10
1:  add     x1, x19, #Node_config
    NODE_FORK (L + (48 + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x20
    add     x1, x21, #16
    add     x2, sp, #(L + 32)
    FORK_CALL on_tick
    cbnz    x0, 9f
    ldr     x0, [sp, #(L + 40)]             /* the waiting blocks of the slots that began */
    ldr     x9, [x20, #Store_genesis_time_ms]   /* the slot of the time before the tick, 0 before genesis */
    subs    x9, x0, x9
    csel    x9, xzr, x9, lo
    LDQ     x10, x20, Store_config + CONFIG_SLOT_DURATION_MS
    cbz     x10, 778f
    udiv    x21, x9, x10
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 48)
    cmp     x0, x21
    b.ls    778f                              /* no new slot */
    mov     x9, #NodeBlock__mem
    str     x9, [sp, #(L + 64)]
    mov     x25, #0
777:
    ldp     x9, x10, [x19, #Node_blocks]
    subs    x10, x10, x25
    b.ls    778f
    str     x10, [sp, #(L + 56)]
    add     x0, x19, x9
    mov     x11, #NodeBlock__mem
    madd    x0, x25, x11, x0
    add     x0, x0, #NodeBlock_slot
    add     x1, sp, #(L + 48)
    add     x2, sp, #(L + 72)
    bl      lantern_node_early
    cbnz    x0, 778f
    ldr     x0, [sp, #(L + 72)]
    cmn     x0, #1
    b.eq    778f
    add     x0, x0, x25
    add     x25, x0, #1
    bl      lantern_node_try_import
    b       777b
778:
    mov     x0, #LANTERN_OK
9:  LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
10: cmp     x9, #NODE_EV_BLOCK
    b.ne    20f
    mov     x27, x28                        /* BLOCK: its root entry from the step's first pass */
    ldr     x9, [x27]
    cbnz    x9, 19f
    add     x0, x27, #8                     /* a known block: nothing */
    bl      lantern_node_find_block
    cmn     x0, #1
    b.ne    19f
    add     x22, x21, #NodeEvent_bytes      /* its bytes, then its entry */
    ldr     x9, [x22, #8]
    add     x25, x22, x9
    mov     x0, x22
    bl      lantern_node_put
    mov     x26, x0
    mov     x0, x19
    add     x1, sp, #(L + 40)
    bl      lantern_node_new_block
    ldr     x0, [sp, #(L + 40)]
    ldr     x9, [x19, #Node_blocks]
    add     x9, x19, x9
    mov     x11, #NodeBlock__mem
    madd    x9, x0, x11, x9
    add     x11, x27, #8
    COPY32  x9, x11
    add     x11, x9, #NodeBlock_parent_root
    add     x12, x25, #116
    ldp     x13, x14, [x12]
    stp     x13, x14, [x11]
    ldp     x13, x14, [x12, #16]
    stp     x13, x14, [x11, #16]
    add     x11, x9, #NodeBlock_parent_block_hash   /* the bid's fields, from the step's first pass */
    add     x12, x27, #40
    COPY_BID x11, x12
    ldr     x11, [x25, #100]
    str     x11, [x9, #NodeBlock_slot]
    str     x26, [x9, #NodeBlock_data_id]
    str     xzr, [x9, #NodeBlock_state_id]
    mov     x11, #NODE_BLOCK_WAITING
    str     x11, [x9, #NodeBlock_status]
    ldr     x11, [x21, #16]
    str     x11, [x9, #NodeBlock_data_available]
    str     xzr, [x9, #NodeBlock_result]
    ldr     x11, [x27, #112]                /* gloas: its bid's commitments, else 0 */
    str     x11, [x9, #NodeBlock_blobs]
    ldr     x11, [x22, #16]
    str     x11, [x9, #NodeBlock_length]
    ldr     x0, [sp, #(L + 40)]
    bl      lantern_node_try_import
19: LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
20: cmp     x9, #NODE_EV_ATTESTATION
    b.ne    30f
    add     x22, x21, #NodeEvent_bytes      /* ATTESTATION: its target checkpoint state, if made */
    ldr     x9, [x22, #16]
    cmp     x9, #(4 + 128 + 96)
    b.lo    29f
    mov     x0, x22
    bl      lantern_node_put
    mov     x26, x0
    ldr     x9, [x22, #8]
    add     x25, x22, x9
    ldr     x0, [x25, #92]
    add     x1, x25, #100
    bl      lantern_node_find_checkpoint
    mov     x9, #0
    cmn     x0, #1
    b.eq    21f
    ldr     x9, [x1, #NodeCheckpoint_state_id]
21: mov     x1, x9
    mov     x0, #NODE_WORK_ATTESTATION
    mov     x2, #0
    mov     x3, x26
    mov     x4, #0
    ldr     x5, [x21, #16]                  /* is_from_block */
    bl      lantern_node_work
29: LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
30: cmp     x9, #NODE_EV_ATTESTER_SLASHING
    b.ne    40f
    add     x0, x20, #(Store_justified_checkpoint + 8)   /* the justified root's post-state */
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    39f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    39f
    ldr     x25, [x1, #NodeBlock_state_id]
    add     x0, x21, #NodeEvent_bytes
    bl      lantern_node_put
    mov     x3, x0
    mov     x0, #NODE_WORK_ATTESTER_SLASHING
    mov     x1, x25
    mov     x2, #0
    mov     x4, #0
    mov     x5, #0
    bl      lantern_node_work
39: LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
40: cmp     x9, #NODE_EV_POW_BLOCK
    b.ne    45f
    add     x22, x21, #NodeEvent_bytes      /* POW_BLOCK: a PowBlock of the node */
    ldr     x9, [x22, #16]
    cmp     x9, #POW_BLOCK_BYTES
    b.ne    49f
    PART    x10, x11, x19, Node_pow_blocks
    mov     x12, #POW_BLOCK_BYTES
    madd    x0, x11, x12, x10
    add     x11, x11, #1
    str     x11, [x19, #(Node_pow_blocks + 8)]
    ldr     x9, [x22, #8]
    add     x1, x22, x9
    mov     x2, #POW_BLOCK_BYTES
    bl      lantern_copy
49: LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
45: cmp     x9, #NODE_EV_ENGINE
    b.ne    47f
    ldr     x9, [x21, #16]
    cbz     x9, 46f
    ldr     x9, [x19, #Node_flags]          /* ENGINE 1: the connection failed; the engine is offline */
    orr     x9, x9, #NODE_FLAG_EL_OFFLINE
    str     x9, [x19, #Node_flags]
    bl      lantern_node_engine_failed
    ldr     x9, [x19, #Node_engine_in]
    add     x9, x19, x9
    str     xzr, [x9, #16]
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
46: add     x22, x21, #NodeEvent_bytes      /* ENGINE 0: its bytes join engine_in */
    ldr     x25, [x19, #Node_engine_in]
    add     x25, x19, x25
    ldr     x9, [x25, #16]
    add     x0, x25, #24
    add     x0, x0, x9
    ldr     x10, [x22, #8]
    add     x1, x22, x10
    ldr     x2, [x22, #16]
    add     x9, x9, x2
    str     x9, [x25, #16]
    bl      lantern_copy
    bl      lantern_node_engine_read
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
47: cmp     x9, #NODE_EV_BUILDER            /* BUILDER: the answer of a builder call */
    b.ne    470f
    bl      lantern_node_builder_event
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
470: cmp    x9, #NODE_EV_DB_ARCHIVE
    b.ne    4701f
    STQ     xzr, x19, Node_archive_busy
    ldr     x9, [x21, #(32 + DbRecord_kind)]
    cbz     x9, 994f
    ldr     x9, [x21, #(32 + DbRecord_slot)]
    lsr     x9, x9, #DB_SEGMENT_SHIFT
    ldr     x10, [x21, #16]
    cmp     x9, x10
    b.ne    994f
    ldr     x9, [x19, #Node_db]
    add     x0, x19, x9
    add     x1, x21, #32
    add     x2, x21, #24
    bl      lantern_db_add
    cbnz    x0, 994f
    ldr     x9, [x21, #(32 + DbRecord_slot)]
    LDQ     x10, x19, Node_archive_first
    stp     x9, x10, [sp, #L]
    ldr     x9, [x21, #24]
    ldr     x10, [x21, #(32 + DbRecord_length)]
    stp     x9, x10, [sp, #(L + 16)]
    add     x0, sp, #L
    ADDQ    x1, x19, Node_archive_slot
    bl      lantern_node_archive_done
994:
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
4701: cmp   x9, #NODE_EV_ENR
    b.ne    471f
    mov     x0, x21                         /* ENR: a record discv5 found */
    bl      lantern_node_enr
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
471: cmp    x9, #NODE_EV_API
    b.ne    472f
    mov     x0, x21                         /* API: the answer to a request */
    bl      lantern_node_api_event
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
472: cmp    x9, #NODE_EV_API_IDENTITY
    b.ne    473f
    ADDQ    x0, x19, Node_api_identity      /* API_IDENTITY: the node keeps the texts */
    ldr     x9, [x21, #(NodeEvent_bytes + 8)]
    add     x1, x21, #NodeEvent_bytes
    add     x1, x1, x9
    mov     x2, #API_IDENTITY_SIZE
    bl      lantern_copy
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
473: cmp    x9, #NODE_EV_API_SENT
    b.ne    474f
    ldr     x0, [x21, #16]                  /* API_SENT: the next chunk of the connection's stream */
    bl      lantern_node_api_sent
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
474: cmp    x9, #NODE_EV_API_CLOSED
    b.ne    475f
    ldr     x0, [x21, #16]                  /* API_CLOSED: the connection's stream ends */
    bl      lantern_node_api_closed
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
475: cmp    x9, #NODE_EV_ENVELOPE
    b.ne    476f
    ldr     x9, [x21, #16]
    str     x9, [sp, #(L + 24)]
    add     x21, x21, #NodeEvent_bytes
    ldr     x9, [x21, #16]                  /* SignedExecutionPayloadEnvelope: its message at 100, the message's beacon_block_root 16 on */
    cmp     x9, #(100 + 80)
    b.lo    978f
    ldr     x10, [x21, #8]
    add     x10, x21, x10
    ldr     w11, [x10]
    cmp     x11, #100
    b.ne    978f
    add     x0, x10, #(100 + 16)
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    978f
    str     x0, [sp, #(L + 48)]
    mov     x22, x1
    ldr     x0, [x22, #NodeBlock_slot]
    add     x1, x19, #Node_config
    NODE_FORK (L + (48 + NODE_CURRENT_SLOT_BYTES))
    str     x0, [sp, #(L + 16)]
    ldr     x9, [x22, #NodeBlock_status]
    ldr     x10, [x22, #NodeBlock_envelope_status]
    stp     x9, x10, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 32)
    bl      lantern_node_envelope_event
    cbnz    x0, 978f
    ldr     x9, [sp, #(L + 32)]
    cbz     x9, 978f
    mov     x0, x21
    bl      lantern_node_put
    str     x0, [x22, #NodeBlock_envelope_id]
    ldr     x9, [x21, #16]
    str     x9, [x22, #NodeBlock_envelope_length]
    ldr     x9, [x19, #Node_time_ms]        /* when it joined (producePayloadAttestationData) */
    str     x9, [x22, #NodeBlock_envelope_ms]
    ldp     x9, x10, [sp, #(L + 32)]
    str     x10, [x22, #NodeBlock_data_available]
    str     x9, [x22, #NodeBlock_envelope_status]
    ldr     x0, [sp, #(L + 48)]
    bl      lantern_node_envelope_go
978:  LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
476: cmp    x9, #NODE_EV_PAYLOAD_ATTESTATION
    b.ne    50f
    add     x21, x21, #NodeEvent_bytes
    ldr     x9, [x21, #16]
    cmp     x9, #146
    b.ne    993f
    ldr     x10, [x21, #8]
    add     x10, x21, x10
    add     x0, x10, #8
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    993f
    ldr     x9, [x21, #16]
    str     x9, [sp, #L]
    ldp     x10, x11, [x1, #NodeBlock_state_id]
    stp     x10, x11, [sp, #(L + 8)]
    add     x0, sp, #L
    add     x1, sp, #(L + 24)
    bl      lantern_node_ptc_event
    cbnz    x0, 993f
    ldr     x9, [sp, #(L + 24)]
    cbz     x9, 993f
    mov     x0, x21
    bl      lantern_node_put
    mov     x3, x0
    ldp     x0, x1, [sp, #(L + 24)]
    mov     x2, #0
    mov     x4, #0
    mov     x5, #0
    bl      lantern_node_work
993:
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
50: ldr     x9, [x21, #NodeAction_work_kind]    /* WORK_DONE */
    cmp     x9, #63                         /* a work that writes the store: the head is due */
    b.hi    503f
    MOVQ    x10, NODE_HEAD_WORKS
    lsr     x10, x10, x9
    tbz     x10, #0, 503f
    mov     x10, #1
    STQ     x10, x19, Node_head_due
503:
    cmp     x9, #NODE_WORK_BLOCK_ATTESTATION     /* a block's vote done: event_votes takes 1 off */
    ccmp    x9, #NODE_WORK_BLOCK_SLASHING, #4, ne
    b.ne    501f
    LDQ     x10, x19, Node_event_votes
    sub     x10, x10, #1
    STQ     x10, x19, Node_event_votes
501: ldr    x10, [x21, #NodeEvent_result]
    cmp     x9, #NODE_WORK_IMPORT_BLOCK
    b.ne    60f
    ldr     x0, [x21, #NodeAction_target]
    PART    x22, x11, x19, Node_blocks
    cmp     x0, x11
    b.hs    59f
    mov     x11, #NodeBlock__mem
    madd    x22, x0, x11, x22
    str     x10, [x22, #NodeBlock_result]
    cmp     x10, #LANTERN_NEED_JUSTIFIED_STATE
    b.ne    51f
    NODE_JUSTIFIED                  /* the justified state, then the same import again */
    ldp     x0, x1, [x21, #NodeAction_work_kind]
    ldr     x2, [x21, #NodeAction_state_b]
    ldr     x3, [x21, #NodeAction_data]
    ldp     x4, x5, [x21, #NodeAction_target]
    bl      lantern_node_work
    ldr     x9, [x21, #NodeAction_state_c]
    str     x9, [x0, #NodeAction_state_c]
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
51: cbnz    x10, 52f
    mov     x9, #NODE_BLOCK_IMPORTED        /* imported: the block event, its light client data, its votes, then its waiting children */
    str     x9, [x22, #NodeBlock_status]
    mov     x0, x22
    bl      lantern_node_api_block_event
    mov     x0, #NODE_WORK_LC_BLOCK
    ldr     x1, [x22, #NodeBlock_state_id]
    mov     x2, #0
    ldr     x3, [x22, #NodeBlock_data_id]
    mov     x4, #0
    mov     x5, #0
    bl      lantern_node_work
    mov     x9, #NODE_LC_ID
    str     x9, [x0, #NodeAction_state_c]
    /* Attestations precede slashings. The last word holds the justified state ID. */
    add     x0, x21, #NodeEvent_root
    add     x1, sp, #L
    bl      lantern_node_votes
    cbnz    x0, 989f
    str     xzr, [sp, #(L + 16)]
981:
    ldr     x5, [sp, #(L + 16)]
    ldr     x9, [sp, #L]
    cmp     x5, x9
    b.hs    982f
    mov     x0, #NODE_WORK_BLOCK_ATTESTATION
    mov     x1, #0
    mov     x2, #0
    ldr     x3, [x22, #NodeBlock_data_id]
    mov     x4, #0
    bl      lantern_node_work
    ldr     x9, [sp, #(L + 16)]
    add     x9, x9, #1
    str     x9, [sp, #(L + 16)]
    b       981b
982:
    ldr     x9, [sp, #(L + 8)]
    cbz     x9, 989f
    add     x0, x20, #(Store_justified_checkpoint + 8)
    bl      lantern_node_find_block
    str     xzr, [sp, #(L + 24)]
    cmn     x0, #1
    b.eq    983f
    ldr     x9, [x1, #NodeBlock_state_id]
    str     x9, [sp, #(L + 24)]
983:
    str     xzr, [sp, #(L + 16)]
984:
    ldr     x5, [sp, #(L + 16)]
    ldr     x9, [sp, #(L + 8)]
    cmp     x5, x9
    b.hs    989f
    mov     x0, #NODE_WORK_BLOCK_SLASHING
    ldr     x1, [sp, #(L + 24)]
    mov     x2, #0
    ldr     x3, [x22, #NodeBlock_data_id]
    mov     x4, #0
    bl      lantern_node_work
    ldr     x9, [sp, #(L + 16)]
    add     x9, x9, #1
    str     x9, [sp, #(L + 16)]
    b       984b
989:
    NODE_IMPORT_CHILDREN
    ldr     x0, [x21, #NodeAction_target]   /* gloas: its envelope */
    bl      lantern_node_envelope_go
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
52: mov     x9, #NODE_BLOCK_INVALID         /* invalid, or of a slot after the store's: waiting (lantern_node_early); its state copy is freed */
    mov     x11, #NODE_BLOCK_WAITING
    cmp     x10, #LANTERN_INVALID_FUTURE_SLOT
    csel    x9, x11, x9, eq
    str     x9, [x22, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_INVALID
    b.ne    521f
    mov     x0, x22
    add     x0, x0, #NodeBlock_envelope_id
    add     x1, sp, #(L + 48)
    bl      lantern_node_envelope_drop
    cbnz    x0, 974f
    ldr     x1, [sp, #(L + 48)]
    cbz     x1, 974f
    mov     x0, #NODE_ACT_BYTES_FREE
    mov     x2, #0
    bl      lantern_node_ids
974:
521:
    mov     x0, #NODE_ACT_STATE_FREE
    ldr     x1, [x22, #NodeBlock_state_id]
    mov     x2, #0
    bl      lantern_node_ids
    str     xzr, [x22, #NodeBlock_state_id]
59: LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
60: cmp     x9, #NODE_WORK_IMPORT_ENVELOPE  /* IMPORT_ENVELOPE: its entry */
    b.ne    600f
    ldr     x0, [x21, #NodeAction_target]
    mov     x1, x10
    bl      lantern_node_envelope_done
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
600: cmp    x9, #NODE_WORK_PTC_MESSAGE      /* PTC_MESSAGE: its bytes go */
    b.eq    71f
    cmp     x9, #NODE_WORK_LC_HEAD          /* the light client events of a new latest update */
    b.ne    601f
    bl      lantern_node_lc_head_done
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
601: cmp    x9, #NODE_WORK_LC_BLOCK
    b.ne    603f
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
603: cmp    x9, #NODE_WORK_LC_SERVE         /* the light client answer to its stream */
    b.ne    604f
    bl      lantern_node_lc_served
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
604: cmp    x9, #NODE_WORK_LC_GOSSIP        /* the light client gossip: a message's validation, a publish */
    b.ne    605f
    bl      lantern_node_lc_validated
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
605: cmp    x9, #NODE_WORK_LC_PUBLISH
    b.ne    602f
    bl      lantern_node_lc_published
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
602: cmp    x9, #NODE_WORK_JUSTIFIED_STATE
    b.ne    61f
    ldr     x9, [x19, #Node_flags]
    bic     x9, x9, #NODE_FLAG_JUSTIFIED_PENDING
    str     x9, [x19, #Node_flags]
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
61: cmp     x9, #NODE_WORK_ATTESTATION
    b.ne    62f
    cmp     x10, #LANTERN_NEED_TARGET_STATE
    b.ne    70f
    ldr     x0, [x21, #NodeEvent_checkpoint]    /* the target state, then the same attestation again */
    add     x1, x21, #(NodeEvent_checkpoint + 8)
    bl      lantern_node_checkpoint_state
    cbz     x0, 71f
    mov     x1, x0
    mov     x0, #NODE_WORK_ATTESTATION
    ldr     x2, [x21, #NodeAction_state_b]
    ldr     x3, [x21, #NodeAction_data]
    ldp     x4, x5, [x21, #NodeAction_target]
    bl      lantern_node_work
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
62: cmp     x9, #NODE_WORK_BLOCK_ATTESTATION   /* BLOCK_ATTESTATION: with NEED_TARGET_STATE, the target state, then again */
    b.ne    622f
    cmp     x10, #LANTERN_NEED_TARGET_STATE
    b.ne    79f
    ldr     x0, [x21, #NodeEvent_checkpoint]
    add     x1, x21, #(NodeEvent_checkpoint + 8)
    bl      lantern_node_checkpoint_state
    cbz     x0, 79f
    mov     x1, x0
    mov     x0, #NODE_WORK_BLOCK_ATTESTATION
    ldr     x2, [x21, #NodeAction_state_b]
    ldr     x3, [x21, #NodeAction_data]
    ldp     x4, x5, [x21, #NodeAction_target]
    bl      lantern_node_work
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
622: cmp    x9, #NODE_WORK_GOSSIP_VOTE         /* GOSSIP_VOTE: the target state; a future slot waits; else the entry goes */
    b.ne    623f
    cmp     x10, #LANTERN_NEED_TARGET_STATE
    b.ne    6221f
    ldr     x0, [x21, #NodeEvent_checkpoint]
    add     x1, x21, #(NodeEvent_checkpoint + 8)
    bl      lantern_node_checkpoint_state
    cbz     x0, 6221f
    mov     x1, x0
    mov     x0, #NODE_WORK_GOSSIP_VOTE
    ldr     x2, [x21, #NodeAction_state_b]
    ldr     x3, [x21, #NodeAction_data]
    ldp     x4, x5, [x21, #NodeAction_target]
    bl      lantern_node_work
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
6221: ldr   x0, [x21, #NodeAction_target]
    NODE_LOOKUP lantern_node_find_message, Node_messages, NodeMessage__mem, (L + 48), 79f
    mov     x22, x1
    ldr     x10, [x21, #NodeEvent_result]
    cmp     x10, #LANTERN_INVALID_FUTURE_SLOT
    b.ne    6222f
    mov     x9, #NODE_MESSAGE_VOTE
    str     x9, [x22, #NodeMessage_state]
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
6222: mov   x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [x22, #NodeMessage_data_id]
    mov     x2, #0
    bl      lantern_node_ids
    mov     x0, x22
    bl      lantern_node_drop_message
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
623: cmp    x9, #NODE_WORK_SERVE               /* SERVE: the chunk to its stream, then the next block or the close */
    b.ne    63f
    ldr     x0, [x21, #NodeAction_target]
    NODE_LOOKUP lantern_node_find_stream, Node_streams, 0, (L + 48), 69f
    mov     x22, x1
    ldr     x9, [x21, #NodeEvent_result]
    cbnz    x9, 68f
    ldr     x25, [x21, #(NodeEvent_chunk + 16)]
    add     x0, x25, #(32 + 7)
    and     x0, x0, #~7
    str     x0, [sp, #(L + 32)]
    bl      lantern_node_out
    cbz     x0, 68f
    ldr     x9, [sp, #(L + 32)]
    mov     x10, #LIBP2P_EVENT_STREAM_WRITE
    stp     x9, x10, [x0]
    ldr     x10, [x22, #NodeStream_handle]
    stp     x10, x25, [x0, #16]
    add     x0, x0, #32
    add     x1, x21, #(NodeEvent_chunk + 24)
    mov     x2, x25
    bl      lantern_copy
    ldr     x9, [x22, #NodeStream_next]
    add     x9, x9, #1
    str     x9, [x22, #NodeStream_next]
    ldr     x10, [x22, #(NodeStream_list + 16)]
    lsr     x10, x10, #3
    cmp     x9, x10
    b.hs    67f
    mov     x9, #NODE_STREAM_SERVE
    str     x9, [x22, #NodeStream_state]
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
67: mov     x0, #LIBP2P_EVENT_STREAM_CLOSE
    ldr     x1, [x22, #NodeStream_handle]
    bl      lantern_node_out_handle
    mov     x0, x22
    bl      lantern_node_drop_stream
69: LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
68: mov     x0, #LIBP2P_EVENT_STREAM_RESET     /* no chunk, or no room for it: a reset */
    ldr     x1, [x22, #NodeStream_handle]
    bl      lantern_node_out_handle
    mov     x0, x22
    bl      lantern_node_drop_stream
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
63: cmp     x9, #NODE_WORK_GOSSIP              /* GOSSIP: the VALIDATION, then a valid block to import */
    b.ne    75f
    mov     x0, #LIBP2P_ACCEPT
    mov     x11, #LIBP2P_IGNORE
    mov     x12, #LIBP2P_REJECT
    cmp     x10, #LANTERN_GOSSIP_REJECT
    csel    x11, x12, x11, eq
    cmp     x10, #LANTERN_VALID
    csel    x25, x0, x11, eq
    ldr     x9, [x21, #NodeAction_target]      /* a valid local message (node.md, Local messages): with NODE_FLAG_SUBSCRIBED its publish, its bytes in the event */
    tbz     x9, #63, 631f
    cmp     x25, #LIBP2P_ACCEPT
    b.ne    631f
    ldr     x9, [x19, #Node_flags]
    tbz     x9, #2, 631f
    ldr     x0, [x21, #NodeAction_arg]
    and     x0, x0, #255
    add     x1, x21, #NodeEvent_chunk
    mov     x2, #0
    bl      lantern_node_publish
631: ldr    x0, [x21, #NodeAction_target]
    mov     x1, x25
    bl      lantern_node_validation
    add     x0, x21, #NodeAction_state_b
    ADDQ    x1, x19, Node_gossip_states
    add     x2, sp, #(L + 48)
    bl      lantern_node_gossip_state_done
    cbnz    x0, 64f
    ldr     x1, [sp, #(L + 48)]
    cbz     x1, 64f
    mov     x0, #NODE_ACT_STATE_FREE
    mov     x2, #0
    bl      lantern_node_ids
64: ldr     x0, [x21, #NodeAction_target]
    NODE_LOOKUP lantern_node_find_message, Node_messages, NodeMessage__mem, (L + 48), 66f
    mov     x22, x1
    cmp     x25, #LIBP2P_ACCEPT
    b.ne    65f
    mov     x0, x20                         /* the event of an operation (node.md, The events), before its bytes go */
    NODE_CURRENT_SLOT (L + 48)
    add     x1, x19, #Node_config
    NODE_FORK (L + (48 + NODE_CURRENT_SLOT_BYTES))
    ldr     x1, [x22, #NodeMessage_topic]
    stp     x0, x1, [sp, #(L + 48)]
    add     x0, sp, #(L + 48)
    add     x1, sp, #(L + 64)
    bl      lantern_node_op_fork
    ldr     x2, [sp, #(L + 64)]
    ldr     x0, [x22, #NodeMessage_topic]
    ldr     x1, [x21, #NodeAction_data]
    bl      lantern_node_op_event
    ldr     x9, [x22, #NodeMessage_topic]   /* a block: its block_gossip event */
    cmp     x9, #GOSSIP_BEACON_BLOCK
    b.ne    638f
    mov     x0, #API_TOPIC_BLOCK_GOSSIP
    add     x1, x21, #NodeEvent_root
    ldr     x2, [x22, #NodeMessage_slot]
    mov     x3, #0
    mov     x4, #0
    bl      lantern_node_api_root_event
638: mov    x0, x20                         /* an operation of the pool keeps its bytes there too */
    NODE_CURRENT_SLOT (L + 48)
    add     x1, x19, #Node_config
    NODE_FORK (L + (48 + NODE_CURRENT_SLOT_BYTES))
    ldr     x1, [x22, #NodeMessage_topic]
    stp     x0, x1, [sp, #(L + 48)]
    add     x0, sp, #(L + 48)
    add     x1, sp, #(L + 64)
    bl      lantern_node_op_fork
    ldr     x3, [sp, #(L + 64)]
    ldr     x0, [x22, #NodeMessage_topic]
    ldr     x1, [x21, #NodeAction_data]
    ldr     x2, [x22, #NodeMessage_length]
    ldp     x4, x5, [x21, #NodeEvent_root]  /* an attestation: its slot, committee index and member */
    ldr     x6, [x21, #(NodeEvent_root + 16)]
    cmp     x0, #GOSSIP_EXECUTION_PAYLOAD_BID  /* a bid or a PTC message: its slot, a bid its value */
    ccmp    x0, #GOSSIP_PAYLOAD_ATTESTATION_MESSAGE, #4, ne
    b.ne    6385f
    ldr     x4, [x22, #NodeMessage_slot]
    ldr     x5, [x21, #NodeEvent_index]
    mov     x6, #0
6385: cmp   x0, #GOSSIP_PROPOSER_PREFERENCES  /* preferences: its proposal_slot, its dependent_root */
    b.ne    6381f
    ldr     x4, [x21, #NodeEvent_index]
    mov     x5, #0
    mov     x6, #0
    add     x7, x22, #NodeMessage_parent_root
6381: bl    lantern_node_pool_add
    ldr     x9, [x22, #NodeMessage_topic]   /* a PTC message: on_payload_attestation_message with its block's post-state */
    cmp     x9, #GOSSIP_PAYLOAD_ATTESTATION_MESSAGE
    b.ne    6382f
    str     x0, [sp, #(L + 40)]
    add     x0, x22, #NodeMessage_parent_root
    bl      lantern_node_post_state
    mov     x1, x0
    cbz     x1, 6383f
    mov     x0, #NODE_WORK_PTC_MESSAGE      /* the work frees the bytes the pool does not hold */
    mov     x2, #0
    ldr     x3, [x21, #NodeAction_data]
    mov     x4, #0
    mov     x5, #0
    bl      lantern_node_work
    b       6384f
6383: ldr   x9, [sp, #(L + 40)]
    cbz     x9, 65f
6384: mov   x0, x22
    bl      lantern_node_drop_message
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
6382: cbz   x0, 639f
    ldr     x9, [x22, #NodeMessage_topic]
    cmp     x9, #GOSSIP_ATTESTER_SLASHING
    b.eq    639f
    mov     x0, x22
    bl      lantern_node_drop_message
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
639: ldr    x9, [x22, #NodeMessage_topic]
    cmp     x9, #GOSSIP_BEACON_AGGREGATE_AND_PROOF
    b.ne    640f
    PART    x10, x11, x19, Node_messages    /* a valid aggregate: kept for its vote, with half the part free */
    ldr     x12, [x19, #Node_blobs]
    ldr     x13, [x19, #Node_messages]
    sub     x12, x12, x13
    mov     x13, #NodeMessage__mem
    udiv    x12, x12, x13
    lsl     x11, x11, #1
    cmp     x11, x12
    b.hs    65f
    mov     x9, #NODE_MESSAGE_VOTE
    str     x9, [x22, #NodeMessage_state]
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
640: cmp    x9, #GOSSIP_ATTESTER_SLASHING
    b.ne    641f
    ldr     x1, [x21, #NodeAction_state_c]     /* a valid attester slashing keeps the bytes: on_attester_slashing with the justified root's state */
    cbz     x1, 65f
    mov     x0, #NODE_WORK_ATTESTER_SLASHING
    mov     x2, #0
    ldr     x3, [x21, #NodeAction_data]
    mov     x4, #0
    mov     x5, #0
    bl      lantern_node_work
    mov     x0, x22
    bl      lantern_node_drop_message
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
641: cmp    x9, #GOSSIP_BEACON_BLOCK
    b.ne    642f
    add     x0, x21, #NodeEvent_root           /* a new block keeps the bytes */
    bl      lantern_node_find_block
    cmn     x0, #1
    b.ne    65f
    mov     x0, x19
    add     x1, sp, #(L + 40)
    bl      lantern_node_new_block
    ldr     x0, [sp, #(L + 40)]
    ldr     x9, [x19, #Node_blocks]
    add     x9, x19, x9
    mov     x11, #NodeBlock__mem
    madd    x9, x0, x11, x9
    add     x11, x21, #NodeEvent_root
    COPY32  x9, x11
    add     x11, x9, #NodeBlock_parent_root
    add     x12, x22, #NodeMessage_parent_root
    COPY32  x11, x12
    add     x11, x9, #NodeBlock_parent_block_hash
    add     x12, x21, #NodeEvent_hash
    COPY_BID x11, x12
    ldr     x11, [x22, #NodeMessage_slot]
    str     x11, [x9, #NodeBlock_slot]
    ldr     x11, [x21, #NodeAction_data]
    str     x11, [x9, #NodeBlock_data_id]
    str     xzr, [x9, #NodeBlock_state_id]
    mov     x11, #NODE_BLOCK_WAITING
    str     x11, [x9, #NodeBlock_status]
    str     xzr, [x9, #NodeBlock_data_available]
    str     xzr, [x9, #NodeBlock_result]
    ldr     x11, [x21, #NodeEvent_index]
    str     x11, [x9, #NodeBlock_blobs]
    ldr     x11, [x22, #NodeMessage_length]
    str     x11, [x9, #NodeBlock_length]
    mov     x0, x22
    bl      lantern_node_drop_message
    ldr     x0, [sp, #(L + 40)]
    NODE_AWAIT (L + (48 + NODE_CURRENT_SLOT_BYTES))
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
642: cmp    x9, #GOSSIP_EXECUTION_PAYLOAD      /* a valid envelope: to its block's entry */
    b.ne    644f
    add     x0, x21, #NodeEvent_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    65f
    stp     x0, x1, [sp, #(L + 48)]
    ldr     x0, [x1, #NodeBlock_blobs]
    str     x0, [sp, #(L + 16)]
    cbz     x0, 974f
    add     x0, x21, #NodeEvent_root
    NODE_COLUMNS_LOOKUP L, 1
974: str    x0, [sp, #(L + 24)]
    ldr     x11, [sp, #(L + 56)]
    ldr     x9, [x11, #NodeBlock_status]
    ldr     x10, [x11, #NodeBlock_envelope_status]
    stp     x9, x10, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 32)
    bl      lantern_node_envelope_gossip
    cbnz    x0, 65f
    ldr     x9, [sp, #(L + 32)]
    cbz     x9, 65f
    ldr     x11, [sp, #(L + 56)]
    ldr     x9, [x21, #NodeAction_data]
    str     x9, [x11, #NodeBlock_envelope_id]
    ldr     x9, [x22, #NodeMessage_length]
    str     x9, [x11, #NodeBlock_envelope_length]
    ldr     x9, [x19, #Node_time_ms]
    str     x9, [x11, #NodeBlock_envelope_ms]
    ldp     x9, x10, [sp, #(L + 32)]
    str     x9, [x11, #NodeBlock_envelope_status]
    str     x10, [x11, #NodeBlock_data_available]
    cbz     x10, 975f
    ldr     x0, [sp, #(L + 48)]
    bl      lantern_node_envelope_go
975: mov    x0, x22
    bl      lantern_node_drop_message
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
644: cmp    x9, #GOSSIP_BLOB_SIDECAR           /* a new valid sidecar keeps the bytes */
    b.eq    643f
    cmp     x9, #GOSSIP_DATA_COLUMN_SIDECAR    /* a column sidecar: of a column the node samples */
    b.ne    65f
    ldr     x0, [x21, #NodeEvent_index]
    bl      lantern_node_sampled
    cbz     x0, 65f
643: add    x0, x21, #NodeEvent_root
    ldr     x1, [x21, #NodeEvent_index]
    NODE_BLOB_LOOKUP (L + 48)
    cbnz    x0, 65f
    bl      lantern_node_new_blob
    mov     x9, x1
    add     x11, x21, #NodeEvent_root
    COPY32  x9, x11
    ldr     x11, [x21, #NodeEvent_index]
    str     x11, [x9, #NodeBlob_index]
    ldr     x11, [x22, #NodeMessage_slot]
    str     x11, [x9, #NodeBlob_slot]
    ldr     x11, [x21, #NodeAction_data]
    str     x11, [x9, #NodeBlob_data_id]
    mov     x11, #NODE_BLOB_VALID
    str     x11, [x9, #NodeBlob_status]
    ldr     x11, [x22, #NodeMessage_length]
    str     x11, [x9, #NodeBlob_length]
    mov     x0, x22
    bl      lantern_node_drop_message
    add     x0, x21, #NodeEvent_root
    bl      lantern_node_blob_added
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
65: mov     x0, x22
    bl      lantern_node_drop_message
66: mov     x0, #NODE_ACT_BYTES_FREE           /* else its bytes go */
    ldr     x1, [x21, #NodeAction_data]
    mov     x2, #0
    bl      lantern_node_ids
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
75: cmp     x9, #NODE_WORK_BACKFILL            /* BACKFILL: a block of the backfill, checked */
    b.ne    751f
    ldr     x0, [x21, #NodeAction_target]
    PART    x9, x11, x19, Node_blocks
    cmp     x0, x11
    b.hs    79f
    mov     x12, #NodeBlock__mem
    madd    x22, x0, x12, x9
    ldr     x9, [x22, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_BF_CHECKING
    b.ne    79f
    cbnz    x10, 76f
    add     x9, x21, #NodeEvent_root
    COPY32  x22, x9
    add     x9, x21, #NodeEvent_hash
    add     x10, x22, #NodeBlock_parent_block_hash
    COPY_BID x10, x9
    ldr     x9, [x21, #NodeEvent_index]
    str     x9, [x22, #NodeBlock_blobs]
    mov     x9, #NODE_BLOCK_BACKFILL
    str     x9, [x22, #NodeBlock_status]
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
751: cmp    x9, #NODE_WORK_SYNC_BLOCK          /* SYNC_BLOCK: the root of a block of a response */
    b.ne    77f
    ldr     x0, [x21, #NodeAction_target]
    PART    x9, x11, x19, Node_blocks
    cmp     x0, x11
    b.hs    79f
    mov     x12, #NodeBlock__mem
    madd    x22, x0, x12, x9
    str     x0, [sp, #(L + 40)]
    ldr     x9, [x22, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_HASHING
    b.ne    79f
    cbnz    x10, 76f
    add     x0, x21, #NodeEvent_root           /* a new root: the block waits for its parent */
    bl      lantern_node_find_block
    cmn     x0, #1
    b.ne    76f
    add     x9, x21, #NodeEvent_root           /* a new root: the block waits for its blobs, then its parent */
    COPY32  x22, x9
    add     x9, x21, #NodeEvent_hash
    add     x10, x22, #NodeBlock_parent_block_hash
    COPY_BID x10, x9
    ldr     x9, [x21, #NodeEvent_index]
    str     x9, [x22, #NodeBlock_blobs]
    str     xzr, [x22, #NodeBlock_data_available]
    ldr     x0, [sp, #(L + 40)]
    NODE_AWAIT (L + (48 + NODE_CURRENT_SLOT_BYTES))
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
76: mov     x9, #NODE_BLOCK_INVALID            /* not a block, or a known root: invalid, its bytes go */
    str     x9, [x22, #NodeBlock_status]
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [x22, #NodeBlock_data_id]
    mov     x2, #0
    bl      lantern_node_ids
    str     xzr, [x22, #NodeBlock_data_id]
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
77: cmp     x9, #NODE_WORK_BLOB                /* BLOB: a sidecar of a response, checked */
    b.ne    85f
    ldr     x0, [x21, #NodeAction_target]
    PART    x9, x11, x19, Node_blobs
    cmp     x0, x11
    b.hs    79f
    mov     x12, #NodeBlob__mem
    madd    x22, x0, x12, x9
    ldr     x9, [x22, #NodeBlob_status]
    cmp     x9, #NODE_BLOB_VERIFYING
    b.ne    79f
    cbnz    x10, 78f
    ldr     x0, [x22, #NodeBlob_slot]          /* fulu: a column the node samples */
    add     x1, x19, #Node_config
    NODE_FORK (L + (48 + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_FULU
    b.lo    771f
    ldr     x0, [x22, #NodeBlob_index]
    bl      lantern_node_sampled
    cbz     x0, 78f
771: add    x0, x21, #NodeEvent_root           /* valid, and not held yet: the entry takes the root */
    ldr     x1, [x22, #NodeBlob_index]
    NODE_BLOB_LOOKUP (L + 48)
    cbnz    x0, 78f
    add     x9, x21, #NodeEvent_root
    COPY32  x22, x9
    mov     x9, #NODE_BLOB_VALID
    str     x9, [x22, #NodeBlob_status]
    mov     x0, x22
    bl      lantern_node_blob_added
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
78: mov     x0, #NODE_ACT_BYTES_FREE           /* not valid, or held: its bytes go, and the entry is free */
    ldr     x1, [x22, #NodeBlob_data_id]
    mov     x2, #0
    bl      lantern_node_ids
    mov     x9, #-1
    stp     x9, x9, [x22]
    stp     x9, x9, [x22, #16]
    str     x9, [x22, #NodeBlob_slot]
    str     xzr, [x22, #NodeBlob_data_id]
    mov     x9, #NODE_BLOB_FREE
    str     x9, [x22, #NodeBlob_status]
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
85: cmp     x9, #NODE_WORK_NEW_PAYLOAD         /* NEW_PAYLOAD, FORKCHOICE, PREPARE_PAYLOAD: the request to the execution engine */
    ccmp    x9, #NODE_WORK_FORKCHOICE, #4, ne
    ccmp    x9, #NODE_WORK_PREPARE_PAYLOAD, #4, ne
    ccmp    x9, #NODE_WORK_GET_PAYLOAD, #4, ne
    b.ne    701f
    cbnz    x10, 87f
    cmp     x9, #NODE_WORK_PREPARE_PAYLOAD     /* a preparation: its proposer; its call updates the fork choice too */
    b.ne    851f
    ldr     x11, [x19, #Node_flags]
    bic     x11, x11, #NODE_FLAG_FCU
    str     x11, [x19, #Node_flags]
    ldr     x11, [x21, #NodeEvent_index]
    STQ     x11, x19, Node_payload_proposer
    mov     x11, #NODE_PAYLOAD_SENT
    STQ     x11, x19, Node_payload_status
    ldr     x11, [x21, #NodeEvent_checkpoint]
    STQ     x11, x19, Node_payload_full
    ldr     x11, [x21, #NodeAction_target]  /* its payload_attributes text, after the request: to the topic's entries */
    tbz     x11, #1, 851f
    ldr     x11, [x21, #NodeEvent_chunk]
    add     x12, x11, #NodeEvent_chunk
    ldr     x13, [x21]
    cmp     x13, x12
    b.ls    851f
    add     x0, x21, x12
    mov     x1, #API_TOPIC_PAYLOAD_ATTRIBUTES
    bl      lantern_node_api_events
851:
    ldr     x25, [x21, #(NodeEvent_chunk + 16)]
    add     x1, x25, #(48 + 7)
    and     x1, x1, #~7
    mov     x0, #NODE_ACT_ENGINE
    bl      lantern_node_act
    str     xzr, [x0, #16]
    ldr     x9, [x0]
    sub     x9, x9, #24
    mov     x10, #24
    stp     x9, x10, [x0, #24]
    str     x25, [x0, #40]
    add     x0, x0, #48
    add     x1, x21, #(NodeEvent_chunk + 24)
    mov     x2, x25
    bl      lantern_copy
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
87: str     xzr, [x19, #Node_engine_method]    /* no request: the call ends */
    ldr     x9, [x21, #NodeAction_work_kind]
    cmp     x9, #NODE_WORK_PREPARE_PAYLOAD
    b.ne    870f
    STQ     xzr, x19, Node_payload_status
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
870: cmp    x9, #NODE_WORK_GET_PAYLOAD
    b.ne    871f
    ldr     x0, [x21, #NodeAction_target]
    PART    x9, x10, x19, Node_api
    cmp     x0, x10
    b.hs    972f
    mov     x10, #NodeApi__mem
    madd    x22, x0, x10, x9
    mov     x0, x22
    add     x1, sp, #L
    bl      lantern_node_produce_fail_at
    cbnz    x0, 972f
    ldr     x1, [sp, #L]
    cbz     x1, 972f
    mov     x0, x22
    bl      lantern_node_produce_fail
972:
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
871: cmp    x9, #NODE_WORK_NEW_PAYLOAD
    b.ne    79f
    ldr     x0, [x21, #NodeAction_target]
    PART    x22, x11, x19, Node_blocks
    cmp     x0, x11
    b.hs    79f
    mov     x11, #NodeBlock__mem
    madd    x22, x0, x11, x22
    ldr     x11, [x22, #NodeBlock_status]
    cmp     x11, #NODE_BLOCK_EXECUTING
    b.ne    872f
    cmp     x10, #LANTERN_NO_PAYLOAD
    b.ne    88f
    mov     x1, #PAYLOAD_STATUS_VALID          /* no payload: the import */
    bl      lantern_node_import_now
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
88: mov     x9, #NODE_BLOCK_INVALID
    str     x9, [x22, #NodeBlock_status]
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [x22, #NodeBlock_data_id]
    mov     x2, #0
    bl      lantern_node_ids
    str     xzr, [x22, #NodeBlock_data_id]
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
872: ldr    x11, [x22, #NodeBlock_envelope_status]  /* gloas: an envelope whose request fails is rejected */
    cmp     x11, #NODE_ENVELOPE_EXECUTING
    b.ne    79f
    mov     x0, x22
    add     x0, x0, #NodeBlock_envelope_id
    add     x1, sp, #(L + 48)
    bl      lantern_node_envelope_drop
    cbnz    x0, 974f
    ldr     x1, [sp, #(L + 48)]
    cbz     x1, 974f
    mov     x0, #NODE_ACT_BYTES_FREE
    mov     x2, #0
    bl      lantern_node_ids
974:
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
701: cmp    x9, #NODE_WORK_API_ENCODE          /* API_ENCODE: the response to its connection */
    b.ne    702f
    mov     x0, x21
    bl      lantern_node_api_done
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
702: cmp    x9, #NODE_WORK_API_CHUNK           /* API_CHUNK: the chunk to its connection */
    b.ne    703f
    mov     x0, x21
    bl      lantern_node_api_chunk_done
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
703: cmp    x9, #NODE_WORK_API_LOOKUP          /* API_LOOKUP: the answer for the slot it found */
    b.ne    704f
    mov     x0, x21
    bl      lantern_node_api_lookup_done
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
704: cmp    x9, #NODE_WORK_API_EVENT           /* API_EVENT: the text to the streams of its topic */
    b.ne    705f
    mov     x0, x21
    bl      lantern_node_api_event_done
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
705: cmp    x9, #NODE_WORK_API_SUBMIT          /* API_SUBMIT: the operations to the pool and out, then the answer */
    b.ne    706f
    mov     x0, x21
    bl      lantern_node_api_submit_done
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
706: cmp    x9, #NODE_WORK_POOL_CHECK          /* POOL_CHECK: the entry stays, or goes */
    b.ne    707f
    ldr     x9, [x21, #NodeAction_target]
    PART    x10, x11, x19, Node_pool
    cmp     x9, x11
    b.hs    7061f
    mov     x12, #NodePool__mem
    madd    x22, x9, x12, x10
    mov     x0, x21
    mov     x1, x22
    add     x2, sp, #(L + 48)
    bl      lantern_node_pool_check_done
    cbnz    x0, 7061f
    ldr     x9, [sp, #(L + 48)]
    cbz     x9, 7061f
    add     x0, x21, #NodeAction_target
    ADDQ    x1, x19, (Node_pool + 8)
    LDQ     x2, x19, Node_pool
    add     x2, x19, x2
    add     x3, sp, #(L + 48)
    bl      lantern_node_pool_drop
    cbnz    x0, 7061f
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [sp, #(L + 48)]
    mov     x2, #0
    bl      lantern_node_ids
7061:
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
707: cmp    x9, #NODE_WORK_PRODUCE_CHECK       /* the works of block production: their entry goes on */
    ccmp    x9, #NODE_WORK_PRODUCE_FOLD, #4, ne
    ccmp    x9, #NODE_WORK_PRODUCE_BLOCK, #4, ne
    b.eq    7071f
    cmp     x9, #NODE_WORK_PRODUCE_BID
    b.eq    7071f
    cmp     x9, #NODE_WORK_PRODUCE_ETH1
    b.ne    708f
7071:
    mov     x0, x21
    bl      lantern_node_produce_done
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
708: cmp    x9, #NODE_WORK_ETH1_CHECK         /* ETH1_CHECK: the follower runs while the bridge is open */
    b.ne    7081f
    ldr     x9, [x21, #NodeEvent_index]
    mov     x10, #2
    mov     x11, #1
    cmp     x9, #0
    csel    x10, x11, x10, ne
    STQ     x10, x19, Node_eth1_state
    ldr     x9, [x21, #NodeEvent_checkpoint]
    STQ     x9, x19, Node_eth1_deposit_index
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
7081: cmp   x9, #NODE_WORK_RECONSTRUCT      /* RECONSTRUCT: its sidecars go out, or it failed */
    b.ne    7086f
    ldr     x9, [x21, #NodeEvent_result]
    cbnz    x9, 7087f
    mov     x9, #2
    STQ     x9, x19, Node_recon_state
    STQ     xzr, x19, Node_recon_next
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
7087: mov   x0, #NODE_ACT_BYTES_FREE
    LDQ     x1, x19, Node_recon_buffer
    mov     x2, #0
    bl      lantern_node_ids
    ADDQ    x0, x19, Node_recon_failed
    ADDQ    x1, x19, Node_recon_root
    COPY32  x0, x1
    STQ     xzr, x19, Node_recon_state
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
7086: cmp   x9, #NODE_WORK_CUSTODY          /* CUSTODY: custody_need, when more */
    b.ne    7084f
    ldr     x9, [x21, #NodeEvent_index]
    LDQ     x10, x19, Node_custody_need
    cmp     x9, x10
    b.ls    7085f
    STQ     x9, x19, Node_custody_need
7085: LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
7084: cmp   x9, #NODE_WORK_ARCHIVE_LOAD       /* ARCHIVE_LOAD of the replay's copy: the replay goes on, or ends (2) */
    b.ne    7082f
    ldr     x9, [x21, #NodeAction_state_a]
    LDQ     x10, x19, Node_replay_copy
    cbz     x10, 7083f
    cmp     x9, x10
    b.ne    7083f
    ldr     x9, [x21, #NodeEvent_result]
    cmp     x9, #LANTERN_VALID
    mov     x10, #2
    csel    x10, xzr, x10, eq
    STQ     x10, x19, Node_replay_loading
7083: LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
7082: sub   x10, x9, #NODE_WORK_PUBLISH_DECODE /* the works of block publishing: their entry goes on */
    cmp     x10, #(NODE_WORK_PUBLISH_SIDECAR - NODE_WORK_PUBLISH_DECODE)
    b.hi    70f
    mov     x0, x21
    bl      lantern_node_publish_done
    LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
70: cmp     x9, #NODE_WORK_ATTESTATION         /* done with an attestation or a slashing: free its bytes */
    ccmp    x9, #NODE_WORK_ATTESTER_SLASHING, #4, ne
    b.ne    79f
71: mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [x21, #NodeAction_data]
    mov     x2, #0
    bl      lantern_node_ids
79: LEAVE (NODE_FORK_LOCALS + 48 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_event

/* ------------------------------------------------------------ libp2p */

/* x0 = room for an event of x0 bytes at the end of the node's queued libp2p events, its size written, or 0. Uses x9-x12. */
LOCAL_FUNCTION lantern_node_out
    UNWIND_END_PROLOGUE
    P2P_OUT x9
    ldr     x10, [x9, #16]
    ldr     x11, [x9]
    sub     x11, x11, #24
    sub     x11, x11, x10
    cmp     x11, x0
    b.lo    1f
    add     x12, x9, #24
    add     x12, x12, x10
    add     x10, x10, x0
    str     x10, [x9, #16]
    str     x0, [x12]
    mov     x0, x12
    ret
1:  mov     x0, #0
    ret
END_FUNCTION lantern_node_out

/* A queued libp2p event of kind x0 with the handle x1: DISCONNECT, STREAM_CLOSE or STREAM_RESET. */
LOCAL_FUNCTION lantern_node_out_handle
    FRAME 16
    stp     x0, x1, [sp, #16]
    mov     x0, #24
    bl      lantern_node_out
    cbz     x0, 1f
    ldp     x9, x10, [sp, #16]
    stp     x9, x10, [x0, #8]
1:  UNFRAME 16
END_FUNCTION lantern_node_out_handle

/* Consume a prefix of complete outgoing events and slide the remaining bytes forward. */
LOCAL_FUNCTION lantern_node_out_consume
    UNWIND_END_PROLOGUE
    ldr     x11, [x1]
    ldr     x9, [x0, #16]
    mov     x10, #0
1:  cbz     x11, 2f
    cmp     x10, x9
    b.eq    2f
    add     x12, x0, x10
    ldr     x12, [x12, #24]
    add     x10, x10, x12
    sub     x11, x11, #1
    b       1b
2:  sub     x9, x9, x10
    str     x9, [x0, #16]
    cbz     x9, 4f
    add     x2, x0, #16
    add     x0, x0, #24
    add     x0, x0, x10
3:  ldrb    w12, [x0]
    strb    w12, [x2, #8]
    add     x0, x0, #1
    add     x2, x2, #1
    sub     x9, x9, #1
    cbnz    x9, 3b
4:  mov     x0, #0
    ret
END_FUNCTION lantern_node_out_consume

/* Find the first matching peer handle in the supplied table. */
LOCAL_FUNCTION lantern_node_find_peer
    UNWIND_END_PROLOGUE
    NODE_FIND_HANDLE
END_FUNCTION lantern_node_find_peer

/* Find the first matching stream handle in the supplied table. */
LOCAL_FUNCTION lantern_node_find_stream
    UNWIND_END_PROLOGUE
    NODE_FIND_HANDLE
END_FUNCTION lantern_node_find_stream

/* Removes the stream entry x0, its NodeResponse free: the last entry takes its place. */
LOCAL_FUNCTION lantern_node_drop_stream
    FRAME 16
    ldr     x9, [x0, #NodeStream_response]
    cbz     x9, 2f
    sub     x9, x9, #1
    LDQ     x10, x19, Node_response_bytes
    LDQ     x11, x19, Node_responses
    madd    x9, x9, x10, x11
    str     xzr, [x19, x9]                  /* NodeResponse_used */
2:  PART    x9, x10, x19, Node_streams
    ldr     x11, [x19, #Node_stream_bytes]
    sub     x10, x10, #1
    str     x10, [x19, #(Node_streams + 8)]
    madd    x1, x10, x11, x9
    cmp     x1, x0
    b.eq    1f
    mov     x2, x11
    bl      lantern_copy
1:  UNFRAME 16
END_FUNCTION lantern_node_drop_stream

/* Remove one disconnected peer after the notice handler drains its streams.
 * Count and array are independent borrows. The last row may be selected. */
LOCAL_FUNCTION lantern_node_drop_peer
    UNWIND_END_PROLOGUE
    ldr     x13, [x1]
    sub     x9, x13, #1
    mov     x10, #NodePeer__mem
    madd    x11, x9, x10, x2
    ldr     x10, [x0]
    add     x12, x2, x10
    str     x9, [x1]
    .irp off, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184, 192, 200, 208, 216, 224, 232
    ldr     x9, [x11, #\off]
    str     x9, [x12, #\off]
    .endr
    mov     x0, #0
    ret
END_FUNCTION lantern_node_drop_peer

/*
 * Read a protocol index. Write its method and version in method order, then
 * version order, or two zero words for an unrecognized index.
 */
LOCAL_FUNCTION lantern_node_protocol
    UNWIND_END_PROLOGUE
    ldr     x10, [x0]
    /* Only indices 0 through 21 have a method and version. */
    mov     x15, #21
    sub     x15, x15, x10
    orr     x15, x15, x10
    lsr     x15, x15, #63
    mov     x13, #1
    sub     x15, x15, x13
    and     x10, x10, x15
    mov     x12, x10
    add     x12, x12, #1
    /* Subtract one for each extra version encountered so far. */
    mov     x13, #0
    sub     x13, x13, x10
    lsr     x13, x13, #63
    sub     x12, x12, x13
    mov     x13, #3
    sub     x13, x13, x10
    lsr     x13, x13, #63
    sub     x12, x12, x13
    mov     x13, #5
    sub     x13, x13, x10
    lsr     x13, x13, #63
    sub     x12, x12, x13
    mov     x13, #8
    sub     x13, x13, x10
    lsr     x13, x13, #63
    sub     x12, x12, x13
    mov     x13, #9
    sub     x13, x13, x10
    lsr     x13, x13, #63
    sub     x12, x12, x13
    and     x12, x12, x15
    mov     x13, x10
    lsl     x13, x13, #1
    /* Two bits per index encode version minus one (0x241104). */
    mov     x14, #577
    lsl     x14, x14, #12
    add     x14, x14, #127
    add     x14, x14, #127
    add     x14, x14, #6
    lsr     x14, x14, x13
    mov     x13, #3
    and     x14, x14, x13
    add     x14, x14, #1
    and     x14, x14, x15
    mov     x11, x14
    str     x12, [x1]
    str     x11, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_protocol

/*
 * A response of one chunk on the stream entry x0, result x1, payload x2 of x3 bytes: a
 * STREAM_WRITE and a STREAM_CLOSE, or a STREAM_RESET when the node has no room; then the entry
 * goes. x21 entry, x22 result, x25 payload, x26 its bytes then the chunk's, x27 the scratch
 * size, x28 the chunk's ByteList. Locals: L a ChunkHeader, L+48 a size, L+56 the payload's ByteList.
 */
LOCAL_FUNCTION lantern_node_respond
    ENTER 64
    mov     x21, x0
    mov     x22, x1
    mov     x25, x2
    mov     x26, x3
    str     x26, [sp, #(L + 48)]
    add     x0, sp, #(L + 48)
    add     x1, sp, #(L + 48)
    bl      lantern_reqresp_chunk_size
    ldr     x27, [x23]                      /* the chunk, then the payload, at the end of scratch */
    add     x9, x26, #(24 + 7)
    and     x9, x9, #~7
    ldr     x10, [sp, #(L + 48)]
    add     x10, x10, #(24 + 7)
    and     x10, x10, #~7
    add     x11, x9, x10
    subs    x12, x27, x11
    b.lo    8f
    str     x12, [x23]
    add     x28, x23, x12
    add     x13, x28, x10
    mov     x14, #24
    stp     x10, x14, [x28]
    str     xzr, [x28, #16]
    stp     x9, x14, [x13]
    str     x26, [x13, #16]
    str     x13, [sp, #(L + 56)]
    add     x0, x13, #24
    mov     x1, x25
    mov     x2, x26
    bl      lantern_copy
    mov     x9, #CHUNK_RESPONSE
    str     x9, [sp, #(L + ChunkHeader_kind)]
    str     xzr, [sp, #(L + ChunkHeader_context_length)]
    str     x22, [sp, #(L + ChunkHeader_result)]
    add     x0, sp, #L
    ldr     x1, [sp, #(L + 56)]
    mov     x2, x23
    mov     x3, x28
    bl      lantern_reqresp_write_chunk
    cbnz    x0, 8f
    ldr     x26, [x28, #16]                 /* a STREAM_WRITE of the chunk, then a STREAM_CLOSE */
    add     x9, x26, #(32 + 7)
    and     x9, x9, #~7
    str     x9, [sp, #(L + 48)]
    add     x0, x9, #24
    bl      lantern_node_out
    cbz     x0, 8f
    ldr     x9, [sp, #(L + 48)]
    mov     x10, #LIBP2P_EVENT_STREAM_WRITE
    stp     x9, x10, [x0]
    ldr     x10, [x21, #NodeStream_handle]
    stp     x10, x26, [x0, #16]
    add     x11, x0, x9
    mov     x12, #24
    mov     x13, #LIBP2P_EVENT_STREAM_CLOSE
    stp     x12, x13, [x11]
    str     x10, [x11, #16]
    add     x0, x0, #32
    ldr     x1, [x28, #8]
    add     x1, x28, x1
    mov     x2, x26
    bl      lantern_copy
    b       9f
8:  mov     x0, #LIBP2P_EVENT_STREAM_RESET
    ldr     x1, [x21, #NodeStream_handle]
    bl      lantern_node_out_handle
9:  str     x27, [x23]
    mov     x0, x21
    bl      lantern_node_drop_stream
    LEAVE 64
END_FUNCTION lantern_node_respond

/* First retained block slot from a store slot and an epoch lookback. */
LOCAL_FUNCTION lantern_node_serve_slot
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x1]
.if SLOTS_PER_EPOCH == 32
    lsr     x9, x9, #5
.elseif SLOTS_PER_EPOCH == 8
    lsr     x9, x9, #3
.else
.error "unsupported block serving preset"
.endif
    subs    x9, x9, x10
    csel    x9, x9, xzr, hs
.if SLOTS_PER_EPOCH == 32
    lsl     x9, x9, #5
.elseif SLOTS_PER_EPOCH == 8
    lsl     x9, x9, #3
.else
.error "unsupported block serving preset"
.endif
    str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_serve_slot

/*
 * The request of the stream entry x0, when its bytes are all there: Status, Ping and
 * MetaData get their answer, Goodbye a close; other methods get ResourceUnavailable.
 * x21 entry, x22 method, x25 the request's size, x26 the scratch size, x27 the payload's
 * ByteList. Locals: L a ChunkHeader, L+48 consumed, L+56 a fork digest, L+64 a payload (96).
 */
LOCAL_FUNCTION lantern_node_request
    ENTER (NODE_FORK_LOCALS + (160 + 16) + NODE_CURRENT_SLOT_BYTES)
    mov     x21, x0
    ldr     x9, [x21, #NodeStream_state]    /* a request already answered: nothing */
    cmp     x9, #NODE_STREAM_EOF
    b.hi    99f
    ldr     x22, [x21, #NodeStream_method]
    cmp     x22, #REQRESP_METADATA          /* MetaData: no request bytes */
    b.eq    50f
    ldr     x9, [x21, #NodeStream_version]  /* the SSZ size of the request */
    mov     x25, #84
    cmp     x22, #REQRESP_STATUS
    b.ne    1f
    cmp     x9, #2
    b.lo    3f
    mov     x25, #92
    b       3f
1:  mov     x25, #8
    cmp     x22, #REQRESP_GOODBYE
    b.eq    3f
    cmp     x22, #REQRESP_PING
    b.eq    3f
    mov     x25, #24
    cmp     x22, #REQRESP_BEACON_BLOCKS_BY_RANGE
    b.eq    3f
    mov     x25, #0                         /* by root: a multiple of 32 bytes, at most the request limit */
    cmp     x22, #REQRESP_BEACON_BLOCKS_BY_ROOT
    b.eq    3f
    mov     x25, #16                        /* blob sidecars, from deneb on: by range 16 bytes, by root a multiple of 40 */
    cmp     x22, #REQRESP_BLOB_SIDECARS_BY_RANGE
    b.eq    2f
    mov     x25, #0
    cmp     x22, #REQRESP_BLOB_SIDECARS_BY_ROOT
    b.eq    2f
    mov     x25, #40                        /* blocks by head, from fulu on: 40 bytes */
    cmp     x22, #REQRESP_BEACON_BLOCKS_BY_HEAD
    b.eq    93f
    mov     x25, #32                        /* the light client methods: 32 bytes, 16, or none */
    cmp     x22, #REQRESP_LIGHT_CLIENT_BOOTSTRAP
    b.eq    3f
    mov     x25, #16
    cmp     x22, #REQRESP_LIGHT_CLIENT_UPDATES_BY_RANGE
    b.eq    3f
    mov     x25, #0
    cmp     x22, #REQRESP_LIGHT_CLIENT_FINALITY_UPDATE
    b.eq    55f
    cmp     x22, #REQRESP_LIGHT_CLIENT_OPTIMISTIC_UPDATE
    b.eq    55f
    mov     x25, #16                        /* envelopes, from gloas on: by range 16 bytes, by root a multiple of 32 */
    cmp     x22, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_RANGE
    b.eq    56f
    mov     x25, #0
    cmp     x22, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT
    b.eq    56f
    cmp     x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE  /* column sidecars, from fulu on: sizes below */
    ccmp    x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_ROOT, #4, ne
    b.ne    92f
93: mov     x0, x20
    NODE_CURRENT_SLOT (L + (160 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_FULU
    b.hs    3f
    b       92f
56: mov     x0, x20
    NODE_CURRENT_SLOT (L + (160 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_GLOAS
    b.hs    3f
    b       92f
2:  mov     x0, x20
    NODE_CURRENT_SLOT (L + (160 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_DENEB
    b.hs    3f
92: mov     x1, #3                          /* ResourceUnavailable */
    b       91f
3:  str     xzr, [sp, #(L + ChunkHeader_kind)]      /* CHUNK_REQUEST */
    str     xzr, [sp, #(L + ChunkHeader_context_length)]
    add     x0, x21, #NodeStream_list
    add     x1, sp, #L
    bl      lantern_reqresp_read_header
    cmp     x0, #LANTERN_REQRESP_MORE
    b.eq    80f
    cbnz    x0, 90f
    ldr     x9, [sp, #(L + ChunkHeader_length)]
    cbnz    x25, 4f
    cmp     x22, #REQRESP_BLOB_SIDECARS_BY_ROOT
    b.eq    5f
    cmp     x22, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT
    b.eq    57f
    cmp     x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE
    b.eq    81f
    cmp     x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_ROOT
    b.eq    82f
    tst     x9, #31                         /* by root */
    b.ne    90f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (160 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    str     x0, [sp, #(L + (160 + 16) + 8)]
    ldr     x9, [x19, #Node_stream_bytes]
    str     x9, [sp, #(L + (160 + 16))]
    add     x0, sp, #(L + (160 + 16))
    add     x1, sp, #(L + (160 + 16) + 32)
    bl      lantern_node_max_blocks
    ldr     x0, [sp, #(L + (160 + 16) + 32)]
    ldr     x9, [sp, #(L + ChunkHeader_length)]
    cmp     x9, x0, lsl #5
    b.hi    90f
    mov     x25, x9
    b       4f
57: tst     x9, #31                         /* envelopes by root: a multiple of 32 bytes, at most the limit */
    b.ne    90f
    str     x1, [sp, #(L + 176 + 8)]
    add     x0, x19, #Node_stream_bytes
    add     x1, sp, #(L + 176)
    bl      lantern_node_max_payloads
    ldr     x0, [sp, #(L + 176)]
    ldr     x1, [sp, #(L + 176 + 8)]
    ldr     x9, [sp, #(L + ChunkHeader_length)]
    cmp     x9, x0, lsl #5
    b.hi    90f
    mov     x25, x9
    b       4f
5:  mov     x10, #40                        /* blob identifiers */
    udiv    x11, x9, x10
    msub    x12, x11, x10, x9
    cbnz    x12, 90f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (160 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    str     x0, [sp, #(L + (160 + 16) + 8)]
    ldr     x9, [x19, #Node_stream_bytes]
    str     x9, [sp, #(L + (160 + 16))]
    ldr     x9, [x19, #(Node_config + CONFIG_MAX_BLOBS_PER_BLOCK)]
    str     x9, [sp, #(L + (160 + 16) + 16)]
    ldr     x9, [x19, #(Node_config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA)]
    str     x9, [sp, #(L + (160 + 16) + 24)]
    add     x0, sp, #(L + (160 + 16))
    add     x1, sp, #(L + (160 + 16) + 32)
    bl      lantern_node_max_blobs
    ldr     x0, [sp, #(L + (160 + 16) + 32)]
    ldr     x9, [sp, #(L + ChunkHeader_length)]
    mov     x10, #40
    udiv    x11, x9, x10
    cmp     x11, x0
    b.hi    90f
    mov     x25, x9
    b       4f
81: subs    x10, x9, #20                    /* column sidecars by range: 20 bytes, then 8 for each column */
    b.lo    90f
    tst     x10, #7
    b.ne    90f
    cmp     x10, #(8 * NUMBER_OF_COLUMNS)
    b.hi    90f
    mov     x25, x9
    b       4f
82: MOVQ    x10, 4 * REQUEST_BLOCKS_LIMIT_DENEB + REQUEST_BLOCKS_LIMIT_DENEB * (36 + 8 * NUMBER_OF_COLUMNS)  /* by root: at most that many identifiers */
    cmp     x9, x10
    b.hi    90f
    mov     x25, x9
4:  cmp     x9, x25
    b.ne    90f
    ldr     x26, [x23]                      /* the payload's ByteList at the end of scratch */
    add     x10, x25, #(24 + 7)
    and     x10, x10, #~7
    sub     x9, x26, x10
    str     x9, [x23]
    add     x27, x23, x9
    mov     x11, #24
    stp     x10, x11, [x27]
    str     xzr, [x27, #16]
    str     x25, [sp, #(L + 56)]            /* length and eof, by address */
    ldr     x9, [x21, #NodeStream_state]
    cmp     x9, #NODE_STREAM_EOF
    cset    x9, eq
    str     x9, [sp, #(L + 64)]
    add     x0, x21, #NodeStream_list
    add     x1, sp, #(L + ChunkHeader_header_bytes)
    add     x2, sp, #(L + 56)
    add     x3, sp, #(L + 64)
    mov     x4, x23
    mov     x5, x27
    add     x6, sp, #(L + 48)
    bl      lantern_reqresp_read_payload
    str     x26, [x23]
    cmp     x0, #LANTERN_REQRESP_MORE
    b.eq    80f
    cbnz    x0, 90f
    add     x27, x27, #24                   /* the SSZ bytes */
    cmp     x22, #REQRESP_BEACON_BLOCKS_BY_RANGE
    b.eq    60f
    cmp     x22, #REQRESP_BEACON_BLOCKS_BY_ROOT
    b.eq    70f
    cmp     x22, #REQRESP_BLOB_SIDECARS_BY_RANGE
    b.eq    65f
    cmp     x22, #REQRESP_BLOB_SIDECARS_BY_ROOT
    b.eq    75f
    cmp     x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE
    b.eq    6083f
    cmp     x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_ROOT
    b.eq    6086f
    cmp     x22, #REQRESP_BEACON_BLOCKS_BY_HEAD
    b.eq    94f
    cmp     x22, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_RANGE
    b.eq    58f
    cmp     x22, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT
    b.eq    59f
    cmp     x22, #REQRESP_LIGHT_CLIENT_BOOTSTRAP
    b.eq    55f
    cmp     x22, #REQRESP_LIGHT_CLIENT_UPDATES_BY_RANGE
    b.eq    55f
    cmp     x22, #REQRESP_GOODBYE
    b.ne    10f
    mov     x0, #LIBP2P_EVENT_STREAM_CLOSE  /* Goodbye: a close */
    ldr     x1, [x21, #NodeStream_handle]
    bl      lantern_node_out_handle
    mov     x0, x21
    bl      lantern_node_drop_stream
    LEAVE (NODE_FORK_LOCALS + (160 + 16) + NODE_CURRENT_SLOT_BYTES)
10: cmp     x22, #REQRESP_PING
    b.ne    20f
    ldr     x9, [x19, #Node_metadata_seq]   /* Ping: our seq_number */
    str     x9, [sp, #(L + 64)]
    mov     x0, x21
    mov     x1, #0
    add     x2, sp, #(L + 64)
    mov     x3, #8
    bl      lantern_node_respond
    LEAVE (NODE_FORK_LOCALS + (160 + 16) + NODE_CURRENT_SLOT_BYTES)
20: ldr     x0, [x21, #NodeStream_peer]     /* Status: the peer's, then ours */
    mov     x1, x27
    mov     x2, x25
    bl      lantern_node_peer_status
    add     x0, sp, #(L + 64)
    bl      lantern_node_status_bytes
    mov     x0, x21
    mov     x1, #0
    add     x2, sp, #(L + 64)
    mov     x3, x25
    bl      lantern_node_respond
    LEAVE (NODE_FORK_LOCALS + (160 + 16) + NODE_CURRENT_SLOT_BYTES)
50: add     x0, sp, #(L + 64)               /* MetaData: seq_number, attnets, syncnets, custody_group_count */
    mov     x1, #32
    ZERO_ALIGNED x0, x1, (L + 160)
    ldr     x9, [x19, #Node_metadata_seq]
    ldr     x10, [x19, #Node_attnets]
    stp     x9, x10, [sp, #(L + 64)]
    LDQ     x9, x19, Node_syncnets
    strb    w9, [sp, #(L + 64 + 16)]
    LDQ     x9, x19, Node_custody_count     /* the custody group count */
    str     x9, [sp, #(L + 56)]
    add     x0, sp, #(L + 64 + 17)
    add     x1, sp, #(L + 56)
    mov     x2, #8
    bl      lantern_copy
    ldr     x9, [x21, #NodeStream_version]
    mov     x3, #16
    cmp     x9, #2
    b.lo    51f
    mov     x3, #17
    b.eq    51f
    mov     x3, #25
51: mov     x0, x21
    mov     x1, #0
    add     x2, sp, #(L + 64)
    bl      lantern_node_respond
    LEAVE (NODE_FORK_LOCALS + (160 + 16) + NODE_CURRENT_SLOT_BYTES)
60: ldp     x25, x26, [x27]             /* BlocksByRange: start_slot, count; from the lower of earliest_slot and backfill_slot */
    ldr     x9, [x19, #Node_earliest_slot]
    ldr     x10, [x19, #Node_backfill_slot]
    cmp     x9, x10
    csel    x9, x9, x10, lo
    cmp     x25, x9
    b.lo    92b
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (160 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    str     x0, [sp, #(L + (160 + 16) + 8)]
    ldr     x9, [x19, #Node_stream_bytes]
    str     x9, [sp, #(L + (160 + 16))]
    add     x0, sp, #(L + (160 + 16))
    add     x1, sp, #(L + (160 + 16) + 32)
    bl      lantern_node_max_blocks
    ldr     x0, [sp, #(L + (160 + 16) + 32)]                 /* at most the limit, and the room of the list */
    cmp     x26, x0
    csel    x26, x26, x0, ls
    adds    x26, x25, x26                   /* the end slot */
    csinv   x26, x26, xzr, cc
    mov     x28, #0                         /* the blocks of the Db in the range, in slot order */
    mov     x27, x25
600: ldr    x9, [x19, #Node_db_next_slot]
    cmp     x27, x9
    b.hs    601f
    cmp     x27, x26
    b.hs    601f
    mov     x0, x27
    bl      lantern_node_db_block
    add     x27, x27, #1
    cbz     x0, 600b
    add     x10, x21, #NodeStream_request
    str     x0, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       600b
601: str    x28, [sp, #(L + 128)]           /* then the canonical blocks of the range from the head down, reversed */
    add     x27, x19, #Node_head_root
61: mov     x0, x27
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    63f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    63f
    ldr     x9, [x1, #NodeBlock_slot]
    cmp     x9, x25
    b.lo    63f
    ldr     x10, [x19, #Node_db_next_slot]
    cmp     x9, x10
    b.lo    63f
    add     x27, x1, #NodeBlock_parent_root
    cmp     x9, x26
    b.hs    61b
    ldr     x9, [x1, #NodeBlock_data_id]
    cbz     x9, 61b
    add     x10, x21, #NodeStream_request
    str     x9, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       61b
63: add     x9, x21, #NodeStream_request    /* in slot order: the part from the head, reversed */
    add     x10, x9, x28, lsl #3
    sub     x10, x10, #8
    ldr     x11, [sp, #(L + 128)]
    add     x9, x9, x11, lsl #3
64: cmp     x9, x10
    b.hs    77f
    ldr     x11, [x9]
    ldr     x12, [x10]
    str     x12, [x9], #8
    str     x11, [x10], #-8
    b       64b
65: ldp     x25, x26, [x27]                 /* BlobSidecarsByRange: start_slot, count */
    ldr     x9, [x19, #Node_earliest_slot]
    cmp     x25, x9
    b.lo    92b
    LDQ     x9, x19, Node_config + CONFIG_MAX_BLOBS_PER_BLOCK   /* the indices of a block */
    LDQ     x10, x19, Node_config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA
    cmp     x9, x10
    csel    x9, x10, x9, lo
    mov     x10, #NODE_BLOB_MAX
    cmp     x9, x10
    csel    x9, x10, x9, hi
    cbz     x9, 78f
    str     x9, [sp, #(L + 72)]
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (160 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    str     x0, [sp, #(L + (160 + 16) + 8)]
    ldr     x9, [x19, #Node_stream_bytes]
    str     x9, [sp, #(L + (160 + 16))]
    ldr     x9, [x19, #(Node_config + CONFIG_MAX_BLOBS_PER_BLOCK)]
    str     x9, [sp, #(L + (160 + 16) + 16)]
    ldr     x9, [x19, #(Node_config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA)]
    str     x9, [sp, #(L + (160 + 16) + 24)]
    add     x0, sp, #(L + (160 + 16))
    add     x1, sp, #(L + (160 + 16) + 32)
    bl      lantern_node_max_blobs
    ldr     x0, [sp, #(L + (160 + 16) + 32)]                  /* at most the limit: the slots whose sidecars it can hold */
    ldr     x9, [sp, #(L + 72)]
    udiv    x10, x0, x9
    cmp     x26, x10
    csel    x26, x26, x10, ls
    adds    x26, x25, x26                   /* the end slot */
    csinv   x26, x26, xzr, cc
    mov     x28, #0                         /* the sidecars of the Db in the range, of deneb or electra, in (slot, index) order */
    mov     x27, x25
650: ldr    x9, [x19, #Node_db_next_slot]
    cmp     x27, x9
    b.hs    653f
    cmp     x27, x26
    b.hs    653f
    mov     x0, x27
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_DENEB
    ccmp    x0, #FORK_ELECTRA, #4, ne
    b.ne    652f
    str     xzr, [sp, #(L + 80)]
651: ldr    x1, [sp, #(L + 80)]
    ldr     x9, [sp, #(L + 72)]
    cmp     x1, x9
    b.hs    652f
    add     x9, x1, #1
    str     x9, [sp, #(L + 80)]
    mov     x0, x27
    bl      lantern_node_db_sidecar
    cbz     x0, 651b
    add     x10, x21, #NodeStream_request
    str     x0, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       651b
652: add    x27, x27, #1
    b       650b
653: str    x28, [sp, #(L + 128)]           /* then those of the canonical blocks from the head down, reversed */
    add     x27, x19, #Node_head_root
66: mov     x0, x27
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    63b
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    63b
    ldr     x9, [x1, #NodeBlock_slot]
    cmp     x9, x25
    b.lo    63b
    ldr     x10, [x19, #Node_db_next_slot]
    cmp     x9, x10
    b.lo    63b
    add     x27, x1, #NodeBlock_parent_root
    cmp     x9, x26
    b.hs    66b
    str     x1, [sp, #(L + 64)]             /* its indices, from the last, of a block of deneb or electra */
    mov     x0, x9
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_DENEB
    ccmp    x0, #FORK_ELECTRA, #4, ne
    b.ne    66b
    ldr     x9, [sp, #(L + 72)]
    str     x9, [sp, #(L + 80)]
67: ldr     x1, [sp, #(L + 80)]
    cbz     x1, 66b
    sub     x1, x1, #1
    str     x1, [sp, #(L + 80)]
    ldr     x0, [sp, #(L + 64)]
    NODE_BLOB_LOOKUP (L + 176)
    cbz     x0, 67b
    ldr     x9, [x0, #NodeBlob_data_id]
    add     x10, x21, #NodeStream_request
    str     x9, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       67b
75: mov     x10, #40                        /* BlobSidecarsByRoot: the sidecars the node holds, in the request's order */
    udiv    x26, x25, x10
    mov     x28, #0
76: cbz     x26, 77f
    mov     x0, x27
    ldr     x1, [x27, #32]
    add     x27, x27, #40
    sub     x26, x26, #1
    NODE_BLOB_LOOKUP (L + 176)
    cbz     x0, 761f
    str     x0, [sp, #(L + 72)]
    ldr     x9, [x0, #NodeBlob_data_id]
    str     x9, [sp, #(L + 64)]
    ldr     x0, [x0, #NodeBlob_slot]        /* a sidecar of deneb or electra */
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_DENEB
    ccmp    x0, #FORK_ELECTRA, #4, ne
    b.ne    76b
    ldr     x0, [sp, #(L + 72)]
    bl      lantern_node_find_block                 /* not of an invalid block */
    cmn     x0, #1
    b.eq    74f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_INVALID
    b.eq    76b
74: ldr     x9, [sp, #(L + 64)]
    add     x10, x21, #NodeStream_request
    str     x9, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       76b
761: ldr    x0, [x19, #Node_db]             /* else the Db's sidecar of the root and index, of deneb or electra */
    add     x0, x19, x0
    sub     x1, x27, #40
    add     x2, sp, #(L + 136)
    bl      lantern_db_find_root
    ldr     x0, [sp, #(L + 136)]
    cmn     x0, #1
    b.eq    76b
    str     x0, [sp, #(L + 144)]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_DENEB
    ccmp    x0, #FORK_ELECTRA, #4, ne
    b.ne    76b
    ldr     x0, [sp, #(L + 144)]
    ldur    x1, [x27, #-8]
    bl      lantern_node_db_sidecar
    cbz     x0, 76b
    add     x10, x21, #NodeStream_request
    str     x0, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       76b
70: lsr     x25, x25, #5                    /* BlocksByRoot: the blocks the node has, in the request's order */
    mov     x28, #0
    mov     x26, x27
71: cbz     x25, 77f
    mov     x0, x26
    bl      lantern_node_find_block
    add     x26, x26, #32
    sub     x25, x25, #1
    cmn     x0, #1
    b.eq    72f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    71b
    ldr     x9, [x1, #NodeBlock_data_id]
    cbnz    x9, 73f
72: ldr     x0, [x19, #Node_db]             /* else the Db's block of the root */
    add     x0, x19, x0
    sub     x1, x26, #32
    add     x2, sp, #(L + 136)
    bl      lantern_db_find_root
    ldr     x0, [sp, #(L + 136)]
    cmn     x0, #1
    b.eq    71b
    bl      lantern_node_db_block
    cbz     x0, 71b
    mov     x9, x0
73: add     x10, x21, #NodeStream_request
    str     x9, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       71b
77: cbz     x28, 78f                        /* the list, then a SERVE work for each block in turn */
    lsl     x9, x28, #3
    str     x9, [x21, #(NodeStream_list + 16)]
    str     xzr, [x21, #NodeStream_next]
    mov     x9, #NODE_STREAM_SERVE
    str     x9, [x21, #NodeStream_state]
    LEAVE (NODE_FORK_LOCALS + (160 + 16) + NODE_CURRENT_SLOT_BYTES)
78: mov     x0, #LIBP2P_EVENT_STREAM_CLOSE  /* no block: an empty answer */
    ldr     x1, [x21, #NodeStream_handle]
    bl      lantern_node_out_handle
    mov     x0, x21
    bl      lantern_node_drop_stream
    LEAVE (NODE_FORK_LOCALS + (160 + 16) + NODE_CURRENT_SLOT_BYTES)
94: ldr     x26, [x27, #32]                 /* BlocksByHead: the ancestry of beacon_root, from it, in descending slot order */
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (160 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    str     x0, [sp, #(L + (160 + 16) + 8)]
    ldr     x9, [x19, #Node_stream_bytes]
    str     x9, [sp, #(L + (160 + 16))]
    add     x0, sp, #(L + (160 + 16))
    add     x1, sp, #(L + (160 + 16) + 32)
    bl      lantern_node_max_blocks
    ldr     x0, [sp, #(L + (160 + 16) + 32)]                 /* at most count, the limit, and the room of the list */
    cmp     x26, x0
    csel    x26, x26, x0, ls
    NODE_SERVE_SLOT (L + 176)    /* the first slot of the epochs the node serves: L+152 */
    str     x0, [sp, #(L + 152)]
    mov     x28, #0
    mov     x0, x27
    bl      lantern_node_find_block
    cmn     x0, #1
    b.ne    95f
    mov     x0, x27                         /* a root the node does not keep: the Db's */
    b       97f
95: cmp     x28, x26                        /* the node's imported blocks, by parent_root */
    b.hs    77b
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    77b
    ldr     x9, [x1, #NodeBlock_data_id]
    cbz     x9, 96f
    ldr     x10, [x1, #NodeBlock_slot]
    ldr     x11, [sp, #(L + 152)]
    cmp     x10, x11
    b.lo    77b
    add     x10, x21, #NodeStream_request
    str     x9, [x10, x28, lsl #3]
    add     x28, x28, #1
    add     x0, x1, #NodeBlock_parent_root
    str     x0, [sp, #(L + 144)]
    bl      lantern_node_find_block
    cmn     x0, #1
    b.ne    95b
    ldr     x0, [sp, #(L + 144)]            /* a parent the node does not keep: the Db's */
    b       97f
96: mov     x0, x1                          /* a block with no bytes: its record in the Db, or none */
97: mov     x1, x0                          /* the Db's blocks from the root at x0, in descending slot order */
    ldr     x0, [x19, #Node_db]
    add     x0, x19, x0
    add     x2, sp, #(L + 136)
    bl      lantern_db_find_root
    ldr     x25, [sp, #(L + 136)]
    cmn     x25, #1
    b.eq    77b
98: cmp     x28, x26
    b.hs    77b
    ldr     x9, [sp, #(L + 152)]
    cmp     x25, x9
    b.lo    77b
    mov     x0, x25
    bl      lantern_node_db_block
    cbz     x0, 981f
    add     x10, x21, #NodeStream_request
    str     x0, [x10, x28, lsl #3]
    add     x28, x28, #1
981: ldr    x9, [x19, #Node_db]
    add     x9, x19, x9
    ldr     x9, [x9, #Db_first_slot]
    cmp     x25, x9
    b.ls    77b
    sub     x25, x25, #1
    b       98b
58: ldp     x25, x26, [x27]                 /* EnvelopesByRange: start_slot, count; from envelope_slot */
    LDQ     x9, x19, Node_envelope_slot
    cmp     x25, x9
    b.lo    92b
    str     x1, [sp, #(L + 176 + 8)]
    add     x0, x19, #Node_stream_bytes
    add     x1, sp, #(L + 176)
    bl      lantern_node_max_payloads
    ldr     x0, [sp, #(L + 176)]
    ldr     x1, [sp, #(L + 176 + 8)]
    cmp     x26, x0
    csel    x26, x26, x0, ls
    adds    x26, x25, x26                   /* the end slot */
    csinv   x26, x26, xzr, cc
    mov     x28, #0                         /* the envelopes of the Db in the range, in slot order */
    mov     x27, x25
580: ldr    x9, [x19, #Node_db_next_slot]
    cmp     x27, x9
    b.hs    581f
    cmp     x27, x26
    b.hs    581f
    mov     x0, x27
    str     x0, [sp, #(L + 176)]
    ldr     x0, [x19, #Node_db]
    add     x0, x19, x0
    add     x1, sp, #(L + 176)
    add     x2, sp, #(L + 184)
    bl      lantern_node_db_envelope
    ldr     x0, [sp, #(L + 184)]
    add     x27, x27, #1
    cbz     x0, 580b
    add     x10, x21, #NodeStream_request
    str     x0, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       580b
581: str    x28, [sp, #(L + 128)]           /* then those of the chain of head_root down to its first block below db_next_slot, reversed */
    add     x27, x19, #Node_head_root
    str     xzr, [sp, #(L + 144)]           /* the block after it in the chain: none for the head */
582: ldr    x12, [sp, #(L + 144)]
    cbz     x12, 583f
    ldr     x9, [x12, #NodeBlock_slot]
    ldr     x10, [x19, #Node_db_next_slot]
    cmp     x9, x10
    b.lo    63b
583: mov    x0, x27
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    63b
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    63b
    ldr     x9, [x1, #NodeBlock_slot]
    cmp     x9, x25
    b.lo    63b
    add     x27, x1, #NodeBlock_parent_root
    ldr     x12, [sp, #(L + 144)]
    str     x1, [sp, #(L + 144)]
    cmp     x9, x26
    b.hs    582b
    ldr     x9, [x1, #NodeBlock_envelope_status]
    cmp     x9, #NODE_ENVELOPE_IMPORTED
    b.ne    582b
    cbz     x12, 584f                       /* its payload of the chain: the next block builds on it */
    add     x9, x12, #NodeBlock_parent_block_hash
    add     x14, x1, #NodeBlock_block_hash
    NE32    x9, x14, 582b
    b       585f
584: LDQ    x9, x19, Node_head_status       /* the head: head_status PAYLOAD_STATUS_FULL */
    cmp     x9, #PAYLOAD_STATUS_FULL
    b.ne    582b
585: ldr    x9, [x1, #NodeBlock_envelope_id]
    add     x10, x21, #NodeStream_request
    str     x9, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       582b
59: lsr     x25, x25, #5                    /* EnvelopesByRoot: the envelopes the node has, in the request's order */
    mov     x28, #0
    mov     x26, x27
590: cbz    x25, 77b
    mov     x0, x26
    bl      lantern_node_find_block
    add     x26, x26, #32
    sub     x25, x25, #1
    cmn     x0, #1
    b.eq    591f
    ldr     x9, [x1, #NodeBlock_envelope_status]
    cmp     x9, #NODE_ENVELOPE_IMPORTED
    b.ne    591f
    ldr     x9, [x1, #NodeBlock_envelope_id]
    cbnz    x9, 592f
591: ldr    x0, [x19, #Node_db]             /* else the Db's envelope of the root */
    add     x0, x19, x0
    sub     x1, x26, #32
    add     x2, sp, #(L + 136)
    bl      lantern_db_find_root
    ldr     x0, [sp, #(L + 136)]
    cmn     x0, #1
    b.eq    590b
    str     x0, [sp, #(L + 176)]
    ldr     x0, [x19, #Node_db]
    add     x0, x19, x0
    add     x1, sp, #(L + 176)
    add     x2, sp, #(L + 184)
    bl      lantern_node_db_envelope
    ldr     x0, [sp, #(L + 184)]
    cbz     x0, 590b
    mov     x9, x0
592: add    x10, x21, #NodeStream_request
    str     x9, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       590b
6083: ldr     w9, [x27, #16]                  /* DataColumnSidecarsByRange: the offset 20, then the columns */
    cmp     x9, #20
    b.ne    90f
    stp     xzr, xzr, [sp, #(L + 80)]       /* the columns asked, then of those the ones sampled */
    sub     x10, x25, #20
    lsr     x10, x10, #3
    add     x11, x27, #20
84: cbz     x10, 841f
    ldr     x12, [x11], #8
    cmp     x12, #NUMBER_OF_COLUMNS
    b.hs    90f
    mov     x13, #1
    lsl     x13, x13, x12
    cmp     x12, #64
    cset    x14, hs
    add     x14, sp, x14, lsl #3
    ldr     x15, [x14, #(L + 80)]
    orr     x15, x15, x13
    str     x15, [x14, #(L + 80)]
    sub     x10, x10, #1
    b       84b
841: ldp    x9, x10, [sp, #(L + 80)]
    ldp     x11, x12, [x19, #Node_columns]
    and     x9, x9, x11
    and     x10, x10, x12
    stp     x9, x10, [sp, #(L + 80)]
    mov     x11, #0                         /* their count: the sidecars of a block */
842: cbz    x9, 843f
    sub     x12, x9, #1
    and     x9, x9, x12
    add     x11, x11, #1
    b       842b
843: cbz    x10, 844f
    sub     x12, x10, #1
    and     x10, x10, x12
    add     x11, x11, #1
    b       843b
844: cbz    x11, 78b
    str     x11, [sp, #(L + 72)]
    ldp     x25, x26, [x27]                 /* start_slot, count */
    ldr     x9, [x19, #Node_earliest_slot]
    cmp     x25, x9
    b.lo    92b
    str     x1, [sp, #(L + 176 + 8)]
    add     x0, x19, #Node_stream_bytes
    add     x1, sp, #(L + 176)
    bl      lantern_node_max_columns
    ldr     x0, [sp, #(L + 176)]
    ldr     x1, [sp, #(L + 176 + 8)]
    ldr     x9, [sp, #(L + 72)]
    udiv    x10, x0, x9
    cmp     x26, x10
    csel    x26, x26, x10, ls
    adds    x26, x25, x26                   /* the end slot */
    csinv   x26, x26, xzr, cc
    mov     x28, #0                         /* the sidecars of the Db in the range, of fulu or later, in (slot, column) order */
    mov     x27, x25
854: ldr    x9, [x19, #Node_db_next_slot]
    cmp     x27, x9
    b.hs    857f
    cmp     x27, x26
    b.hs    857f
    mov     x0, x27
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_FULU
    b.lo    856f
    str     xzr, [sp, #(L + 96)]
855: ldr    x1, [sp, #(L + 96)]
    cmp     x1, #128
    b.hs    856f
    add     x9, x1, #1
    str     x9, [sp, #(L + 96)]
    cmp     x1, #64
    ldr     x9, [sp, #(L + 80)]
    ldr     x10, [sp, #(L + 88)]
    csel    x9, x9, x10, lo
    lsr     x9, x9, x1
    tbz     x9, #0, 855b
    mov     x0, x27
    bl      lantern_node_db_sidecar
    cbz     x0, 855b
    add     x10, x21, #NodeStream_request
    str     x0, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       855b
856: add    x27, x27, #1
    b       854b
857: str    x28, [sp, #(L + 128)]           /* then those of the canonical blocks from the head down, reversed */
    add     x27, x19, #Node_head_root
85: mov     x0, x27
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    63b
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    63b
    ldr     x9, [x1, #NodeBlock_slot]
    cmp     x9, x25
    b.lo    63b
    ldr     x10, [x19, #Node_db_next_slot]
    cmp     x9, x10
    b.lo    63b
    add     x27, x1, #NodeBlock_parent_root
    cmp     x9, x26
    b.hs    85b
    str     x1, [sp, #(L + 64)]             /* its columns, from the last, of a block of fulu or later */
    mov     x0, x9
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_FULU
    b.lo    85b
    mov     x9, #128
    str     x9, [sp, #(L + 96)]
851: ldr    x1, [sp, #(L + 96)]
    cbz     x1, 85b
    sub     x1, x1, #1
    str     x1, [sp, #(L + 96)]
    cmp     x1, #64
    ldr     x9, [sp, #(L + 80)]
    ldr     x10, [sp, #(L + 88)]
    csel    x9, x9, x10, lo
    lsr     x9, x9, x1
    tbz     x9, #0, 851b
    ldr     x0, [sp, #(L + 64)]
    NODE_BLOB_LOOKUP (L + 176)
    cbz     x0, 851b
    ldr     x9, [x0, #NodeBlob_data_id]
    add     x10, x21, #NodeStream_request
    str     x9, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       851b
6086: cbz     x25, 78b                        /* DataColumnSidecarsByRoot: the identifiers' offsets, then each */
    ldr     w9, [x27]
    tst     x9, #3
    b.ne    90f
    lsr     x26, x9, #2
    cbz     x26, 90f
    cmp     x26, #REQUEST_BLOCKS_LIMIT_DENEB
    b.hi    90f
    cmp     x9, x25
    b.hi    90f
    mov     x28, #0                         /* first check each identifier, and count the columns */
    mov     x10, #0
87: cmp     x10, x26
    b.hs    871f
    ldr     w11, [x27, x10, lsl #2]
    add     x12, x10, #1
    mov     x13, x25
    cmp     x12, x26
    b.hs    872f
    ldr     w13, [x27, x12, lsl #2]
872: cmp    x13, x11
    b.lo    90f
    cmp     x13, x25
    b.hi    90f
    sub     x14, x13, x11                   /* block_root, the offset 36, 8 bytes for each column */
    subs    x14, x14, #36
    b.lo    90f
    tst     x14, #7
    b.ne    90f
    add     x15, x27, x11
    ldr     w16, [x15, #32]
    cmp     x16, #36
    b.ne    90f
    lsr     x14, x14, #3
    cmp     x14, #NUMBER_OF_COLUMNS
    b.hi    90f
    add     x28, x28, x14
    add     x15, x15, #36
873: cbz    x14, 874f
    ldr     x16, [x15], #8
    cmp     x16, #NUMBER_OF_COLUMNS
    b.hs    90f
    sub     x14, x14, #1
    b       873b
874: mov    x10, x12
    b       87b
871: str     x1, [sp, #(L + 176 + 8)]
    add     x0, x19, #Node_stream_bytes
    add     x1, sp, #(L + 176)
    bl      lantern_node_max_columns
    ldr     x0, [sp, #(L + 176)]
    ldr     x1, [sp, #(L + 176 + 8)]
    cmp     x28, x0
    b.hi    90f
    mov     x28, #0                         /* then the sidecars the node holds, in the request's order */
    str     xzr, [sp, #(L + 96)]
88: ldr     x10, [sp, #(L + 96)]
    cmp     x10, x26
    b.hs    77b
    ldr     w11, [x27, x10, lsl #2]
    add     x10, x10, #1
    str     x10, [sp, #(L + 96)]
    mov     x13, x25
    cmp     x10, x26
    b.hs    881f
    ldr     w13, [x27, x10, lsl #2]
881: add    x15, x27, x11
    str     x15, [sp, #(L + 64)]
    sub     x14, x13, x11
    sub     x14, x14, #36
    lsr     x14, x14, #3
    str     x14, [sp, #(L + 112)]
    add     x15, x15, #36
    str     x15, [sp, #(L + 104)]
89: ldr     x14, [sp, #(L + 112)]
    cbz     x14, 88b
    sub     x14, x14, #1
    str     x14, [sp, #(L + 112)]
    ldr     x15, [sp, #(L + 104)]
    ldr     x1, [x15], #8
    str     x15, [sp, #(L + 104)]
    str     x1, [sp, #(L + 152)]
    ldr     x0, [sp, #(L + 64)]
    NODE_BLOB_LOOKUP (L + 176)
    cbz     x0, 892f
    str     x0, [sp, #(L + 120)]
    ldr     x0, [x0, #NodeBlob_slot]        /* a sidecar of fulu or later */
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_FULU
    b.lo    89b
    ldr     x0, [sp, #(L + 64)]             /* not of an invalid block */
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    891f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_INVALID
    b.eq    89b
891: ldr    x9, [sp, #(L + 120)]
    ldr     x9, [x9, #NodeBlob_data_id]
    add     x10, x21, #NodeStream_request
    str     x9, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       89b
892: ldr    x0, [x19, #Node_db]             /* else the Db's column of the root, of fulu or later */
    add     x0, x19, x0
    ldr     x1, [sp, #(L + 64)]
    add     x2, sp, #(L + 136)
    bl      lantern_db_find_root
    ldr     x0, [sp, #(L + 136)]
    cmn     x0, #1
    b.eq    89b
    str     x0, [sp, #(L + 144)]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((160 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_FULU
    b.lo    89b
    ldr     x0, [sp, #(L + 144)]
    ldr     x1, [sp, #(L + 152)]
    bl      lantern_node_db_sidecar
    cbz     x0, 89b
    add     x10, x21, #NodeStream_request
    str     x0, [x10, x28, lsl #3]
    add     x28, x28, #1
    b       89b
80: ldr     x9, [x21, #NodeStream_state]    /* more bytes come, unless the peer closed */
    cmp     x9, #NODE_STREAM_EOF
    b.eq    90f
    LEAVE (NODE_FORK_LOCALS + (160 + 16) + NODE_CURRENT_SLOT_BYTES)
90: mov     x1, #1                          /* InvalidRequest */
91: mov     x0, x21
    mov     x2, sp
    mov     x3, #0
    bl      lantern_node_respond
99: LEAVE (NODE_FORK_LOCALS + (160 + 16) + NODE_CURRENT_SLOT_BYTES)
55: mov     x0, x21                         /* a light client method: its work */
    mov     x1, x27
    mov     x2, x25
    bl      lantern_node_lc_request
    LEAVE (NODE_FORK_LOCALS + (160 + 16) + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_request

/* Select between the two block request limits at the current fork.
 * The input contains the stream stride and fork number.
 * Store the capped count in a separate word and return LANTERN_OK.
 */
LOCAL_FUNCTION lantern_node_max_blocks
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    sub     x9, x9, #NodeStream__fixed
    lsr     x9, x9, #3
    ldr     x10, [x0, #8]
    mov     x11, #REQUEST_BLOCKS_LIMIT
    mov     x12, #REQUEST_BLOCKS_LIMIT_DENEB
    cmp     x10, #FORK_DENEB
    csel    x11, x12, x11, hs
    cmp     x9, x11
    csel    x9, x11, x9, hs
    str     x9, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_max_blocks

/* Select between the two per-block blob limits from Config at the current fork.
 * The input contains the stream stride and fork number followed by the two limits.
 * Store the capped count in a separate word and return LANTERN_OK.
 * Compare in units of 128 before selecting the shifted count, so overflow cannot reduce the cap.
 */
LOCAL_FUNCTION lantern_node_max_blobs
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    sub     x9, x9, #NodeStream__fixed
    lsr     x9, x9, #3
    ldr     x10, [x0, #8]
    ldr     x11, [x0, #16]
    ldr     x12, [x0, #24]
    cmp     x10, #FORK_ELECTRA
    csel    x11, x12, x11, hs
    lsr     x10, x9, #7
    lsl     x12, x11, #7
    cmp     x10, x11
    csel    x9, x12, x9, hs
    str     x9, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_max_blobs

/* Bound the number of column IDs by the stream list and the Deneb
 * block request limit times the number of columns. Return LANTERN_OK.
 */
LOCAL_FUNCTION lantern_node_max_columns
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    mov     x0, #(REQUEST_BLOCKS_LIMIT_DENEB * NUMBER_OF_COLUMNS)
    sub     x9, x9, #NodeStream__fixed
    lsr     x9, x9, #3
    cmp     x0, x9
    csel    x0, x0, x9, ls
    str     x0, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_max_columns

/* Read the stream stride and write the number of envelope IDs that fit,
 * capped at MAX_REQUEST_PAYLOADS. The caller lends the idle slot workspace
 * for the result and saved arguments. The status is always LANTERN_OK.
 */
LOCAL_FUNCTION lantern_node_max_payloads
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    mov     x0, #REQUEST_PAYLOADS_LIMIT
    sub     x9, x9, #NodeStream__fixed
    lsr     x9, x9, #3
    cmp     x0, x9
    csel    x0, x0, x9, ls
    str     x0, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_max_payloads

/* Find a stream in SERVE whose next request ID fits in its row. */
LOCAL_FUNCTION lantern_node_serve
    UNWIND_END_PROLOGUE
    mov     x9, #0
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0, #8]
    ldr     x11, [x1]
    cmp     x11, x10
    cset    x10, lo
    ldr     x11, [x0]
    mov     x12, #NODE_STREAM_SERVE
    eor     x11, x11, x12
    orr     x10, x10, x11
    cmp     x10, xzr
    b.eq    3f
    ldr     x10, [x1, #16]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_serve

/* ------------------------------------------------------------ gossip */

/* Find the first matching message handle in the supplied table. */
LOCAL_FUNCTION lantern_node_find_message
    UNWIND_END_PROLOGUE
    NODE_FIND_HANDLE
END_FUNCTION lantern_node_find_message

/* Removes the message entry x0: the last entry takes its place. */
LOCAL_FUNCTION lantern_node_drop_message
    FRAME 16
    PART    x9, x10, x19, Node_messages
    sub     x10, x10, #1
    str     x10, [x19, #(Node_messages + 8)]
    mov     x11, #NodeMessage__mem
    madd    x1, x10, x11, x9
    cmp     x1, x0
    b.eq    1f
    mov     x2, #NodeMessage__mem
    bl      lantern_copy
1:  UNFRAME 16
END_FUNCTION lantern_node_drop_message

/* x0 = 1 when the actions have room for x0 bytes and 4096 more, else 0; 0 when the room is below 0. Uses x9-x12. */
LOCAL_FUNCTION lantern_node_room
    UNWIND_END_PROLOGUE
    ldp     x9, x10, [x24, #8]
    ldr     x11, [x24]
    subs    x11, x11, x9
    b.lo    1f
    subs    x11, x11, x10
    b.lo    1f
    add     x12, x0, #4096
    cmp     x11, x12
    cset    x0, hs
    ret
1:  mov     x0, #0
    ret
END_FUNCTION lantern_node_room

/*
 * A VALIDATION of the libp2p message handle x0 with the result x1; for a handle of bit 63, a local
 * message's, lantern_node_api_local instead (node.md, Local messages).
 */
LOCAL_FUNCTION lantern_node_validation
    FRAME 16
    tbz     x0, #63, 2f
    bl      lantern_node_api_local
    b       1f
2:  stp     x0, x1, [sp, #16]
    mov     x0, #LIBP2P_EV_VALIDATION_SIZE
    bl      lantern_node_out
    cbz     x0, 1f
    mov     x9, #LIBP2P_EVENT_VALIDATION
    str     x9, [x0, #8]
    ldp     x9, x10, [sp, #16]
    stp     x9, x10, [x0, #16]
1:  UNFRAME 16
END_FUNCTION lantern_node_validation

/* The gossip topic x0 with the subnet x1 at the ForkDigest x2: an event of kind x3 (SUBSCRIBE or UNSUBSCRIBE). x21 the topic's length, x22 the kind. Locals: L a GossipTopic, L+24 a ByteList of the topic. */
LOCAL_FUNCTION lantern_node_sub
    ENTER 176
    mov     x22, x3
    str     x2, [sp, #(L + GossipTopic_fork_digest)]
    stp     x0, x1, [sp, #(L + GossipTopic_name)]
    mov     x9, #(24 + 128)
    mov     x10, #24
    stp     x9, x10, [sp, #(L + 24)]
    str     xzr, [sp, #(L + 40)]
    add     x0, sp, #L
    add     x1, sp, #(L + 24)
    bl      lantern_gossip_topic
    cbnz    x0, 9f
    ldr     x21, [sp, #(L + 40)]
    add     x0, x21, #(24 + 7)
    and     x0, x0, #~7
    bl      lantern_node_out
    cbz     x0, 9f
    stp     x22, x21, [x0, #8]
    add     x0, x0, #24
    add     x1, sp, #(L + 48)
    mov     x2, x21
    bl      lantern_copy
9:  LEAVE 176
END_FUNCTION lantern_node_sub

/*
 * The node's Status at x0 (92 bytes: v2; v1 is its first 84): compute_fork_digest of the
 * store's epoch, the store's finalized checkpoint (a zero root at GENESIS_EPOCH), head_root and its
 * slot, and earliest_slot.
 * x21 out, x22 the slot. Locals: L an epoch, L+8 a ForkDigest, L+16 a slot.
 */
LOCAL_FUNCTION lantern_node_status_bytes
    ENTER (NODE_FORK_LOCALS + (32 + 16) + NODE_CURRENT_SLOT_BYTES)
    mov     x21, x0
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (32 + 16))
    mov     x22, x0
    add     x1, x19, #Node_config
    NODE_FORK (L + ((32 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x9, #SLOTS_PER_EPOCH
    udiv    x9, x22, x9
    str     x9, [sp, #L]
    str     xzr, [sp, #(L + 8)]
    add     x0, x19, #Node_genesis_validators_root
    add     x1, sp, #L
    add     x2, x19, #Node_config
    mov     x3, x23
    add     x4, sp, #(L + 8)
    FORK_CALL compute_fork_digest
    mov     x0, x21                         /* fork_digest */
    add     x1, sp, #(L + 8)
    mov     x2, #4
    bl      lantern_copy
    add     x0, x21, #4                     /* finalized_root, finalized_epoch */
    add     x1, x20, #(Store_finalized_checkpoint + 8)
    mov     x2, #32
    bl      lantern_copy
    add     x0, x21, #36
    add     x1, x20, #Store_finalized_checkpoint
    mov     x2, #8
    bl      lantern_copy
    ldr     x9, [x20, #Store_finalized_checkpoint]  /* the genesis finalized checkpoint: a zero root */
    cbnz    x9, 2f
    add     x0, x21, #4
    mov     x1, #32
    ZERO_SPAN x0, x1, (L + 32)
2:  add     x0, x21, #44                    /* head_root, head_slot */
    add     x1, x19, #Node_head_root
    mov     x2, #32
    bl      lantern_copy
    add     x0, x19, #Node_head_root
    bl      lantern_node_find_block
    mov     x9, #0
    cmn     x0, #1
    b.eq    1f
    ldr     x9, [x1, #NodeBlock_slot]
1:  str     x9, [sp, #(L + 16)]
    add     x0, x21, #76
    add     x1, sp, #(L + 16)
    mov     x2, #8
    bl      lantern_copy
    ldr     x9, [x19, #Node_earliest_slot]  /* earliest_available_slot: Status v2; custody_slot above it and the column window's start */
    LDQ     x10, x19, Node_custody_slot
    cmp     x10, x9
    b.ls    2f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (32 + 16))
    mov     x11, #SLOTS_PER_EPOCH
    udiv    x0, x0, x11
    LDQ     x12, x19, Node_config + CONFIG_MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS
    subs    x0, x0, x12
    csel    x0, xzr, x0, lo
    mul     x0, x0, x11
    ldr     x9, [x19, #Node_earliest_slot]
    LDQ     x10, x19, Node_custody_slot
    cmp     x10, x0
    csel    x9, x10, x9, hi
2:  str     x9, [sp, #(L + 16)]
    add     x0, x21, #84
    add     x1, sp, #(L + 16)
    mov     x2, #8
    bl      lantern_copy
    LEAVE (NODE_FORK_LOCALS + (32 + 16) + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_status_bytes

/*
 * With NODE_FLAG_DISCV5, the node's record entries for the epoch at x0 of the fork x1: a
 * NODE_ACT_DISCV5 of SET_ENTRY events: eth2, attnets, from altair syncnets, from fulu cgc and nfd.
 * x21 the fork, x22 the action, x25 the next event. Locals: L the epoch.
 */
.set NODE_ENR_ACTION, 48 + 64 + 56 * 4
LOCAL_FUNCTION lantern_node_enr_entries
    ENTER 16
    ldr     x9, [x19, #Node_flags]
    tbz     x9, #6, 9f                      /* NODE_FLAG_DISCV5 */
    ldr     x9, [x0]
    str     x9, [sp, #L]
    mov     x21, x1
    mov     x0, #NODE_ACT_DISCV5
    mov     x1, #NODE_ENR_ACTION
    bl      lantern_node_act
    mov     x22, x0
    str     xzr, [x22, #16]
    mov     x9, #(NODE_ENR_ACTION - 24)
    mov     x10, #24
    stp     x9, x10, [x22, #24]
    add     x25, x22, #48
    mov     x9, #64                         /* eth2: the ENRForkID of the epoch */
    mov     x10, #DISCV5_EVENT_SET_ENTRY
    stp     x9, x10, [x25]
    mov     x9, #4
    MOVQ    x10, 0x32687465
    stp     x9, x10, [x25, #16]
    mov     x9, #16
    stp     xzr, x9, [x25, #32]
    add     x0, x19, #Node_genesis_validators_root
    add     x1, sp, #L
    add     x2, x19, #Node_config
    mov     x3, x23
    add     x4, x25, #48
    mov     x15, x21
    FORK_CALL compute_enr_fork_id
    add     x25, x25, #64
    mov     x9, #56                         /* attnets: the bits of the node's subnets */
    mov     x10, #DISCV5_EVENT_SET_ENTRY
    stp     x9, x10, [x25]
    mov     x9, #7
    MOVQ    x10, 0x007374656e747461
    stp     x9, x10, [x25, #16]
    mov     x9, #8
    stp     xzr, x9, [x25, #32]
    ldr     x9, [x19, #Node_attnets]
    str     x9, [x25, #48]
    add     x25, x25, #56
    cmp     x21, #FORK_ALTAIR
    b.lo    8f
    mov     x9, #56                         /* syncnets: the bits of the sync subnets the node keeps */
    mov     x10, #DISCV5_EVENT_SET_ENTRY
    stp     x9, x10, [x25]
    mov     x9, #8
    MOVQ    x10, 0x7374656e636e7973
    stp     x9, x10, [x25, #16]
    mov     x9, #1
    stp     xzr, x9, [x25, #32]
    LDQ     x9, x19, Node_syncnets
    str     x9, [x25, #48]
    add     x25, x25, #56
    cmp     x21, #FORK_FULU
    b.lo    8f
    mov     x9, #56                         /* cgc: the custody group count, big-endian, no leading zero byte */
    mov     x10, #DISCV5_EVENT_SET_ENTRY
    stp     x9, x10, [x25]
    mov     x9, #3
    MOVQ    x10, 0x636763
    stp     x9, x10, [x25, #16]
    str     xzr, [x25, #32]
    str     xzr, [x25, #48]
    LDQ     x11, x19, Node_custody_count
    clz     x12, x11                        /* n bytes: 8 - its leading zero bytes */
    lsr     x12, x12, #3
    mov     x13, #8
    sub     x12, x13, x12
    str     x12, [x25, #40]
    cbz     x12, 1f
    rev     x11, x11                        /* big-endian; its last n bytes move to the front */
    sub     x13, x13, x12
    lsl     x13, x13, #3
    lsr     x11, x11, x13
    str     x11, [x25, #48]
1:  add     x25, x25, #56
    mov     x9, #56                         /* nfd: the next fork digest */
    mov     x10, #DISCV5_EVENT_SET_ENTRY
    stp     x9, x10, [x25]
    mov     x9, #3
    MOVQ    x10, 0x64666e
    stp     x9, x10, [x25, #16]
    mov     x9, #4
    stp     xzr, x9, [x25, #32]
    str     xzr, [x25, #48]
    add     x0, x19, #Node_genesis_validators_root
    add     x1, sp, #L
    add     x2, x19, #Node_config
    mov     x3, x23
    add     x4, x25, #48
    CALL_GLOBAL lantern_gloas_compute_next_fork_digest     /* the last fork's: it knows every fork's version */
    add     x25, x25, #56
8:  add     x9, x22, #48                    /* the events' bytes */
    sub     x9, x25, x9
    str     x9, [x22, #40]
9:  LEAVE 16
END_FUNCTION lantern_node_enr_entries

/* Compare the requested short key with decoded ENR pairs in order.
 * The result is a record-relative u32 offset and u32 length, or two zeros. */
LOCAL_FUNCTION lantern_node_enr_pair
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #DISCV5_ENR_COUNT]
    add     x0, x0, #DISCV5_ENR_PAIRS
    ldr     x10, [x2]
    add     x2, x2, #8
1:  cbz     x9, 5f
    ldr     w11, [x0, #DISCV5_PAIR_KEY_LEN]
    cmp     x11, x10
    b.ne    4f
    ldr     w11, [x0, #DISCV5_PAIR_KEY_OFFSET]
    add     x11, x1, x11
    add     x12, x10, #0
2:  cbz     x12, 3f
    sub     x12, x12, #1
    add     x13, x11, x12
    ldrb    w13, [x13]
    add     x14, x2, x12
    ldrb    w14, [x14]
    cmp     x13, x14
    b.ne    4f
    b       2b
3:  ldr     w11, [x0, #DISCV5_PAIR_VALUE_KIND]
    cmp     x11, #1
    b.ne    5f
    ldr     x11, [x0, #DISCV5_PAIR_VALUE_OFFSET]
    b       6f
4:  add     x0, x0, #DISCV5_PAIR_SIZE
    sub     x9, x9, #1
    b       1b
5:  mov     x11, #0
6:  str     x11, [x3]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_enr_pair

/*
 * The node record of the NODE_EV_ENR x0: a DIAL of its TCP address when it has an ip, a tcp
 * pair of 1 or 2 bytes, an eth2 pair of compute_fork_digest at the store's epoch, a peer ID no
 * NodePeer has, and room for a peer. x21 the record's ByteList, x22 the Enr, x25 the scratch size,
 * restored on return, x26 the port, x27 the DIAL. Locals: L the peer ID (39 bytes), L+48 the
 * node's Status (96), whose first 4 bytes are that digest.
 */
LOCAL_FUNCTION lantern_node_enr
    ENTER (NODE_FORK_LOCALS + 208 + NODE_CURRENT_SLOT_BYTES)
    add     x21, x0, #NodeEvent_bytes
    ldr     x25, [x23]
    MOVQ    x9, DISCV5_ENR_SIZE + DISCV5_ENR_SCRATCH    /* the Enr and its scratch at the end of scratch */
    subs    x10, x25, x9
    b.lo    9f
    str     x10, [x23]
    add     x22, x23, x10
    add     x1, x22, #DISCV5_ENR_SIZE
    MOVQ    x9, DISCV5_ENR_SCRATCH
    str     x9, [x1]
    mov     x0, x21
    mov     x2, x22
    CALL_GLOBAL discv5_enr_decode
    cbnz    x0, 9f
    ldr     x9, [x22, #DISCV5_ENR_HAS]
    tbz     x9, #0, 9f                      /* an ip */
    mov     x0, x22                         /* a tcp port of 1 or 2 bytes */
    ldr     x1, [x21, #8]
    add     x1, x21, x1
    MOVQ    x2, 0x706374
    mov     x3, #3
    stp     x3, x2, [sp, #(L + 160)]
    add     x2, sp, #(L + 160)
    add     x3, sp, #(L + 176)
    bl      lantern_node_enr_pair
    ldr     w0, [sp, #(L + 176)]
    ldr     w1, [sp, #(L + 180)]
    cbz     x0, 91f
    ldr     x9, [x21, #8]
    add     x0, x0, x21
    add     x0, x0, x9
91:
    cbz     x0, 9f
    cmp     x1, #1
    b.lo    9f
    cmp     x1, #2
    b.hi    9f
    ldrb    w26, [x0]
    b.ne    1f
    ldrb    w9, [x0, #1]
    orr     x26, x9, x26, lsl #8
1:  mov     x0, x22                         /* an eth2 of the node's fork_digest */
    ldr     x1, [x21, #8]
    add     x1, x21, x1
    MOVQ    x2, 0x32687465
    mov     x3, #4
    stp     x3, x2, [sp, #(L + 160)]
    add     x2, sp, #(L + 160)
    add     x3, sp, #(L + 176)
    bl      lantern_node_enr_pair
    ldr     w0, [sp, #(L + 176)]
    ldr     w1, [sp, #(L + 180)]
    cbz     x0, 91f
    ldr     x9, [x21, #8]
    add     x0, x0, x21
    add     x0, x0, x9
91:
    cbz     x0, 9f
    cmp     x1, #4
    b.lo    9f
    ldrb    w9, [x0]
    ldrb    w10, [x0, #1]
    orr     w9, w9, w10, lsl #8
    ldrb    w10, [x0, #2]
    orr     w9, w9, w10, lsl #16
    ldrb    w10, [x0, #3]
    orr     w9, w9, w10, lsl #24
    str     w9, [sp, #L]
    add     x0, sp, #(L + 48)
    bl      lantern_node_status_bytes
    ldr     w9, [sp, #L]
    ldr     w10, [sp, #(L + 48)]
    cmp     w9, w10
    b.ne    9f
    MOVQ    x9, 0x0000211202082500          /* the peer ID: identity multihash of the protobuf secp256k1 key */
    str     x9, [sp, #L]
    add     x0, sp, #(L + 6)
    add     x1, x22, #DISCV5_ENR_PUBKEY
    mov     x2, #33
    bl      lantern_copy
    PART    x9, x10, x19, Node_peers        /* not a peer of the node */
2:  cbz     x10, 4f
    ldr     x11, [x9, #NodePeer_id_len]
    cmp     x11, #39
    b.ne    3f
    mov     x12, #0
5:  cmp     x12, #39
    b.hs    9f
    add     x13, x9, #NodePeer_id
    ldrb    w14, [x13, x12]
    add     x15, sp, #L
    ldrb    w15, [x15, x12]
    cmp     w14, w15
    b.ne    3f
    add     x12, x12, #1
    b       5b
3:  add     x9, x9, #NodePeer__mem
    sub     x10, x10, #1
    b       2b
4:  mov     x0, x19
    add     x1, sp, #(L + 96)
    bl      lantern_node_peer_room
    ldr     x0, [sp, #(L + 96)]
    ldr     x1, [sp, #(L + 96 + 8)]
    ldr     x2, [sp, #(L + 96 + 16)]
    cmp     x2, x1
    b.lo    41f
    cmp     x2, x0
    b.hs    9f
    /* Preserve the dial port across the peer fold. */
    str     x26, [sp, #(L + 120)]
    SHORT_COLUMNS 192
    ldr     x26, [sp, #(L + 120)]
    stp     x0, x1, [sp, #(L + 96)]
    orr     x9, x0, x1
    cbz     x9, 9f
    mov     x0, x22                         /* the record's custody: of its cgc, or of CUSTODY_REQUIREMENT groups */
    ldr     x1, [x21, #8]
    add     x1, x21, x1
    MOVQ    x2, 0x636763
    mov     x3, #3
    stp     x3, x2, [sp, #(L + 160)]
    add     x2, sp, #(L + 160)
    add     x3, sp, #(L + 176)
    bl      lantern_node_enr_pair
    ldr     w0, [sp, #(L + 176)]
    ldr     w1, [sp, #(L + 180)]
    cbz     x0, 91f
    ldr     x9, [x21, #8]
    add     x0, x0, x21
    add     x0, x0, x9
91:
    ldr     x9, [x19, #(Node_config + CONFIG_CUSTODY_REQUIREMENT)]
    cbz     x0, 43f
    cmp     x1, #8
    b.hi    9f
    mov     x9, #0                          /* big-endian, no leading zero byte */
42: cbz     x1, 43f
    ldrb    w10, [x0], #1
    orr     x9, x10, x9, lsl #8
    sub     x1, x1, #1
    b       42b
43: add     x10, x22, #DISCV5_ENR_NODE_ID   /* its NodeID: the digest's bytes in reverse order */
    add     x11, sp, #(L + 48 + 31)
    mov     x12, #32
44: ldrb    w13, [x10], #1
    strb    w13, [x11], #-1
    subs    x12, x12, #1
    b.ne    44b
    add     x0, sp, #(L + 48)
    mov     x1, x9
    add     x2, x19, #Node_config
    add     x3, sp, #(L + 80)
    bl      lantern_node_custody_columns
    ldp     x9, x10, [sp, #(L + 80)]        /* a short column in it: a column dial */
    ldp     x11, x12, [sp, #(L + 96)]
    and     x9, x9, x11
    and     x10, x10, x12
    orr     x9, x9, x10
    cbz     x9, 9f
41: mov     x0, #LIBP2P_EV_DIAL_SIZE        /* the DIAL */
    bl      lantern_node_out
    cbz     x0, 9f
    mov     x27, x0
    mov     x9, #LIBP2P_EVENT_DIAL
    str     x9, [x27, #8]
    bl      lantern_node_new_id
    orr     x0, x0, #NODE_DIAL_TAG
    str     x0, [x27, #LIBP2P_EV_TAG]
    mov     x9, #4
    stp     x9, x26, [x27, #(LIBP2P_EV_DIAL_ADDR + LIBP2P_ADDR_FAMILY)]
    stp     xzr, xzr, [x27, #(LIBP2P_EV_DIAL_ADDR + LIBP2P_ADDR_IP)]
    ldr     w9, [x22, #DISCV5_ENR_IP4]
    str     w9, [x27, #(LIBP2P_EV_DIAL_ADDR + LIBP2P_ADDR_IP)]
    mov     x9, #39
    str     x9, [x27, #LIBP2P_EV_DIAL_ID_LEN]
    add     x0, x27, #LIBP2P_EV_DIAL_ID
    mov     x1, #48
    ZERO_SPAN x0, x1, (L + 144)
    add     x0, x27, #LIBP2P_EV_DIAL_ID
    add     x1, sp, #L
    mov     x2, #39
    bl      lantern_copy
    mov     x9, #LIBP2P_TCP
    stp     x9, xzr, [x27, #LIBP2P_EV_DIAL_TRANSPORT]
    ldr     x9, [x19, #Node_dialing]
    add     x9, x9, #1
    str     x9, [x19, #Node_dialing]
9:  str     x25, [x23]
    LEAVE (NODE_FORK_LOCALS + 208 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_enr

/*
 * With NODE_FLAG_DISCV5, below the open room or with short columns (node.md, the peer room), a
 * NODE_ACT_DISCV5 of a LOOKUP whose target is the 32 entropy bytes of the tick x0, when lookup_ms
 * is 0 or NODE_LOOKUP_MS before time_ms. Then, with short columns and dialing + the peers at the
 * capacity, a DISCONNECT of the last peer with NODE_PEER_METADATA whose custody holds none of the
 * node's columns. x21 the tick, then a peer; x22 the action, then the peers left; x25 and x26 the
 * short columns.
 */
LOCAL_FUNCTION lantern_node_lookup
    ENTER (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
    mov     x21, x0
    ldr     x9, [x19, #Node_flags]
    tbz     x9, #6, 9f
    ldr     x9, [x19, #Node_lookup_ms]
    cbz     x9, 1f
    ldr     x10, [x19, #Node_time_ms]
    MOVQ    x11, NODE_LOOKUP_MS
    add     x9, x9, x11
    cmp     x10, x9
    b.lo    9f
1:  SHORT_COLUMNS 0
    mov     x25, x0
    mov     x26, x1
    mov     x0, x19
    add     x1, sp, #(L + 0)
    bl      lantern_node_peer_room
    ldr     x0, [sp, #(L + 0)]
    ldr     x1, [sp, #(L + 0 + 8)]
    ldr     x2, [sp, #(L + 0 + 16)]
    cmp     x2, x1
    b.lo    2f
    orr     x9, x25, x26
    cbz     x9, 9f
2:  mov     x0, #96                         /* the action: 16, 24 a ByteList, 48 the LOOKUP */
    bl      lantern_node_room
    cbz     x0, 9f
    mov     x0, #NODE_ACT_DISCV5
    mov     x1, #96
    bl      lantern_node_act
    mov     x22, x0
    str     xzr, [x22, #16]
    mov     x9, #72
    mov     x10, #24
    stp     x9, x10, [x22, #24]
    mov     x9, #DISCV5_EV_LOOKUP_SIZE
    str     x9, [x22, #40]
    mov     x10, #DISCV5_EVENT_LOOKUP
    stp     x9, x10, [x22, #48]
    add     x0, x22, #(48 + DISCV5_EV_LOOKUP_TARGET)
    add     x1, x21, #LIBP2P_TICK_ENTROPY
    mov     x2, #32
    bl      lantern_copy
    ldr     x9, [x19, #Node_time_ms]
    cmp     x9, #1
    csinc   x9, x9, xzr, hs
    str     x9, [x19, #Node_lookup_ms]
    orr     x9, x25, x26                    /* short columns and no room: the last spare peer goes */
    cbz     x9, 9f
    mov     x0, x19
    add     x1, sp, #(L + 0)
    bl      lantern_node_peer_room
    ldr     x0, [sp, #(L + 0)]
    ldr     x1, [sp, #(L + 0 + 8)]
    ldr     x2, [sp, #(L + 0 + 16)]
    cmp     x2, x0
    b.lo    9f
    PART    x21, x22, x19, Node_peers
    cbz     x22, 9f
    sub     x9, x22, #1
    mov     x10, #NodePeer__mem
    madd    x21, x9, x10, x21
3:  ldr     x9, [x21, #NodePeer_flags]
    tst     x9, #NODE_PEER_METADATA
    b.eq    4f
    ldp     x9, x10, [x21, #NodePeer_custody]   /* none of the node's columns */
    ldp     x11, x12, [x19, #Node_columns]
    and     x9, x9, x11
    and     x10, x10, x12
    orr     x9, x9, x10
    cbz     x9, 5f
4:  sub     x21, x21, #NodePeer__mem
    subs    x22, x22, #1
    b.ne    3b
    b       9f
5:  mov     x0, #LIBP2P_EVENT_DISCONNECT
    ldr     x1, [x21, #NodePeer_handle]
    bl      lantern_node_out_handle
9:  LEAVE (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_lookup

/*
 * The gossip topics of the fork x0 at the ForkDigest x1: an event of kind x2 (SUBSCRIBE or
 * UNSUBSCRIBE) for each. x21 the fork, x22 a subnet, x25 the subnets. Locals: L the digest, L+8
 * the kind.
 */
LOCAL_FUNCTION lantern_node_topics
    ENTER 16
    mov     x21, x0
    stp     x1, x2, [sp, #L]
    .irp name, GOSSIP_BEACON_BLOCK, GOSSIP_BEACON_AGGREGATE_AND_PROOF, GOSSIP_VOLUNTARY_EXIT, GOSSIP_PROPOSER_SLASHING, GOSSIP_ATTESTER_SLASHING
    mov     x0, #\name
    mov     x1, #0
    ldp     x2, x3, [sp, #L]
    bl      lantern_node_sub
    .endr
    mov     x22, #0                         /* beacon_attestation of each subnet the node keeps */
10: cmp     x22, #ATTESTATION_SUBNET_COUNT
    b.hs    12f
    LDQ     x9, x19, Node_subnets
    lsr     x9, x9, x22
    tbz     x9, #0, 11f
    mov     x0, #GOSSIP_BEACON_ATTESTATION
    mov     x1, x22
    ldp     x2, x3, [sp, #L]
    bl      lantern_node_sub
11: add     x22, x22, #1
    b       10b
12:
    cmp     x21, #FORK_ALTAIR
    b.lo    9f
    mov     x0, #GOSSIP_SYNC_COMMITTEE_CONTRIBUTION_AND_PROOF
    mov     x1, #0
    ldp     x2, x3, [sp, #L]
    bl      lantern_node_sub
    mov     x22, #0                         /* sync_committee of each sync subnet the node keeps */
13: cmp     x22, #SYNC_COMMITTEE_SUBNET_COUNT
    b.hs    14f
    LDQ     x9, x19, Node_syncnets
    lsr     x9, x9, x22
    tbz     x9, #0, 15f
    mov     x0, #GOSSIP_SYNC_COMMITTEE
    mov     x1, x22
    ldp     x2, x3, [sp, #L]
    bl      lantern_node_sub
15: add     x22, x22, #1
    b       13b
14: mov     x0, #GOSSIP_LIGHT_CLIENT_FINALITY_UPDATE   /* the light client topics */
    mov     x1, #0
    ldp     x2, x3, [sp, #L]
    bl      lantern_node_sub
    mov     x0, #GOSSIP_LIGHT_CLIENT_OPTIMISTIC_UPDATE
    mov     x1, #0
    ldp     x2, x3, [sp, #L]
    bl      lantern_node_sub
    cmp     x21, #FORK_CAPELLA
    b.lo    9f
    mov     x0, #GOSSIP_BLS_TO_EXECUTION_CHANGE
    mov     x1, #0
    ldp     x2, x3, [sp, #L]
    bl      lantern_node_sub
    cmp     x21, #FORK_DENEB                /* deneb and electra: every blob sidecar subnet */
    b.lo    9f
    cmp     x21, #FORK_FULU
    b.hs    4f
    LDQ     x25, x19, Node_config + CONFIG_BLOB_SIDECAR_SUBNET_COUNT
    cmp     x21, #FORK_ELECTRA
    b.lo    2f
    LDQ     x25, x19, Node_config + CONFIG_BLOB_SIDECAR_SUBNET_COUNT_ELECTRA
2:  mov     x22, #0
3:  cmp     x22, x25
    b.hs    9f
    mov     x0, #GOSSIP_BLOB_SIDECAR
    mov     x1, x22
    ldp     x2, x3, [sp, #L]
    bl      lantern_node_sub
    add     x22, x22, #1
    b       3b
4:  cmp     x21, #FORK_GLOAS               /* gloas: the bid, payload, PTC message and preferences topics */
    b.lo    8f
    .irp name, GOSSIP_EXECUTION_PAYLOAD_BID, GOSSIP_EXECUTION_PAYLOAD, GOSSIP_PAYLOAD_ATTESTATION_MESSAGE, GOSSIP_PROPOSER_PREFERENCES
    mov     x0, #\name
    mov     x1, #0
    ldp     x2, x3, [sp, #L]
    bl      lantern_node_sub
    .endr
8:  LDQ     x25, x19, Node_config + CONFIG_DATA_COLUMN_SIDECAR_SUBNET_COUNT   /* fulu: the subnet of each column sampled, once */
    cbz     x25, 9f
    mov     x26, #0                         /* the subnets subscribed: x26 below 64, x27 from 64 */
    mov     x27, #0
    mov     x22, #0
5:  cmp     x22, #128
    b.hs    9f
    mov     x0, x22
    bl      lantern_node_sampled
    cbz     x0, 7f
    udiv    x9, x22, x25                    /* compute_subnet_for_data_column_sidecar: column % DATA_COLUMN_SIDECAR_SUBNET_COUNT */
    msub    x1, x9, x25, x22
    mov     x10, #1
    lsl     x10, x10, x1
    cmp     x1, #64
    b.hs    6f
    tst     x26, x10
    b.ne    7f
    orr     x26, x26, x10
    b       61f
6:  tst     x27, x10
    b.ne    7f
    orr     x27, x27, x10
61: mov     x0, #GOSSIP_DATA_COLUMN_SIDECAR
    ldp     x2, x3, [sp, #L]
    bl      lantern_node_sub
7:  add     x22, x22, #1
    b       5b
9:  LEAVE 16
END_FUNCTION lantern_node_topics

/*
 * x0 = the attestation subnets of the node at epoch x0 (node.md), bit i for subnet i:
 * lantern_compute_subscribed_subnet of the node ID for each index below SUBNETS_PER_NODE, of the
 * fork of the store's slot; 0 on a failure. Apart from lantern_node_subscribe, as FORK_CALL takes the
 * labels 81 to 89. x21 the index, x22 the subnets, x25 the fork. Locals: L the epoch, L+8 the
 * index, L+16 a subnet.
 */
LOCAL_FUNCTION lantern_node_attnets
    ENTER (NODE_FORK_LOCALS + 32 + NODE_CURRENT_SLOT_BYTES)
    str     x0, [sp, #L]
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 32)
    add     x1, x19, #Node_config
    NODE_FORK (L + (32 + NODE_CURRENT_SLOT_BYTES))
    mov     x25, x0
    mov     x22, #0
    mov     x21, #0
1:  LDQ     x9, x19, Node_config + CONFIG_SUBNETS_PER_NODE
    cmp     x21, x9
    b.hs    9f
    cmp     x21, #ATTESTATION_SUBNET_COUNT
    b.hs    9f
    str     x21, [sp, #(L + 8)]
    mov     x15, x25
    add     x0, x19, #Node_node_id
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    add     x3, x19, #Node_config
    mov     x4, x23
    add     x5, sp, #(L + 16)
    FORK_CALL compute_subscribed_subnet
    cbnz    x0, 8f
    ldr     x9, [sp, #(L + 16)]
    and     x9, x9, #(ATTESTATION_SUBNET_COUNT - 1)
    mov     x10, #1
    lsl     x10, x10, x9
    orr     x22, x22, x10
    add     x21, x21, #1
    b       1b
8:  mov     x22, #0
9:  mov     x0, x22
    LEAVE (NODE_FORK_LOCALS + 32 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_attnets

/* Install a resolved attestation mask. Check sequence exhaustion before either store. */
LOCAL_FUNCTION lantern_node_attnets_set
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x1]
    cmp     x9, x10
    b.eq    1f
    ldr     x11, [x2]
    add     x11, x11, #1
    cbz     x11, 2f
    str     x9, [x1]
    str     x11, [x2]
1:  mov     x0, #LANTERN_OK
    ret
2:  mov     x0, #LANTERN_INVALID_OVERFLOW
    ret
END_FUNCTION lantern_node_attnets_set

/* One bit per changed subnet on the current and optional next digest. */
LOCAL_FUNCTION lantern_node_subnet_topics
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    ldr     x11, [x0, #16]
    eor     x10, x9, x10
    cmp     x11, #0
    and     x11, x9, x10
    csel    x10, xzr, x11, eq
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_subnet_topics

/* The subscription driver emits in subnet order. Reuse the inactive
 * current-slot scratch for the query, masks and loop cursor. */
.macro NODE_SUBNET_EVENTS take, omit, kind, topic
    stp     \take, \omit, [sp, #(L + 32)]
    ldr     x9, [x19, #Node_next_digest]
    str     x9, [sp, #(L + 48)]
    add     x0, sp, #(L + 32)
    add     x1, sp, #(L + 56)
    bl      lantern_node_subnet_topics
    cbnz    x0, 9f
    mov     x25, #0
971:
    cmp     x25, #64
    b.hs    973f
    ldr     x9, [sp, #(L + 56)]
    lsr     x9, x9, x25
    tbz     x9, #0, 972f
    mov     x0, #\topic
    mov     x1, x25
    ldr     x2, [x19, #Node_fork_digest]
    mov     x3, #\kind
    bl      lantern_node_sub
    ldr     x9, [sp, #(L + 64)]
    lsr     x9, x9, x25
    tbz     x9, #0, 972f
    mov     x0, #\topic
    mov     x1, x25
    ldr     x2, [sp, #(L + 48)]
    mov     x3, #\kind
    bl      lantern_node_sub
972:
    add     x25, x25, #1
    b       971b
973:
.endm

/* Scan expiry words from high to low, folding one bit per word into
 * the mask. The current time and the initial mask are caller inputs. */
LOCAL_FUNCTION lantern_node_subnets_want
    UNWIND_END_PROLOGUE
    ldr     x10, [x1]
    mov     x9, #0
    mov     x13, #1
    mov     x11, #ATTESTATION_SUBNET_COUNT
1:  sub     x11, x11, #1
    lsl     x12, x11, #3
    add     x12, x0, x12
    ldr     x12, [x12]
    cmp     x10, x12
    csel    x12, x13, xzr, lo
    add     x9, x9, x9
    add     x9, x9, x12
    cbnz    x11, 1b
    ldr     x10, [x2]
    orr     x9, x9, x10
    str     x9, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_subnets_want

/* Scan expiry words from high to low, folding one bit per word into
 * the mask. The current time and the initial mask are caller inputs. */
LOCAL_FUNCTION lantern_node_syncnets_want
    UNWIND_END_PROLOGUE
    ldr     x10, [x1]
    mov     x9, #0
    mov     x13, #1
    mov     x11, #SYNC_COMMITTEE_SUBNET_COUNT
1:  sub     x11, x11, #1
    lsl     x12, x11, #3
    add     x12, x0, x12
    ldr     x12, [x12]
    cmp     x10, x12
    csel    x12, x13, xzr, lo
    add     x9, x9, x9
    add     x9, x9, x12
    cbnz    x11, 1b
    ldr     x10, [x2]
    orr     x9, x9, x10
    str     x9, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_syncnets_want
.if ATTESTATION_SUBNET_COUNT > 64 || SYNC_COMMITTEE_SUBNET_COUNT > 8
.error "node_subnets_want: the subnets fit a u64, the sync subnets the MetaData's syncnets byte"
.endif

/* Select newly required subnets in both halves of the projected custody set. */
LOCAL_FUNCTION lantern_node_column_raise_topics
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    ldr     x11, [x0, #16]
    ldr     x12, [x0, #24]
    eor     x10, x9, x10
    and     x9, x9, x10
    eor     x12, x11, x12
    and     x10, x11, x12
    str     x9, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_column_raise_topics

/* Count rows with a matching root and valid status. Query is a root,
 * row count and byte stride. The output is a separate count word. */
.if NodeBlob_status != 56 || NODE_BLOB_VALID != 2
.error "reconstruction count requires the NodeBlob status layout"
.endif
LOCAL_FUNCTION lantern_node_recon_count
    UNWIND_END_PROLOGUE
    mov     x9, #0
    mov     x13, #0
1:  ldr     x10, [x1, #32]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    eor     x10, x10, x11
    ldr     x11, [x0, #8]
    ldr     x12, [x1, #8]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #16]
    ldr     x12, [x1, #16]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #24]
    ldr     x12, [x1, #24]
    eor     x11, x11, x12
    orr     x10, x10, x11
    ldr     x11, [x0, #56]
    mov     x12, #NODE_BLOB_VALID
    eor     x11, x11, x12
    orr     x10, x10, x11
    cbnz    x10, 3f
    add     x13, x13, #1
3:  ldr     x10, [x1, #40]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  str     x13, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_recon_count

/*
 * The reconstruction (node.md), at the quiet point: with recon_state 0, the first root of
 * NODE_BLOB_VALID column sidecars of a fulu slot, NUMBER_OF_COLUMNS / 2 or more and fewer than
 * NUMBER_OF_COLUMNS, not recon_failed, a third of its slot past: the join of their bytes, the
 * buffer of all sidecars, the work; with recon_state 2, a PUBLISH_SIDECAR of the next column the
 * node lacks, or the end. With fewer columns than NUMBER_OF_COLUMNS / 2, no root: an entry is
 * NODE_BLOB_VALID only for a column the node samples. An entry of the root of the last entry
 * weighed is not weighed again. x21 an entry, x22 the entries left, x25 the count, x26 the last
 * entry weighed, then the root's entry, x27 a column, x28 the joined id. Locals: L the join
 * action, L+8 the ids written.
 */
LOCAL_FUNCTION lantern_node_reconstruct_due
    ENTER (NODE_FORK_LOCALS + 80)
    LDQ     x9, x19, Node_recon_state
    cmp     x9, #2
    b.eq    50f
    cbnz    x9, 99f
    add     x0, x19, #Node_columns
    add     x1, sp, #L
    bl      lantern_node_column_count               /* fewer columns than half: no root has half */
    ldr     x0, [sp, #L]
    cmp     x0, #(NUMBER_OF_COLUMNS / 2)
    b.lo    99f
    mov     x26, #0
    PART    x21, x22, x19, Node_blobs
1:  cbz     x22, 99f
    ldr     x9, [x21, #NodeBlob_status]
    cmp     x9, #NODE_BLOB_VALID
    b.ne    3f
    cbz     x26, 10f                        /* the root of the last entry weighed: weighed */
    NE32    x26, x21, 10f
    b       3f
10: mov     x26, x21
    ldr     x0, [x21, #NodeBlob_slot]
    add     x1, x19, #Node_config
    NODE_FORK (L + 16)
    cmp     x0, #FORK_FULU
    b.lo    3f
    ADDQ    x9, x19, Node_recon_failed
    NE32    x9, x21, 11f
    b       3f
11: PART    x0, x9, x19, Node_blobs
    mov     x10, #NodeBlob__mem
    add     x1, sp, #(L + NODE_FORK_LOCALS + 16)
    stp     x9, x10, [x1, #32]
    ldp     x9, x10, [x21]
    stp     x9, x10, [x1]
    ldp     x9, x10, [x21, #16]
    stp     x9, x10, [x1, #16]
    add     x2, x1, #48
    bl      lantern_node_recon_count
    ldr     x0, [sp, #(L + NODE_FORK_LOCALS + 64)]
    cmp     x0, #(NUMBER_OF_COLUMNS / 2)
    b.lo    3f
    cmp     x0, #NUMBER_OF_COLUMNS
    b.hs    3f
    mov     x25, x0
    ldr     x9, [x21, #NodeBlob_slot]       /* a third of its slot past */
    LDQ     x10, x19, Node_config + CONFIG_SLOT_DURATION_MS
    ldr     x11, [x20, #Store_genesis_time_ms]
    madd    x11, x9, x10, x11
    mov     x12, #3
    udiv    x12, x10, x12
    add     x11, x11, x12
    ldr     x9, [x19, #Node_time_ms]
    cmp     x9, x11
    b.lo    3f
    mov     x0, #1024
    add     x0, x0, x25, lsl #3
    bl      lantern_node_room
    cbz     x0, 99f
    b       20f
3:  add     x21, x21, #NodeBlob__mem
    sub     x22, x22, #1
    b       1b
20: mov     x26, x21
    bl      lantern_node_new_id                     /* the join of the held sidecars, by index */
    mov     x28, x0
    mov     x0, #NODE_ACT_BYTES_JOIN
    lsl     x1, x25, #3
    add     x1, x1, #32
    bl      lantern_node_act
    stp     x28, x25, [x0, #16]
    str     x0, [sp, #L]
    str     xzr, [sp, #(L + 8)]
    mov     x27, #0
21: cmp     x27, #NUMBER_OF_COLUMNS
    b.hs    22f
    add     x0, x26, #NodeBlob_block_root
    mov     x1, x27
    NODE_BLOB_LOOKUP (L + NODE_FORK_LOCALS + 16)
    cbz     x0, 23f
    ldr     x9, [sp, #(L + 8)]
    cmp     x9, x25
    b.hs    23f
    ldr     x10, [x0, #NodeBlob_data_id]
    ldr     x11, [sp, #L]
    add     x11, x11, #32
    str     x10, [x11, x9, lsl #3]
    add     x9, x9, #1
    str     x9, [sp, #(L + 8)]
23: add     x27, x27, #1
    b       21b
22: bl      lantern_node_new_id                     /* the buffer of every sidecar */
    STQ     x0, x19, Node_recon_buffer
    mov     x0, #NODE_ACT_BYTES_NEW
    mov     x1, #NODE_ACT_BYTES_NEW_SIZE
    bl      lantern_node_act
    LDQ     x9, x19, Node_recon_buffer
    ldr     x10, [x26, #NodeBlob_length]
    add     x10, x10, #(24 + 7)
    and     x10, x10, #~7
    mov     x11, #NUMBER_OF_COLUMNS
    mul     x10, x10, x11
    add     x10, x10, #24
    stp     x9, x10, [x0, #16]
    mov     x0, #NODE_WORK_RECONSTRUCT
    mov     x1, #0
    LDQ     x2, x19, Node_recon_buffer
    mov     x3, x28
    mov     x4, #0
    mov     x5, #0
    bl      lantern_node_work
    mov     x0, #NODE_ACT_BYTES_FREE
    mov     x1, x28
    mov     x2, #0
    bl      lantern_node_ids
    ADDQ    x0, x19, Node_recon_root
    add     x1, x26, #NodeBlob_block_root
    COPY32  x0, x1
    ldr     x9, [x26, #NodeBlob_slot]
    STQ     x9, x19, Node_recon_slot
    mov     x9, #1
    STQ     x9, x19, Node_recon_state
    b       99f
50: LDQ     x27, x19, Node_recon_next       /* the next column the node lacks */
51: cmp     x27, #NUMBER_OF_COLUMNS
    b.hs    59f
    ADDQ    x0, x19, Node_recon_root
    mov     x1, x27
    NODE_BLOB_LOOKUP (L + NODE_FORK_LOCALS + 16)
    cbz     x0, 52f
    add     x27, x27, #1
    b       51b
52: mov     x0, #NODE_ACT_WORK_SIZE
    bl      lantern_node_room
    cbz     x0, 99f
    mov     x0, #NODE_WORK_PUBLISH_SIDECAR
    mov     x1, #0
    LDQ     x2, x19, Node_recon_buffer
    mov     x3, #0
    mov     x4, #-1
    mov     x5, x27
    bl      lantern_node_work
    add     x9, x27, #1
    STQ     x9, x19, Node_recon_next
    mov     x9, #3
    STQ     x9, x19, Node_recon_state
    b       99f
59: mov     x0, #NODE_ACT_BYTES_FREE        /* none left: the buffer goes */
    LDQ     x1, x19, Node_recon_buffer
    mov     x2, #0
    bl      lantern_node_ids
    STQ     xzr, x19, Node_recon_state
99: LEAVE (NODE_FORK_LOCALS + 80)
END_FUNCTION lantern_node_reconstruct_due

/*
 * (data, settings, scratch, out): node.md, lantern_node_reconstruct: for each blob,
 * crypto_kzg_recover_cells_and_kzg_proofs of the held cells, then every column's sidecar. x19
 * scratch, x20 settings, x21 out, x22 the held sidecars, x23 the blobs, x24 a sidecar's length,
 * x25 an out ByteList's size, x26 a row or a column, x27 an entry or a column, x28 the first
 * sidecar's bytes. Locals: L the data's end, L+8 the KzgScratch, L+16 the CellIndexList, L+24 the
 * CellList, L+32 the recovered cells, L+40 their proofs, L+48 the held sidecars' bytes.
 */
.set RECON_KZG, 64
.set RECON_INDICES, RECON_KZG + CRYPTO_KZG_SCRATCH
.set RECON_CELLS, RECON_INDICES + 1056
.set RECON_OUT_CELLS, RECON_CELLS + 24 + 128 * 2048
.set RECON_OUT_PROOFS, RECON_OUT_CELLS + 128 * 2048
.set RECON_HELD, RECON_OUT_PROOFS + 128 * 48
.set RECON_SCRATCH, RECON_HELD + 128 * 8
.set RECON_FIXED, 356                       /* a DataColumnSidecar's fixed part */
.set RECON_ROW, 2048 + 48 + 48              /* its bytes for each blob: a cell, a commitment, a proof */
.if RECON_SCRATCH > CRYPTO_KZG_SCRATCH + 540672
.error "the reconstruction's scratch is past its documented need"
.endif
FUNCTION lantern_node_reconstruct
    ENTER 64
    mov     x20, x1
    mov     x19, x2
    mov     x21, x3
    ldr     x9, [x19]
    MOVQ    x10, CRYPTO_KZG_SCRATCH + 540672
    cmp     x9, x10
    b.lo    8f
    MOVQ    x9, RECON_KZG
    add     x9, x19, x9
    str     x9, [sp, #(L + 8)]
    MOVQ    x9, RECON_INDICES
    add     x9, x19, x9
    str     x9, [sp, #(L + 16)]
    MOVQ    x9, RECON_CELLS
    add     x9, x19, x9
    str     x9, [sp, #(L + 24)]
    MOVQ    x9, RECON_OUT_CELLS
    add     x9, x19, x9
    str     x9, [sp, #(L + 32)]
    MOVQ    x9, RECON_OUT_PROOFS
    add     x9, x19, x9
    str     x9, [sp, #(L + 40)]
    MOVQ    x9, RECON_HELD
    add     x9, x19, x9
    str     x9, [sp, #(L + 48)]
    ldp     x9, x10, [x0, #8]               /* the held sidecars: ByteLists at multiples of 8 */
    add     x27, x0, x9
    add     x10, x27, x10
    str     x10, [sp, #L]
    mov     x22, #0
1:  ldr     x10, [sp, #L]
    cmp     x27, x10
    b.hs    2f
    add     x9, x27, #24
    cmp     x9, x10
    b.hi    7f
    ldp     x11, x12, [x27]
    ldr     x13, [x27, #16]
    cmp     x12, #24
    b.ne    7f
    add     x14, x13, #24
    cmp     x14, x11
    b.hi    7f
    add     x14, x27, x11
    cmp     x14, x10
    b.hi    7f
    cmp     x22, #NUMBER_OF_COLUMNS
    b.hs    7f
    add     x15, x27, #24
    cbnz    x22, 11f
    mov     x24, x13                        /* the first: the length and the blob count */
    mov     x28, x15
    subs    x16, x24, #RECON_FIXED
    b.lo    7f
    MOVQ    x9, RECON_ROW
    udiv    x23, x16, x9
    msub    x17, x23, x9, x16
    cbnz    x17, 7f
    cbz     x23, 7f
11: cmp     x13, x24                        /* each of that length, with the offsets of n blobs */
    b.ne    7f
    ldr     w9, [x15, #8]
    cmp     x9, #RECON_FIXED
    b.ne    7f
    MOVQ    x10, 2048
    mov     x16, #RECON_FIXED
    madd    x16, x23, x10, x16
    ldr     w9, [x15, #12]
    cmp     x9, x16
    b.ne    7f
    mov     x10, #48
    madd    x16, x23, x10, x16
    ldr     w9, [x15, #16]
    cmp     x9, x16
    b.ne    7f
    ldr     x9, [x15]                       /* its index, ascending, below NUMBER_OF_COLUMNS */
    cmp     x9, #NUMBER_OF_COLUMNS
    b.hs    7f
    ldr     x10, [sp, #(L + 16)]
    add     x10, x10, #24
    cbz     x22, 12f
    sub     x12, x22, #1
    ldr     x12, [x10, x12, lsl #3]
    cmp     x9, x12
    b.ls    7f
12: str     x9, [x10, x22, lsl #3]
    ldr     x10, [sp, #(L + 48)]
    str     x15, [x10, x22, lsl #3]
    add     x22, x22, #1
    add     x11, x11, #7
    and     x11, x11, #~7
    add     x27, x27, x11
    b       1b
2:  cmp     x22, #(NUMBER_OF_COLUMNS / 2)
    b.lo    7f
    add     x25, x24, #(24 + 7)             /* the out sidecars' room */
    and     x25, x25, #~7
    mov     x9, #NUMBER_OF_COLUMNS
    mul     x9, x9, x25
    ldr     x10, [x21]
    subs    x10, x10, #24
    b.lo    8f
    cmp     x9, x10
    b.hi    8f
    mov     x10, #24
    stp     x10, x9, [x21, #8]
    mov     x26, #0                         /* each sidecar: its ByteList, index, the first's fixed part and commitments */
3:  cmp     x26, #NUMBER_OF_COLUMNS
    b.hs    4f
    madd    x27, x26, x25, x21
    add     x27, x27, #24
    mov     x9, #24
    stp     x25, x9, [x27]
    str     x24, [x27, #16]
    add     x0, x27, #(24 + 8)
    add     x1, x28, #8
    mov     x2, #(RECON_FIXED - 8)
    bl      lantern_copy
    str     x26, [x27, #24]
    MOVQ    x10, 2048
    mov     x9, #RECON_FIXED
    madd    x10, x23, x10, x9
    add     x0, x27, #24
    add     x0, x0, x10
    add     x1, x28, x10
    mov     x9, #48
    mul     x2, x23, x9
    bl      lantern_copy
    add     x26, x26, #1
    b       3b
4:  mov     x26, #0                         /* each blob: recover its row, then its cells and proofs into the sidecars */
5:  cmp     x26, x23
    b.hs    9f
    ldr     x9, [sp, #(L + 24)]
    MOVQ    x10, 24 + 128 * 2048
    mov     x11, #24
    stp     x10, x11, [x9]
    str     x22, [x9, #16]
    ldr     x9, [sp, #(L + 16)]
    MOVQ    x10, 24 + 128 * 8
    stp     x10, x11, [x9]
    str     x22, [x9, #16]
    mov     x27, #0
51: cmp     x27, x22
    b.hs    52f
    ldr     x0, [sp, #(L + 24)]
    add     x0, x0, #24
    add     x0, x0, x27, lsl #11
    ldr     x1, [sp, #(L + 48)]
    ldr     x1, [x1, x27, lsl #3]
    add     x1, x1, #RECON_FIXED
    add     x1, x1, x26, lsl #11
    MOVQ    x2, 2048
    bl      lantern_copy
    add     x27, x27, #1
    b       51b
52: ldr     x9, [sp, #(L + 8)]
    MOVQ    x10, CRYPTO_KZG_SCRATCH
    str     x10, [x9]
    mov     x0, x20
    ldr     x1, [sp, #(L + 16)]
    ldr     x2, [sp, #(L + 24)]
    ldr     x3, [sp, #(L + 8)]
    ldr     x4, [sp, #(L + 32)]
    ldr     x5, [sp, #(L + 40)]
    CALL_GLOBAL crypto_kzg_recover_cells_and_kzg_proofs
    cbnz    x0, 7f
    mov     x27, #0
53: cmp     x27, #NUMBER_OF_COLUMNS
    b.hs    54f
    madd    x0, x27, x25, x21               /* sidecar c's cell r */
    add     x0, x0, #(24 + 24 + RECON_FIXED)
    add     x0, x0, x26, lsl #11
    ldr     x1, [sp, #(L + 32)]
    add     x1, x1, x27, lsl #11
    MOVQ    x2, 2048
    bl      lantern_copy
    madd    x0, x27, x25, x21               /* and its proof r */
    add     x0, x0, #(24 + 24)
    MOVQ    x9, 2048 + 48
    mov     x10, #RECON_FIXED
    madd    x9, x23, x9, x10
    add     x0, x0, x9
    mov     x10, #48
    madd    x0, x26, x10, x0
    ldr     x1, [sp, #(L + 40)]
    madd    x1, x27, x10, x1
    mov     x2, #48
    bl      lantern_copy
    add     x27, x27, #1
    b       53b
54: add     x26, x26, #1
    b       5b
9:  mov     x0, #LANTERN_OK
    LEAVE 64
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE 64
7:  mov     x0, #LANTERN_INVALID_ENCODING
    LEAVE 64
END_FUNCTION lantern_node_reconstruct

/* First preparation whose exclusive expiry reaches the one-based epoch. */
LOCAL_FUNCTION lantern_node_custody_due
    UNWIND_END_PROLOGUE
    mov     x9, #0
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    cmp     x10, x11
    b.hs    3f
    ldr     x10, [x1, #16]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_custody_due

/*
 * The node's gossip topics (node.md; altair p2p-interface.md, Transitioning the gossip), one
 * change a step, when p2p_out has room: the topics of the fork of the store's epoch at its
 * ForkDigest, once for each digest, with the record entries; else those of the epoch
 * NODE_SUBSCRIBE_AHEAD later, when its digest differs; else, from NODE_SUBSCRIBE_AHEAD epochs
 * after the digest changed, the old digest's topics leave. x21 the epoch, x22 its fork, x25 its
 * digest, x26 a fork, x27 a digest. Locals: L an epoch, L+8 a ForkDigest.
 */
LOCAL_FUNCTION lantern_node_subscribe
    ENTER (NODE_FORK_LOCALS + 32 + NODE_CURRENT_SLOT_BYTES)
    P2P_OUT x9
    ldr     x11, [x9]
    ldr     x10, [x9, #16]
    sub     x11, x11, #24
    sub     x11, x11, x10
    mov     x12, #(64 * 128)
    cmp     x11, x12
    b.lo    9f
    mov     x0, #NODE_ENR_ACTION            /* and the actions room for the record entries */
    bl      lantern_node_room
    cbz     x0, 9f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 32)
    mov     x9, #SLOTS_PER_EPOCH
    udiv    x21, x0, x9
    str     x21, [sp, #L]
    add     x1, x19, #Node_config
    NODE_FORK (L + (32 + NODE_CURRENT_SLOT_BYTES))
    mov     x22, x0
    mov     x15, x0
    str     xzr, [sp, #(L + 8)]
    add     x0, x19, #Node_genesis_validators_root
    add     x1, sp, #L
    add     x2, x19, #Node_config
    mov     x3, x23
    add     x4, sp, #(L + 8)
    FORK_CALL compute_fork_digest
    cbnz    x0, 9f
    ldr     x25, [sp, #(L + 8)]
    ldr     x9, [x19, #Node_flags]
    tbz     x9, #2, 19f                      /* NODE_FLAG_SUBSCRIBED */
    ldr     x11, [x19, #Node_fork_digest]
    cmp     x25, x11
    b.eq    20f
19: mov     x0, x21
    bl      lantern_node_attnets
    str     x0, [sp, #(L + 24)]
    add     x0, sp, #(L + 24)
    add     x1, x19, #Node_attnets
    add     x2, x19, #Node_metadata_seq
    bl      lantern_node_attnets_set
    cbnz    x0, 9f
    ldr     x9, [x19, #Node_flags]
    tbz     x9, #2, 1f
    ldr     x11, [x19, #Node_fork_digest]
    str     x11, [x19, #Node_old_digest]    /* a new digest: the old one's topics leave later */
    add     x12, x21, #NODE_SUBSCRIBE_AHEAD
    str     x12, [x19, #Node_old_epoch]
    mov     x0, #0                          /* of the fork of the epoch before */
    cbz     x21, 11f
    sub     x0, x21, #1
    mov     x9, #SLOTS_PER_EPOCH
    mul     x0, x0, x9
11: add     x1, x19, #Node_config
    NODE_FORK (L + (32 + NODE_CURRENT_SLOT_BYTES))
    str     x0, [x19, #Node_old_fork]
    ldr     x9, [x19, #Node_flags]
1:  str     x25, [x19, #Node_fork_digest]
    orr     x9, x9, #NODE_FLAG_SUBSCRIBED
    str     x9, [x19, #Node_flags]
    ldr     x9, [x19, #Node_attnets]
    str     x9, [sp, #(L + 24)]
    ADDQ    x0, x19, Node_subnet_until
    add     x1, sp, #(L + 32)
    add     x2, sp, #(L + 24)
    bl      lantern_node_subnets_want
    ldr     x0, [sp, #(L + 24)]
    STQ     x0, x19, Node_subnets
    add     x0, sp, #L                      /* the record entries of the new digest */
    mov     x1, x22
    bl      lantern_node_enr_entries
    ldr     x9, [x19, #Node_next_digest]    /* its topics, unless they are there ahead */
    str     xzr, [x19, #Node_next_digest]
    cmp     x9, x25
    b.eq    9f
    mov     x0, x22
    mov     x1, x25
    mov     x2, #LIBP2P_EVENT_SUBSCRIBE
    bl      lantern_node_topics
    b       9f
20: add     x9, x21, #NODE_SUBSCRIBE_AHEAD  /* ahead: the topics of the digest of a later epoch */
    str     x9, [sp, #L]
    mov     x10, #SLOTS_PER_EPOCH
    mul     x0, x9, x10
    add     x1, x19, #Node_config
    NODE_FORK (L + (32 + NODE_CURRENT_SLOT_BYTES))
    mov     x26, x0
    mov     x15, x0
    str     xzr, [sp, #(L + 8)]
    add     x0, x19, #Node_genesis_validators_root
    add     x1, sp, #L
    add     x2, x19, #Node_config
    mov     x3, x23
    add     x4, sp, #(L + 8)
    FORK_CALL compute_fork_digest
    cbnz    x0, 9f
    ldr     x27, [sp, #(L + 8)]
    cmp     x27, x25
    b.eq    30f
    ldr     x9, [x19, #Node_next_digest]
    cmp     x9, x27
    b.eq    30f
    str     x27, [x19, #Node_next_digest]
    mov     x0, x26
    mov     x1, x27
    mov     x2, #LIBP2P_EVENT_SUBSCRIBE
    bl      lantern_node_topics
    b       9f
30: mov     x0, x21                         /* the subnets of the epoch, when they changed: attnets and the record */
    bl      lantern_node_attnets
    ldr     x27, [x19, #Node_attnets]
    cmp     x0, x27
    b.eq    32f
    str     x0, [sp, #(L + 24)]
    add     x0, sp, #(L + 24)
    add     x1, x19, #Node_attnets
    add     x2, x19, #Node_metadata_seq
    bl      lantern_node_attnets_set
    cbnz    x0, 9f
    str     x21, [sp, #L]
    add     x0, sp, #L
    mov     x1, x22
    bl      lantern_node_enr_entries
    b       9f
32: ldr     x9, [x19, #Node_attnets]
    str     x9, [sp, #(L + 24)]
    ADDQ    x0, x19, Node_subnet_until
    add     x1, sp, #(L + 32)
    add     x2, sp, #(L + 24)
    bl      lantern_node_subnets_want
    ldr     x0, [sp, #(L + 24)]               /* the subnets the node keeps, when they changed */
    LDQ     x27, x19, Node_subnets
    cmp     x0, x27
    b.eq    33f
    mov     x26, x0
    NODE_SUBNET_EVENTS x27, x26, LIBP2P_EVENT_UNSUBSCRIBE, GOSSIP_BEACON_ATTESTATION
    NODE_SUBNET_EVENTS x26, x27, LIBP2P_EVENT_SUBSCRIBE, GOSSIP_BEACON_ATTESTATION
    STQ     x26, x19, Node_subnets
    b       9f
33: cmp     x22, #FORK_ALTAIR               /* the sync subnets the node keeps, when they changed: the MetaData and the record */
    b.lo    34f
    str     x21, [sp, #(L + 16)]
    str     xzr, [sp, #(L + 24)]
    ADDQ    x0, x19, Node_sync_until
    add     x1, sp, #(L + 16)
    add     x2, sp, #(L + 24)
    bl      lantern_node_syncnets_want
    ldr     x0, [sp, #(L + 24)]
    LDQ     x27, x19, Node_syncnets
    cmp     x0, x27
    b.eq    34f
    mov     x26, x0
    NODE_SUBNET_EVENTS x27, x26, LIBP2P_EVENT_UNSUBSCRIBE, GOSSIP_SYNC_COMMITTEE
    NODE_SUBNET_EVENTS x26, x27, LIBP2P_EVENT_SUBSCRIBE, GOSSIP_SYNC_COMMITTEE
    STQ     x26, x19, Node_syncnets
    ldr     x9, [x19, #Node_metadata_seq]
    add     x9, x9, #1
    str     x9, [x19, #Node_metadata_seq]
    str     x21, [sp, #L]
    add     x0, sp, #L
    mov     x1, x22
    bl      lantern_node_enr_entries
    b       9f
34: cmp     x22, #FORK_FULU                 /* validator custody: a raise of custody_count, its columns, topics, MetaData and record */
    b.lo    31f
    LDQ     x26, x19, Node_custody_need
    LDQ     x27, x19, Node_custody_count
    cmp     x26, x27
    b.ls    31f
    STQ     x26, x19, Node_custody_count
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 32)
    STQ     x0, x19, Node_custody_slot
    ldp     x9, x10, [x19, #Node_columns]
    stp     x9, x10, [sp, #(L + 16)]
    LDQ     x9, x19, Node_config + CONFIG_SAMPLES_PER_SLOT
    cmp     x9, x26
    csel    x1, x9, x26, hs
    add     x0, x19, #Node_node_id
    add     x2, x19, #Node_config
    add     x3, x19, #Node_columns
    bl      lantern_node_custody_columns
    add     x0, sp, #(L + 16)
    /* Project custody to subnet bits before taking the difference. The
     * fork and slot scratch now holds the mask query and result. */
    stp     x21, x22, [sp, #L]
    mov     x21, #0
    mov     x22, #0
    mov     x25, #0
    mov     x26, #0
    LDQ     x9, x19, Node_config + CONFIG_DATA_COLUMN_SIDECAR_SUBNET_COUNT
    cbz     x9, 829f
    mov     x27, #0
821:  cmp     x27, #128                       /* the subnets of the columns before and now */
    b.hs    825f
    udiv    x10, x27, x9
    msub    x10, x10, x9, x27
    mov     x11, #1
    lsl     x11, x11, x10
    lsr     x12, x27, #3
    ldrb    w13, [x0, x12]
    and     x14, x27, #7
    lsr     x13, x13, x14
    tbz     x13, #0, 822f
    cmp     x10, #64
    b.hs    8211f
    orr     x21, x21, x11
    b       822f
8211: orr     x22, x22, x11
822:  add     x12, x19, x12
    ldrb    w13, [x12, #Node_columns]
    lsr     x13, x13, x14
    tbz     x13, #0, 823f
    cmp     x10, #64
    b.hs    8221f
    orr     x25, x25, x11
    b       823f
8221: orr     x26, x26, x11
823:  add     x27, x27, #1
    b       821b
825:  stp     x25, x21, [sp, #(L + 32)]
    stp     x26, x22, [sp, #(L + 48)]
    add     x0, sp, #(L + 32)
    add     x1, sp, #(L + 64)
    bl      lantern_node_column_raise_topics
    cbnz    x0, 829f
    ldp     x25, x26, [sp, #(L + 64)]
    mov     x27, #0
826:  cmp     x27, #128
    b.hs    829f
    cmp     x27, #64
    b.hs    8261f
    lsr     x9, x25, x27
    b       8262f
8261: sub     x9, x27, #64
    lsr     x9, x26, x9
8262: tbz     x9, #0, 827f
    mov     x0, #GOSSIP_DATA_COLUMN_SIDECAR
    mov     x1, x27
    ldr     x2, [x19, #Node_fork_digest]
    mov     x3, #LIBP2P_EVENT_SUBSCRIBE
    bl      lantern_node_sub
    ldr     x2, [x19, #Node_next_digest]
    cbz     x2, 827f
    mov     x0, #GOSSIP_DATA_COLUMN_SIDECAR
    mov     x1, x27
    mov     x3, #LIBP2P_EVENT_SUBSCRIBE
    bl      lantern_node_sub
827:  add     x27, x27, #1
    b       826b
829:  ldp     x21, x22, [sp, #L]
    ldr     x9, [x19, #Node_metadata_seq]
    add     x9, x9, #1
    str     x9, [x19, #Node_metadata_seq]
    str     x21, [sp, #L]
    add     x0, sp, #L
    mov     x1, x22
    bl      lantern_node_enr_entries
    b       9f
31: ldr     x9, [x19, #Node_old_digest]     /* the old digest's topics leave */
    cbz     x9, 9f
    ldr     x10, [x19, #Node_old_epoch]
    cmp     x21, x10
    b.lo    9f
    str     xzr, [x19, #Node_old_digest]
    ldr     x0, [x19, #Node_old_fork]
    mov     x1, x9
    mov     x2, #LIBP2P_EVENT_UNSUBSCRIBE
    bl      lantern_node_topics
9:  LEAVE (NODE_FORK_LOCALS + 32 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_subscribe

/*
 * The MESSAGE x0 of libp2p, whose data is in the libp2p state x1: its MESSAGE_ID, then a
 * NodeMessage with its bytes, uncompressed, in a BYTES_PUT. x21 the notice, x22 the libp2p state,
 * x25 the entry, x26 the scratch size, restored on return, x27 the topic's ByteList, then the
 * bytes', x28 the data's ByteList. Locals: L a GossipTopic, L+24 the message-id, L+48 a length.
 */
LOCAL_FUNCTION lantern_node_message
    ENTER (NODE_FORK_LOCALS + (64 + 16) + NODE_CURRENT_SLOT_BYTES)
    mov     x21, x0
    mov     x22, x1
    ldr     x26, [x23]
    ldr     x9, [x21, #LIBP2P_ACT_MSG_TOPIC_LEN]    /* the topic's and the data's ByteLists at the end of scratch */
    add     x9, x9, #(24 + 7)
    and     x9, x9, #~7
    ldr     x10, [x21, #LIBP2P_ACT_MSG_DATA_LEN]
    add     x10, x10, #(24 + 7)
    and     x10, x10, #~7
    add     x11, x9, x10
    MOVQ    x12, LANTERN_SCRATCH_FIXED
    add     x12, x11, x12
    cmp     x26, x12
    b.lo    99f
    sub     x12, x26, x11
    str     x12, [x23]
    add     x27, x23, x12
    add     x28, x27, x9
    mov     x13, #24
    ldr     x14, [x21, #LIBP2P_ACT_MSG_TOPIC_LEN]
    stp     x9, x13, [x27]
    str     x14, [x27, #16]
    ldr     x15, [x21, #LIBP2P_ACT_MSG_DATA_LEN]
    stp     x10, x13, [x28]
    str     x15, [x28, #16]
    add     x0, x27, #24
    add     x1, x21, #LIBP2P_ACT_MSG_TOPIC
    mov     x2, x14
    bl      lantern_copy
    add     x0, x28, #24
    ldr     x9, [x21, #LIBP2P_ACT_MSG_DATA_OFF]
    add     x1, x22, x9
    ldr     x2, [x21, #LIBP2P_ACT_MSG_DATA_LEN]
    bl      lantern_copy
    mov     x0, x27                         /* the topic */
    add     x1, sp, #L
    bl      lantern_gossip_topic_parse
    cbz     x0, 1f
    stp     xzr, xzr, [sp, #(L + GossipTopic_name)]
    ldr     x9, [x19, #Node_fork_digest]    /* a topic of no name: as of the node's ForkDigest */
    str     x9, [sp, #(L + GossipTopic_fork_digest)]
1:  mov     x0, x20                         /* the message-id, of the fork of the store's slot */
    NODE_CURRENT_SLOT (L + (64 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((64 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x27
    mov     x1, x28
    add     x2, x19, #Node_config
    mov     x3, x23
    add     x4, sp, #(L + 24)
    FORK_CALL compute_message_id
    cbnz    x0, 99f
    mov     x0, #LIBP2P_EV_MSG_ID_SIZE      /* MESSAGE_ID */
    bl      lantern_node_out
    cbz     x0, 99f
    mov     x9, #LIBP2P_EVENT_MESSAGE_ID
    str     x9, [x0, #8]
    ldr     x9, [x21, #LIBP2P_ACT_HANDLE]
    mov     x10, #20
    stp     x9, x10, [x0, #16]
    add     x0, x0, #32
    stp     xzr, xzr, [x0]
    stp     xzr, xzr, [x0, #16]
    add     x1, sp, #(L + 24)
    mov     x2, #20
    bl      lantern_copy
    PART    x9, x10, x19, Node_messages     /* the entry */
    ldr     x11, [x19, #Node_blobs]
    ldr     x12, [x19, #Node_messages]
    sub     x11, x11, x12
    mov     x12, #NodeMessage__mem
    udiv    x11, x11, x12
    cmp     x10, x11
    b.hs    99f
    madd    x25, x10, x12, x9
    add     x10, x10, #1
    str     x10, [x19, #(Node_messages + 8)]
    mov     x0, x25
    mov     x1, #NodeMessage__mem
    ZERO_ALIGNED x0, x1, (L + 64)
    ldr     x9, [x21, #LIBP2P_ACT_HANDLE]
    ldr     x10, [x21, #LIBP2P_ACT_MSG_PEER]
    stp     x9, x10, [x25, #NodeMessage_handle]
    ldp     x9, x10, [sp, #(L + GossipTopic_name)]
    stp     x9, x10, [x25, #NodeMessage_topic]
    mov     x9, #NODE_MESSAGE_OTHER_DIGEST  /* a topic of another ForkDigest: IGNORE, unread */
    str     x9, [x25, #NodeMessage_state]
    ldr     x9, [sp, #(L + GossipTopic_fork_digest)]
    ldr     x10, [x19, #Node_fork_digest]
    cmp     x9, x10
    b.eq    3f
    ldr     x10, [x19, #Node_next_digest]   /* but proposer_preferences at next_digest before gloas */
    cbz     x10, 99f
    cmp     x9, x10
    b.ne    99f
    ldr     x9, [sp, #(L + GossipTopic_name)]
    cmp     x9, #GOSSIP_PROPOSER_PREFERENCES
    b.ne    99f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (64 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((64 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_GLOAS
    b.hs    99f
3:  mov     x9, #NODE_MESSAGE_CORRUPT       /* the bytes, uncompressed */
    str     x9, [x25, #NodeMessage_state]
    mov     x0, x28
    add     x1, sp, #(L + 48)
    CALL_GLOBAL snappy_get_uncompressed_length
    cbnz    x0, 99f
    ldr     x9, [sp, #(L + 48)]
    LDQ     x10, x19, Node_config + CONFIG_MAX_PAYLOAD_SIZE
    cmp     x9, x10
    b.hi    99f
    mov     x10, #NODE_MESSAGE_NO_ROOM
    str     x10, [x25, #NodeMessage_state]
    add     x9, x9, #(24 + 7)
    and     x9, x9, #~7
    ldr     x10, [x23]
    cmp     x10, x9
    b.lo    99f
    add     x0, x9, #48                     /* room for its BYTES_PUT */
    bl      lantern_node_room
    cbz     x0, 99f
    ldr     x10, [x23]
    ldr     x9, [sp, #(L + 48)]
    add     x9, x9, #(24 + 7)
    and     x9, x9, #~7
    sub     x10, x10, x9
    str     x10, [x23]
    add     x27, x23, x10
    mov     x10, #24
    stp     x9, x10, [x27]
    str     xzr, [x27, #16]
    mov     x0, x28
    mov     x1, x27
    CALL_GLOBAL snappy_uncompress
    cbz     x0, 2f
    mov     x9, #NODE_MESSAGE_CORRUPT
    str     x9, [x25, #NodeMessage_state]
    b       99f
2:  mov     x0, x25
    mov     x1, x27
    bl      lantern_node_message_bytes
99: str     x26, [x23]
    LEAVE (NODE_FORK_LOCALS + (64 + 16) + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_message

/*
 * The uncompressed bytes of the ByteList x1 of the NodeMessage x0 (node.md, NodeMessage): the slot
 * and the parent root its topic reads from them (a block or a block header, a sidecar, an
 * envelope, a bid, preferences, a PTC message, an aggregate), then a BYTES_PUT of them as its
 * data_id, its length, and NODE_MESSAGE_ID. x25 the entry, x27 the bytes.
 */
LOCAL_FUNCTION lantern_node_message_bytes
    ENTER (0 + NODE_CURRENT_SLOT_BYTES)
    mov     x25, x0
    mov     x27, x1
    ldr     x9, [x25, #NodeMessage_topic]   /* the slot and parent root of a block or a block header */
    ldr     x10, [x27, #16]
    add     x11, x27, #24
    cmp     x9, #GOSSIP_BEACON_BLOCK
    b.ne    3f
    cmp     x10, #(100 + 84)
    b.lo    5f
    add     x11, x11, #100
    b       4f
3:  cmp     x9, #GOSSIP_BLOB_SIDECAR
    b.ne    31f
    MOVQ    x12, NODE_BLOB_HEADER + 48
    cmp     x10, x12
    b.lo    5f
    MOVQ    x12, NODE_BLOB_HEADER
    add     x11, x11, x12
    b       4f
31: cmp     x9, #GOSSIP_DATA_COLUMN_SIDECAR
    b.ne    32f
    mov     x0, x20                         /* gloas: the sidecar's slot at 16 and beacon_block_root at 24 */
    NODE_CURRENT_SLOT (L + 0)
    mov     x10, #SLOTS_PER_EPOCH
    udiv    x0, x0, x10
    LDQ     x9, x19, Node_config + CONFIG_GLOAS_FORK_EPOCH
    ldr     x10, [x27, #16]
    add     x11, x27, #24
    cmp     x0, x9
    b.hs    34f
    cmp     x10, #(20 + 48)
    b.lo    5f
    add     x11, x11, #20
4:  ldr     x12, [x11]
    str     x12, [x25, #NodeMessage_slot]
    add     x0, x25, #NodeMessage_parent_root
    add     x1, x11, #16
    mov     x2, #32
    bl      lantern_copy
    b       5f
34: cmp     x10, #56
    b.lo    5f
    ldr     x12, [x11, #16]
    add     x11, x11, #24
    b       38f
35: cmp     x9, #GOSSIP_EXECUTION_PAYLOAD      /* an envelope: its message at 100, beacon_block_root 16 on */
    b.ne    36f
    cmp     x10, #(100 + 48)
    b.lo    5f
    ldr     w12, [x11]
    cmp     x12, #100
    b.ne    5f
    mov     x12, #0
    add     x11, x11, #(100 + 16)
    b       38f
36: cmp     x9, #GOSSIP_EXECUTION_PAYLOAD_BID  /* a bid: its message at 100, slot 164 on, parent_block_root 32 on */
    b.ne    37f
    cmp     x10, #(100 + 224)
    b.lo    5f
    ldr     w12, [x11]
    cmp     x12, #100
    b.ne    5f
    ldr     x12, [x11, #(100 + 164)]
    add     x11, x11, #(100 + 32)
    b       38f
37: cmp     x9, #GOSSIP_PROPOSER_PREFERENCES   /* preferences: compute_shuffling_lookahead_start_slot of proposal_slot's epoch, dependent_root */
    b.ne    39f
    cmp     x10, #(76 + 96)
    b.lo    5f
    ldr     x12, [x11, #32]
    mov     x13, #SLOTS_PER_EPOCH
    udiv    x12, x12, x13
    subs    x12, x12, #MIN_SEED_LOOKAHEAD
    csel    x12, x12, xzr, hs
    mul     x12, x12, x13
38: str     x12, [x25, #NodeMessage_slot]   /* the slot x12, the root at x11 */
    add     x0, x25, #NodeMessage_parent_root
    mov     x1, x11
    mov     x2, #32
    bl      lantern_copy
    b       5f
39: cmp     x9, #GOSSIP_PAYLOAD_ATTESTATION_MESSAGE  /* a PTC message: the slot of its data 40 on, beacon_block_root 8 on */
    b.ne    5f
    cmp     x10, #146
    b.lo    5f
    ldr     x12, [x11, #40]
    add     x11, x11, #8
    b       38b
32: cmp     x9, #GOSSIP_BEACON_AGGREGATE_AND_PROOF  /* an aggregate: the slot of its data */
    b.ne    35b
    mov     x0, x27
    add     x1, sp, #(L + 0)
    bl      lantern_node_aggregate
    mov     x12, #-1
    cbnz    x0, 33f
    ldr     x1, [sp, #(L + 0)]
    ldr     x2, [sp, #(L + 8)]
    add     x1, x27, x1
    cmp     x2, #12
    b.lo    33f
    ldr     x12, [x1, #4]
33: str     x12, [x25, #NodeMessage_slot]
5:  mov     x0, x27                         /* the bytes, kept by the shell */
    bl      lantern_node_put
    str     x0, [x25, #NodeMessage_data_id]
    ldr     x9, [x27, #16]
    str     x9, [x25, #NodeMessage_length]
    mov     x9, #NODE_MESSAGE_ID
    str     x9, [x25, #NodeMessage_state]
    LEAVE (0 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_message_bytes

/* The MESSAGE_STATUS x0 of libp2p: lantern_node_message_run of its message's entry, when the node holds one. Locals: the status. */
LOCAL_FUNCTION lantern_node_message_status
    FRAME (16 + 32)
    ldr     x9, [x0, #LIBP2P_ACT_STATUS]
    str     x9, [sp, #16]
    ldr     x0, [x0, #LIBP2P_ACT_HANDLE]
    NODE_LOOKUP lantern_node_find_message, Node_messages, NodeMessage__mem, (16 + 16), 9f
    mov     x0, x1
    ldr     x1, [sp, #16]
    bl      lantern_node_message_run
9:  UNFRAME (16 + 32)
END_FUNCTION lantern_node_message_status

/*
 * The NodeMessage x0 of the status x1 (LIBP2P_MSG_*). NEW: a GOSSIP work with the head state, for
 * a block, a block header, a bid or preferences a copy of its parent's (dependent root's)
 * post-state, and the state of the justified root (gloas: node.md, the gossip states); or a
 * VALIDATION when the node holds no bytes for it. Else its bytes and its entry go. x22 the entry,
 * x25 the head state, x26 the proposer state, x27 the justified state.
 */
LOCAL_FUNCTION lantern_node_message_run
    ENTER (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
    mov     x22, x0
    cmp     x1, #LIBP2P_MSG_NEW
    b.ne    80f
    ldr     x9, [x22, #NodeMessage_state]
    cmp     x9, #NODE_MESSAGE_ID
    b.eq    1f
    mov     x1, #LIBP2P_IGNORE
    cmp     x9, #NODE_MESSAGE_CORRUPT
    b.ne    70f
    mov     x1, #LIBP2P_REJECT
70: ldr     x0, [x22, #NodeMessage_handle]
    bl      lantern_node_validation
    b       80f
1:  mov     x0, #(NODE_ACT_WORK_SIZE + 64)  /* room for the work, a state copy and a state free */
    bl      lantern_node_room
    mov     x1, #LIBP2P_IGNORE
    cbz     x0, 70b
    ldr     x9, [x22, #NodeMessage_topic]   /* a light client update: matched against the light client store's */
    cmp     x9, #GOSSIP_LIGHT_CLIENT_FINALITY_UPDATE
    ccmp    x9, #GOSSIP_LIGHT_CLIENT_OPTIMISTIC_UPDATE, #4, ne
    b.ne    11f
    mov     x5, x9
    mov     x0, #NODE_WORK_LC_GOSSIP
    mov     x1, #0
    mov     x2, #0
    ldr     x3, [x22, #NodeMessage_data_id]
    ldr     x4, [x22, #NodeMessage_handle]
    bl      lantern_node_work
    mov     x9, #NODE_LC_ID
    str     x9, [x0, #NodeAction_state_c]
    mov     x9, #NODE_MESSAGE_VALIDATING
    str     x9, [x22, #NodeMessage_state]
    LEAVE (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
11: mov     x25, #0                         /* the head state */
    add     x0, x19, #Node_head_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    2f
    ldr     x25, [x1, #NodeBlock_state_id]
2:  mov     x26, #0                         /* the proposer state: a copy of the parent's, when it comes before */
    ldr     x9, [x22, #NodeMessage_topic]
    cmp     x9, #GOSSIP_BEACON_BLOCK
    ccmp    x9, #GOSSIP_BLOB_SIDECAR, #4, ne
    ccmp    x9, #GOSSIP_DATA_COLUMN_SIDECAR, #4, ne
    ccmp    x9, #GOSSIP_EXECUTION_PAYLOAD_BID, #4, ne
    ccmp    x9, #GOSSIP_PROPOSER_PREFERENCES, #4, ne
    b.ne    3f
    add     x0, x22, #NodeMessage_parent_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    3f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    3f
    ldr     x9, [x1, #NodeBlock_slot]
    ldr     x10, [x22, #NodeMessage_slot]
    cmp     x10, x9
    b.hi    22f
    cbnz    x10, 3f                         /* preferences of the lookahead start slot 0: its dependent slot 0 too */
    ldr     x11, [x22, #NodeMessage_topic]
    cmp     x11, #GOSSIP_PROPOSER_PREFERENCES
    b.ne    3f
22: ldr     x27, [x1, #NodeBlock_state_id]
    cbnz    x27, 21f
    mov     x28, x1                         /* a parent with no post-state above F's slot: it again */
    bl      lantern_node_f_slot
    ldr     x9, [x28, #NodeBlock_slot]
    cmp     x9, x0
    b.ls    3f
    mov     x0, x28
    bl      lantern_node_rebuild
    mov     x27, x0
    cbz     x27, 3f
    mov     x1, x28
21: ldr     x9, [x1, #NodeBlock_slot]
    mov     x0, x9                          /* of the same fork */
    add     x1, x19, #Node_config
    NODE_FORK (L + (0 + NODE_CURRENT_SLOT_BYTES))
    mov     x28, x0
    ldr     x0, [x22, #NodeMessage_slot]
    add     x1, x19, #Node_config
    NODE_FORK (L + (0 + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x28
    b.ne    3f
    /* Reuse the completed fork and slot queries for cache selection. */
    ADDQ    x28, x19, Node_gossip_states
    .irp row, 0, 1
    ldr     x9, [x22, #NodeMessage_slot]
    ldr     x10, [x28, #(NodeGossipState_slot + 56 * \row)]
    eor     x9, x9, x10
    .irp off, 0, 8, 16, 24
    ldr     x11, [x22, #(NodeMessage_parent_root + \off)]
    ldr     x10, [x28, #(NodeGossipState_root + 56 * \row + \off)]
    eor     x11, x11, x10
    orr     x9, x9, x11
    .endr
    str     x9, [sp, #(L + 16 * \row)]
    ldr     x9, [x28, #(NodeGossipState_state + 56 * \row)]
    str     x9, [sp, #(L + 8 + 16 * \row)]
    ldr     x9, [x28, #(NodeGossipState_uses + 56 * \row)]
    str     x9, [sp, #(L + 32 + 8 * \row)]
    .endr
    add     x0, sp, #L
    add     x1, sp, #(L + 48)
    bl      lantern_node_gossip_state
    cbnz    x0, 3f
    ldr     x26, [sp, #(L + 48)]
    cbz     x26, 23f
    ldr     x9, [x28, #NodeGossipState_state]
    cmp     x9, x26
    b.eq    24f
    add     x28, x28, #NodeGossipState__mem
24: ldr     x9, [x28, #NodeGossipState_uses]
    add     x9, x9, #1
    str     x9, [x28, #NodeGossipState_uses]
    b       3f
23: ldr     x9, [sp, #(L + 56)]
    cmp     x9, #2
    b.eq    25f
    mov     x10, #NodeGossipState__mem
    madd    x28, x9, x10, x28
    ldr     x1, [x28, #NodeGossipState_state]
    cbz     x1, 25f
    mov     x0, #NODE_ACT_STATE_FREE
    mov     x2, #0
    bl      lantern_node_ids
25: bl      lantern_node_new_id
    mov     x26, x0
    mov     x2, x0
    mov     x0, #NODE_ACT_STATE_COPY
    mov     x1, x27
    bl      lantern_node_ids
    ldr     x9, [sp, #(L + 56)]
    cmp     x9, #2
    b.eq    3f
    str     x26, [x28, #NodeGossipState_state]
    .irp off, 0, 8, 16, 24
    ldr     x9, [x22, #(NodeMessage_parent_root + \off)]
    str     x9, [x28, #(NodeGossipState_root + \off)]
    .endr
    ldr     x9, [x22, #NodeMessage_slot]
    str     x9, [x28, #NodeGossipState_slot]
    mov     x9, #1
    str     x9, [x28, #NodeGossipState_uses]
3:  mov     x27, #0                         /* the state of the justified root */
    add     x0, x20, #(Store_justified_checkpoint + 8)
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    4f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    4f
    ldr     x27, [x1, #NodeBlock_state_id]
4:  ldr     x9, [x22, #NodeMessage_topic]   /* gloas (node.md, the gossip states) */
    cmp     x9, #GOSSIP_EXECUTION_PAYLOAD   /* an envelope or a column: the post-state of the root as state_c */
    b.eq    41f
    cmp     x9, #GOSSIP_DATA_COLUMN_SIDECAR
    b.ne    42f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 0)
    mov     x10, #SLOTS_PER_EPOCH
    udiv    x0, x0, x10
    LDQ     x9, x19, Node_config + CONFIG_GLOAS_FORK_EPOCH
    cmp     x0, x9
    b.lo    49f
41: add     x0, x22, #NodeMessage_parent_root
    bl      lantern_node_post_state
    mov     x27, x0
    b       49f
42: cmp     x9, #GOSSIP_EXECUTION_PAYLOAD_BID  /* a bid: the parent's post-state as state_a, its envelope as state_c */
    b.ne    49f
    add     x0, x22, #NodeMessage_parent_root
    bl      lantern_node_post_state
    mov     x25, x0
    mov     x27, #0
    cbz     x1, 49f
    ldr     x9, [x1, #NodeBlock_envelope_status]
    cmp     x9, #NODE_ENVELOPE_IMPORTED
    b.ne    49f
    ldr     x27, [x1, #NodeBlock_envelope_id]
49: mov     x0, #NODE_WORK_GOSSIP
    mov     x1, x25
    mov     x2, x26
    ldr     x3, [x22, #NodeMessage_data_id]
    ldr     x4, [x22, #NodeMessage_handle]
    ldp     x5, x9, [x22, #NodeMessage_topic]
    orr     x5, x5, x9, lsl #8
    bl      lantern_node_work
    str     x27, [x0, #NodeAction_state_c]
    mov     x9, #NODE_MESSAGE_VALIDATING
    str     x9, [x22, #NodeMessage_state]
    LEAVE (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
80: ldr     x1, [x22, #NodeMessage_data_id] /* no work: its bytes and its entry go */
    cbz     x1, 81f
    mov     x0, #32
    bl      lantern_node_room
    cbz     x0, 81f
    mov     x0, #NODE_ACT_BYTES_FREE
    ldr     x1, [x22, #NodeMessage_data_id]
    mov     x2, #0
    bl      lantern_node_ids
81: mov     x0, x22
    bl      lantern_node_drop_message
    LEAVE (NODE_FORK_LOCALS + 0 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_message_run

/* ------------------------------------------------------------ sync */

/*
 * The Status of x2 bytes at x1 (84, or 92 for v2) of the peer of handle x0, kept in its entry;
 * then the Status rules (phase0 p2p-interface.md): a fork_digest the node does not have, or a
 * finalized checkpoint of the node's finalized epoch or before that is not of the node's chain,
 * gives a DISCONNECT. x21 the bytes, x22 their size, x25 the entry, x26 the peer's finalized
 * epoch, x27 a slot. Locals: L the node's Status (92).
 */
LOCAL_FUNCTION lantern_node_peer_status
    ENTER (96 + 32)
    mov     x21, x1
    mov     x22, x2
    NODE_LOOKUP lantern_node_find_peer, Node_peers, NodePeer__mem, (L + 96), 9f
    mov     x25, x1
    str     xzr, [x25, #NodePeer_fork_digest]
    add     x0, x25, #NodePeer_fork_digest
    mov     x1, x21
    mov     x2, #4
    bl      lantern_copy
    add     x0, x25, #NodePeer_finalized_root
    add     x1, x21, #4
    mov     x2, #(32 + 8 + 32 + 8)          /* finalized root and epoch, head root and slot */
    bl      lantern_copy
    str     xzr, [x25, #NodePeer_earliest_slot]
    cmp     x22, #92
    b.ne    1f
    add     x0, x25, #NodePeer_earliest_slot
    add     x1, x21, #84
    mov     x2, #8
    bl      lantern_copy
1:  ldr     x9, [x25, #NodePeer_flags]
    orr     x9, x9, #NODE_PEER_STATUS
    str     x9, [x25, #NodePeer_flags]
    ldr     x9, [x19, #Node_time_ms]
    str     x9, [x25, #NodePeer_status_ms]
    add     x0, sp, #L                      /* its fork_digest: the node's of the store's epoch, or the one ahead or before around a fork */
    bl      lantern_node_status_bytes
    ldr     x9, [x25, #NodePeer_fork_digest]
    ldr     w10, [sp, #L]
    cmp     x9, x10
    b.eq    2f
    ldr     x10, [x19, #Node_next_digest]
    cmp     x9, x10
    b.eq    2f
    ldr     x10, [x19, #Node_old_digest]
    cmp     x9, x10
    b.ne    8f
2:  ldr     x26, [x25, #NodePeer_finalized_epoch]   /* its finalized checkpoint: of GENESIS_EPOCH, or after the store's, as it is */
    cbz     x26, 9f
    ldr     x10, [x20, #Store_finalized_checkpoint]
    cmp     x26, x10
    b.hi    9f
    b.lo    3f
    add     x14, x25, #NodePeer_finalized_root  /* the store's finalized epoch: its root */
    add     x15, x20, #(Store_finalized_checkpoint + 8)
    NE32    x14, x15, 8f
    b       9f
3:  ldr     x9, [x19, #Node_db]             /* before: the Db's last block at or before the epoch's first slot */
    add     x9, x19, x9
    mov     x11, #SLOTS_PER_EPOCH
    mul     x27, x26, x11
    ldr     x10, [x9, #Db_end_slot]
    cbz     x10, 9f
    sub     x10, x10, #1
    cmp     x27, x10
    csel    x27, x10, x27, hi
4:  ldr     x12, [x9, #Db_first_slot]
    cmp     x27, x12
    b.lo    9f
    sub     x13, x27, x12
    ldr     x11, [x9, #Db_slots]
    add     x11, x9, x11
    mov     x14, #DbSlot__mem
    madd    x15, x13, x14, x11
    ldr     x14, [x15, #DbSlot_block]
    cbnz    x14, 5f
    cbz     x27, 9f
    sub     x27, x27, #1
    b       4b
5:  add     x14, x25, #NodePeer_finalized_root
    NE32    x14, x15, 8f                    /* DbSlot_root */
    b       9f
8:  mov     x0, #LIBP2P_EVENT_DISCONNECT    /* a DISCONNECT; it syncs nothing until it goes */
    ldr     x1, [x25, #NodePeer_handle]
    bl      lantern_node_out_handle
    ldr     x9, [x25, #NodePeer_flags]
    bic     x9, x9, #NODE_PEER_STATUS
    str     x9, [x25, #NodePeer_flags]
9:  LEAVE (96 + 32)
END_FUNCTION lantern_node_peer_status

/* Find the first stream with both the opening state and the requested tag.
 * The table, query and index word use the same layout as the handle lookup. */
LOCAL_FUNCTION lantern_node_find_opening
    UNWIND_END_PROLOGUE
    mov     x9, #0
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    eor     x10, x10, x11
    ldr     x11, [x0, #NodeStream_state]
    mov     x12, #NODE_STREAM_OPENING
    eor     x11, x11, x12
    orr     x10, x10, x11
    cmp     x10, xzr
    b.eq    3f
    ldr     x10, [x1, #16]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_find_opening

/*
 * The stream entry x0 goes; the node's BeaconBlocksByRange request ends with it. The sync's:
 * with blocks, sync_slot = max(sync_start, min(sync_got, sync_slot)); with none and not read to its
 * end, sync_start. Gloas: an ExecutionPayloadEnvelopesByRoot not read to its end, envelope_ms 0.
 */
LOCAL_FUNCTION lantern_node_end_stream
    FRAME 16
    ldr     x9, [x0, #NodeStream_handle]    /* the backfill's stream: the backfill has none */
    ldr     x10, [x19, #Node_backfill_handle]
    cbz     x10, 2f
    cmp     x9, x10
    b.ne    2f
    str     xzr, [x19, #Node_backfill_handle]
    b       1f
2:  ldr     x9, [x0, #NodeStream_state]
    cmp     x9, #NODE_STREAM_OPENING
    b.lo    1f
    ldr     x9, [x0, #NodeStream_method]
    cmp     x9, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT
    b.ne    4f
    ldr     x10, [x0, #NodeStream_next]     /* not read to its end: the envelope fetch again, from the next peer */
    cmp     x10, #2
    b.eq    1f
    STQ     xzr, x19, Node_envelope_ms
    b       1f
4:  cmp     x9, #REQRESP_BEACON_BLOCKS_BY_RANGE
    b.ne    1f
    ldr     x9, [x19, #Node_flags]
    and     x9, x9, #~NODE_FLAG_SYNCING
    str     x9, [x19, #Node_flags]
    LDQ     x9, x19, Node_sync_got          /* blocks: the next request after its last block */
    cbnz    x9, 3f
    ldr     x10, [x0, #NodeStream_next]     /* none, and not read to its end: the range again */
    cmp     x10, #2
    b.eq    1f
3:  ldr     x10, [x19, #Node_sync_slot]
    cmp     x9, x10
    csel    x9, x9, x10, lo
    LDQ     x10, x19, Node_sync_start
    cmp     x9, x10
    csel    x9, x10, x9, lo
    str     x9, [x19, #Node_sync_slot]
1:  bl      lantern_node_drop_stream
    UNFRAME 16
END_FUNCTION lantern_node_end_stream

/*
 * A request of the node: method x0, version x1, to the peer of handle x2, its SSZ bytes at x3
 * of x4 bytes: a NodeStream in NODE_STREAM_OPENING whose list holds the request chunk, and an
 * OPEN_STREAM of its protocol ID; but for Status and GetMetaData, it takes a free NodeResponse.
 * x0 = the entry, or 0 when the streams part, the NodeResponse entries, scratch or p2p_out have no
 * room. x21 the entry, x22 the request's ByteList, x25 the scratch size, restored on return, x26
 * the peer, x27 the bytes, x28 their size. Locals: L a ChunkHeader, L+48 a ReqRespProtocol, L+64
 * a ByteList of the protocol ID (152), L+216 the tag, L+224 the NodeResponse's index + 1, or 0.
 */
LOCAL_FUNCTION lantern_node_open
    ENTER (240 + 16)
    stp     x0, x1, [sp, #(L + 48)]
    mov     x26, x2
    mov     x27, x3
    mov     x28, x4
    ldr     x25, [x23]
    PART    x10, x11, x19, Node_streams     /* room for the entry */
    ldr     x12, [x19, #Node_messages]
    ldr     x13, [x19, #Node_streams]
    sub     x12, x12, x13
    ldr     x13, [x19, #Node_stream_bytes]
    udiv    x12, x12, x13
    cmp     x11, x12
    b.hs    8f
    madd    x21, x11, x13, x10
    mov     x9, #0                          /* a free NodeResponse, but for Status and GetMetaData */
    ldr     x10, [sp, #(L + 48)]
    cmp     x10, #REQRESP_STATUS
    ccmp    x10, #REQRESP_METADATA, #4, ne
    b.eq    11f
    PART    x10, x11, x19, Node_responses
    LDQ     x13, x19, Node_response_bytes
    mov     x12, #0
10: cmp     x12, x11
    b.hs    8f
    madd    x14, x12, x13, x10
    ldr     x9, [x14, #NodeResponse_used]
    add     x12, x12, #1
    cbnz    x9, 10b
    mov     x9, x12
11: str     x9, [sp, #(L + 224)]
    add     x9, x28, #(24 + 7)              /* the request's ByteList at the end of scratch */
    and     x9, x9, #~7
    subs    x10, x25, x9
    b.lo    8f
    str     x10, [x23]
    add     x22, x23, x10
    mov     x11, #24
    stp     x9, x11, [x22]
    str     x28, [x22, #16]
    add     x0, x22, #24
    mov     x1, x27
    mov     x2, x28
    bl      lantern_copy
    mov     x0, x21                         /* the entry, its list empty */
    mov     x1, #NodeStream__fixed
    ZERO_ALIGNED x0, x1, (L + 240)
    ldr     x9, [x19, #Node_stream_bytes]
    sub     x9, x9, #NodeStream_list
    mov     x10, #24
    stp     x9, x10, [x21, #NodeStream_list]
    ldr     x9, [x19, #Node_time_ms]
    str     x9, [x21, #NodeStream_opened_ms]
    cbz     x28, 1f                         /* no request bytes: an empty list */
    mov     x9, #CHUNK_REQUEST              /* the request chunk in the list */
    str     x9, [sp, #(L + ChunkHeader_kind)]
    str     xzr, [sp, #(L + ChunkHeader_context_length)]
    str     xzr, [sp, #(L + ChunkHeader_result)]
    add     x0, sp, #L
    mov     x1, x22
    mov     x2, x23
    add     x3, x21, #NodeStream_list
    bl      lantern_reqresp_write_chunk
    cbnz    x0, 8f
1:  mov     x9, #(24 + 128)                 /* the protocol ID */
    mov     x10, #24
    stp     x9, x10, [sp, #(L + 64)]
    str     xzr, [sp, #(L + 80)]
    add     x0, sp, #(L + 48)
    add     x1, sp, #(L + 64)
    bl      lantern_reqresp_protocol_id
    cbnz    x0, 8f
    bl      lantern_node_new_id                     /* the tag */
    orr     x0, x0, #NODE_STREAM_TAG
    str     x0, [sp, #(L + 216)]
    mov     x0, #(40 + LIBP2P_PROTO_SIZE)   /* OPEN_STREAM */
    bl      lantern_node_out
    cbz     x0, 8f
    mov     x22, x0
    mov     x9, #LIBP2P_EVENT_OPEN_STREAM
    str     x9, [x22, #8]
    ldr     x9, [sp, #(L + 216)]
    stp     x26, x9, [x22, #16]
    mov     x9, #1
    ldr     x10, [sp, #(L + 80)]
    stp     x9, x10, [x22, #32]
    add     x0, x22, #48
    mov     x1, #128
    ZERO_SPAN x0, x1, (L + 240)
    add     x0, x22, #48
    add     x1, sp, #(L + 88)
    ldr     x2, [sp, #(L + 80)]
    bl      lantern_copy
    ldr     x9, [sp, #(L + 224)]            /* its NodeResponse: used, its list empty */
    str     x9, [x21, #NodeStream_response]
    cbz     x9, 12f
    sub     x9, x9, #1
    LDQ     x10, x19, Node_response_bytes
    LDQ     x11, x19, Node_responses
    madd    x9, x9, x10, x11
    add     x9, x19, x9
    ldr     x11, [x19, #Node_time_ms]       /* used: the time of the open, at least 1 */
    cmp     x11, #1
    csinc   x11, x11, xzr, hs
    str     x11, [x9, #NodeResponse_used]
    sub     x10, x10, #NodeResponse_list
    mov     x11, #24
    stp     x10, x11, [x9, #NodeResponse_list]
    str     xzr, [x9, #(NodeResponse_list + 16)]
12: ldr     x9, [sp, #(L + 216)]            /* the entry joins the part */
    stp     x9, x26, [x21, #NodeStream_handle]
    ldp     x9, x10, [sp, #(L + 48)]
    stp     x9, x10, [x21, #NodeStream_method]
    mov     x9, #NODE_STREAM_OPENING
    str     x9, [x21, #NodeStream_state]
    ldr     x9, [x19, #(Node_streams + 8)]
    add     x9, x9, #1
    str     x9, [x19, #(Node_streams + 8)]
    str     x25, [x23]
    mov     x0, x21
    LEAVE (240 + 16)
8:  str     x25, [x23]
    mov     x0, #0
    LEAVE (240 + 16)
END_FUNCTION lantern_node_open

/* Reuse the lookup scratch words after consuming the index.
 * Keep offsets relative to Node until the call returns. */
.macro NODE_STREAM_LIST slot
    sub     x9, x0, x19
    add     x9, x9, #NodeStream_list
    str     x9, [sp, #(\slot)]
    LDQ     x9, x19, Node_responses
    add     x9, x9, #NodeResponse_list
    str     x9, [sp, #(\slot + 8)]
    LDQ     x9, x19, Node_response_bytes
    str     x9, [sp, #(\slot + 16)]
    add     x0, x0, #NodeStream_response
    add     x1, sp, #(\slot)
    add     x2, sp, #(\slot + 24)
    bl      lantern_node_stream_list
    ldr     x0, [sp, #(\slot + 24)]
    add     x0, x19, x0
.endm

/* Pointers to NodeStream_response, three layout words and a list offset. */
LOCAL_FUNCTION lantern_node_stream_list
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x1]
    cbz     x9, 1f
    sub     x9, x9, #1
    ldr     x10, [x1, #16]
    mul     x9, x9, x10
    ldr     x10, [x1, #8]
    add     x10, x10, x9
1:  str     x10, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_stream_list

/* Pointers to the response table, its PartRef and stride, and the free count. */
LOCAL_FUNCTION lantern_node_free_responses
    UNWIND_END_PROLOGUE
    mov     x9, #0
    mov     x11, #0
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    cbnz    x10, 3f
    add     x11, x11, #1
3:  ldr     x10, [x1, #16]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  str     x11, [x2]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_free_responses


/* The previous NODE_CURRENT_SLOT and NODE_FORK spills are dead at each use.
 * The peer query occupies bytes 0..47, its result 48..55 and the base 56..63. */
.macro NEXT_PEER buf, earliest
    str     x0, [sp, #(\buf + 8)]
    str     x1, [sp, #(\buf + 32)]
.if \earliest
    str     x1, [sp, #(\buf + 40)]
.else
    mov     x9, #-1
    str     x9, [sp, #(\buf + 40)]
.endif
    mov     x9, #1
    add     x9, x9, x2, lsl #2
    ldr     x10, [x19, #Node_fork_digest]
    stp     x9, x10, [sp, #(\buf + 16)]
    PART    x0, x9, x19, Node_peers
    str     x9, [sp, #\buf]
    str     x0, [sp, #(\buf + 56)]
    add     x1, sp, #\buf
    add     x2, sp, #(\buf + 48)
    bl      lantern_node_next_peer
    ldr     x0, [sp, #(\buf + 48)]
.endm

/*
 * Search peers once in circular order. Query words are count, start, required
 * flags, padded fork digest, minimum head slot and maximum earliest slot.
 * Publish an index or UINT64_MAX. The status is always zero.
 */
LOCAL_FUNCTION lantern_node_next_peer
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    cbz     x9, 3f
    ldr     x10, [x1, #8]
    udiv    x11, x10, x9
    msub    x10, x11, x9, x10
    mov     x11, x9
    mov     x12, #NodePeer__mem
1:  madd    x13, x10, x12, x0
    ldr     x14, [x13, #NodePeer_flags]
    ldr     x15, [x1, #16]
    and     x14, x14, x15
    cmp     x14, x15
    b.ne    2f
    ldr     x14, [x13, #NodePeer_fork_digest]
    ldr     x15, [x1, #24]
    cmp     x14, x15
    b.ne    2f
    ldr     x14, [x13, #NodePeer_head_slot]
    ldr     x15, [x1, #32]
    cmp     x14, x15
    b.lo    2f
    ldr     x14, [x13, #NodePeer_earliest_slot]
    ldr     x15, [x1, #40]
    cmp     x14, x15
    b.ls    4f
2:  sub     x11, x11, #1
    cbz     x11, 3f
    add     x10, x10, #1
    cmp     x10, x9
    b.lo    1b
    mov     x10, #0
    b       1b
3:  mov     x10, #-1
4:  str     x10, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_next_peer

/*
 * x0 = 1 when the response bytes of the node's request stream x0 wait for room, else 0. Each
 * complete chunk is read: a Status goes to the peer's entry; a block becomes a NodeBlock in
 * NODE_BLOCK_HASHING, a BYTES_PUT of its bytes and a SYNC_BLOCK work of its root. After a Status,
 * after the last chunk and STREAM_EOF, after an error result, or on a bad chunk (with a
 * STREAM_RESET), the stream ends. x21 the entry, x22 the method, x25 the scratch size, restored on
 * return, x26 the payload's ByteList, x27 the SSZ size, x28 a block entry, then the chunk's bytes.
 * A block of the sync's stream moves sync_got past its slot; the end after STREAM_EOF with no bytes
 * left makes next 2. Locals: L a ChunkHeader, L+48 a length, then a block index, L+56 eof, L+64
 * the payload bytes read, L+72 the ByteList of the response bytes (lantern_node_stream_list).
 */
LOCAL_FUNCTION lantern_node_response
    ENTER (80 + 32)
    mov     x21, x0
    ldr     x22, [x21, #NodeStream_method]
    ldr     x25, [x23]
    NODE_STREAM_LIST (L + 80)                /* the response bytes: in its NodeResponse, or its list */
    str     x0, [sp, #(L + 72)]
1:  ldr     x9, [sp, #(L + 72)]
    ldr     x9, [x9, #16]
    cbnz    x9, 2f
    ldr     x9, [x21, #NodeStream_next]     /* no bytes: the end after STREAM_EOF, read to its end */
    cbz     x9, 90f
    mov     x9, #2
    str     x9, [x21, #NodeStream_next]
    b       80f
2:  mov     x9, #CHUNK_RESPONSE             /* blocks by range v2, blob and column sidecars: a ForkDigest context */
    str     x9, [sp, #(L + ChunkHeader_kind)]
    mov     x9, #4
    cmp     x22, #REQRESP_BLOB_SIDECARS_BY_RANGE
    b.eq    3f
    cmp     x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE
    b.eq    3f
    cmp     x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_ROOT
    b.eq    3f
    cmp     x22, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT
    b.eq    3f
    mov     x9, #0
    cmp     x22, #REQRESP_BEACON_BLOCKS_BY_RANGE
    b.ne    3f
    ldr     x10, [x21, #NodeStream_version]
    cmp     x10, #2
    b.lo    3f
    mov     x9, #4
3:  str     x9, [sp, #(L + ChunkHeader_context_length)]
    ldr     x0, [sp, #(L + 72)]
    add     x1, sp, #L
    bl      lantern_reqresp_read_header
    cmp     x0, #LANTERN_REQRESP_MORE
    b.eq    5f
    cbnz    x0, 85f
    ldr     x9, [sp, #(L + ChunkHeader_result)]
    cbnz    x9, 80f
    ldr     x27, [sp, #(L + ChunkHeader_length)]
    cmp     x22, #REQRESP_STATUS
    b.ne    4f
    ldr     x10, [x21, #NodeStream_version]
    mov     x11, #84
    cmp     x10, #2
    b.lo    31f
    mov     x11, #92
31: cmp     x27, x11
    b.ne    85f
    b       41f
4:  cmp     x22, #REQRESP_METADATA          /* MetaData v3 */
    b.ne    43f
    cmp     x27, #NODE_METADATA_V3
    b.ne    85f
    b       41f
43: cmp     x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE
    ccmp    x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_ROOT, #4, ne
    b.ne    44f
    cmp     x27, #NODE_COLUMN_GLOAS_FIXED   /* a column sidecar: room for its BYTES_PUT, its work, its entry */
    b.lo    85f
    MOVQ    x10, NODE_COLUMN_BYTES
    cmp     x27, x10
    b.hi    85f
    add     x0, x27, #(48 + NODE_ACT_WORK_SIZE + 7)
    b       45f
44: cmp     x22, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT
    b.ne    46f
    cmp     x27, #NODE_ENVELOPE_FIXED       /* an envelope: room for its BYTES_PUT and its work */
    b.lo    85f
    LDQ     x10, x19, Node_config + CONFIG_MAX_PAYLOAD_SIZE
    cmp     x27, x10
    b.hi    85f
    add     x0, x27, #(48 + NODE_ACT_WORK_SIZE + 7)
    bl      lantern_node_room
    cbz     x0, 95f
    b       41f
46: cmp     x22, #REQRESP_BLOB_SIDECARS_BY_RANGE
    b.ne    42f
    MOVQ    x10, NODE_BLOB_BYTES            /* a blob sidecar: room for its BYTES_PUT, its work, its entry */
    cmp     x27, x10
    b.ne    85f
    MOVQ    x0, NODE_BLOB_BYTES + 48 + NODE_ACT_WORK_SIZE + 7
45: bl      lantern_node_room
    cbz     x0, 95f
    ldr     x10, [x19, #(Node_blobs + 8)]
    ldr     x11, [x19, #Node_api]           /* the blobs' capacity: up to the api part */
    ldr     x12, [x19, #Node_blobs]
    sub     x11, x11, x12
    mov     x12, #NodeBlob__mem
    udiv    x11, x11, x12
    cmp     x10, x11
    b.hs    95f
    b       41f
42: cmp     x27, #(100 + 84)                /* a block: room for its BYTES_PUT, its work, its entry */
    b.lo    85f
    LDQ     x10, x19, Node_config + CONFIG_MAX_PAYLOAD_SIZE
    cmp     x27, x10
    b.hi    85f
    add     x0, x27, #(48 + NODE_ACT_WORK_SIZE + 7)
    bl      lantern_node_room
    cbz     x0, 95f
    ldr     x10, [x19, #(Node_blocks + 8)]
    ldr     x11, [x19, #Node_checkpoints]
    ldr     x12, [x19, #Node_blocks]
    sub     x11, x11, x12
    mov     x12, #NodeBlock__mem
    udiv    x11, x11, x12
    cmp     x10, x11
    b.hs    95f
41: add     x9, x27, #(24 + 7)              /* the payload's ByteList at the end of scratch */
    and     x9, x9, #~7
    subs    x10, x25, x9
    b.lo    85f
    str     x10, [x23]
    add     x26, x23, x10
    mov     x11, #24
    stp     x9, x11, [x26]
    str     xzr, [x26, #16]
    str     x27, [sp, #(L + 48)]            /* length and eof, by address */
    ldr     x9, [x21, #NodeStream_next]
    str     x9, [sp, #(L + 56)]
    ldr     x0, [sp, #(L + 72)]
    add     x1, sp, #(L + ChunkHeader_header_bytes)
    add     x2, sp, #(L + 48)
    add     x3, sp, #(L + 56)
    mov     x4, x23
    mov     x5, x26
    add     x6, sp, #(L + 64)
    bl      lantern_reqresp_read_payload
    cmp     x0, #LANTERN_REQRESP_MORE
    b.eq    5f
    cbnz    x0, 85f
    cmp     x22, #REQRESP_STATUS
    b.ne    6f
    ldr     x0, [x21, #NodeStream_peer]     /* Status: the peer's */
    add     x1, x26, #24
    mov     x2, x27
    bl      lantern_node_peer_status
    b       7f
6:  cmp     x22, #REQRESP_METADATA
    b.ne    62f
    ldr     x0, [x21, #NodeStream_peer]     /* MetaData: the peer's custody */
    NODE_LOOKUP lantern_node_find_peer, Node_peers, NodePeer__mem, (L + 80), 7f
    mov     x0, x1
    ldur    x1, [x26, #(24 + 17)]           /* custody_group_count */
    bl      lantern_node_peer_custody
    b       7f
62: cmp     x22, #REQRESP_BLOB_SIDECARS_BY_RANGE
    b.eq    61f
    cmp     x22, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT
    b.ne    65f
    /* Reuse the consumed header below header_bytes, keeping offsets 40,
     * 64 and the list pointer live for the common chunk advance. */
    ldr     x10, [x26, #8]                  /* its message at 100, the message's beacon_block_root 16 on */
    add     x10, x26, x10
    ldr     w11, [x10]
    cmp     x11, #100
    b.ne    977f
    add     x0, x10, #(100 + 16)
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    977f
    str     x0, [sp, #(L + 32)]
    mov     x27, x1
    mov     x0, #1
    ldr     x9, [x27, #NodeBlock_blobs]
    cbz     x9, 976f
    mov     x0, x27
    NODE_COLUMNS_LOOKUP L, 1
976:str     x0, [sp, #(L + 24)]
    ldr     x0, [x27, #NodeBlock_slot]
    add     x1, x19, #Node_config
    NODE_FORK (L + 80)
    str     x0, [sp, #(L + 16)]
    ldr     x9, [x27, #NodeBlock_status]
    ldr     x10, [x27, #NodeBlock_envelope_status]
    stp     x9, x10, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 48)
    bl      lantern_node_envelope_response
    cbnz    x0, 977f
    ldr     x9, [sp, #(L + 48)]
    cbz     x9, 977f
    mov     x0, x26
    bl      lantern_node_put
    str     x0, [x27, #NodeBlock_envelope_id]
    ldr     x9, [x26, #16]
    str     x9, [x27, #NodeBlock_envelope_length]
    ldr     x9, [x19, #Node_time_ms]
    str     x9, [x27, #NodeBlock_envelope_ms]
    str     xzr, [x19, #Node_envelope_ms]
    ldp     x9, x10, [sp, #(L + 48)]
    str     x9, [x27, #NodeBlock_envelope_status]
    str     x10, [x27, #NodeBlock_data_available]
    cbz     x10, 977f
    ldr     x0, [sp, #(L + 32)]
    bl      lantern_node_envelope_go
977:b       7f
65:
    cmp     x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE
    ccmp    x22, #REQRESP_DATA_COLUMN_SIDECARS_BY_ROOT, #4, ne
    b.eq    63f
    mov     x0, x19
    add     x1, sp, #(L + 48)
    bl      lantern_node_new_block
    ldr     x0, [sp, #(L + 48)]
    ldr     x9, [x19, #Node_blocks]
    add     x9, x19, x9
    mov     x11, #NodeBlock__mem
    madd    x28, x0, x11, x9
    ldr     x9, [x26, #(24 + 100)]
    str     x9, [x28, #NodeBlock_slot]
    add     x0, x28, #NodeBlock_parent_root
    add     x1, x26, #(24 + 116)
    mov     x2, #32
    bl      lantern_copy
    mov     x9, #NODE_BLOCK_HASHING         /* of the backfill's stream: NODE_BLOCK_BF_CHECKING */
    ldr     x10, [x21, #NodeStream_handle]
    ldr     x11, [x19, #Node_backfill_handle]
    cmp     x10, x11
    mov     x12, #NODE_BLOCK_BF_CHECKING
    csel    x9, x12, x9, eq
    str     x9, [x28, #NodeBlock_status]
    mov     x9, #1
    str     x9, [x28, #NodeBlock_data_available]
    mov     x0, x26
    bl      lantern_node_put
    str     x0, [x28, #NodeBlock_data_id]
    ldr     x9, [x26, #16]
    str     x9, [x28, #NodeBlock_length]
    mov     x27, x0
    mov     x0, #NODE_WORK_SYNC_BLOCK
    mov     x1, #0
    ldr     x9, [x28, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_BF_CHECKING
    b.ne    642f
    ldr     x9, [x19, #Node_backfill_got]
    add     x9, x9, #1
    str     x9, [x19, #Node_backfill_got]
    add     x0, x20, #(Store_finalized_checkpoint + 8)  /* BACKFILL: with F's post-state */
    bl      lantern_node_find_block
    mov     x9, #0
    cmn     x0, #1
    b.eq    641f
    ldr     x9, [x1, #NodeBlock_state_id]
641: mov    x1, x9
    mov     x0, #NODE_WORK_BACKFILL
    b       64f
642: ldr    x9, [x28, #NodeBlock_slot]      /* the sync's: sync_got past its slot */
    add     x9, x9, #1
    LDQ     x10, x19, Node_sync_got
    cmp     x9, x10
    csel    x9, x9, x10, hi
    STQ     x9, x19, Node_sync_got
64: mov     x2, #0
    mov     x3, x27
    ldr     x4, [sp, #(L + 48)]
    mov     x5, #0
    bl      lantern_node_work
    b       7f
61: bl      lantern_node_new_blob                   /* a blob sidecar: its entry, its bytes, the work of its checks */
    str     x0, [sp, #(L + 48)]
    mov     x28, x1
    ldr     x9, [x26, #24]                  /* its index, and the slot of its block header */
    str     x9, [x28, #NodeBlob_index]
    LDQ     x9, x26, 24 + NODE_BLOB_HEADER
    str     x9, [x28, #NodeBlob_slot]
    mov     x9, #NODE_BLOB_VERIFYING
    str     x9, [x28, #NodeBlob_status]
    mov     x0, x26
    bl      lantern_node_put
    str     x0, [x28, #NodeBlob_data_id]
    ldr     x9, [x26, #16]
    str     x9, [x28, #NodeBlob_length]
    mov     x3, x0
    mov     x0, #NODE_WORK_BLOB
    mov     x1, #0
    mov     x2, #0
    ldr     x4, [sp, #(L + 48)]
    mov     x5, #0
    bl      lantern_node_work
    b       7f
63: ldr     w9, [x26, #(24 + 8)]            /* a column sidecar; gloas: its first offset is its fixed size */
    cmp     x9, #NODE_COLUMN_GLOAS_FIXED
    b.eq    67f
    cmp     x27, #NODE_COLUMN_FIXED
    b.lo    85f
    bl      lantern_node_new_blob                   /* its entry, its bytes, the work of its checks */
    str     x0, [sp, #(L + 48)]
    mov     x28, x1
    ldr     x9, [x26, #24]                  /* its index, and the slot of its block header */
    str     x9, [x28, #NodeBlob_index]
    ldur    x9, [x26, #(24 + NODE_COLUMN_HEADER)]
    str     x9, [x28, #NodeBlob_slot]
    mov     x9, #NODE_BLOB_VERIFYING
    str     x9, [x28, #NodeBlob_status]
    mov     x0, x26
    bl      lantern_node_put
    str     x0, [x28, #NodeBlob_data_id]
    ldr     x9, [x26, #16]
    str     x9, [x28, #NodeBlob_length]
    mov     x3, x0
    mov     x0, #NODE_WORK_BLOB
    mov     x1, #0
    mov     x2, #0
    ldr     x4, [sp, #(L + 48)]
    mov     x5, #1
    bl      lantern_node_work
    b       7f
67: add     x0, x26, #(24 + NODE_COLUMN_GLOAS_ROOT)  /* gloas: of an imported block with a post-state, else dropped */
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    7f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_IMPORTED
    b.ne    7f
    ldr     x9, [x1, #NodeBlock_state_id]
    cbz     x9, 7f
    str     x9, [sp, #(L + 56)]
    bl      lantern_node_new_blob                   /* its entry, its bytes, the work of its checks with that state */
    str     x0, [sp, #(L + 48)]
    mov     x28, x1
    ldr     x9, [x26, #24]
    str     x9, [x28, #NodeBlob_index]
    ldr     x9, [x26, #(24 + NODE_COLUMN_GLOAS_SLOT)]
    str     x9, [x28, #NodeBlob_slot]
    mov     x9, #NODE_BLOB_VERIFYING
    str     x9, [x28, #NodeBlob_status]
    mov     x0, x26
    bl      lantern_node_put
    str     x0, [x28, #NodeBlob_data_id]
    ldr     x9, [x26, #16]
    str     x9, [x28, #NodeBlob_length]
    mov     x3, x0
    mov     x0, #NODE_WORK_BLOB
    ldr     x1, [sp, #(L + 56)]
    mov     x2, #0
    ldr     x4, [sp, #(L + 48)]
    mov     x5, #1
    bl      lantern_node_work
7:  str     x25, [x23]                      /* the chunk leaves the list */
    ldr     x9, [sp, #(L + ChunkHeader_header_bytes)]
    ldr     x10, [sp, #(L + 64)]
    add     x28, x9, x10
    ldr     x10, [sp, #(L + 72)]
    ldr     x9, [x10, #16]
    sub     x2, x9, x28
    str     x2, [x10, #16]
    ldr     x9, [x10, #8]
    add     x0, x10, x9
    add     x1, x0, x28
    bl      lantern_copy
    cmp     x22, #REQRESP_STATUS            /* Status and MetaData: one chunk */
    b.eq    80f
    cmp     x22, #REQRESP_METADATA
    b.eq    80f
    b       1b
5:  str     x25, [x23]                      /* part of a chunk: more bytes, or the end after STREAM_EOF */
    ldr     x9, [x21, #NodeStream_next]
    cbnz    x9, 80f
90: mov     x0, #0
    LEAVE (80 + 32)
95: mov     x0, #1
    LEAVE (80 + 32)
85: str     x25, [x23]                      /* a bad chunk: a reset */
    mov     x0, #LIBP2P_EVENT_STREAM_RESET
    ldr     x1, [x21, #NodeStream_handle]
    bl      lantern_node_out_handle
80: mov     x0, x21
    bl      lantern_node_end_stream
    mov     x0, #0
    LEAVE (80 + 32)
END_FUNCTION lantern_node_response

/*
 * The sidecar requests of a range (node.md): a BlobSidecarsByRange v1 to the peer x0 of the slots of
 * x1, count x2, in the blob window whose fork is deneb or electra, then from fulu (x3 the fork of
 * the store's slot) the DataColumnSidecarsByRange v1 of the slots in the column window to the peers
 * with NODE_PEER_METADATA that serve its first slot, from sidecar_peer and around. x0 = 1 when a request has no room or the node cannot open it, else 0.
 * Locals as lantern_node_sync's: L the range, L+24 a request's range, L+40 the fork, L+48 the columns asked,
 * L+64 count or send, L+72 the column requests, L+80 the peer. x21 a peer, x22 the peers left, x25
 * the request's bytes, x28 the scratch size.
 */
LOCAL_FUNCTION lantern_node_sidecar_ask
    ENTER (112 + NODE_CURRENT_SLOT_BYTES)
    str     x0, [sp, #(L + 80)]
    str     x4, [sp, #(L + 16)]
    stp     x1, x2, [sp, #L]
    str     x3, [sp, #(L + 40)]
    mov     x21, x0
    NODE_SIDECAR_WINDOW (L + 112), CONFIG_MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS, FORK_DENEB
    mov     x9, #SLOTS_PER_EPOCH
    umulh   x10, x0, x9
    cbnz    x10, 7f
    mul     x0, x0, x9
    ldp     x11, x12, [sp, #L]              /* the range from there, before fulu's first slot */
    adds    x12, x11, x12
    csinv   x12, x12, xzr, cc
    cmp     x11, x0
    csel    x11, x0, x11, lo
    ldr     x10, [x19, #(Node_config + 16 * FORK_FULU)]
    umulh   x13, x10, x9
    cbnz    x13, 8f
    mul     x10, x10, x9
    cmp     x12, x10
    csel    x12, x10, x12, hi
8:  cmp     x11, x12
    b.hs    7f
    sub     x12, x12, x11
    stp     x11, x12, [sp, #(L + 24)]
    MOVQ    x1, Node_responses
    add     x1, x19, x1
    ldr     x0, [x1]
    add     x0, x19, x0
    add     x2, sp, #(L + 96)
    bl      lantern_node_free_responses
    ldr     x0, [sp, #(L + 96)]             /* two NodeResponse entries free, and room for it and the blocks' request */
    cmp     x0, #2
    b.lo    9f
    ldr     x11, [x19, #(Node_streams + 8)]
    ldr     x12, [x19, #Node_messages]
    ldr     x13, [x19, #Node_streams]
    sub     x12, x12, x13
    ldr     x13, [x19, #Node_stream_bytes]
    udiv    x12, x12, x13
    add     x11, x11, #2
    cmp     x11, x12
    b.hi    9f
    mov     x0, #REQRESP_BLOB_SIDECARS_BY_RANGE
    mov     x1, #1
    ldr     x2, [x21, #NodePeer_handle]
    add     x3, sp, #(L + 24)
    mov     x4, #16
    bl      lantern_node_open
    cbz     x0, 9f
7:  ldr     x9, [sp, #(L + 40)]             /* fulu: the column requests */
    cmp     x9, #FORK_FULU
    b.lo    71f
    NODE_SIDECAR_WINDOW (L + 112), CONFIG_MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS, FORK_FULU
    mov     x9, #SLOTS_PER_EPOCH
    umulh   x10, x0, x9
    cbnz    x10, 71f
    mul     x0, x0, x9
    ldp     x11, x12, [sp, #L]              /* the range from there */
    adds    x12, x11, x12
    csinv   x12, x12, xzr, cc
    cmp     x11, x0
    csel    x11, x0, x11, lo
    cmp     x11, x12
    b.hs    71f
    sub     x12, x12, x11
    stp     x11, x12, [sp, #(L + 24)]
    ldr     x28, [x23]                      /* the request's bytes at the end of scratch */
    MOVQ    x9, 24 + 8 * 128                /* 8-aligned */
    subs    x10, x28, x9
    b.lo    9f
    str     x10, [x23]
    add     x25, x23, x10
    str     xzr, [sp, #(L + 64)]            /* first count the requests, then send them */
72: stp     xzr, xzr, [sp, #(L + 48)]
    str     xzr, [sp, #(L + 72)]
    PART    x21, x22, x19, Node_peers       /* from sidecar_peer, around */
    cbz     x22, 76f
    LDQ     x9, x19, Node_sidecar_peer
    udiv    x10, x9, x22
    msub    x9, x10, x22, x9
    mov     x10, #NodePeer__mem
    madd    x21, x9, x10, x21
73: cbz     x22, 76f
    ldr     x9, [x21, #NodePeer_flags]
    tst     x9, #NODE_PEER_METADATA
    b.eq    75f
    mov     x0, x21                         /* it serves the range's first slot */
    add     x1, sp, #(L + 24)
    add     x2, sp, #(L + 104)
    bl      lantern_node_peer_serves
    ldr     x0, [sp, #(L + 104)]
    cbz     x0, 75f
    ldr     x9, [sp, #(L + 16)]             /* the columns asked for that it custodies, not asked yet */
    ldp     x9, x10, [x9]
    ldp     x11, x12, [x21, #NodePeer_custody]
    and     x9, x9, x11
    and     x10, x10, x12
    ldp     x11, x12, [sp, #(L + 48)]
    bic     x9, x9, x11
    bic     x10, x10, x12
    orr     x13, x9, x10
    cbz     x13, 75f
    orr     x11, x11, x9
    orr     x12, x12, x10
    stp     x11, x12, [sp, #(L + 48)]
    ldr     x13, [sp, #(L + 72)]
    add     x13, x13, #1
    str     x13, [sp, #(L + 72)]
    ldr     x13, [sp, #(L + 64)]
    cbz     x13, 75f
    ldp     x11, x12, [sp, #(L + 24)]       /* start_slot, count, the offset 20, the columns in ascending order */
    stp     x11, x12, [x25]
    mov     w11, #20
    str     w11, [x25, #16]
    add     x11, x25, #20
    mov     x12, #0
74: cmp     x12, #128
    b.hs    741f
    cmp     x12, #64
    csel    x13, x9, x10, lo
    lsr     x13, x13, x12
    tbz     x13, #0, 742f
    str     x12, [x11], #8
742: add    x12, x12, #1
    b       74b
741: mov    x0, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE
    mov     x1, #1
    ldr     x2, [x21, #NodePeer_handle]
    mov     x3, x25
    sub     x4, x11, x25
    bl      lantern_node_open
    cbz     x0, 78f
75: add     x21, x21, #NodePeer__mem
    sub     x22, x22, #1
    PART    x9, x10, x19, Node_peers
    mov     x11, #NodePeer__mem
    madd    x10, x10, x11, x9
    cmp     x21, x10
    csel    x21, x9, x21, hs
    b       73b
76: ldr     x13, [sp, #(L + 64)]
    cbnz    x13, 77f
    MOVQ    x1, Node_responses
    add     x1, x19, x1
    ldr     x0, [x1]
    add     x0, x19, x0
    add     x2, sp, #(L + 96)
    bl      lantern_node_free_responses
    ldr     x0, [sp, #(L + 96)]             /* as many NodeResponse entries free, and room for the column requests and the blocks' request */
    ldr     x9, [sp, #(L + 72)]
    add     x9, x9, #1
    cmp     x0, x9
    b.lo    78f
    ldr     x9, [sp, #(L + 72)]
    ldr     x11, [x19, #(Node_streams + 8)]
    ldr     x12, [x19, #Node_messages]
    ldr     x13, [x19, #Node_streams]
    sub     x12, x12, x13
    ldr     x13, [x19, #Node_stream_bytes]
    udiv    x12, x12, x13
    add     x11, x11, x9
    add     x11, x11, #1
    cmp     x11, x12
    b.hi    78f
    mov     x13, #1
    str     x13, [sp, #(L + 64)]
    b       72b
78: str     x28, [x23]
    b       9f
77: str     x28, [x23]
71: mov     x0, #0
    LEAVE (112 + NODE_CURRENT_SLOT_BYTES)
9:  mov     x0, #1
    LEAVE (112 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_sidecar_ask

/* First peer with a Status timestamp at or before the inclusive refresh cutoff. */
LOCAL_FUNCTION lantern_node_status_refresh
    UNWIND_END_PROLOGUE
    mov     x9, #0
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0, #(NodePeer_status_ms - NodePeer_flags)]
    ldr     x11, [x1]
    cmp     x11, x10
    cset    x10, lo
    ldr     x11, [x0]
    mov     x12, #NODE_PEER_STATUS
    bic     x11, x12, x11
    orr     x10, x10, x11
    cmp     x10, xzr
    b.eq    3f
    ldr     x10, [x1, #16]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_status_refresh

/*
 * The sidecar retry (node.md): with no BlobSidecarsByRange or DataColumnSidecarsByRange of the
 * node open, no NodeBlob in NODE_BLOB_VERIFYING, a block below the store's slot in NODE_BLOCK_BLOBS
 * or with its envelope in NODE_ENVELOPE_BLOBS,
 * from sidecar_ms + NODE_SIDECAR_RETRY_MS on: the sidecar requests of the slots of those blocks from
 * the lowest to the highest, at most NODE_SYNC_BATCH, the blob request to a peer from sidecar_peer;
 * sidecar_ms takes time_ms, and sidecar_peer 1 more. x21 an entry, x22 the entries left, x25 the
 * lowest slot, x26 the highest, then the count, x27 the fork of the store's slot, x28 its slot.
 */
LOCAL_FUNCTION lantern_node_sidecar_retry
    ENTER (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
    LDQ     x9, x19, Node_sidecar_ms        /* its time */
    MOVQ    x10, NODE_SIDECAR_RETRY_MS
    add     x9, x9, x10
    ldr     x10, [x19, #Node_time_ms]
    cmp     x10, x9
    b.lo    9f
    PART    x21, x22, x19, Node_streams     /* no sidecar request of the node open */
    ldr     x11, [x19, #Node_stream_bytes]
1:  cbz     x22, 2f
    ldr     x9, [x21, #NodeStream_state]
    cmp     x9, #NODE_STREAM_OPENING
    b.lo    11f
    ldr     x9, [x21, #NodeStream_method]
    cmp     x9, #REQRESP_BLOB_SIDECARS_BY_RANGE
    ccmp    x9, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE, #4, ne
    b.eq    9f
11: add     x21, x21, x11
    sub     x22, x22, #1
    b       1b
2:  PART    x21, x22, x19, Node_blobs       /* no sidecar verifying */
3:  cbz     x22, 4f
    ldr     x9, [x21, #NodeBlob_status]
    cmp     x9, #NODE_BLOB_VERIFYING
    b.eq    9f
    add     x21, x21, #NodeBlob__mem
    sub     x22, x22, #1
    b       3b
4:  mov     x0, x20                         /* the slots of the blocks below the store's slot that wait for sidecars */
    NODE_CURRENT_SLOT (L + 16)
    mov     x28, x0
    mov     x25, #-1
    mov     x26, #0
    PART    x21, x22, x19, Node_blocks
5:  cbz     x22, 6f
    ldr     x9, [x21, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_BLOBS
    b.eq    52f
    ldr     x9, [x21, #NodeBlock_envelope_status]   /* gloas: an envelope that waits for columns */
    cmp     x9, #NODE_ENVELOPE_BLOBS
    b.ne    51f
52: ldr     x9, [x21, #NodeBlock_slot]
    cmp     x9, x28
    b.hs    51f
    cmp     x9, x25
    csel    x25, x9, x25, lo
    cmp     x9, x26
    csel    x26, x9, x26, hi
51: add     x21, x21, #NodeBlock__mem
    sub     x22, x22, #1
    b       5b
6:  cmn     x25, #1
    b.eq    9f
    sub     x26, x26, x25                   /* the count: to the highest, at most NODE_SYNC_BATCH */
    add     x26, x26, #1
    mov     x9, #NODE_SYNC_BATCH
    cmp     x26, x9
    csel    x26, x26, x9, lo
    stp     xzr, xzr, [sp, #L]              /* the columns those blocks of the range lack */
    PART    x21, x22, x19, Node_blocks
7:  cbz     x22, 8f
    ldr     x9, [x21, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_BLOBS
    b.eq    72f
    ldr     x9, [x21, #NodeBlock_envelope_status]
    cmp     x9, #NODE_ENVELOPE_BLOBS
    b.ne    71f
72: ldr     x9, [x21, #NodeBlock_slot]
    subs    x9, x9, x25
    b.lo    71f
    cmp     x9, x26
    b.hs    71f
    mov     x0, x21
    NODE_COLUMNS_LOOKUP (L + 16), 0
    ldp     x9, x10, [sp, #L]
    orr     x9, x9, x11
    orr     x10, x10, x17
    stp     x9, x10, [sp, #L]
71: add     x21, x21, #NodeBlock__mem
    sub     x22, x22, #1
    b       7b
8:  mov     x0, x28                         /* the fork of the store's slot */
    add     x1, x19, #Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    mov     x27, x0
    LDQ     x0, x19, Node_sidecar_peer      /* the blob request's peer: it serves the first slot */
    mov     x1, x25
    cmp     x27, #FORK_FULU
    cset    x2, hs
    NEXT_PEER (L + 16), 1
    cmn     x0, #1
    b.eq    9f
    ldr     x1, [sp, #((L + 16) + 56)]
    mov     x9, #NodePeer__mem
    madd    x1, x0, x9, x1
    mov     x0, x1
    mov     x1, x25
    mov     x2, x26
    mov     x3, x27
    add     x4, sp, #L
    bl      lantern_node_sidecar_ask
    ldr     x9, [x19, #Node_time_ms]
    STQ     x9, x19, Node_sidecar_ms
    LDQ     x9, x19, Node_sidecar_peer
    add     x9, x9, #1
    STQ     x9, x19, Node_sidecar_peer
9:  LEAVE (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_sidecar_retry

/*
 * The envelope fetch (node.md, gloas): from envelope_ms + NODE_SIDECAR_RETRY_MS on, or with
 * envelope_ms 0, when the fork of the store's slot is gloas or later and no
 * ExecutionPayloadEnvelopesByRoot of the node is open: the roots of the full parents whose
 * payloads the blocks in NODE_BLOCK_WAITING wait for (lantern_node_try_import), not invalid, with
 * their envelope NODE_ENVELOPE_NONE or NODE_ENVELOPE_INVALID, at most the limit, to the first peer
 * from envelope_peer with a Status of the node's fork_digest and a head_slot at least their highest
 * slot; envelope_ms takes time_ms, envelope_peer the peer's index + 1. x21 an entry, x22 the
 * entries left, x25 the roots (at the end of scratch), x26 their count, x27 the highest slot, x28
 * the scratch size, restored on return. Locals: L the limit, L+8 the peer's index.
 */
LOCAL_FUNCTION lantern_node_envelope_fetch
    ENTER (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
    LDQ     x9, x19, Node_envelope_ms       /* its time */
    cbz     x9, 1f
    MOVQ    x10, NODE_SIDECAR_RETRY_MS
    add     x9, x9, x10
    ldr     x10, [x19, #Node_time_ms]
    cmp     x10, x9
    b.lo    99f
1:  mov     x0, x20
    NODE_CURRENT_SLOT (L + 16)
    add     x1, x19, #Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_GLOAS
    b.lo    99f
    PART    x21, x22, x19, Node_streams     /* no envelope request of the node open */
    ldr     x11, [x19, #Node_stream_bytes]
2:  cbz     x22, 3f
    ldr     x9, [x21, #NodeStream_state]
    cmp     x9, #NODE_STREAM_OPENING
    b.lo    21f
    ldr     x9, [x21, #NodeStream_method]
    cmp     x9, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT
    b.eq    99f
21: add     x21, x21, x11
    sub     x22, x22, #1
    b       2b
3:  str     x1, [sp, #(L + 16 + 8)]
    add     x0, x19, #Node_stream_bytes
    add     x1, sp, #(L + 16)
    bl      lantern_node_max_payloads
    ldr     x0, [sp, #(L + 16)]
    ldr     x1, [sp, #(L + 16 + 8)]
    str     x0, [sp, #L]
    ldr     x28, [x23]
    subs    x9, x28, x0, lsl #5
    b.lo    99f
    str     x9, [x23]
    add     x25, x23, x9
    mov     x26, #0
    mov     x27, #0
    PART    x21, x22, x19, Node_blocks
4:  cbz     x22, 7f
    ldr     x9, [x21, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_WAITING
    b.ne    6f
    ldr     x0, [x21, #NodeBlock_slot]
    add     x1, x19, #Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_GLOAS
    b.lo    6f
    add     x0, x21, #NodeBlock_parent_root /* its parent in the store: full, its payload not verified */
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    6f
    ldr     x9, [x1, #BlockNode_payload_verified]
    cbnz    x9, 6f
    add     x14, x1, #BlockNode_block_hash
    add     x15, x21, #NodeBlock_parent_block_hash
    NE32    x14, x15, 6f
    add     x0, x21, #NodeBlock_parent_root /* the parent's entry: not invalid, with no envelope or an invalid one */
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    6f
    ldr     x9, [x1, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_INVALID
    b.eq    6f
    ldr     x9, [x1, #NodeBlock_envelope_status]
    cmp     x9, #NODE_ENVELOPE_NONE
    ccmp    x9, #NODE_ENVELOPE_INVALID, #4, ne
    b.ne    6f
    ldr     x12, [x1, #NodeBlock_slot]
    mov     x9, #0                          /* a root not listed yet */
5:  cmp     x9, x26
    b.hs    51f
    add     x14, x25, x9, lsl #5
    add     x15, x21, #NodeBlock_parent_root
    add     x9, x9, #1
    NE32    x14, x15, 5b
    b       6f
51: ldr     x9, [sp, #L]
    cmp     x26, x9
    b.hs    7f
    add     x9, x25, x26, lsl #5
    add     x10, x21, #NodeBlock_parent_root
    COPY32  x9, x10
    add     x26, x26, #1
    cmp     x12, x27
    csel    x27, x12, x27, hi
6:  add     x21, x21, #NodeBlock__mem
    sub     x22, x22, #1
    b       4b
7:  cbz     x26, 98f                        /* the request */
    LDQ     x0, x19, Node_envelope_peer
    mov     x1, x27
    mov     x2, #0
    NEXT_PEER (L + 16), 0
    cmn     x0, #1
    b.eq    98f
    ldr     x1, [sp, #((L + 16) + 56)]
    mov     x9, #NodePeer__mem
    madd    x1, x0, x9, x1
    str     x0, [sp, #(L + 8)]
    ldr     x2, [x1, #NodePeer_handle]
    mov     x0, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT
    mov     x1, #1
    mov     x3, x25
    lsl     x4, x26, #5
    bl      lantern_node_open
    cbz     x0, 98f
    ldr     x9, [x19, #Node_time_ms]
    STQ     x9, x19, Node_envelope_ms
    ldr     x9, [sp, #(L + 8)]
    add     x9, x9, #1
    STQ     x9, x19, Node_envelope_peer
98: str     x28, [x23]
99: LEAVE (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_envelope_fetch

/* By-root envelope admission on a matched block. The response loop owns
 * the byte list, column lookup and publication of the returned pair. */
LOCAL_FUNCTION lantern_node_envelope_response
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x12, [x0, #8]
    ldr     x11, [x0, #16]
    ldr     x10, [x0, #24]
    cmp     x11, #FORK_GLOAS
    mov     x11, #NODE_ENVELOPE_WAITING
    csel    x11, x11, xzr, hs
    cmp     x9, #NODE_BLOCK_INVALID
    csel    x11, xzr, x11, eq
    cmp     x12, #NODE_ENVELOPE_INVALID
    csel    x12, xzr, x12, eq
    cmp     x12, #0
    csel    x11, x11, xzr, eq
    mov     x9, #NODE_ENVELOPE_BLOBS
    cmp     x11, #0
    csel    x9, xzr, x9, eq
    cmp     x10, #0
    csel    x10, xzr, x11, eq
    csel    x11, x9, x11, eq
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_envelope_response

/* First hashing block or waiting block below the sync cursor.
 * Setting bit 2 maps WAITING (1) to HASHING (5) and preserves HASHING. */
LOCAL_FUNCTION lantern_node_sync_gap
    UNWIND_END_PROLOGUE
    mov     x9, #0
1:  ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    2f
    ldr     x10, [x0]
    ldr     x11, [x1]
    cmp     x10, x11
    cset    x10, lo
    ldr     x11, [x0, #(NodeBlock_status - NodeBlock_slot)]
    mov     x12, #NODE_BLOCK_HASHING
    orr     x11, x11, x10, lsl #2
    eor     x10, x11, x12
    cmp     x10, xzr
    b.eq    3f
    ldr     x10, [x1, #16]
    add     x0, x0, x10
    add     x9, x9, #1
    b       1b
2:  mov     x9, #-1
3:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_sync_gap

/*
 * x0 = 1 when a response waits for room, else 0. The bytes of each response are read. From
 * fulu, each peer with a Status and no MetaData asked gets a GetMetaData v3. Then, with no
 * BeaconBlocksByRange of the node open, one to a peer from sync_peer of the node's ForkDigest (from
 * fulu, with its MetaData read) whose Status head_slot is at least the next slot: max(the head's slot + 1,
 * sync_slot), at most NODE_SYNC_BATCH slots. Before it, with room for two streams, a
 * BlobSidecarsByRange of the range's slots in the blob window before fulu; from fulu, a
 * DataColumnSidecarsByRange of the range's slots in the column window to each peer whose custody
 * holds sampled columns no earlier peer was asked for, with room for those and the blocks'
 * request. x21 a peer, x22 the streams or peers left, x25 a column request at the end of scratch,
 * x26 the result, x27 the start slot, x28 the scratch size. Locals: L the request (24), L+24 the
 * blob or column range (16), L+40 the fork of the store's slot, L+48 the columns asked (16), L+64
 * the pass (0 counts, 1 sends), L+72 the column requests, L+80 the peer of the blocks, L+96 its index.
 * Then the sidecar retry and the backfill's request.
 */
LOCAL_FUNCTION lantern_node_sync
    ENTER (NODE_FORK_LOCALS + 112 + NODE_CURRENT_SLOT_BYTES)
    mov     x26, #0
    ldr     x22, [x19, #(Node_streams + 8)] /* the responses, from the last stream: an end moves the last */
1:  cbz     x22, 3f
    sub     x22, x22, #1
    ldr     x9, [x19, #Node_streams]
    add     x9, x19, x9
    ldr     x10, [x19, #Node_stream_bytes]
    madd    x0, x22, x10, x9
    ldr     x9, [x0, #NodeStream_state]
    cmp     x9, #NODE_STREAM_RESPONSE
    b.ne    1b
    bl      lantern_node_response
    orr     x26, x26, x0
    b       1b
3:  ldr     x22, [x19, #(Node_streams + 8)] /* the request timeout (node.md): from the last stream, an end moves the last */
33: cbz     x22, 34f
    sub     x22, x22, #1
    ldr     x9, [x19, #Node_streams]
    add     x9, x19, x9
    ldr     x10, [x19, #Node_stream_bytes]
    madd    x21, x22, x10, x9
    ldr     x9, [x21, #NodeStream_state]
    cmp     x9, #NODE_STREAM_OPENING
    b.lo    33b
    ldr     x9, [x21, #NodeStream_response] /* its NodeResponse: no bytes for NODE_REQUEST_MS; with none, from its open */
    cbz     x9, 36f
    sub     x9, x9, #1
    LDQ     x10, x19, Node_response_bytes
    LDQ     x11, x19, Node_responses
    madd    x9, x9, x10, x11
    ldr     x9, [x19, x9]                   /* NodeResponse_used */
    b       37f
36: ldr     x9, [x21, #NodeStream_opened_ms]
37: MOVQ    x10, NODE_REQUEST_MS
    add     x9, x9, x10
    ldr     x10, [x19, #Node_time_ms]
    cmp     x10, x9
    b.lo    33b
    ldr     x9, [x21, #NodeStream_state]
    cmp     x9, #NODE_STREAM_RESPONSE
    b.ne    35f
    mov     x0, #LIBP2P_EVENT_STREAM_RESET
    ldr     x1, [x21, #NodeStream_handle]
    bl      lantern_node_out_handle
35: mov     x0, x21
    bl      lantern_node_end_stream
    b       33b
34: mov     x0, x20                         /* the fork of the store's slot */
    NODE_CURRENT_SLOT (L + 112)
    add     x1, x19, #Node_config
    NODE_FORK (L + (112 + NODE_CURRENT_SLOT_BYTES))
    str     x0, [sp, #(L + 40)]
    cmp     x0, #FORK_FULU
    b.lo    31f
    PART    x21, x22, x19, Node_peers       /* fulu: a GetMetaData v3 to each peer with a Status and none asked */
30: cbz     x22, 31f
    ldr     x9, [x21, #NodePeer_flags]
    tbz     x9, #0, 32f                     /* NODE_PEER_STATUS */
    tst     x9, #(NODE_PEER_METADATA | NODE_PEER_METADATA_ASKED)
    b.ne    32f
    ldr     x11, [x19, #(Node_streams + 8)] /* room for it and two more */
    ldr     x12, [x19, #Node_messages]
    ldr     x13, [x19, #Node_streams]
    sub     x12, x12, x13
    ldr     x13, [x19, #Node_stream_bytes]
    udiv    x12, x12, x13
    add     x11, x11, #3
    cmp     x11, x12
    b.hi    31f
    mov     x0, #REQRESP_METADATA
    mov     x1, #3
    ldr     x2, [x21, #NodePeer_handle]
    mov     x3, #0
    mov     x4, #0
    bl      lantern_node_open
    cbz     x0, 31f
    ldr     x9, [x21, #NodePeer_flags]
    orr     x9, x9, #NODE_PEER_METADATA_ASKED
    str     x9, [x21, #NodePeer_flags]
32: add     x21, x21, #NodePeer__mem
    sub     x22, x22, #1
    b       30b
31: ldr     x9, [x19, #Node_flags]
    tbnz    x9, #3, 9f                      /* NODE_FLAG_SYNCING */
    /* After a missing parent, scan only for a hashing veto by setting the limit to zero. */
    PART    x21, x22, x19, Node_blocks
    ldr     x9, [x19, #Node_sync_slot]
    str     x9, [sp, #L]
    mov     x9, #NodeBlock__mem
    str     x9, [sp, #(L + 16)]
    mov     x27, #0
781:
    cbz     x22, 783f
    str     x22, [sp, #(L + 8)]
    add     x0, x21, #NodeBlock_slot
    add     x1, sp, #L
    add     x2, sp, #(L + 24)
    bl      lantern_node_sync_gap
    cbnz    x0, 9f
    ldr     x9, [sp, #(L + 24)]
    cmn     x9, #1
    b.eq    783f
    sub     x22, x22, x9
    mov     x10, #NodeBlock__mem
    madd    x21, x9, x10, x21
    ldr     x9, [x21, #NodeBlock_status]
    cmp     x9, #NODE_BLOCK_HASHING
    b.eq    782f
    add     x0, x21, #NodeBlock_parent_root
    add     x21, x21, #NodeBlock__mem
    sub     x22, x22, #1
    bl      lantern_node_find_block
    cmn     x0, #1
    b.ne    781b
    mov     x27, #1
    str     xzr, [sp, #L]
    b       781b
782:
    mov     x27, #0
783:
    add     x0, x19, #Node_head_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    9f
    ldr     x9, [x1, #NodeBlock_slot]
    adds    x9, x9, #1
    b.cs    9f
    cbz     x27, 784f
    str     x9, [x19, #Node_sync_slot]
784:
    mov     x27, x9
    ldr     x9, [x19, #Node_sync_slot]
    cmp     x9, x27
    csel    x27, x9, x27, hi
    LDQ     x0, x19, Node_sync_peer         /* a peer ahead, from sync_peer */
    mov     x1, x27
    ldr     x2, [sp, #(L + 40)]             /* from fulu: its MetaData read; its earliest_slot at most the start */
    cmp     x2, #FORK_FULU
    cset    x2, hs
    NEXT_PEER (L + 112), 1
    cmn     x0, #1
    b.eq    90f
    ldr     x1, [sp, #((L + 112) + 56)]
    mov     x9, #NodePeer__mem
    madd    x1, x0, x9, x1
    str     x0, [sp, #(L + 96)]
    mov     x21, x1
    str     x21, [sp, #(L + 80)]
    ldr     x9, [x21, #NodePeer_head_slot]
    sub     x9, x9, x27                     /* the request: start_slot, count, step 1 */
    add     x9, x9, #1
    mov     x10, #NODE_SYNC_BATCH
    cmp     x9, x10
    csel    x9, x9, x10, lo
    stp     x27, x9, [sp, #L]
    mov     x10, #1
    str     x10, [sp, #(L + 16)]
    ldr     x0, [sp, #(L + 80)]             /* the sidecar requests of the range */
    ldp     x1, x2, [sp, #L]
    ldr     x3, [sp, #(L + 40)]
    add     x4, x19, #Node_columns
    bl      lantern_node_sidecar_ask
    cbnz    x0, 9f
71: ldr     x21, [sp, #(L + 80)]
    mov     x0, x20                         /* version 2 from altair on */
    NODE_CURRENT_SLOT (L + 112)
    add     x1, x19, #Node_config
    NODE_FORK (L + (112 + NODE_CURRENT_SLOT_BYTES))
    mov     x1, #1
    cmp     x0, #FORK_ALTAIR
    cinc    x1, x1, hs
    mov     x0, #REQRESP_BEACON_BLOCKS_BY_RANGE
    ldr     x2, [x21, #NodePeer_handle]
    add     x3, sp, #L
    mov     x4, #24
    bl      lantern_node_open
    cbz     x0, 9f
    ldr     x9, [x19, #Node_flags]
    orr     x9, x9, #NODE_FLAG_SYNCING
    str     x9, [x19, #Node_flags]
    ldp     x9, x10, [sp, #L]               /* sync_start, sync_got, sync_slot, sync_peer */
    STQ     x9, x19, Node_sync_start
    STQ     xzr, x19, Node_sync_got
    add     x9, x9, x10
    str     x9, [x19, #Node_sync_slot]
    ldr     x9, [sp, #(L + 96)]
    add     x9, x9, #1
    STQ     x9, x19, Node_sync_peer
    b       9f
90: mov     x0, x20                         /* none: a fresh Status of a peer, when the store's slot is above the start */
    NODE_CURRENT_SLOT (L + 112)
    cmp     x0, x27
    b.ls    9f
    ldr     x9, [x19, #Node_status_ms]      /* at most each NODE_STATUS_MS */
    cbz     x9, 91f
    ldr     x10, [x19, #Node_time_ms]
    MOVQ    x11, NODE_STATUS_MS
    add     x9, x9, x11
    cmp     x10, x9
    b.lo    9f
91: ldr     x11, [x19, #(Node_streams + 8)] /* room for it */
    ldr     x12, [x19, #Node_messages]
    ldr     x13, [x19, #Node_streams]
    sub     x12, x12, x13
    ldr     x13, [x19, #Node_stream_bytes]
    udiv    x12, x12, x13
    add     x11, x11, #1
    cmp     x11, x12
    b.hi    9f
    LDQ     x0, x19, Node_status_peer       /* the first peer from status_peer with a Status of the node's fork_digest */
    mov     x1, #0
    mov     x2, #0
    NEXT_PEER (L + 112), 0
    cmn     x0, #1
    b.eq    9f
    ldr     x1, [sp, #((L + 112) + 56)]
    mov     x9, #NodePeer__mem
    madd    x1, x0, x9, x1
    str     x0, [sp, #(L + 96)]
    mov     x21, x1
    ldr     x28, [sp, #(L + 40)]            /* the fork of the store's slot: v2 from fulu */
    add     x0, sp, #L
    bl      lantern_node_status_bytes
    mov     x1, #1
    mov     x4, #84
    cmp     x28, #FORK_FULU
    b.lo    95f
    mov     x1, #2
    mov     x4, #92
95: mov     x0, #REQRESP_STATUS
    ldr     x2, [x21, #NodePeer_handle]
    add     x3, sp, #L
    bl      lantern_node_open
    cbz     x0, 9f
    ldr     x9, [x19, #Node_time_ms]
    str     x9, [x19, #Node_status_ms]
    ldr     x9, [sp, #(L + 96)]
    add     x9, x9, #1
    STQ     x9, x19, Node_status_peer
9:  /* A Status refresh uses the range request's expired workspace. */
    ldr     x12, [x19, #Node_messages]      /* room for it */
    ldr     x13, [x19, #Node_streams]
    sub     x12, x12, x13
    ldr     x13, [x19, #Node_stream_bytes]
    udiv    x12, x12, x13
    ldr     x11, [x19, #(Node_streams + 8)]
    cmp     x11, x12
    b.hs    989f
    LDQ     x9, x19, Node_config + CONFIG_SLOT_DURATION_MS
    mov     x10, #NODE_STATUS_REFRESH_SLOTS
    umulh   x11, x9, x10
    cbnz    x11, 989f
    mul     x9, x9, x10
    ldr     x10, [x19, #Node_time_ms]
    subs    x10, x10, x9
    b.lo    989f
    str     x10, [sp, #L]
    PART    x21, x22, x19, Node_peers
    cbz     x22, 989f
    mov     x9, #NodePeer__mem
    stp     x22, x9, [sp, #(L + 8)]
    add     x0, x21, #NodePeer_flags
    add     x1, sp, #L
    add     x2, sp, #(L + 24)
    bl      lantern_node_status_refresh
    cbnz    x0, 989f
    ldr     x9, [sp, #(L + 24)]
    cmn     x9, #1
    b.eq    989f
    mov     x10, #NodePeer__mem
    madd    x21, x9, x10, x21
    add     x0, sp, #L
    bl      lantern_node_status_bytes
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 112)
    add     x1, x19, #Node_config
    NODE_FORK (L + (112 + NODE_CURRENT_SLOT_BYTES))
    mov     x9, x0
    mov     x1, #1
    mov     x4, #84
    cmp     x9, #FORK_FULU
    b.lo    984f
    mov     x1, #2
    mov     x4, #92
984:  mov     x0, #REQRESP_STATUS
    ldr     x2, [x21, #NodePeer_handle]
    add     x3, sp, #L
    bl      lantern_node_open
    cbz     x0, 989f
    ldr     x9, [x19, #Node_time_ms]
    str     x9, [x21, #NodePeer_status_ms]
989:
    bl      lantern_node_sidecar_retry
    bl      lantern_node_envelope_fetch
    bl      lantern_node_backfill_ask
    mov     x0, x26
    LEAVE (NODE_FORK_LOCALS + 112 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_sync

/*
 * The libp2p application notice x0 of the libp2p state x1. x21 the notice, x22 an entry, x25
 * method, x26 version, x27 the state. Locals: L a Status (96).
 */
LOCAL_FUNCTION lantern_node_notice
    ENTER (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
    mov     x21, x0
    mov     x27, x1
    ldr     x9, [x21, #LIBP2P_ACT_KIND]
    cmp     x9, #LIBP2P_ACTION_MESSAGE
    b.ne    60f
    mov     x0, x21
    mov     x1, x27
    bl      lantern_node_message
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
60: cmp     x9, #LIBP2P_ACTION_MESSAGE_STATUS
    b.ne    62f
    mov     x0, x21
    bl      lantern_node_message_status
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
62: cmp     x9, #LIBP2P_ACTION_STREAM_OPENED
    b.ne    63f
    ldr     x0, [x21, #LIBP2P_ACT_SO_TAG]   /* the node's request stream: the request, then the close of our side */
    NODE_LOOKUP lantern_node_find_opening, Node_streams, 0, (L + (96 + 16)), 621f
    b       620f
621:
    mov     x0, #LIBP2P_EVENT_STREAM_RESET  /* a tag of no stream of the node: the stream goes */
    ldr     x1, [x21, #LIBP2P_ACT_STREAM]
    bl      lantern_node_out_handle
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
620: mov    x22, x1
    ldr     x9, [x21, #LIBP2P_ACT_STREAM]
    str     x9, [x22, #NodeStream_handle]
    ldr     x10, [x21, #LIBP2P_ACT_SO_TAG]  /* the backfill's stream: its handle */
    ldr     x11, [x19, #Node_backfill_handle]
    cmp     x10, x11
    csel    x11, x9, x11, eq
    str     x11, [x19, #Node_backfill_handle]
    mov     x9, #NODE_STREAM_RESPONSE
    str     x9, [x22, #NodeStream_state]
    str     xzr, [x22, #NodeStream_next]
    ldr     x26, [x22, #(NodeStream_list + 16)]
    cbz     x26, 66f                        /* no request bytes: only the close */
    add     x25, x26, #(32 + 7)
    and     x25, x25, #~7
    add     x0, x25, #24
    bl      lantern_node_out
    cbz     x0, 68f
    mov     x10, #LIBP2P_EVENT_STREAM_WRITE
    stp     x25, x10, [x0]
    ldr     x10, [x22, #NodeStream_handle]
    stp     x10, x26, [x0, #16]
    add     x11, x0, x25
    mov     x12, #24
    mov     x13, #LIBP2P_EVENT_STREAM_CLOSE
    stp     x12, x13, [x11]
    str     x10, [x11, #16]
    add     x0, x0, #32
    add     x1, x22, #NodeStream_request
    mov     x2, x26
    bl      lantern_copy
    str     xzr, [x22, #(NodeStream_list + 16)]
69: LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
66: mov     x0, #24
    bl      lantern_node_out
    cbz     x0, 68f
    mov     x9, #24
    mov     x10, #LIBP2P_EVENT_STREAM_CLOSE
    stp     x9, x10, [x0]
    ldr     x10, [x22, #NodeStream_handle]
    str     x10, [x0, #16]
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
68: mov     x0, #LIBP2P_EVENT_STREAM_RESET  /* no room: a reset */
    ldr     x1, [x22, #NodeStream_handle]
    bl      lantern_node_out_handle
    mov     x0, x22
    bl      lantern_node_end_stream
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
63: cmp     x9, #LIBP2P_ACTION_STREAM_FAILED
    b.ne    61f
    ldr     x0, [x21, #LIBP2P_ACT_STREAM]   /* its tag */
    NODE_LOOKUP lantern_node_find_opening, Node_streams, 0, (L + (96 + 16)), 69b
    mov     x0, x1
    bl      lantern_node_end_stream
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
61: cmp     x9, #LIBP2P_ACTION_PEER_CONNECTED
    b.ne    64f
    ldr     x10, [x21, #LIBP2P_ACT_PC_TAG]  /* a dial of the node ends */
    tst     x10, #NODE_DIAL_TAG
    b.eq    65f
    ldr     x10, [x19, #Node_dialing]
    cbz     x10, 65f
    sub     x10, x10, #1
    str     x10, [x19, #Node_dialing]
65: mov     x0, x19
    add     x1, sp, #(L + 0)
    bl      lantern_node_peer_room
    ldr     x0, [sp, #(L + 0)]
    ldr     x1, [sp, #(L + 0 + 8)]
    ldr     x2, [sp, #(L + 0 + 16)]
    PART    x10, x11, x19, Node_peers
    cmp     x11, x0
    b.hs    651f
    ldr     x9, [x21, #LIBP2P_ACT_PC_DIRECTION]
    cmp     x9, #LIBP2P_INBOUND
    b.ne    652f
    cmp     x2, x1
    b.lo    652f
651: mov    x0, #LIBP2P_EVENT_DISCONNECT
    ldr     x1, [x21, #LIBP2P_ACT_PEER]
    bl      lantern_node_out_handle
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
652: mov    x13, #NodePeer__mem
1:  madd    x22, x11, x13, x10
    add     x11, x11, #1
    str     x11, [x19, #(Node_peers + 8)]
    mov     x0, x22
    mov     x1, #NodePeer__mem
    ZERO_ALIGNED x0, x1, (L + 96)
    ldr     x9, [x21, #LIBP2P_ACT_PEER]
    str     x9, [x22, #NodePeer_handle]
    ldr     x9, [x21, #LIBP2P_ACT_PC_DIRECTION]
    str     x9, [x22, #NodePeer_direction]
    add     x0, x22, #NodePeer_address      /* its connection's address and transport */
    add     x1, x21, #LIBP2P_ACT_PC_ADDR
    mov     x2, #32
    bl      lantern_copy
    ldr     x9, [x21, #LIBP2P_ACT_PC_TRANSPORT]
    str     x9, [x22, #NodePeer_transport]
    ldr     x2, [x21, #LIBP2P_ACT_PC_ID_LEN]
    cmp     x2, #48
    b.ls    2f
    mov     x2, #48
2:  str     x2, [x22, #NodePeer_id_len]
    add     x0, x22, #NodePeer_id
    add     x1, x21, #LIBP2P_ACT_PC_ID
    bl      lantern_copy
    ldr     x9, [x22, #NodePeer_direction]  /* we dialled: our Status first (v2 from fulu, v1 before) */
    cmp     x9, #LIBP2P_OUTBOUND
    b.ne    69b
    add     x0, sp, #L
    bl      lantern_node_status_bytes
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (96 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((96 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x1, #1
    mov     x4, #84
    cmp     x0, #FORK_FULU
    b.lo    3f
    mov     x1, #2
    mov     x4, #92
3:  mov     x0, #REQRESP_STATUS
    ldr     x2, [x22, #NodePeer_handle]
    add     x3, sp, #L
    bl      lantern_node_open
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
64: cmp     x9, #LIBP2P_ACTION_DIAL_FAILED
    b.ne    10f
    ldr     x10, [x21, #LIBP2P_ACT_TAG]     /* a dial of the node ends */
    tst     x10, #NODE_DIAL_TAG
    b.eq    69b
    ldr     x10, [x19, #Node_dialing]
    cbz     x10, 69b
    sub     x10, x10, #1
    str     x10, [x19, #Node_dialing]
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
10: cmp     x9, #LIBP2P_ACTION_PEER_DISCONNECTED
    b.ne    20f
    ldr     x0, [x21, #LIBP2P_ACT_PEER]
    NODE_LOOKUP lantern_node_find_peer, Node_peers, NodePeer__mem, (L + (96 + 16)), 19f
    mov     x0, x1
    mov     x21, x0
    ldr     x22, [x21, #NodePeer_handle]
901:  PART    x9, x10, x19, Node_streams      /* its streams */
    ldr     x11, [x19, #Node_stream_bytes]
902:  cbz     x10, 903f
    ldr     x12, [x9, #NodeStream_peer]
    cmp     x12, x22
    b.ne    921f
    mov     x0, x9
    bl      lantern_node_end_stream
    b       901b
921: add     x9, x9, x11
    sub     x10, x10, #1
    b       902b
903: mov     x0, x21
    ldr     x2, [x19, #Node_peers]
    add     x2, x19, x2
    sub     x0, x0, x2
    str     x0, [sp, #L]
    add     x0, sp, #L
    add     x1, x19, #(Node_peers + 8)
    bl      lantern_node_drop_peer
19: LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
20: cmp     x9, #LIBP2P_ACTION_STREAM_INBOUND
    b.ne    30f
    ldr     x0, [x21, #LIBP2P_ACT_SI_PROTOCOL]      /* a request stream: its entry, or a reset */
    str     x0, [sp, #(L + 16)]
    add     x0, sp, #(L + 16)
    add     x1, sp, #L
    bl      lantern_node_protocol
    ldp     x0, x1, [sp, #L]
    cbz     x0, 28f
    mov     x25, x0
    mov     x26, x1
    PART    x10, x11, x19, Node_streams
    ldr     x12, [x19, #Node_messages]
    ldr     x13, [x19, #Node_streams]
    sub     x12, x12, x13
    ldr     x13, [x19, #Node_stream_bytes]
    udiv    x12, x12, x13
    cmp     x11, x12
    b.hs    28f
    madd    x22, x11, x13, x10
    add     x11, x11, #1
    str     x11, [x19, #(Node_streams + 8)]
    ldr     x9, [x21, #LIBP2P_ACT_STREAM]
    ldr     x10, [x21, #LIBP2P_ACT_SI_PEER]
    stp     x9, x10, [x22, #NodeStream_handle]
    stp     x25, x26, [x22, #NodeStream_method]
    mov     x9, #NODE_STREAM_REQUEST
    str     x9, [x22, #NodeStream_state]
    str     xzr, [x22, #NodeStream_response]
    sub     x9, x13, #NodeStream_list
    mov     x10, #24
    stp     x9, x10, [x22, #NodeStream_list]
    str     xzr, [x22, #(NodeStream_list + 16)]
    mov     x0, x22
    bl      lantern_node_request
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
28: mov     x0, #LIBP2P_EVENT_STREAM_RESET
    ldr     x1, [x21, #LIBP2P_ACT_STREAM]
    bl      lantern_node_out_handle
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
30: cmp     x9, #LIBP2P_ACTION_STREAM_DATA
    b.ne    40f
    ldr     x0, [x21, #LIBP2P_ACT_STREAM]   /* request bytes: kept, then read */
    NODE_LOOKUP lantern_node_find_stream, Node_streams, 0, (L + (96 + 16)), 39f
    mov     x22, x1
    mov     x0, x1                          /* its list: of its NodeResponse, else its own */
    NODE_STREAM_LIST (L + (96 + 16))
    ldr     x9, [x0, #16]
    ldr     x10, [x21, #LIBP2P_ACT_SD_COUNT]
    ldp     x11, x12, [x0]
    sub     x11, x11, x12
    sub     x11, x11, x9
    cmp     x10, x11
    b.hi    38f
    add     x11, x9, x10
    str     x11, [x0, #16]
    add     x0, x0, x12
    add     x0, x0, x9
    add     x1, x21, #LIBP2P_ACT_SD_DATA
    mov     x2, x10
    bl      lantern_copy
    ldr     x9, [x22, #NodeStream_response] /* a request with a NodeResponse: the time of its bytes */
    cbz     x9, 36f
    sub     x9, x9, #1
    LDQ     x10, x19, Node_response_bytes
    LDQ     x11, x19, Node_responses
    madd    x9, x9, x10, x11
    ldr     x11, [x19, #Node_time_ms]
    cmp     x11, #1
    csinc   x11, x11, xzr, hs
    str     x11, [x19, x9]                  /* NodeResponse_used */
36: mov     x0, x22
    ldr     x9, [x22, #NodeStream_state]
    cmp     x9, #NODE_STREAM_RESPONSE
    b.ne    37f
    bl      lantern_node_response                   /* response bytes of the node's request */
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
37: bl      lantern_node_request
39: LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
38: mov     x0, #LIBP2P_EVENT_STREAM_RESET  /* more than the room: a reset */
    ldr     x1, [x22, #NodeStream_handle]
    bl      lantern_node_out_handle
    mov     x0, x22
    bl      lantern_node_end_stream
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
40: cmp     x9, #LIBP2P_ACTION_STREAM_EOF
    b.ne    50f
    ldr     x0, [x21, #LIBP2P_ACT_STREAM]
    NODE_LOOKUP lantern_node_find_stream, Node_streams, 0, (L + (96 + 16)), 49f
    ldr     x9, [x1, #NodeStream_state]
    cmp     x9, #NODE_STREAM_RESPONSE
    b.ne    41f
    mov     x9, #1                          /* the response is complete */
    str     x9, [x1, #NodeStream_next]
    mov     x0, x1
    bl      lantern_node_response
    LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
41: cmp     x9, #NODE_STREAM_EOF            /* while its request is read */
    b.hi    49f
    mov     x9, #NODE_STREAM_EOF
    str     x9, [x1, #NodeStream_state]
    mov     x0, x1
    bl      lantern_node_request
49: LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
50: cmp     x9, #LIBP2P_ACTION_STREAM_RESET
    b.ne    59f
    ldr     x0, [x21, #LIBP2P_ACT_STREAM]
    NODE_LOOKUP lantern_node_find_stream, Node_streams, 0, (L + (96 + 16)), 59f
    mov     x0, x1
    bl      lantern_node_end_stream
59: LEAVE (NODE_FORK_LOCALS + (96 + 16) + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_notice

/* One action of the notice fold. The three input words are kind, first
 * payload word and previous wakeup. Write dispatch and next wakeup. */
LOCAL_FUNCTION lantern_node_p2p_notices
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    ldr     x11, [x0, #16]
    cmp     x9, #LIBP2P_ACTION_WAKEUP
    csel    x10, x10, x11, eq
    mov     x11, #1
    cmp     x9, #LIBP2P_ACTION_PEER_CONNECTED
    csel    x11, x11, xzr, hs
    cmp     x9, #LIBP2P_ACTION_SEND_DATAGRAM
    csel    x11, x11, xzr, lo
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_p2p_notices

/* Each pinned libp2p action has a length, kind and at least one payload
 * word. Reuse the inactive slot and fork areas for the view, result and
 * action bounds. The step owns all calls that mutate the node. */
.macro NODE_P2P_NOTICES
    mov     x9, #-1
    str     x9, [sp, #(L + 80)]
    ldp     x9, x10, [x0, #8]
    add     x9, x0, x9
    add     x10, x9, x10
    str     x10, [sp, #(L + 256)]
981:
    ldr     x10, [sp, #(L + 256)]
    cmp     x9, x10
    b.hs    983f
    str     x9, [sp, #(L + 248)]
    ldp     x10, x11, [x9, #LIBP2P_ACT_KIND]
    stp     x10, x11, [sp, #(L + 208)]
    ldr     x10, [sp, #(L + 80)]
    str     x10, [sp, #(L + 224)]
    add     x0, sp, #(L + 208)
    add     x1, sp, #(L + 232)
    bl      lantern_node_p2p_notices
    cbnz    x0, 983f
    ldp     x9, x10, [sp, #(L + 232)]
    str     x10, [sp, #(L + 80)]
    cbz     x9, 982f
    ldr     x0, [sp, #(L + 248)]
    ldr     x1, [sp, #(L + 16)]
    bl      lantern_node_notice
982:
    ldr     x9, [sp, #(L + 248)]
    ldr     x10, [x9]
    add     x9, x9, x10
    b       981b
983:
.endm

/* (events, lengths, queue) -> status. The enclosing scan supplies both byte
 * counts. Check free space before copying any aligned inner event words. */
LOCAL_FUNCTION lantern_node_p2p_append
    UNWIND_END_PROLOGUE
    ldr     x13, [x2, #16]
    ldr     x9, [x2]
    sub     x9, x9, #24
    sub     x9, x9, x13
    ldr     x11, [x1, #8]
    cmp     x9, x11
    b.lo    8f
    ldr     x10, [x1]
    mov     x9, #0
1:  cmp     x9, x10
    b.eq    9f
    add     x14, x0, x9
    ldr     x15, [x14, #8]
    cmp     x15, #NODE_EV_P2P
    b.ne    3f
    ldr     x11, [x14, #16]
    add     x12, x14, #16
2:  ldr     x15, [x12]
    add     x16, x2, x13
    str     x15, [x16, #24]
    add     x12, x12, #8
    add     x13, x13, #8
    sub     x11, x11, #8
    cbnz    x11, 2b
3:  ldr     x15, [x14]
    add     x9, x9, x15
    b       1b
9:  str     x13, [x2, #16]
    mov     x0, #LANTERN_OK
    ret
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
END_FUNCTION lantern_node_p2p_append

/* Scan the complete node events, skipping the accepted P2P events.
 * Return the first remaining offset and sum of unaccepted inner event lengths. */
LOCAL_FUNCTION lantern_node_p2p_left
    UNWIND_END_PROLOGUE
    ldr     x10, [x1]
    ldr     x11, [x2]
    mov     x9, #0
    add     x12, x10, #0
    mov     x13, #0
1:  cmp     x9, x10
    b.eq    9f
    add     x14, x0, x9
    ldr     x15, [x14, #8]
    cmp     x15, #NODE_EV_P2P
    b.ne    3f
    cbz     x11, 2f
    sub     x11, x11, #1
    b       3f
2:  cmp     x12, x10
    b.ne    21f
    add     x12, x9, #0
21: ldr     x15, [x14, #16]
    add     x13, x13, x15
3:  ldr     x15, [x14]
    add     x9, x9, x15
    b       1b
9:  str     x12, [x3]
    str     x13, [x3, #8]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_node_p2p_left

/* Count the whole events in a valid queue prefix, store the count and return OK. */
LOCAL_FUNCTION lantern_node_out_count
    UNWIND_END_PROLOGUE
    mov     x9, #0
    mov     x10, #0
1:  ldr     x11, [x1]
    cmp     x10, x11
    b.eq    2f
    ldr     x11, [x0]
    add     x0, x0, x11
    add     x10, x10, x11
    add     x9, x9, #1
    b       1b
2:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_out_count

/*
 * libp2p_step of the state x0 with the tick x1, the event list x2 and the scratch x3, its
 * actions in a P2P_LIST action that takes the action room left less x4 bytes, its StepResult at
 * x5: x0 = 0 and x1 = the actions' ByteList; 1 when the room is short; or libp2p's status, with
 * no action added. x21 state, x22 tick, x25 list, x26 scratch, x27 result, x28 the action.
 */
LOCAL_FUNCTION lantern_node_p2p_round
    ENTER 0
    mov     x21, x0
    mov     x22, x1
    mov     x25, x2
    mov     x26, x3
    mov     x27, x5
    ldp     x9, x10, [x24, #8]
    ldr     x11, [x24]
    sub     x11, x11, x9
    sub     x11, x11, x10
    subs    x11, x11, x4
    b.lo    8f
    MOVQ    x12, LIBP2P_ACTIONS_MIN + 24 + 16
    cmp     x11, x12
    b.lo    8f
    lsr     x13, x11, #1                    /* half of it, when that is enough: the rest for the notices */
    cmp     x13, x12
    csel    x11, x13, x11, hs
    and     x11, x11, #~7
    add     x28, x24, x9
    add     x28, x28, x10
    mov     x12, #NODE_ACT_P2P_LIST
    stp     x11, x12, [x28]
    sub     x12, x11, #16
    mov     x13, #24
    stp     x12, x13, [x28, #16]
    str     xzr, [x28, #32]
    mov     x0, x21
    mov     x1, x22
    mov     x2, x25
    mov     x3, x26
    add     x4, x28, #16
    mov     x5, x27
    CALL_GLOBAL libp2p_step
    cbnz    x0, 9f
    ldr     x9, [x28, #32]                  /* the action holds the actions written */
    add     x10, x9, #24
    str     x10, [x28, #16]
    add     x10, x10, #16
    str     x10, [x28]
    ldr     x11, [x24, #16]
    add     x11, x11, x10
    str     x11, [x24, #16]
    add     x1, x28, #16
    mov     x0, #0
    LEAVE 0
8:  mov     x0, #1
9:  LEAVE 0
END_FUNCTION lantern_node_p2p_round

/*
 * (out, count): the protocol IDs of the req/resp protocols the node answers, as libp2p
 * ProtocolEntry values in the ByteList out, by method then version; count = how many.
 * x19 out, x20 count, x21 the protocols, x22 an index, x23 an entry. Locals: L a ReqRespProtocol,
 * L+16 a ByteList of an ID.
 */
FUNCTION lantern_node_protocols
    ENTER (176 + 16)
    mov     x19, x0
    mov     x20, x1
    mov     x21, #0
1:  mov     x0, x21
    str     x0, [sp, #(L + 16)]
    add     x0, sp, #(L + 16)
    add     x1, sp, #L
    bl      lantern_node_protocol
    ldp     x0, x1, [sp, #L]
    cbz     x0, 2f
    add     x21, x21, #1
    b       1b
2:  mov     x9, #LIBP2P_PROTO_SIZE
    mul     x9, x21, x9
    add     x10, x9, #24
    ldr     x11, [x19]
    cmp     x11, x10
    b.lo    8f
    mov     x10, #24
    stp     x10, x9, [x19, #8]
    str     x21, [x20]
    mov     x22, #0
    add     x23, x19, #24
3:  cmp     x22, x21
    b.hs    7f
    mov     x0, x22
    str     x0, [sp, #(L + 16)]
    add     x0, sp, #(L + 16)
    add     x1, sp, #L
    bl      lantern_node_protocol
    mov     x0, x23
    mov     x1, #LIBP2P_PROTO_SIZE
    ZERO_SPAN x0, x1, (L + 176)
    mov     x9, #(24 + 128)
    mov     x10, #24
    stp     x9, x10, [sp, #(L + 16)]
    str     xzr, [sp, #(L + 32)]
    add     x0, sp, #L
    add     x1, sp, #(L + 16)
    bl      lantern_reqresp_protocol_id
    ldr     x2, [sp, #(L + 32)]
    str     x2, [x23]
    add     x0, x23, #8
    add     x1, sp, #(L + 40)
    bl      lantern_copy
    add     x23, x23, #LIBP2P_PROTO_SIZE
    add     x22, x22, #1
    b       3b
7:  mov     x0, #LANTERN_OK
    LEAVE (176 + 16)
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (176 + 16)
END_FUNCTION lantern_node_protocols

/*
 * The root entry at x28 of the BLOCK event x0: its first u64 is 0, the root, the bid's
 * NODE_BID_BYTES and the count of its blob_kzg_commitments (each zero before gloas) follow; or the
 * first u64 is not 0 when the bytes are no SignedBeaconBlock. x0 = the status. Locals: L the
 * blob count, L+8 the fork.
 */
LOCAL_FUNCTION lantern_node_block_entry
    ENTER (NODE_FORK_LOCALS + 16)
    add     x21, x0, #NodeEvent_bytes
    mov     x9, #1
    str     x9, [x28]
    ldr     x9, [x21, #16]
    cmp     x9, #(100 + 84)
    b.lo    9f
    ldr     x9, [x21, #8]
    add     x9, x21, x9
    ldr     x0, [x9, #100]                  /* the slot of the message */
    add     x1, x19, #Node_config
    NODE_FORK (L + 16)
    mov     x15, x0
    str     x15, [sp, #(L + 8)]
    mov     x0, x21
    mov     x1, x23
    add     x2, x28, #8
    mov     x3, x28
    add     x4, sp, #L                      /* its blob count: kept in gloas, its bid's */
    add     x5, x28, #40
    FORK_CALL node_block_root
    ldr     x9, [sp, #L]
    ldr     x10, [sp, #(L + 8)]
    cmp     x10, #FORK_GLOAS
    csel    x9, x9, xzr, hs
    str     x9, [x28, #112]
    LEAVE (NODE_FORK_LOCALS + 16)
9:  mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + 16)
END_FUNCTION lantern_node_block_entry

/*
 * (node, store, p2p, tick, events, scratch, actions, result): x19 node, x20 store, x21 the
 * events, x22 their end, x23 scratch, x24 actions, x25 result, x26 the event count, x27 the
 * BLOCK and GOSSIP WORK_DONE events, x28 the event bytes, then the root entries of the BLOCK events.
 * Locals: L the WORK_DONE events, L+8 the scratch size, L+16 p2p, L+24 tick, L+32 the end of
 * the events handled, L+40 the queue's free bytes the P2P events take, saved, L+48 the libp2p scratch, L+56 the bytes of
 * the P2P events, L+64 the P2P events, L+72 the action room kept for the node, L+80 wakeup,
 * L+88 libp2p's StepResult, L+96 libp2p's actions, L+104 the libp2p steps, L+112 a stream waits,
 * L+120 the GOSSIP WORK_DONE events, L+128 the bytes of the ENGINE events, L+136 1 with an ENR event,
 * L+144 the POW_BLOCK events, L+192 the publishes of the pool POSTs, L+200 the records of local messages.
 */
FUNCTION lantern_node_step
    ENTER (NODE_FORK_LOCALS + 256)
    mov     x19, x0
    mov     x20, x1
    stp     x2, x3, [sp, #(L + 16)]
    ldp     x9, x10, [x4, #8]
    add     x21, x4, x9
    add     x22, x21, x10
    mov     x23, x5
    mov     x24, x6
    mov     x25, x7
    mov     x26, #0                         /* first: check every event, and count */
    mov     x27, #0
    mov     x28, #0
    str     xzr, [sp, #L]
    str     xzr, [sp, #(L + 120)]
    str     xzr, [sp, #(L + 128)]
    str     xzr, [sp, #(L + 136)]
    str     xzr, [sp, #(L + 144)]
    stp     xzr, xzr, [sp, #(L + 56)]
    stp     xzr, xzr, [sp, #(L + 176)]       /* API: the largest scratch, and the API events */
    stp     xzr, xzr, [sp, #(L + 192)]       /* the publishes of the pool POSTs, the local messages */
    mov     x11, x21
1:  cmp     x11, x22
    b.hs    5f
    sub     x9, x22, x11
    cmp     x9, #16
    b.lo    7f
    ldp     x12, x13, [x11]                 /* size, kind */
    cmp     x12, #16
    b.lo    7f
    tst     x12, #7
    b.ne    7f
    cmp     x12, x9
    b.hi    7f
    sub     x14, x13, #1
    cmp     x14, #NODE_EV_LAST
    b.hs    7f
    cmp     x13, #NODE_EV_BUILDER           /* BUILDER: a call, + 256 for a failure, else its bytes; with NODE_FLAG_BUILDER */
    b.ne    161f
    ldr     x14, [x19, #Node_flags]
    tbz     x14, #11, 7f
    cmp     x12, #24
    b.lo    7f
    ldr     x14, [x11, #16]
    and     x15, x14, #255
    cmp     x15, #NODE_BUILDER_CALLS
    b.hs    7f
    lsr     x15, x14, #8
    cmp     x15, #1
    b.hi    7f
    b.eq    4f
    cmp     x12, #(24 + 24)
    b.lo    7f
    ldp     x14, x15, [x11, #(24 + 8)]
    cmp     x14, #24
    b.ne    7f
    sub     x14, x12, #(24 + 24)
    cmp     x15, x14
    b.hi    7f
    b       4f
161: cmp    x13, #NODE_EV_DB_ARCHIVE        /* DB_ARCHIVE: a state record the shell wrote; with NODE_FLAG_DB */
    b.ne    162f
    ldr     x14, [x19, #Node_flags]
    tbz     x14, #7, 7f
    cmp     x12, #NODE_EV_DB_ARCHIVE_SIZE
    b.lo    7f
    b       4f
162: cmp    x13, #NODE_EV_ENVELOPE          /* ENVELOPE, PAYLOAD_ATTESTATION: the ByteList at 24 */
    b.hs    3f
    cmp     x13, #NODE_EV_API_SENT          /* API_SENT, API_CLOSED: the connection at 16 */
    b.lo    11f
    cmp     x12, #24
    b.lo    7f
    b       4f
11: cmp     x13, #NODE_EV_TICK
    b.ne    2f
    cmp     x12, #24
    b.lo    7f
    b       4f
2:  cmp     x13, #NODE_EV_WORK_DONE
    b.ne    21f
    cmp     x12, #NODE_EV_WORK_DONE_SIZE
    b.lo    7f
    ldr     x14, [x11, #NodeAction_work_kind]   /* SERVE, and NEW_PAYLOAD or FORKCHOICE of LANTERN_VALID: a ByteList of the chunk inside */
    cmp     x14, #NODE_WORK_GOSSIP          /* GOSSIP: a block or a blob it may add */
    cinc    x27, x27, eq
    b.ne    23f
    ldr     x15, [sp, #(L + 120)]
    add     x15, x15, #1
    str     x15, [sp, #(L + 120)]
    ldr     x15, [x11, #NodeAction_target]  /* a local message (node.md, Local messages): an API answer's actions; of LANTERN_VALID, its bytes inside, and subscribed their publish */
    tbz     x15, #63, 22f
    add     x28, x28, #2048
    ldr     x15, [x11, #NodeEvent_result]
    cbnz    x15, 22f
    ldr     x9, [x19, #Node_flags]
    tbz     x9, #2, 24f
    mov     x9, #512
    add     x9, x9, x12, lsl #1
    ldr     x10, [sp, #(L + 192)]
    add     x10, x10, x9
    str     x10, [sp, #(L + 192)]
    MOVQ    x9, SNAPPY_SCRATCH_COMPRESS + 192
    add     x9, x9, x12
    ldr     x10, [sp, #(L + 176)]
    cmp     x9, x10
    csel    x10, x9, x10, hi
    str     x10, [sp, #(L + 176)]
    b       24f
23: cmp     x14, #NODE_WORK_IMPORT_BLOCK    /* a valid IMPORT_BLOCK: a work for each vote */
    b.ne    231f
    ldr     x15, [x11, #NodeEvent_result]
    cbnz    x15, 22f
    ldr     x15, [x11, #NodeEvent_index]
    mov     x16, #128
    cmp     x15, x16
    csel    x15, x16, x15, hi
    ldr     x16, [x11, #NodeEvent_root]
    cmp     x16, #2
    mov     x17, #2
    csel    x16, x17, x16, hi
    add     x15, x15, x16
    add     x15, x15, #1                    /* and its light client work */
    mov     x16, #NODE_ACT_WORK_SIZE
    madd    x28, x15, x16, x28
    b       22f
231: sub    x15, x14, #NODE_WORK_PUBLISH_DECODE /* the works of a publish: an API answer; of LANTERN_VALID, bytes inside */
    cmp     x15, #(NODE_WORK_PUBLISH_SIDECAR - NODE_WORK_PUBLISH_DECODE)
    b.hi    2312f
    ldr     x15, [sp, #(L + 184)]
    add     x15, x15, #1
    str     x15, [sp, #(L + 184)]
    cmp     x14, #NODE_WORK_PUBLISH_CHECK   /* a block, or a blob, it may add */
    cinc    x27, x27, eq
    cmp     x14, #NODE_WORK_PUBLISH_SIDECAR
    b.ne    2313f
    ldr     x15, [sp, #(L + 120)]
    add     x15, x15, #1
    str     x15, [sp, #(L + 120)]
2313: ldr   x15, [x11, #NodeEvent_result]
    cbnz    x15, 22f
    cmp     x14, #NODE_WORK_PUBLISH_SIDECARS
    b.eq    22f
    cmp     x12, #(NodeEvent_chunk + 24)    /* its ByteList at NodeEvent_chunk */
    b.lo    7f
    add     x15, x11, #NodeEvent_chunk
    ldp     x15, x16, [x15, #8]
    cmp     x15, #24
    b.ne    7f
    sub     x15, x12, #(NodeEvent_chunk + 24)
    cmp     x16, x15
    b.hi    7f
    add     x28, x28, x12                   /* its bytes of actions */
    ldr     x9, [x19, #Node_flags]          /* subscribed: p2p_out for its publish, and scratch for it */
    tbz     x9, #2, 22f
    mov     x9, #512
    add     x9, x9, x12, lsl #1
    ldr     x10, [sp, #(L + 192)]
    add     x10, x10, x9
    str     x10, [sp, #(L + 192)]
    MOVQ    x9, SNAPPY_SCRATCH_COMPRESS + 192
    add     x9, x9, x12
    ldr     x10, [sp, #(L + 176)]
    cmp     x9, x10
    csel    x10, x9, x10, hi
    str     x10, [sp, #(L + 176)]
    b       22f
2312: cmp   x14, #NODE_WORK_SERVE
    b.eq    24f
    cmp     x14, #NODE_WORK_API_SUBMIT      /* API_SUBMIT: an API answer; of LANTERN_VALID, its records inside */
    b.ne    2310f
    ldr     x15, [sp, #(L + 184)]
    add     x15, x15, #1
    str     x15, [sp, #(L + 184)]
    ldr     x15, [x11, #NodeEvent_result]
    cbnz    x15, 22f
    stp     x11, x12, [sp, #(L + 160)]
    mov     x0, x11
    mov     x1, x12
    bl      lantern_node_submit_check
    ldp     x11, x12, [sp, #(L + 160)]
    cbnz    x0, 7f
    ldr     x15, [x11, #NodeAction_arg]     /* a bid's or preferences': a message entry and a GOSSIP work's actions for each record (node.md, Local messages) */
    and     x15, x15, #255
    mov     x9, #API_OP_SUBMIT_PROPOSER_PREFERENCES
    cmp     x15, #API_OP_PUBLISH_EXECUTION_PAYLOAD_BID
    ccmp    x15, x9, #4, ne
    b.ne    2314f
    ldr     x9, [x11, #NodeEvent_index]
    ldr     x10, [sp, #(L + 200)]
    add     x10, x10, x9
    str     x10, [sp, #(L + 200)]
    mov     x10, #(NODE_ACT_WORK_SIZE + 64)
    madd    x28, x9, x10, x28
    add     x28, x28, #4096
2314: add   x28, x28, x12                   /* twice its bytes of actions */
    ldr     x9, [x19, #Node_flags]          /* subscribed: p2p_out for its publishes, and scratch for one */
    tbz     x9, #2, 22f
    ldr     x9, [x11, #NodeEvent_index]
    mov     x10, #512
    mul     x9, x9, x10
    add     x9, x9, x12, lsl #1
    ldr     x10, [sp, #(L + 192)]
    add     x10, x10, x9
    str     x10, [sp, #(L + 192)]
    MOVQ    x9, SNAPPY_SCRATCH_COMPRESS + 192
    add     x9, x9, x12
    ldr     x10, [sp, #(L + 176)]
    cmp     x9, x10
    csel    x10, x9, x10, hi
    str     x10, [sp, #(L + 176)]
    b       22f
2310:
    cmp     x14, #NODE_WORK_API_LOOKUP      /* API_LOOKUP: an API answer's scratch and actions */
    b.ne    234f
    ldp     x9, x10, [sp, #(L + 176)]
    MOVQ    x15, NODE_API_SCRATCH
    cmp     x15, x9
    csel    x9, x15, x9, hi
    add     x10, x10, #1
    stp     x9, x10, [sp, #(L + 176)]
    b       22f
234: cmp    x14, #NODE_WORK_API_CHUNK       /* API_CHUNK of LANTERN_VALID: its ByteList at NodeEvent_api_bytes */
    b.ne    232f
    ldr     x15, [x11, #NodeEvent_result]
    cbnz    x15, 22f
    cmp     x12, #(NodeEvent_api_bytes + 24)
    b.lo    7f
    add     x14, x11, #NodeEvent_api_bytes
    ldp     x14, x15, [x14, #8]
    cmp     x14, #24
    b.ne    7f
    sub     x14, x12, #(NodeEvent_api_bytes + 24)
    cmp     x15, x14
    b.hi    7f
    b       22f
232: cmp    x14, #NODE_WORK_API_ENCODE
    b.eq    233f
    cmp     x14, #NODE_WORK_NEW_PAYLOAD
    ccmp    x14, #NODE_WORK_FORKCHOICE, #4, ne
    b.ne    22f
233:
    ldr     x15, [x11, #NodeEvent_result]
    cbnz    x15, 22f
24:
    cmp     x12, #(NodeEvent_chunk + 24)
    b.lo    7f
    ldp     x14, x15, [x11, #(NodeEvent_chunk + 8)]
    cmp     x14, #24
    b.ne    7f
    sub     x14, x12, #(NodeEvent_chunk + 24)
    cmp     x15, x14
    b.hi    7f
22: ldr     x14, [sp, #L]
    add     x14, x14, #1
    str     x14, [sp, #L]
    b       4f
21: cmp     x13, #NODE_EV_ENGINE            /* ENGINE: arg 0 with bytes, or 1; with NODE_FLAG_ENGINE */
    b.ne    211f
    ldr     x14, [x19, #Node_flags]
    tbz     x14, #4, 7f
    cmp     x12, #24
    b.lo    7f
    ldr     x14, [x11, #16]
    cmp     x14, #1
    b.hi    7f
    b.eq    4f
    cmp     x12, #(24 + 24)
    b.lo    7f
    ldp     x14, x15, [x11, #(24 + 8)]
    cmp     x14, #24
    b.ne    7f
    sub     x14, x12, #(24 + 24)
    cmp     x15, x14
    b.hi    7f
    ldr     x14, [sp, #(L + 128)]
    add     x14, x14, x15
    str     x14, [sp, #(L + 128)]
    b       4f
211: cmp    x13, #NODE_EV_P2P               /* a libp2p event inside, for a node with a libp2p state */
    b.ne    3f
    ldr     x14, [sp, #(L + 16)]
    cbz     x14, 7f
    cmp     x12, #(16 + 16)
    b.lo    7f
    ldr     x14, [x11, #16]
    cmp     x14, #16
    b.lo    7f
    tst     x14, #7
    b.ne    7f
    sub     x15, x12, #16
    cmp     x14, x15
    b.hi    7f
    ldp     x15, x16, [sp, #(L + 56)]
    add     x15, x15, x14
    add     x16, x16, #1
    stp     x15, x16, [sp, #(L + 56)]
    b       4f
3:  cmp     x13, #NODE_EV_PAYLOAD_STATUS    /* the ByteList at 24: its bytes inside the event */
    b.eq    7f
    cmp     x12, #(24 + 24)
    b.lo    7f
    ldp     x14, x15, [x11, #(24 + 8)]
    cmp     x14, #24
    b.ne    7f
    sub     x14, x12, #(24 + 24)
    cmp     x15, x14
    b.hi    7f
    cmp     x13, #NODE_EV_ENR               /* ENR: with p2p */
    b.ne    31f
    ldr     x14, [sp, #(L + 16)]
    cbz     x14, 7f
    mov     x14, #1
    str     x14, [sp, #(L + 136)]
31: cmp     x13, #NODE_EV_API               /* API, API_IDENTITY: their bytes keep their rules */
    b.lo    32f
    cmp     x13, #NODE_EV_API_IDENTITY
    b.hi    4f
    stp     x11, x12, [sp, #(L + 160)]
    mov     x0, x11
    bl      lantern_node_api_check
    ldp     x11, x12, [sp, #(L + 160)]
    cbnz    x0, 7f
    ldr     x13, [x11, #8]
    ldp     x9, x10, [sp, #(L + 176)]
    cmp     x1, x9
    csel    x9, x1, x9, hi
    cmp     x13, #NODE_EV_API
    cinc    x10, x10, eq
    stp     x9, x10, [sp, #(L + 176)]
    b.ne    4f
    add     x14, x11, #(NodeEvent_bytes + 24)   /* API: 16 bytes of actions for each byte of the body, its ids */
    ldr     x15, [x14, #HttpRequest_status]
    cbnz    x15, 4f
    ldr     x15, [x14, #(HttpRequest_body + 8)]
    add     x28, x28, x15, lsl #4
    b       4f
32: cmp     x13, #NODE_EV_BLOCK
    cinc    x27, x27, eq
    cmp     x13, #NODE_EV_POW_BLOCK         /* POW_BLOCK: counted at L+144 */
    b.ne    4f
    ldr     x14, [sp, #(L + 144)]
    add     x14, x14, #1
    str     x14, [sp, #(L + 144)]
4:  add     x26, x26, #1
    add     x28, x28, x12
    add     x11, x11, x12
    b       1b
5:  add     x0, x19, #Node_columns
    add     x1, sp, #(L + 152)
    bl      lantern_node_column_count               /* the columns sampled, for the blobs part */
    bl      lantern_node_api_publish_count          /* an answer for each publishBlockV2 that waits */
    ldr     x9, [sp, #(L + 184)]
    add     x9, x9, x0
    str     x9, [sp, #(L + 184)]
    bl      lantern_node_api_event_count            /* with event streams: NODE_API_SCRATCH of scratch, 1024 per event for each */
    cbz     x0, 58f
    ldr     x9, [sp, #(L + 176)]
    mov     x10, #NODE_API_SCRATCH
    cmp     x9, x10
    csel    x9, x10, x9, lo
    str     x9, [sp, #(L + 176)]
58: mov     x12, #1024
    mul     x0, x0, x12
    add     x0, x0, #512
    mov     x12, x0                         /* room: actions, node parts, scratch */
    madd    x12, x26, x12, x28
    add     x12, x12, #(2 * NODE_ACT_WORK_SIZE)
    LDQ     x13, x19, Node_pool + 8         /* a POOL_CHECK for each pool entry */
    mov     x14, #NODE_ACT_WORK_SIZE
    madd    x12, x13, x14, x12
    ldr     x13, [sp, #(L + 184)]           /* 2048 for each API answer */
    mov     x14, #2048
    madd    x12, x13, x14, x12
    ldr     x13, [x19, #(Node_blocks + 8)]  /* the prune's and the rebuilds' actions: 384 for each block, 160 for each blob, 32 for each checkpoint */
    mov     x14, #384
    madd    x12, x13, x14, x12
    ldr     x13, [x19, #(Node_blobs + 8)]
    mov     x14, #160
    madd    x12, x13, x14, x12
    ldr     x13, [x19, #(Node_checkpoints + 8)]
    add     x12, x12, x13, lsl #5
    add     x12, x12, #2048                 /* and 2048 free: the crossing of a fork boundary takes 208 */
    ldr     x9, [x19, #Node_engine_method]  /* a getPayload in flight: its result's bytes, as engine_in holds them, and 1072 */
    cmp     x9, #ENGINE_METHOD_GET_PAYLOAD
    b.ne    581f
    ldr     x9, [x19, #Node_engine_in]
    add     x9, x19, x9
    ldr     x9, [x9, #16]
    add     x12, x12, x9
    add     x12, x12, #1072
581: LDQ    x9, x19, Node_eth1_state    /* the eth1 follower: its snapshot and its call */
    cmp     x9, #1
    b.ne    582f
    str     x12, [sp, #(L + 72)]
    ADDQ    x0, x19, Node_eth1_state
    add     x1, sp, #(L + 208)
    bl      lantern_node_eth1_snapshot_size
    ldr     x0, [sp, #(L + 208)]
    ldr     x12, [sp, #(L + 72)]
    add     x12, x12, x0
    add     x12, x12, #2048
582: str    x12, [sp, #(L + 72)]
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 51f
    MOVQ    x9, LIBP2P_ACTIONS_MIN + 24 + 16
    add     x12, x12, x9
51: ldp     x9, x10, [x24, #8]
    ldr     x11, [x24]
    subs    x11, x11, x9
    b.lo    81f
    subs    x11, x11, x10
    b.lo    81f
    cmp     x11, x12
    b.lo    81f
    ldr     x9, [x19, #Node_checkpoints]    /* blocks: one entry for each BLOCK event */
    ldr     x10, [x19, #Node_blocks]
    sub     x9, x9, x10
    mov     x10, #NodeBlock__mem
    udiv    x9, x9, x10
    ldr     x10, [x19, #(Node_blocks + 8)]
    sub     x9, x9, x10
    ldr     x11, [sp, #(L + 16)]            /* with p2p, NODE_SYNC_BATCH more for the responses */
    cmp     x11, #0
    mov     x12, #NODE_SYNC_BATCH
    csel    x12, x12, xzr, ne
    add     x10, x27, x12
    cmp     x9, x10
    b.lo    85f
    ldr     x9, [x19, #Node_api]            /* blobs: one for each GOSSIP WORK_DONE event, and with p2p a batch's sidecars */
    ldr     x10, [x19, #Node_blobs]
    sub     x9, x9, x10
    mov     x10, #NodeBlob__mem
    udiv    x9, x9, x10
    ldr     x10, [x19, #(Node_blobs + 8)]
    sub     x9, x9, x10
    ldr     x10, [sp, #(L + 120)]
    ldr     x11, [sp, #(L + 16)]
    cbz     x11, 54f
    LDQ     x11, x19, Node_config + CONFIG_MAX_BLOBS_PER_BLOCK
    LDQ     x12, x19, Node_config + CONFIG_MAX_BLOBS_PER_BLOCK_ELECTRA
    cmp     x11, x12
    csel    x11, x12, x11, lo
    ldr     x12, [sp, #(L + 152)]
    cmp     x11, x12
    csel    x11, x12, x11, lo
    lsr     x12, x11, #32
    cbnz    x12, 86f
    mov     x12, #NODE_SYNC_BATCH
    madd    x10, x11, x12, x10
54: cmp     x9, x10
    b.lo    86f
    ldr     x9, [x19, #Node_blobs]          /* messages: one for each record of a bid or preferences */
    ldr     x10, [x19, #Node_messages]
    sub     x9, x9, x10
    mov     x10, #NodeMessage__mem
    udiv    x9, x9, x10
    ldr     x10, [x19, #(Node_messages + 8)]
    sub     x9, x9, x10
    ldr     x10, [sp, #(L + 200)]
    cmp     x9, x10
    b.lo    8601f
    ldr     x9, [x19, #Node_engine_in]      /* engine_in: the bytes of the ENGINE events */
    add     x9, x19, x9
    ldr     x10, [x9]
    ldr     x11, [x9, #16]
    sub     x10, x10, #24
    sub     x10, x10, x11
    ldr     x11, [sp, #(L + 128)]
    cmp     x10, x11
    b.lo    87f
    ldr     x9, [x19, #Node_pow_blocks]     /* checkpoints: two for each WORK_DONE event, and two */
    ldr     x10, [x19, #Node_checkpoints]
    sub     x9, x9, x10
    mov     x10, #NodeCheckpoint__mem
    udiv    x9, x9, x10
    ldr     x10, [x19, #(Node_checkpoints + 8)]
    sub     x9, x9, x10
    ldr     x10, [sp, #L]
    lsl     x10, x10, #1
    add     x10, x10, #2
    cmp     x9, x10
    b.lo    88f
    ldr     x9, [x19, #Node_flags]          /* with NODE_FLAG_DB at a new finalized epoch: the Db's room for the archive */
    tst     x9, #NODE_FLAG_DB
    b.eq    56f
    ldr     x11, [x19, #Node_db]
    add     x11, x19, x11
    ldr     x9, [x20, #Store_finalized_checkpoint]
    ldr     x10, [x19, #Node_pruned_epoch]
    cmp     x9, x10
    b.ls    561f
    mov     x10, #SLOTS_PER_EPOCH           /* the slots to the finalized checkpoint's */
    mul     x9, x9, x10
    add     x9, x9, #1
    ldr     x10, [x11, #Db_first_slot]
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    ldr     x10, [x11, #(Db_slots + 8)]
    cmp     x10, x9
    b.lo    93f
561: ldr    x9, [x11, #Db_blocks]           /* the roots, at each step for the backfill: twice the blocks */
    ldr     x10, [x19, #(Node_blocks + 8)]
    add     x9, x9, x10
    lsl     x9, x9, #1
    ldr     x10, [x11, #(Db_roots + 8)]
    cmp     x10, x9
    b.lo    94f
    ldr     x9, [x19, #Node_backfill_start]  /* a backfill request open or unweighed: the slots below backfill_slot */
    cmn     x9, #1
    b.eq    56f
    ldr     x9, [x19, #Node_backfill_slot]
    ldr     x10, [x11, #Db_first_slot]
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    ldr     x10, [x11, #(Db_slots + 8)]
    cmp     x10, x9
    b.lo    93f
56:
    ldr     x9, [sp, #(L + 184)]            /* api: an entry free for each API event */
    cbz     x9, 57f
    bl      lantern_node_api_free
    ldr     x9, [sp, #(L + 184)]
    cmp     x0, x9
    b.lo    95f
57: LDQ     x9, x19, Node_eth1_state        /* eth1_deposits: NODE_ETH1_ROOM entries free while the follower runs */
    cmp     x9, #1
    b.ne    571f
    ldr     x9, [x19, #Node_eth1_leaves]
    ldr     x10, [x19, #Node_eth1_deposits]
    sub     x9, x9, x10
    mov     x10, #Eth1Deposit__mem
    udiv    x9, x9, x10
    ldr     x10, [x19, #(Node_eth1_deposits + 8)]
    sub     x9, x9, x10
    cmp     x9, #NODE_ETH1_ROOM
    b.lo    9601f
571:
    ldr     x9, [x19, #Node_peers]          /* pow blocks: one for each POW_BLOCK event */
    ldr     x10, [x19, #Node_pow_blocks]
    sub     x9, x9, x10
    mov     x10, #POW_BLOCK_BYTES
    udiv    x9, x9, x10
    ldr     x10, [x19, #(Node_pow_blocks + 8)]
    sub     x9, x9, x10
    ldr     x10, [sp, #(L + 144)]
    cmp     x9, x10
    b.lo    89f
    mov     x9, #NODE_ROOT_ENTRY            /* scratch: the root entries, and with p2p the queue's bytes the P2P events take and libp2p's scratch, at its end */
    mul     x12, x27, x9
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 52f
    P2P_OUT x13                             /* the queue has room for the P2P events */
    ldr     x9, [x13]
    ldr     x10, [x13, #16]
    sub     x9, x9, #24
    sub     x9, x9, x10
    ldr     x10, [sp, #(L + 56)]
    ldr     x14, [sp, #(L + 192)]           /* and for the publishes of the pool POSTs */
    add     x14, x14, x10
    cmp     x9, x14
    b.lo    90f
    add     x12, x12, x10
    MOVQ    x9, LIBP2P_SCRATCH_SIZE
    add     x12, x12, x9
52: ldr     x9, [x20, #Store_validators]    /* and what get_head needs */
    ldr     x10, [x20, #Store_blocks]
    sub     x9, x9, x10
    lsl     x9, x9, #4
    mov     x10, #BlockNode__mem
    udiv    x9, x9, x10
    MOVQ    x10, LANTERN_SCRATCH_FIXED + 64
    add     x9, x9, x10
    add     x9, x9, x12
    ldr     x10, [x19, #(Node_blocks + 8)]  /* and the prune's chain of blocks */
    add     x9, x9, x10, lsl #3
    ldr     x10, [sp, #(L + 136)]           /* with an ENR event, the record's decoding */
    cbz     x10, 55f
    MOVQ    x10, DISCV5_ENR_SIZE + DISCV5_ENR_SCRATCH
    add     x9, x9, x10
55:
    ldr     x10, [sp, #(L + 176)]           /* and the largest API answer's */
    add     x9, x9, x10
    ldr     x10, [x23]
    cmp     x10, x9
    b.lo    83f
    str     x10, [sp, #(L + 8)]
    sub     x10, x10, x12
    str     x10, [x23]
    add     x28, x23, x10
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 53f
    mov     x9, #NODE_ROOT_ENTRY
    madd    x9, x27, x9, x28                /* the saved queue bytes, then libp2p's scratch */
    str     x9, [sp, #(L + 40)]
    ldr     x10, [sp, #(L + 56)]
    add     x9, x9, x10
    str     x9, [sp, #(L + 48)]
    MOVQ    x10, LIBP2P_SCRATCH_SIZE
    str     x10, [x9]
53: mov     x9, #NODE_SHORT_SCRATCH         /* the root of each BLOCK event, before any change; its room: scratch */
    str     x9, [x25, #NodeStepResult_short]
    mov     x27, x21
11: cmp     x27, x22
    b.hs    13f
    ldr     x9, [x27, #8]
    cmp     x9, #NODE_EV_BLOCK
    b.ne    12f
    mov     x0, x27
    bl      lantern_node_block_entry
    cbnz    x0, 14f
    add     x28, x28, #NODE_ROOT_ENTRY
12: ldr     x9, [x27]
    add     x27, x27, x9
    b       11b
13: str     x22, [sp, #(L + 32)]            /* libp2p: the queued events, then the P2P events */
    mov     x9, #-1
    str     x9, [sp, #(L + 80)]
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 30f
    P2P_OUT x27                             /* x27 the queue, x28 its bytes before the P2P events */
    ldr     x28, [x27, #16]
    ldr     x0, [sp, #(L + 40)]             /* the free bytes of the queue the P2P events take, kept */
    add     x1, x27, #24
    add     x1, x1, x28
    ldr     x2, [sp, #(L + 56)]
    bl      lantern_copy
    mov     x0, x21
    sub     x9, x22, x21
    ldr     x10, [sp, #(L + 56)]
    stp     x9, x10, [sp, #(L + 128)]
    add     x1, sp, #(L + 128)
    mov     x2, x27
    bl      lantern_node_p2p_append
    cbnz    x0, 14f
    ldp     x0, x1, [sp, #(L + 16)]
    mov     x2, x27
    ldr     x3, [sp, #(L + 48)]
    ldr     x4, [sp, #(L + 72)]
    add     x5, sp, #(L + 88)
    bl      lantern_node_p2p_round
    cbz     x0, 24f
    str     x0, [sp, #(L + 104)]            /* a status of libp2p: the queue as it was, and nothing else changed */
    str     x28, [x27, #16]
    add     x0, x27, #24
    add     x0, x0, x28
    ldr     x1, [sp, #(L + 40)]
    ldr     x2, [sp, #(L + 56)]
    bl      lantern_copy
    ldr     x9, [sp, #(L + 104)]
    cmp     x9, #LIBP2P_BUFFER_TOO_SMALL
    mov     x9, #LANTERN_BUFFER_TOO_SMALL
    mov     x10, #LANTERN_INVALID_EVENT
    csel    x0, x9, x10, eq
    mov     x9, #NODE_SHORT_ACTIONS         /* libp2p's room: actions */
    str     x9, [x25, #NodeStepResult_short]
    b       14f
24: str     x1, [sp, #(L + 96)]             /* from here on the step holds */
    add     x0, x27, #24                    /* count queued events before the P2P suffix */
    str     x28, [sp, #(L + 104)]
    add     x1, sp, #(L + 104)
    add     x2, sp, #(L + 112)
    bl      lantern_node_out_count
    ldr     x0, [sp, #(L + 112)]
    ldr     x9, [sp, #(L + 88)]
    subs    x2, x9, x0
    csel    x2, x2, xzr, hs
    mov     x0, x21
    sub     x9, x22, x21
    stp     x9, x2, [sp, #(L + 128)]
    add     x1, sp, #(L + 128)
    add     x2, sp, #(L + 136)
    add     x3, sp, #(L + 144)
    bl      lantern_node_p2p_left
    ldp     x0, x1, [sp, #(L + 144)]
    add     x0, x21, x0
    str     x0, [sp, #(L + 32)]             /* the step ends at the next one */
    ldr     x9, [x27, #16]                  /* the ones left go from the queue's end */
    sub     x9, x9, x1
    str     x9, [x27, #16]
    P2P_OUT x0
    add     x1, sp, #(L + 88)
    bl      lantern_node_out_consume
29: ldr     x9, [sp, #(L + 72)]             /* the notices keep the room of the step's events */
    ldr     x10, [x24]
    sub     x10, x10, x9
    str     x10, [x24]
    ldr     x0, [sp, #(L + 96)]
    NODE_P2P_NOTICES
    ldr     x9, [sp, #(L + 72)]
    ldr     x10, [x24]
    add     x10, x10, x9
    str     x10, [x24]
30: bl      lantern_node_prune                      /* at a new finalized epoch, the prune; then each event, in order */
    ldr     x9, [x23]
    add     x28, x23, x9
    mov     x26, #0
    mov     x27, x21
6:  ldr     x9, [sp, #(L + 32)]
    cmp     x27, x9
    b.hs    9f
    add     x26, x26, #1
    ldr     x9, [x27, #8]
    cmp     x9, #NODE_EV_P2P
    b.eq    15f
    mov     x0, x27
    bl      lantern_node_event
    ldr     x9, [x27, #8]
    cmp     x9, #NODE_EV_BLOCK
    b.ne    15f
    add     x28, x28, #NODE_ROOT_ENTRY
15: ldr     x9, [x27]
    add     x27, x27, x9
    b       6b
9:  bl      lantern_node_head
    bl      lantern_node_publish_poll               /* the answers of the published blocks whose import ended */
    /* Check the head once per store epoch when both followers are enabled. */
    ldr     x9, [x19, #Node_flags]
    tst     x9, #NODE_FLAG_ENGINE
    b.eq    790f
    tst     x9, #NODE_FLAG_ETH1
    b.eq    790f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 208)
    add     x0, sp, #(L + 208)
    ADDQ    x1, x19, Node_eth1_check_epoch
    add     x2, sp, #(L + 216)
    bl      lantern_node_eth1_check_due
    cbnz    x0, 790f
    ldr     x9, [sp, #(L + 216)]
    cbz     x9, 790f
    add     x0, x19, #Node_head_root
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    790f
    ldr     x1, [x1, #NodeBlock_state_id]
    cbz     x1, 790f
    ldr     x9, [sp, #(L + 216)]
    STQ     x9, x19, Node_eth1_check_epoch
    mov     x0, #NODE_WORK_ETH1_CHECK
    mov     x2, #0
    mov     x3, #0
    mov     x4, #0
    mov     x5, #0
    bl      lantern_node_work
790:
    /* Validator custody at most once per store epoch from Fulu. */
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 208)
    add     x1, x19, #Node_config
    NODE_FORK (L + 256)
    cmp     x0, #FORK_FULU
    b.lo    791f
    ldr     x9, [sp, #(L + 208)]
    mov     x10, #SLOTS_PER_EPOCH
    udiv    x9, x9, x10
    add     x9, x9, #1
    LDQ     x10, x19, Node_custody_epoch
    cmp     x9, x10
    b.ls    791f
    str     x9, [sp, #(L + 208)]
    PART    x9, x10, x19, Node_proposers
    cbz     x10, 791f
    add     x0, x9, #NodeProposer_until_epoch
    str     x10, [sp, #(L + 216)]
    mov     x9, #NodeProposer__mem
    str     x9, [sp, #(L + 224)]
    add     x1, sp, #(L + 208)
    add     x2, sp, #(L + 232)
    bl      lantern_node_custody_due
    cbnz    x0, 791f
    ldr     x9, [sp, #(L + 232)]
    cmn     x9, #1
    b.eq    791f
    add     x0, x20, #(Store_finalized_checkpoint + 8)
    bl      lantern_node_find_block
    cmn     x0, #1
    b.eq    791f
    ldr     x1, [x1, #NodeBlock_state_id]
    cbz     x1, 791f
    ldr     x9, [sp, #(L + 208)]
    STQ     x9, x19, Node_custody_epoch
    mov     x0, #NODE_WORK_CUSTODY
    mov     x2, #0
    mov     x3, #0
    mov     x4, #0
    mov     x5, #0
    bl      lantern_node_work
791:
    bl      lantern_node_engine_next
    bl      lantern_node_shed                       /* the post-states the node can rebuild go */
    /* Publish each STATE_FREE before clearing the corresponding cache row.
     * Stop at the first action that does not fit. */
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 208)
    str     x0, [sp, #(L + 128)]
    ADDQ    x10, x19, Node_gossip_states
    ldr     x9, [x10, #(0 * NodeGossipState__mem + NodeGossipState_slot)]
    str     x9, [sp, #(L + 136)]
    ldr     x9, [x10, #(0 * NodeGossipState__mem + NodeGossipState_uses)]
    str     x9, [sp, #(L + 144)]
    ldr     x9, [x10, #(0 * NodeGossipState__mem + NodeGossipState_state)]
    str     x9, [sp, #(L + 152)]
    ldr     x9, [x10, #(1 * NodeGossipState__mem + NodeGossipState_slot)]
    str     x9, [sp, #(L + 160)]
    ldr     x9, [x10, #(1 * NodeGossipState__mem + NodeGossipState_uses)]
    str     x9, [sp, #(L + 168)]
    ldr     x9, [x10, #(1 * NodeGossipState__mem + NodeGossipState_state)]
    str     x9, [sp, #(L + 176)]
    add     x0, sp, #(L + 128)
    add     x1, sp, #(L + 184)
    bl      lantern_node_gossip_shed
    cbnz    x0, 973f
971: ldr  x9, [sp, #(L + 184)]
    cbz     x9, 972f
    mov     x0, #32
    bl      lantern_node_room
    cbz     x0, 973f
    mov     x0, #NODE_ACT_STATE_FREE
    ldr     x1, [sp, #(L + 184)]
    mov     x2, #0
    bl      lantern_node_ids
    ADDQ    x10, x19, (Node_gossip_states + 0 * NodeGossipState__mem)
    stp     xzr, xzr, [x10]
    stp     xzr, xzr, [x10, #16]
    stp     xzr, xzr, [x10, #32]
    str     xzr, [x10, #48]
972: ldr  x9, [sp, #(L + 192)]
    cbz     x9, 973f
    mov     x0, #32
    bl      lantern_node_room
    cbz     x0, 973f
    mov     x0, #NODE_ACT_STATE_FREE
    ldr     x1, [sp, #(L + 192)]
    mov     x2, #0
    bl      lantern_node_ids
    ADDQ    x10, x19, (Node_gossip_states + 1 * NodeGossipState__mem)
    stp     xzr, xzr, [x10]
    stp     xzr, xzr, [x10, #16]
    stp     xzr, xzr, [x10, #32]
    str     xzr, [x10, #48]
973:
    bl      lantern_node_api_head_events            /* the head and finalized_checkpoint events, at a quiet point */
    bl      lantern_node_lc_due                     /* the light client updates due on gossip */
    bl      lantern_node_produce_due                /* the produceBlockV3 entries whose bid is late */
    bl      lantern_node_replay_due                 /* the replay in flight: its next blocks */
    bl      lantern_node_reconstruct_due            /* the reconstruction of a block's columns, and its sidecars */
    bl      lantern_node_backfill_link              /* the backfill's blocks of the chain join the Db */
    bl      lantern_node_drop_sidecars              /* the sidecars the node no longer serves go */
    str     xzr, [sp, #(L + 112)]
    ldr     x9, [sp, #(L + 16)]             /* the next block of each stream that serves, then libp2p again */
    cbz     x9, 40f
    bl      lantern_node_subscribe
    /* Queue one request per ready stream while work records fit. */
    ldr     x9, [x19, #Node_stream_bytes]
    str     x9, [sp, #(L + 224)]
    subs    x9, x9, #(NodeStream_request + 8)
    b.lo    779f
    lsr     x9, x9, #3
    str     x9, [sp, #(L + 208)]
    ldp     x9, x10, [x19, #Node_streams]
    add     x0, x19, x9
    str     x10, [sp, #(L + 216)]
775:
    ldr     x10, [sp, #(L + 216)]
    cbz     x10, 779f
    str     x0, [sp, #(L + 240)]
    add     x0, x0, #NodeStream_state
    add     x1, sp, #(L + 208)
    add     x2, sp, #(L + 232)
    bl      lantern_node_serve
    cbnz    x0, 778f
    ldr     x9, [sp, #(L + 232)]
    cmn     x9, #1
    b.eq    779f
    ldr     x10, [sp, #(L + 216)]
    sub     x10, x10, x9
    sub     x10, x10, #1
    str     x10, [sp, #(L + 216)]
    ldr     x10, [sp, #(L + 240)]
    ldr     x11, [sp, #(L + 224)]
    madd    x10, x9, x11, x10
    str     x10, [sp, #(L + 240)]
    mov     x0, #NODE_ACT_WORK_SIZE
    bl      lantern_node_room
    cbz     x0, 778f
    ldr     x9, [sp, #(L + 240)]
    mov     x0, #NODE_WORK_SERVE
    mov     x1, #0
    mov     x2, #0
    ldr     x10, [x9, #(NodeStream_list + 16)]
    ldr     x11, [x9, #NodeStream_next]
    cmp     x11, x10, lsr #3
    b.hs    776f
    add     x10, x9, x11, lsl #3
    ldr     x3, [x10, #NodeStream_request]
    ldr     x4, [x9, #NodeStream_handle]
    ldr     x10, [x9, #NodeStream_method]
    ldr     x5, [x9, #NodeStream_version]
    add     x5, x5, x10, lsl #8
    bl      lantern_node_work
    ldr     x0, [sp, #(L + 240)]
    mov     x9, #NODE_STREAM_SERVING
    str     x9, [x0, #NodeStream_state]
776: ldr    x0, [sp, #(L + 240)]
    ldr     x9, [sp, #(L + 224)]
    add     x0, x0, x9
    b       775b
778:
    mov     x0, #1
    b       780f
779:
    mov     x0, #0
780:
    str     x0, [sp, #(L + 112)]
    /* Queue due votes while work records fit. */
    mov     x0, x20
    NODE_CURRENT_SLOT (L + 208)
    cbz     x0, 789f
    sub     x0, x0, #1
    str     x0, [sp, #(L + 208)]
    mov     x9, #NodeMessage__mem
    str     x9, [sp, #(L + 224)]
    ldp     x9, x10, [x19, #Node_messages]
    add     x0, x19, x9
    str     x10, [sp, #(L + 216)]
785:
    ldr     x10, [sp, #(L + 216)]
    cbz     x10, 789f
    str     x0, [sp, #(L + 240)]
    add     x0, x0, #NodeMessage_state
    add     x1, sp, #(L + 208)
    add     x2, sp, #(L + 232)
    bl      lantern_node_vote_due
    cbnz    x0, 788f
    ldr     x9, [sp, #(L + 232)]
    cmn     x9, #1
    b.eq    789f
    ldr     x10, [sp, #(L + 216)]
    sub     x10, x10, x9
    sub     x10, x10, #1
    str     x10, [sp, #(L + 216)]
    ldr     x10, [sp, #(L + 240)]
    mov     x11, #NodeMessage__mem
    madd    x10, x9, x11, x10
    str     x10, [sp, #(L + 240)]
    mov     x0, #NODE_ACT_WORK_SIZE
    bl      lantern_node_room
    cbz     x0, 788f
    ldr     x9, [sp, #(L + 240)]
    mov     x0, #NODE_WORK_GOSSIP_VOTE
    mov     x1, #0
    mov     x2, #0
    ldr     x3, [x9, #NodeMessage_data_id]
    ldr     x4, [x9, #NodeMessage_handle]
    mov     x5, #0
    bl      lantern_node_work
    ldr     x0, [sp, #(L + 240)]
    mov     x9, #NODE_MESSAGE_VOTING
    str     x9, [x0, #NodeMessage_state]
    add     x0, x0, #NodeMessage__mem
    b       785b
788:
    mov     x0, #1
    b       790f
789:
    mov     x0, #0
790:
    ldr     x9, [sp, #(L + 112)]
    orr     x9, x9, x0
    str     x9, [sp, #(L + 112)]
    bl      lantern_node_sync
    ldr     x9, [sp, #(L + 112)]
    orr     x9, x9, x0
    str     x9, [sp, #(L + 112)]
    ldr     x0, [sp, #(L + 24)]
    bl      lantern_node_lookup
    str     xzr, [sp, #(L + 104)]
32: P2P_OUT x2
    ldr     x9, [x2, #16]
    cbz     x9, 40f
    ldr     x10, [sp, #(L + 104)]
    cmp     x10, #NODE_P2P_ROUNDS
    b.hs    40f
    add     x10, x10, #1
    str     x10, [sp, #(L + 104)]
    ldp     x0, x1, [sp, #(L + 16)]
    ldr     x3, [sp, #(L + 48)]
    mov     x4, #4096
    add     x5, sp, #(L + 88)
    bl      lantern_node_p2p_round
    cbnz    x0, 40f
    str     x1, [sp, #(L + 96)]
    P2P_OUT x0
    add     x1, sp, #(L + 88)
    bl      lantern_node_out_consume
    ldr     x0, [sp, #(L + 96)]
    NODE_P2P_NOTICES
    b       32b
40: P2P_OUT x9                              /* events left, or a stream that waits: the next step is due now */
    ldr     x9, [x9, #16]
    ldr     x10, [sp, #(L + 112)]
    orr     x9, x9, x10
    cbz     x9, 41f
    ldr     x10, [sp, #(L + 24)]
    ldr     x10, [x10, #LIBP2P_TICK_NOW]
    str     x10, [sp, #(L + 80)]
41: ldr     x9, [sp, #(L + 8)]
    str     x9, [x23]
    ldr     x9, [sp, #(L + 80)]
    stp     x26, x9, [x25]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + 256)
14: ldr     x9, [sp, #(L + 8)]              /* a status before any change */
    str     x9, [x23]
    LEAVE (NODE_FORK_LOCALS + 256)
7:  mov     x0, #LANTERN_INVALID_EVENT
    LEAVE (NODE_FORK_LOCALS + 256)
81: mov     x9, #NODE_SHORT_ACTIONS         /* the buffer with too little room */
    b       84f
85: mov     x10, #NodeRoom_blocks           /* a part of the node: the NodeRoom field of its capacity */
    b       82f
86: mov     x10, #NodeRoom_blobs
    b       82f
8601: mov   x10, #NodeRoom_messages
    b       82f
87: mov     x10, #NodeRoom_engine_bytes
    b       82f
88: mov     x10, #NodeRoom_checkpoints
    b       82f
89: mov     x10, #NodeRoom_pow_blocks
    b       82f
93: mov     x10, #NodeRoom_db_slots
    b       82f
94: mov     x10, #NodeRoom_db_roots
    b       82f
95: mov     x10, #NodeRoom_api_streams
    b       82f
9601: mov   x10, #NodeRoom_eth1_deposits
    b       82f
90: mov     x10, #NodeRoom_p2p_out
82: str     x10, [x25, #NodeStepResult_room]
    mov     x9, #NODE_SHORT_NODE
    b       84f
83: mov     x9, #NODE_SHORT_SCRATCH
84: str     x9, [x25, #NodeStepResult_short]
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + 256)
END_FUNCTION lantern_node_step

/*
 * (node, store, seen, work, state_a, state_b, state_c, data, settings, scratch, event): x19 node,
 * x20 store, x21 work, x22 state_a, x23 data, x24 scratch, x25 event, x26 the event's room.
 * Locals: L the BlockOptions (32), or a chunk's size, a fork digest and a ChunkHeader (64);
 * L+64 seen, L+72 state_b, L+80 state_c, L+88 settings, L+96 a NodeGossip, or a ForkchoiceState
 * (96) and the custody columns (16).
 */
/* The StateRoom of an upgraded state (node.md, NODE_WORK_UPGRADE): as the binary's anchor has. */
    RODATA
    .p2align 3
node_upgrade_room:
    .quad 1024, 2048, 64, 1024, 64, 64, 4, 4096, 1024, 1024

FUNCTION lantern_node_run
    ENTER (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
    mov     x19, x0
    mov     x20, x1
    mov     x21, x3
    mov     x22, x4
    stp     x2, x5, [sp, #(L + 64)]         /* seen, state_b, state_c, settings */
    str     x6, [sp, #(L + 80)]
    mov     x23, x7
    ldp     x9, x24, [sp, #(NODE_FORK_LOCALS + NODE_CURRENT_SLOT_BYTES + 96 + 224)]      /* the ninth to eleventh arguments */
    str     x9, [sp, #(L + 88)]
    ldr     x25, [sp, #(NODE_FORK_LOCALS + NODE_CURRENT_SLOT_BYTES + 96 + 224 + 16)]
    ldr     x26, [x25]                      /* the event's room */
    cmp     x26, #NODE_EV_WORK_DONE_SIZE
    b.lo    7f
    mov     x9, #NODE_EV_WORK_DONE_SIZE     /* the event: the work's fields, the result */
    mov     x10, #NODE_EV_WORK_DONE
    stp     x9, x10, [x25]
    .irp off, 16, 24, 32, 40, 48, 56, 64
    ldr     x9, [x21, #\off]
    str     x9, [x25, #\off]
    .endr
    add     x0, x25, #NodeEvent_result
    mov     x1, #(NODE_EV_WORK_DONE_SIZE - NodeEvent_result)
    ZERO_ALIGNED x0, x1, (L + 208)
    ldr     x9, [x21, #NodeAction_work_kind]
    sub     x10, x9, #NODE_WORK_LC_BLOCK    /* the light client works: of the light client store, state_c */
    cmp     x10, #(NODE_WORK_LC_PUBLISH - NODE_WORK_LC_BLOCK)
    b.hi    5f
    mov     x8, x26                         /* the event's room */
    mov     x0, x19
    mov     x1, x20
    mov     x2, x21
    mov     x3, x22
    mov     x4, x23
    ldr     x5, [sp, #(L + 80)]
    mov     x6, x24
    mov     x7, x25
    bl      lantern_node_run_lc
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
5:  cmp     x9, #NODE_WORK_IMPORT_BLOCK
    b.ne    10f
    ldr     x9, [x19, #Node_flags]          /* IMPORT_BLOCK: the options, then the fork's on_block */
    tst     x9, #NODE_FLAG_OPTIMISTIC
    mov     x12, #PAYLOAD_STATUS_VALID
    mov     x10, #PAYLOAD_STATUS_NOT_VALIDATED
    csel    x12, x10, x12, ne
    ldr     x0, [x21, #NodeAction_target]
    PART    x9, x10, x19, Node_blocks
    mov     x11, #0
    cmp     x0, x10
    b.hs    1f
    mov     x10, #NodeBlock__mem
    madd    x9, x0, x10, x9
    ldr     x11, [x9, #NodeBlock_data_available]
    ldr     x10, [x19, #Node_flags]         /* with NODE_FLAG_ENGINE, the block's: the engine's answer */
    tst     x10, #NODE_FLAG_ENGINE
    b.eq    1f
    ldr     x12, [x9, #NodeBlock_payload_status]
1:  str     x12, [sp, #(L + BlockOptions_payload_status)]
    str     x11, [sp, #(L + BlockOptions_data_available)]
    str     xzr, [sp, #(L + BlockOptions_has_pow_block)]
    str     xzr, [sp, #(L + BlockOptions_has_pow_parent)]
    ldr     x9, [x23, #16]
    cmp     x9, #(100 + 84)
    b.lo    18f
    ldr     x9, [x23, #8]
    add     x9, x23, x9
    ldr     x27, [x9, #100]
    mov     x0, x27
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x28, x0
    ldr     x0, [x22, #NODE_STATE_SLOT]     /* the state's slot of the block's fork */
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x28
    b.ne    19f
    ldr     x9, [x22, #NODE_STATE_SLOT]     /* slots_done: the state at the block's slot, the first of its fork */
    mov     x10, #0
    cmp     x9, x27
    b.ne    11f
    cbz     x9, 11f
    sub     x0, x9, #1
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x28
    cset    x10, ne
11: str     x10, [sp, #(L + BlockOptions_slots_done)]
    mov     x15, x28
    mov     x0, x20
    mov     x1, x19
    mov     x2, x23
    mov     x3, x22
    add     x4, sp, #L
    mov     x5, x24
    add     x6, x25, #NodeEvent_result
    FORK_CALL node_import
    cmp     x0, #LANTERN_NEED_JUSTIFIED_STATE
    b.ne    972f
    str     x0, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
972: cbnz   x0, 973f                        /* valid: the counts of its votes */
    ldr     x9, [x25, #NodeEvent_result]
    cbnz    x9, 973f
    mov     x9, #4
    mov     x10, #-1
    stp     x9, x10, [sp, #(L + 16)]
    mov     x0, x23
    add     x1, sp, #(L + 16)
    add     x2, sp, #(L + 32)
    bl      lantern_node_body_item
    cbnz    x0, 974f
    ldr     x0, [sp, #(L + 32)]
974: str    x0, [sp, #(L + 8)]
    mov     x9, #0
    mov     x10, #-1
    stp     x9, x10, [sp, #(L + 16)]
    mov     x0, x23
    add     x1, sp, #(L + 16)
    add     x2, sp, #(L + 32)
    bl      lantern_node_body_item
    cbnz    x0, 974f
    ldr     x0, [sp, #(L + 32)]
974: str    x0, [sp, #(L + 0)]
    add     x0, sp, #L
    add     x1, x25, #NodeEvent_root
    bl      lantern_node_vote_counts
973: LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
18: mov     x9, #LANTERN_INVALID_ENCODING
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
19: mov     x9, #LANTERN_INVALID_SLOT
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
10: sub     x10, x9, #NODE_WORK_IMPORT_ENVELOPE
    cmp     x10, #(NODE_WORK_PTC_MESSAGE - NODE_WORK_IMPORT_ENVELOPE)
    b.hi    102f
    ldr     x0, [x22, #NODE_STATE_SLOT]     /* IMPORT_ENVELOPE, PTC_MESSAGE: gloas, with its block's post-state */
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_GLOAS
    b.lo    19b
    ldr     x9, [x21, #NodeAction_work_kind]
    cmp     x9, #NODE_WORK_PTC_MESSAGE
    b.eq    101f
    ldr     x9, [x21, #NodeAction_arg]      /* IMPORT_ENVELOPE: the options of its entry */
    str     x9, [sp, #(L + BlockOptions_payload_status)]
    mov     x11, #0
    ldr     x0, [x21, #NodeAction_target]
    PART    x9, x10, x19, Node_blocks
    cmp     x0, x10
    b.hs    1f
    mov     x10, #NodeBlock__mem
    madd    x9, x0, x10, x9
    ldr     x11, [x9, #NodeBlock_data_available]
1:  str     x11, [sp, #(L + BlockOptions_data_available)]
    mov     x0, x20
    mov     x1, x23
    mov     x2, x22
    add     x3, sp, #L
    mov     x4, x24
    add     x5, x25, #NodeEvent_result
    CALL_GLOBAL lantern_gloas_node_import_envelope
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
101: mov    x0, x20                         /* PTC_MESSAGE: on_payload_attestation_message from the wire */
    mov     x1, x23
    mov     x2, x22
    mov     x3, x24
    add     x4, x25, #NodeEvent_result
    CALL_GLOBAL lantern_gloas_node_ptc_message
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
102: cmp    x9, #NODE_WORK_JUSTIFIED_STATE
    b.ne    20f
    ldr     x0, [x22, #NODE_STATE_SLOT]     /* JUSTIFIED_STATE: the fork of the state's slot */
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x20
    mov     x1, x22
    FORK_CALL store_justified_checkpoint_state
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
20: cmp     x9, #NODE_WORK_TARGET_STATE
    b.ne    30f
    ldr     x0, [x22, #NODE_STATE_SLOT]     /* TARGET_STATE: store_target_checkpoint_state of the checkpoint */
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    ldr     x9, [x21, #NodeAction_target]
    PART    x1, x10, x19, Node_checkpoints
    cmp     x9, x10
    b.hs    8f
    mov     x10, #NodeCheckpoint__mem
    madd    x1, x9, x10, x1
    mov     x0, x22
    add     x2, x19, #Node_config
    mov     x3, x24
    add     x4, x25, #NodeEvent_result
    FORK_CALL store_target_checkpoint_state
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
30: cmp     x9, #NODE_WORK_ATTESTATION
    b.ne    40f
    ldr     x9, [x23, #16]                  /* ATTESTATION: the fork of its slot */
    cmp     x9, #(4 + 128 + 96)
    b.lo    18b
    ldr     x9, [x23, #8]
    add     x9, x23, x9
    ldr     x0, [x9, #4]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x20
    mov     x1, x23
    add     x2, x21, #NodeAction_arg
    mov     x3, x22
    mov     x4, x24
    add     x5, x25, #NodeEvent_result
    add     x6, x25, #NodeEvent_checkpoint
    FORK_CALL node_attestation
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
40: cmp     x9, #NODE_WORK_ATTESTER_SLASHING
    b.ne    50f
    mov     x0, x20                         /* ATTESTER_SLASHING: the fork of the store's slot */
    NODE_CURRENT_SLOT (L + (208 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x28, x0
    cbz     x22, 42f                        /* no post-state of the justified root; a state of another fork: IGNORE */
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x28
    b.ne    69f
41: mov     x15, x28
    mov     x0, x20
    mov     x1, x23
    mov     x2, x22
    mov     x3, x24
    add     x4, x25, #NodeEvent_result
    FORK_CALL node_attester_slashing
99: LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
42: mov     x9, #LANTERN_NEED_JUSTIFIED_STATE
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
50: cmp     x9, #NODE_WORK_SERVE
    b.ne    60f
    ldr     x10, [x21, #NodeAction_arg]     /* SERVE: the chunk of the block's or sidecar's bytes, with room for it */
    lsr     x10, x10, #8
    ldr     x9, [x23, #16]
    mov     x11, #(NODE_COLUMN_HEADER + 8)
    cmp     x10, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE
    ccmp    x10, #REQRESP_DATA_COLUMN_SIDECARS_BY_ROOT, #4, ne
    b.eq    53f
    mov     x11, #NODE_ENVELOPE_SLOT_END
    cmp     x10, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_RANGE
    ccmp    x10, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT, #4, ne
    b.eq    53f
    cmp     x10, #REQRESP_BLOB_SIDECARS_BY_RANGE
    ccmp    x10, #REQRESP_BLOB_SIDECARS_BY_ROOT, #4, ne
    mov     x11, #(100 + 84)
    MOVQ    x12, NODE_BLOB_HEADER + 8
    csel    x11, x12, x11, eq
53: cmp     x9, x11
    b.lo    18b
    str     x9, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #L
    bl      lantern_reqresp_chunk_size
    ldr     x9, [sp, #L]
    add     x9, x9, #(NodeEvent_chunk + 24 + 7)
    and     x9, x9, #~7
    cmp     x26, x9
    b.lo    7f
    ldr     x9, [x23, #8]                   /* the context: ForkDigest of the epoch of the block's or header's slot */
    add     x9, x23, x9
    ldr     x10, [x21, #NodeAction_arg]
    lsr     x10, x10, #8
    cmp     x10, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE
    ccmp    x10, #REQRESP_DATA_COLUMN_SIDECARS_BY_ROOT, #4, ne
    b.eq    54f
    cmp     x10, #REQRESP_BLOB_SIDECARS_BY_RANGE
    ccmp    x10, #REQRESP_BLOB_SIDECARS_BY_ROOT, #4, ne
    b.eq    51f
    cmp     x10, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_RANGE
    ccmp    x10, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT, #4, ne
    b.eq    505f
    ldr     x27, [x9, #100]
    b       52f
505: ldr    x27, [x9, #(NODE_ENVELOPE_SLOT_END - 8)]  /* an envelope: its payload's slot_number, its block's slot */
    b       52f
54: ldr     w12, [x9, #8]                   /* gloas: its first offset is its fixed size */
    cmp     x12, #NODE_COLUMN_GLOAS_FIXED
    b.eq    506f
    ldur    x27, [x9, #NODE_COLUMN_HEADER]
    b       52f
506: ldr    x27, [x9, #NODE_COLUMN_GLOAS_SLOT]
    b       52f
51: LDQ     x27, x9, NODE_BLOB_HEADER
52:
    mov     x0, x27
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x9, #SLOTS_PER_EPOCH
    udiv    x9, x27, x9
    str     x9, [sp, #L]
    str     xzr, [sp, #(L + 8)]
    add     x0, x19, #Node_genesis_validators_root
    add     x1, sp, #L
    add     x2, x19, #Node_config
    mov     x3, x24
    add     x4, sp, #(L + 8)
    FORK_CALL compute_fork_digest
    cbnz    x0, 99b
    mov     x9, #CHUNK_RESPONSE             /* the header: blocks v1 have no context bytes */
    str     x9, [sp, #(L + 16 + ChunkHeader_kind)]
    ldr     x9, [x21, #NodeAction_arg]
    and     x10, x9, #255
    lsr     x9, x9, #8
    cmp     x9, #REQRESP_BLOB_SIDECARS_BY_RANGE
    ccmp    x9, #REQRESP_BLOB_SIDECARS_BY_ROOT, #4, ne
    ccmp    x9, #REQRESP_DATA_COLUMN_SIDECARS_BY_RANGE, #4, ne
    ccmp    x9, #REQRESP_DATA_COLUMN_SIDECARS_BY_ROOT, #4, ne
    ccmp    x9, #REQRESP_BEACON_BLOCKS_BY_HEAD, #4, ne
    ccmp    x9, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_RANGE, #4, ne
    ccmp    x9, #REQRESP_EXECUTION_PAYLOAD_ENVELOPES_BY_ROOT, #4, ne
    ccmp    x10, #2, #2, ne                 /* a sidecar method, blocks by head or an envelope method: C set, so hs */
    mov     x9, #4
    csel    x9, x9, xzr, hs
    str     x9, [sp, #(L + 16 + ChunkHeader_context_length)]
    str     xzr, [sp, #(L + 16 + ChunkHeader_result)]
    ldr     w9, [sp, #(L + 8)]
    str     x9, [sp, #(L + 16 + ChunkHeader_context)]
    add     x27, x25, #NodeEvent_chunk      /* the chunk's ByteList after the WORK_DONE fields */
    sub     x9, x26, #NodeEvent_chunk
    mov     x10, #24
    stp     x9, x10, [x27]
    str     xzr, [x27, #16]
    add     x0, sp, #(L + 16)
    mov     x1, x23
    mov     x2, x24
    mov     x3, x27
    bl      lantern_reqresp_write_chunk
    cbnz    x0, 99b
    ldr     x9, [x27, #16]                  /* the sizes of the list and the event */
    add     x9, x9, #(24 + 7)
    and     x9, x9, #~7
    str     x9, [x27]
    add     x9, x9, #NodeEvent_chunk
    str     x9, [x25]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
60: cmp     x9, #NODE_WORK_GOSSIP
    b.ne    70f
    ldr     x9, [x21, #NodeAction_target]   /* GOSSIP of a local message (node.md, Local messages): room for its bytes */
    tbz     x9, #63, 601f
    ldr     x9, [x23, #16]
    add     x9, x9, #(NodeEvent_chunk + 24 + 7)
    and     x9, x9, #~7
    cmp     x26, x9
    b.lo    68f
601: mov    x0, x20                         /* the fork of the store's slot; a head state of another: IGNORE */
    NODE_CURRENT_SLOT (L + (208 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x28, x0
    cbz     x22, 61f
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x28
    b.ne    69f
61: ldr     x9, [sp, #(L + 64)]             /* the inputs of the fork's node_gossip */
    str     x9, [sp, #(L + 96 + NodeGossip_seen)]
    str     x20, [sp, #(L + 96 + NodeGossip_store)]
    ldr     x9, [x19, #Node_time_ms]
    str     x9, [sp, #(L + 96 + NodeGossip_time_ms)]
    ldr     x9, [x21, #NodeAction_arg]
    and     x10, x9, #255
    lsr     x9, x9, #8
    str     x10, [sp, #(L + 96 + NodeGossip_topic)]
    str     x9, [sp, #(L + 96 + NodeGossip_subnet)]
    str     x22, [sp, #(L + 96 + NodeGossip_head)]
    ldr     x27, [sp, #(L + 72)]            /* the proposer and justified states, 0 when of another fork */
    cbz     x27, 62f
    ldr     x0, [x27, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x28
    csel    x27, x27, xzr, eq
62: str     x27, [sp, #(L + 96 + NodeGossip_proposer)]
    ldr     x27, [sp, #(L + 80)]
    ldr     x9, [sp, #(L + 96 + NodeGossip_topic)]
    cmp     x9, #GOSSIP_EXECUTION_PAYLOAD_BID   /* gloas bid and preferences: the head node; a bid's state_c its parent's envelope */
    ccmp    x9, #GOSSIP_PROPOSER_PREFERENCES, #4, ne
    b.ne    64f
    cmp     x9, #GOSSIP_EXECUTION_PAYLOAD_BID
    csel    x9, x27, xzr, eq
    str     x9, [sp, #(L + 96 + NodeGossip_envelope)]
    csel    x27, xzr, x27, eq
    add     x0, x19, #Node_head_root
    bl      lantern_node_store_find
    ldr     x9, [x19, #Node_head_status]
    stp     x0, x9, [sp, #(L + 96 + NodeGossip_fc_head)]
64: cbz     x27, 63f
    ldr     x0, [x27, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x28
    csel    x27, x27, xzr, eq
63: str     x27, [sp, #(L + 96 + NodeGossip_justified)]
    ldr     x9, [sp, #(L + 88)]
    str     x9, [sp, #(L + 96 + NodeGossip_settings)]
    add     x9, x19, #Node_config
    str     x9, [sp, #(L + 96 + NodeGossip_config)]
    mov     x15, x28
    add     x9, sp, #(L + 96)               /* the NodeGossip: each input its own argument */
    sub     sp, sp, #48                     /* the ninth to thirteenth arguments: data, scratch, result, root, index */
    stp     x23, x24, [sp]
    add     x10, x25, #NodeEvent_result
    add     x11, x25, #NodeEvent_root
    stp     x10, x11, [sp, #16]
    add     x10, x25, #NodeEvent_index
    str     x10, [sp, #32]
    ldp     x0, x1, [x9, #NodeGossip_seen]
    add     x2, x9, #NodeGossip_time_ms
    ldp     x3, x4, [x9, #NodeGossip_head]
    ldp     x5, x6, [x9, #NodeGossip_justified]
    ldr     x7, [x9, #NodeGossip_config]
    FORK_CALL node_gossip
    add     sp, sp, #48
    cbnz    x0, 67f
    ldr     x9, [x21, #NodeAction_target]   /* a valid local message: its bytes in a ByteList at NodeEvent_chunk */
    tbz     x9, #63, 67f
    ldr     x9, [x25, #NodeEvent_result]
    cbnz    x9, 67f
    ldr     x2, [x23, #16]
    add     x9, x2, #(24 + 7)
    and     x9, x9, #~7
    mov     x10, #24
    add     x0, x25, #NodeEvent_chunk
    stp     x9, x10, [x0]
    str     x2, [x0, #16]
    add     x9, x9, #NodeEvent_chunk
    str     x9, [x25]
    ldr     x9, [x23, #8]
    add     x1, x23, x9
    add     x0, x0, #24
    bl      lantern_copy
    ldr     x2, [x23, #16]                  /* zero bytes after them */
    add     x0, x25, #(NodeEvent_chunk + 24)
    add     x0, x0, x2
    ldr     x1, [x25]
    sub     x1, x1, #(NodeEvent_chunk + 24)
    sub     x1, x1, x2
    ZERO_SPAN x0, x1, (L + 208)
    mov     x0, #LANTERN_OK
67: LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
68: mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
69: mov     x9, #LANTERN_GOSSIP_IGNORE
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
70: cmp     x9, #NODE_WORK_SYNC_BLOCK
    b.ne    80f
    ldr     x9, [x23, #16]                  /* SYNC_BLOCK: node_block_root of the fork of its slot */
    cmp     x9, #(100 + 84)
    b.lo    18b
    ldr     x9, [x23, #8]
    add     x9, x23, x9
    ldr     x0, [x9, #100]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x23
    mov     x1, x24
    add     x2, x25, #NodeEvent_root
    add     x3, x25, #NodeEvent_result
    add     x4, x25, #NodeEvent_index
    add     x5, x25, #NodeEvent_hash
    FORK_CALL node_block_root
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
80: cmp     x9, #NODE_WORK_BLOB
    b.ne    82f
    ldr     x10, [x21, #NodeAction_arg]
    cbnz    x10, 88f
    ldr     x9, [x23, #16]                  /* BLOB: node_blob_sidecar of the fork of its slot, deneb or electra */
    MOVQ    x10, NODE_BLOB_HEADER + 8
    cmp     x9, x10
    b.lo    18b
    ldr     x9, [x23, #8]
    add     x9, x23, x9
    LDQ     x0, x9, NODE_BLOB_HEADER
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x23
    add     x1, x19, #Node_config
    ldr     x2, [sp, #(L + 88)]
    mov     x3, x24
    add     x4, x25, #NodeEvent_result
    add     x5, x25, #NodeEvent_root
    cmp     x15, #FORK_DENEB
    b.ne    81f
    CALL_GLOBAL lantern_deneb_node_blob_sidecar
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
81: cmp     x15, #FORK_ELECTRA
    b.ne    18b
    CALL_GLOBAL lantern_electra_node_blob_sidecar
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
88: ldr     x9, [x23, #16]                  /* arg 1: node_column_sidecar, of a slot of fulu; gloas with state_a */
    cmp     x9, #(NODE_COLUMN_HEADER + 8)
    b.lo    18b
    ldr     x9, [x23, #8]
    add     x9, x23, x9
    ldr     w10, [x9, #8]
    cmp     x10, #NODE_COLUMN_GLOAS_FIXED
    b.eq    806f
    ldur    x0, [x9, #NODE_COLUMN_HEADER]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_FULU
    b.ne    18b
    mov     x0, x23
    add     x1, x19, #Node_config
    ldr     x2, [sp, #(L + 88)]
    mov     x3, x24
    add     x4, x25, #NodeEvent_result
    add     x5, x25, #NodeEvent_root
    CALL_GLOBAL lantern_fulu_node_column_sidecar
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
806: ldr    x0, [x9, #NODE_COLUMN_GLOAS_SLOT]  /* gloas: its first offset is its fixed size */
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_GLOAS
    b.lo    18b
    cbz     x22, 18b
    mov     x0, x23
    add     x1, x19, #Node_config
    ldr     x2, [sp, #(L + 88)]
    mov     x3, x24
    add     x4, x25, #NodeEvent_result
    add     x5, x25, #NodeEvent_root
    mov     x6, x22
    CALL_GLOBAL lantern_gloas_node_column_sidecar
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
82: cmp     x9, #NODE_WORK_NEW_PAYLOAD
    b.ne    83f
    cbnz    x22, 821f                       /* gloas: an envelope, with its block's post-state */
    ldr     x9, [x23, #16]                  /* NEW_PAYLOAD: node_new_payload of the fork of the block's slot, bellatrix to fulu */
    cmp     x9, #(100 + 84)
    b.lo    18b
    ldr     x9, [x23, #8]
    add     x9, x23, x9
    ldr     x0, [x9, #100]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    cmp     x15, #FORK_BELLATRIX
    b.lo    86f
    cmp     x15, #FORK_GLOAS
    b.hs    86f
    cmp     x26, #(NodeEvent_chunk + 24)
    b.lo    7f
    add     x27, x25, #NodeEvent_chunk      /* the request's ByteList after the WORK_DONE fields */
    sub     x9, x26, #NodeEvent_chunk
    mov     x10, #24
    stp     x9, x10, [x27]
    str     xzr, [x27, #16]
    mov     x0, x23
    mov     x1, x19
    add     x2, x21, #NodeAction_arg
    mov     x3, x24
    mov     x4, x27
    add     x5, x25, #NodeEvent_result
    FORK_CALL_BELLATRIX node_new_payload
    cbnz    x0, 99b
    ldr     x9, [x25, #NodeEvent_result]
    cbnz    x9, 99b
    b       84f
821: ldr    x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, #FORK_GLOAS
    b.lo    86f
    cmp     x26, #(NodeEvent_chunk + 24)
    b.lo    7f
    add     x27, x25, #NodeEvent_chunk
    sub     x9, x26, #NodeEvent_chunk
    mov     x10, #24
    stp     x9, x10, [x27]
    str     xzr, [x27, #16]
    mov     x0, x23
    mov     x1, x19
    add     x2, x21, #NodeAction_arg
    mov     x3, x24
    mov     x4, x27
    add     x5, x25, #NodeEvent_result
    mov     x6, x22
    CALL_GLOBAL lantern_gloas_node_new_payload
    cbnz    x0, 99b
    ldr     x9, [x25, #NodeEvent_result]
    cbnz    x9, 99b
    b       84f
83: cmp     x9, #NODE_WORK_FORKCHOICE
    b.ne    830f
    mov     x0, x20                         /* FORKCHOICE: of the fork of the store's slot */
    NODE_CURRENT_SLOT (L + (208 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x28, x0
    cmp     x28, #FORK_BELLATRIX
    b.lo    86f
    add     x0, x19, #Node_head_root        /* the ForkchoiceState at L+96: head, safe (justified), finalized */
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    87f
    mov     x0, x1                          /* the head's hash: gloas, of its payload when its status is FULL */
    LDQ     x9, x19, Node_head_status
    cmp     x9, #PAYLOAD_STATUS_FULL
    cset    x1, eq
    add     x2, sp, #(L + 96)
    NODE_EL_HASH
    add     x0, x20, #(Store_justified_checkpoint + 8)
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    87f
    mov     x0, x1
    mov     x1, #0
    add     x2, sp, #(L + 128)
    NODE_EL_HASH
    add     x0, x20, #(Store_finalized_checkpoint + 8)
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    87f
    mov     x0, x1
    mov     x1, #0
    add     x2, sp, #(L + 160)
    NODE_EL_HASH
    ldp     x9, x10, [x19, #Node_columns]   /* gloas: the custody columns after it */
    stp     x9, x10, [sp, #(L + 192)]
    ldp     x9, x10, [sp, #(L + 96)]        /* a head of no payload: no call */
    ldp     x11, x12, [sp, #(L + 112)]
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x9, x9, x11
    cbz     x9, 86f
    mov     x23, #0                         /* no payload attributes */
    ldr     x27, [x24]
    /*
     * The request of the ForkchoiceState at L+96 and the attributes x23 (or 0), with x27 the
     * scratch's size to give back. At the end of scratch: the JSON (536, or FCU_JSON_ATTRIBUTES
     * with attributes), the token (280), the host (88); L+8 the JSON's room.
     */
831: cmp    x26, #(NodeEvent_chunk + 24)
    b.lo    832f
    ldr     x10, [x24]
    mov     x11, #(536 + 368)
    MOVQ    x12, FCU_JSON_ATTRIBUTES + 368
    cmp     x23, #0
    csel    x11, x11, x12, eq
    add     x9, x11, #512
    cmp     x10, x9
    b.lo    832f
    sub     x10, x10, x11
    str     x10, [x24]
    add     x22, x24, x10
    sub     x13, x11, #368
    str     x13, [sp, #(L + 8)]
    mov     x11, #24
    stp     x13, x11, [x22]
    str     xzr, [x22, #16]
    mov     x9, #280
    add     x12, x22, x13
    stp     x9, x11, [x12]
    str     xzr, [x12, #16]
    mov     x9, #88
    add     x12, x12, #280
    stp     x9, x11, [x12]
    ldr     x2, [x19, #Node_engine_host_len]
    str     x2, [x12, #16]
    add     x0, x12, #24
    add     x1, x19, #Node_engine_host
    bl      lantern_copy
    add     x0, sp, #(L + 96)
    mov     x1, x23
    add     x2, x21, #NodeAction_arg
    mov     x3, x22
    mov     x15, x28
    FORK_CALL_BELLATRIX engine_forkchoice_updated
    cbnz    x0, 85f
    ldr     x9, [x19, #Node_time_ms]        /* the JWT at the time in seconds */
    mov     x10, #1000
    udiv    x9, x9, x10
    str     x9, [sp, #L]
    add     x0, x19, #Node_jwt_secret
    add     x1, sp, #L
    mov     x2, x24
    ldr     x3, [sp, #(L + 8)]
    add     x3, x22, x3
    bl      lantern_jwt_token
    cbnz    x0, 85f
    add     x3, x25, #NodeEvent_chunk       /* the HTTP request after the WORK_DONE fields */
    sub     x9, x26, #NodeEvent_chunk
    mov     x10, #24
    stp     x9, x10, [x3]
    str     xzr, [x3, #16]
    ldr     x1, [sp, #(L + 8)]
    add     x1, x22, x1
    add     x0, x1, #280
    mov     x2, x22
    bl      lantern_http_post
    cbnz    x0, 85f
    str     x27, [x24]
    add     x27, x25, #NodeEvent_chunk
84: ldr     x9, [x27, #16]                  /* the sizes of the list and the event */
    add     x9, x9, #(24 + 7)
    and     x9, x9, #~7
    str     x9, [x27]
    add     x9, x9, #NodeEvent_chunk
    str     x9, [x25]
    ldr     x10, [x21, #NodeAction_work_kind]   /* a preparation with 2 in target: the payload_attributes text after it */
    cmp     x10, #NODE_WORK_PREPARE_PAYLOAD
    b.ne    841f
    ldr     x10, [x21, #NodeAction_target]
    tbz     x10, #1, 841f
    add     x0, x25, x9
    sub     x10, x26, x9
    and     x10, x10, #~7
    cmp     x10, #64
    b.lo    842f
    mov     x11, #24
    stp     x10, x11, [x0]
    str     xzr, [x0, #16]
    ldr     x1, [sp, #(L + 32)]
    mov     x2, x23
    ldr     x3, [x25, #NodeEvent_index]
    ADDQ    x4, x19, Node_payload_root
    add     x5, sp, #(L + 96)
    mov     x15, x28
    bl      lantern_api_payload_event_text
    cbnz    x0, 842f
    ldr     x9, [x25]
    add     x10, x25, x9
    ldr     x11, [x10, #16]
    add     x11, x11, #(24 + 7)
    and     x11, x11, #~7
    str     x11, [x10]
    add     x9, x9, x11
    str     x9, [x25]
841: mov    x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
842: mov    x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
85: str     x27, [x24]                      /* a status, with the scratch's size back */
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
832: str    x27, [x24]                      /* too little room, with the scratch's size back */
    mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
86: mov     x9, #LANTERN_NO_PAYLOAD
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
87: mov     x9, #LANTERN_INVALID_UNKNOWN_BLOCK
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
830: cmp    x9, #NODE_WORK_PREPARE_PAYLOAD
    b.ne    890f
    cbz     x22, 837f                       /* PREPARE_PAYLOAD: of the fork of the state's slot; the state at L+32 */
    str     xzr, [x25, #NodeEvent_checkpoint]   /* the NodePrepare's full in gloas, else 0 */
    str     x22, [sp, #(L + 32)]
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x28, x0
    cmp     x28, #FORK_BELLATRIX
    b.lo    836f
    mov     x0, x22                         /* the proposer: (state, out) in fulu, (state, scratch, out) before */
    add     x2, sp, #(L + 16)
    cmp     x28, #FORK_FULU
    csel    x1, x2, x24, hs
    mov     x15, x28
    FORK_CALL get_beacon_proposer_index
    cbnz    x0, 838f
    ldr     x9, [sp, #(L + 16)]
    str     x9, [x25, #NodeEvent_index]
    ldr     x10, [x22, #NODE_STATE_SLOT]    /* its fee recipient: an entry past the state's epoch */
    mov     x11, #SLOTS_PER_EPOCH
    udiv    x10, x10, x11
    PART    x12, x13, x19, Node_proposers
833: cbz    x13, 8335f
    ldr     x14, [x12, #NodeProposer_validator_index]
    ldr     x15, [x12, #NodeProposer_until_epoch]
    cmp     x14, x9
    ccmp    x15, x10, #0, eq
    b.hi    834f
    add     x12, x12, #NodeProposer__mem
    sub     x13, x13, #1
    b       833b
834: str    x12, [sp, #(L + 24)]
    b       8336f
8335: ldr   x9, [x21, #NodeAction_target]    /* forced (1): a fee recipient of zero bytes, at L+40 */
    tbz     x9, #0, 836f
    stp     xzr, xzr, [sp, #(L + 40)]
    str     xzr, [sp, #(L + 56)]
    add     x12, sp, #(L + 24)
    str     x12, [sp, #(L + 24)]
8336:
    ADDQ    x0, x19, Node_payload_root      /* the ForkchoiceState: the parent's hash (gloas: below), safe (justified), finalized */
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    839f
    stp     x0, x1, [sp, #(L + 72)]         /* the parent's node index and BlockNode */
    mov     x0, x1
    mov     x1, #1
    add     x2, sp, #(L + 96)
    NODE_EL_HASH
    add     x0, x20, #(Store_justified_checkpoint + 8)
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    839f
    mov     x0, x1
    mov     x1, #0
    add     x2, sp, #(L + 128)
    NODE_EL_HASH
    add     x0, x20, #(Store_finalized_checkpoint + 8)
    bl      lantern_node_store_find
    cmn     x0, #1
    b.eq    839f
    mov     x0, x1
    mov     x1, #0
    add     x2, sp, #(L + 160)
    NODE_EL_HASH
    cmp     x28, #FORK_GLOAS
    b.hs    8337f
    /* a parent of no payload: no call */
    ldp     x9, x10, [sp, #(L + 96)]
    ldp     x11, x12, [sp, #(L + 112)]
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x0, x9, x11
    cbz     x0, 836f
8337: ldr   x27, [x24]                      /* the attributes, then a NodePrepare, at the end of scratch */
    MOVQ    x9, PAYLOAD_ATTRIBUTES_ROOM + NodePrepare__mem + 512
    cmp     x27, x9
    b.lo    832b
    MOVQ    x9, PAYLOAD_ATTRIBUTES_ROOM + NodePrepare__mem
    sub     x10, x27, x9
    str     x10, [x24]
    add     x9, x24, x10
    MOVQ    x10, PAYLOAD_ATTRIBUTES_ROOM
    add     x10, x9, x10
    str     x10, [sp, #(L + 88)]
    str     xzr, [x10, #NodePrepare_full]
    ldr     x11, [sp, #(L + 24)]            /* the proposer's fee recipient, then 4 zero bytes */
    add     x11, x11, #NodeProposer_fee_recipient
    ldp     x12, x13, [x11]
    ldr     w14, [x11, #16]
    stp     x12, x13, [x10, #NodePrepare_fee_recipient]
    str     x14, [x10, #(NodePrepare_fee_recipient + 16)]
    cmp     x28, #FORK_GLOAS
    b.hs    8338f
    mov     x0, x22                         /* before gloas: get_payload_attributes(state, preferences, config, scratch, out) */
    add     x1, x10, #NodePrepare_fee_recipient
    add     x2, x19, #Node_config
    mov     x3, x24
    mov     x4, x9
    mov     x5, #0
    mov     x15, x28
    FORK_CALL_BELLATRIX get_payload_attributes
    b       8339f
8338: MOVQ  x11, PREPARE_EVENT_ROOM          /* gloas: the event's room first, as the call changes the state */
    cmp     x26, x11
    b.lo    832b
    ldr     x11, [sp, #(L + 72)]            /* lantern_node_payload_attributes; the head: the parent's node, FULL with 4 in target */
    str     x11, [x10, #NodePrepare_head]
    ldr     x11, [x21, #NodeAction_target]
    tst     x11, #4
    mov     x12, #PAYLOAD_STATUS_EMPTY
    mov     x13, #PAYLOAD_STATUS_FULL
    csel    x12, x13, x12, ne
    str     x12, [x10, #(NodePrepare_head + 8)]
    ldr     x11, [sp, #(L + 64)]
    str     x11, [x10, #NodePrepare_seen]
    mov     x0, x20
    mov     x1, x10
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
    mov     x5, x9
    CALL_GLOBAL lantern_gloas_node_payload_attributes
8339: cbz   x0, 8340f
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    835f
    str     x27, [x24]
    b       838f
8340: ldr   x23, [sp, #(L + 88)]             /* the attributes */
    MOVQ    x9, PAYLOAD_ATTRIBUTES_ROOM
    sub     x23, x23, x9
    cmp     x28, #FORK_GLOAS
    b.lo    831b
    ldr     x0, [sp, #(L + 80)]             /* gloas: the parent's hash, of its payload on full */
    ldr     x1, [sp, #(L + 88)]
    ldr     x1, [x1, #NodePrepare_full]
    str     x1, [x25, #NodeEvent_checkpoint]
    add     x2, sp, #(L + 96)
    NODE_EL_HASH
    ldp     x9, x10, [sp, #(L + 96)]
    ldp     x11, x12, [sp, #(L + 112)]
    orr     x9, x9, x10
    orr     x11, x11, x12
    orr     x0, x9, x11
    cbnz    x0, 831b
    str     x27, [x24]
    b       836f
838: str    x0, [x25, #NodeEvent_result]     /* a failed check: the result */
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
836: mov    x9, #LANTERN_NO_PAYLOAD
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
837: mov    x0, #LANTERN_INVALID_EVENT
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
835: str    x27, [x24]                      /* a status, with the scratch's size back */
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
839: mov    x9, #LANTERN_INVALID_UNKNOWN_BLOCK
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
890: cmp    x9, #NODE_WORK_PRODUCE_CHECK
    b.ne    8410f
    cbz     x22, 837b                       /* PRODUCE_CHECK: lantern_node_produce_check of the request in the entry's cursor */
    cbz     x23, 8402f                      /* with data (produceBlockV4): first its BuilderConfig at NodeEvent_chunk, JSON with arg 0 */
    cmp     x26, #(NodeEvent_chunk + 24)
    b.lo    8419f
    add     x3, x25, #NodeEvent_chunk
    sub     x9, x26, #NodeEvent_chunk
    mov     x10, #24
    stp     x9, x10, [x3]
    str     xzr, [x3, #16]
    mov     x0, x23
    ldr     x1, [x21, #NodeAction_arg]
    eor     x1, x1, #1
    mov     x2, x24
    CALL_GLOBAL lantern_gloas_node_builder_config
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8401f
    cbz     x0, 8403f
    str     x0, [x25, #NodeEvent_result]    /* no BuilderConfig: LANTERN_INVALID_ENCODING */
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8403: add   x9, x25, #NodeEvent_chunk       /* the sizes of the list and the event */
    ldr     x10, [x9, #16]
    add     x10, x10, #(24 + 7)
    and     x10, x10, #~7
    str     x10, [x9]
    add     x10, x10, #NodeEvent_chunk
    str     x10, [x25]
8402: ldr   x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    ldr     x9, [x21, #NodeAction_target]
    PART    x10, x11, x19, Node_api
    cmp     x9, x11
    b.hs    837b
    mov     x11, #NodeApi__mem
    madd    x1, x9, x11, x10
    add     x1, x1, #NodeApi_cursor
    mov     x0, x22
    mov     x2, x24
    add     x3, x25, #NodeEvent_root        /* the proposer, then the health */
    FORK_CALL node_produce_check
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8401f
    str     x0, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
8401: LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8410: cmp   x9, #NODE_WORK_GET_PAYLOAD
    b.ne    8420f
    ldr     x9, [x21, #NodeAction_target]   /* GET_PAYLOAD: engine_getPayload of the fork of the entry's slot */
    PART    x10, x11, x19, Node_api
    cmp     x9, x11
    b.hs    837b
    mov     x11, #NodeApi__mem
    madd    x9, x9, x11, x10
    ldr     x0, [x9, #NodeApi_slot]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x28, x0
    cmp     x26, #(NodeEvent_chunk + 24)
    b.lo    8419f
    ldr     x27, [x24]                      /* at the end of scratch: the JSON (536), the token (280), the host (88) */
    MOVQ    x9, 904 + 512
    cmp     x27, x9
    b.lo    8419f
    sub     x10, x27, #904
    str     x10, [x24]
    add     x22, x24, x10
    mov     x11, #24
    mov     x9, #536
    stp     x9, x11, [x22]
    str     xzr, [x22, #16]
    mov     x9, #280
    add     x12, x22, #536
    stp     x9, x11, [x12]
    str     xzr, [x12, #16]
    mov     x9, #88
    add     x12, x22, #816
    stp     x9, x11, [x12]
    ldr     x2, [x19, #Node_engine_host_len]
    str     x2, [x12, #16]
    add     x0, x22, #(816 + 24)
    add     x1, x19, #Node_engine_host
    bl      lantern_copy
    ADDQ    x0, x19, Node_payload_id
    add     x1, x21, #NodeAction_arg
    mov     x2, x22
    mov     x15, x28
    FORK_CALL_BELLATRIX engine_get_payload
    cbnz    x0, 8418f
    ldr     x9, [x19, #Node_time_ms]        /* the JWT at the time in seconds */
    mov     x10, #1000
    udiv    x9, x9, x10
    str     x9, [sp, #L]
    add     x0, x19, #Node_jwt_secret
    add     x1, sp, #L
    mov     x2, x24
    add     x3, x22, #536
    bl      lantern_jwt_token
    cbnz    x0, 8418f
    add     x3, x25, #NodeEvent_chunk       /* the HTTP request after the WORK_DONE fields */
    sub     x9, x26, #NodeEvent_chunk
    mov     x10, #24
    stp     x9, x10, [x3]
    str     xzr, [x3, #16]
    add     x0, x22, #816
    add     x1, x22, #536
    mov     x2, x22
    bl      lantern_http_post
    cbnz    x0, 8418f
    str     x27, [x24]
    add     x9, x25, #NodeEvent_chunk       /* the sizes of the list and the event */
    ldr     x10, [x9, #16]
    add     x10, x10, #(24 + 7)
    and     x10, x10, #~7
    str     x10, [x9]
    add     x10, x10, #NodeEvent_chunk
    str     x10, [x25]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8418: str   x27, [x24]
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8419: mov   x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8420: cmp   x9, #NODE_WORK_PRODUCE_FOLD
    b.ne    8425f
    cbz     x22, 837b                       /* PRODUCE_FOLD: lantern_node_produce_fold of the pool entry in state_b, into the draft in place */
    ldr     x9, [sp, #(L + 72)]
    cbz     x9, 837b
    cbz     x23, 837b
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x22
    ldr     x1, [sp, #(L + 72)]
    mov     x2, x23
    ldr     x3, [x21, #NodeAction_arg]
    mov     x4, x24
    add     x5, x19, #Node_config
    FORK_CALL node_produce_fold
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8449f
    str     x0, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8425: cmp   x9, #NODE_WORK_PRODUCE_ETH1
    b.ne    8426f
    cbz     x22, 837b                       /* PRODUCE_ETH1: lantern_node_produce_eth1 into the draft, from the snapshot in state_b */
    cbz     x23, 837b
    ldr     x9, [sp, #(L + 72)]
    cbz     x9, 837b
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x22
    mov     x1, x23
    ldr     x2, [sp, #(L + 72)]
    add     x3, x19, #Node_config
    mov     x4, x24
    FORK_CALL node_produce_eth1
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8449f
    str     x0, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8426: cmp   x9, #NODE_WORK_ETH1_CHECK
    b.ne    8427f
    cbz     x22, 837b                       /* ETH1_CHECK: lantern_node_eth1_check, its two words at index and checkpoint */
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x22
    add     x1, sp, #(L + 96)
    FORK_CALL node_eth1_check
    ldp     x9, x10, [sp, #(L + 96)]
    str     x9, [x25, #NodeEvent_index]
    str     x10, [x25, #NodeEvent_checkpoint]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8427: cmp   x9, #NODE_WORK_ARCHIVE_LOAD
    b.ne    8428f
    cbz     x22, 837b                       /* ARCHIVE_LOAD: the state of a Db state record into state_a */
    cbz     x23, 837b
    mov     x0, x22
    ldr     x1, [sp, #(L + 72)]
    mov     x2, x23
    mov     x3, x24
    mov     x4, x19
    bl      lantern_node_run_archive
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8449f
    str     x0, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8428: cmp   x9, #NODE_WORK_CUSTODY
    b.ne    8429f
    cbz     x22, 837b                       /* CUSTODY: lantern_node_custody with the store's epoch, its count at NodeEvent_index */
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (208 + 16))
    mov     x9, #SLOTS_PER_EPOCH
    udiv    x0, x0, x9
    str     x0, [sp, #(L + 96)]
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x22
    mov     x1, x19
    add     x2, sp, #(L + 96)
    add     x3, sp, #(L + 104)
    FORK_CALL node_custody
    cbnz    x0, 838b
    ldr     x9, [sp, #(L + 104)]
    str     x9, [x25, #NodeEvent_index]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8429: cmp   x9, #NODE_WORK_RECONSTRUCT
    b.ne    8430f
    cbz     x23, 837b                       /* RECONSTRUCT: lantern_node_reconstruct of data into state_b */
    ldr     x3, [sp, #(L + 72)]
    cbz     x3, 837b
    mov     x0, x23
    ldr     x1, [sp, #(L + 88)]
    mov     x2, x24
    bl      lantern_node_reconstruct
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8449f
    str     x0, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8430: cmp   x9, #NODE_WORK_PRODUCE_BLOCK
    b.ne    8445f
    cbz     x22, 837b                       /* PRODUCE_BLOCK: lantern_node_produce_block, as a ByteList at NodeEvent_chunk */
    cbz     x23, 837b
    cmp     x26, #(NodeEvent_chunk + 24)
    b.lo    8419b
    add     x9, x25, #NodeEvent_chunk
    sub     x10, x26, #NodeEvent_chunk
    mov     x11, #24
    stp     x10, x11, [x9]
    str     xzr, [x9, #16]
    ldr     x9, [x21, #NodeAction_target]   /* the request: the entry's cursor */
    PART    x10, x11, x19, Node_api
    cmp     x9, x11
    b.hs    837b
    mov     x11, #NodeApi__mem
    madd    x9, x9, x11, x10
    add     x9, x9, #NodeApi_cursor
    str     x9, [sp, #(L + 32)]
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x22
    mov     x1, x23
    ldr     x2, [sp, #(L + 32)]             /* the request */
    add     x3, x19, #Node_config
    ldr     x4, [sp, #(L + 72)]             /* the result: state_b */
    ldr     x5, [sp, #(L + 80)]             /* the bid: state_c */
    mov     x6, x24
    add     x7, x25, #NodeEvent_chunk
    add     x9, x25, #NodeEvent_checkpoint  /* the values: blinded, payload value, block value */
    sub     sp, sp, #16                     /* the ninth argument */
    str     x9, [sp]
    FORK_CALL node_produce_block
    add     sp, sp, #16
8440: cmp   x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8449f
    cbz     x0, 8441f
    str     x0, [x25, #NodeEvent_result]    /* a failed check: the result, no bytes */
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8441: add   x9, x25, #NodeEvent_chunk       /* the sizes of the list and the event */
    ldr     x10, [x9, #16]
    add     x10, x10, #(24 + 7)
    and     x10, x10, #~7
    str     x10, [x9]
    add     x10, x10, #NodeEvent_chunk
    str     x10, [x25]
    mov     x0, #LANTERN_OK
8449: LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8445: cmp   x9, #NODE_WORK_PRODUCE_BID
    b.ne    8450f
    cbz     x22, 837b                       /* PRODUCE_BID: the bid's JSON of the answer, lantern_node_produce_bid as a ByteList at NodeEvent_chunk */
    cbz     x23, 837b
    cmp     x26, #(NodeEvent_chunk + 24)
    b.lo    8419b
    add     x9, x25, #NodeEvent_chunk
    sub     x10, x26, #NodeEvent_chunk
    mov     x11, #24
    stp     x10, x11, [x9]
    str     xzr, [x9, #16]
    ldr     x9, [x21, #NodeAction_target]   /* at L+96: the request (the entry's cursor), the config */
    PART    x10, x11, x19, Node_api
    cmp     x9, x11
    b.hs    837b
    mov     x11, #NodeApi__mem
    madd    x9, x9, x11, x10
    add     x9, x9, #NodeApi_cursor
    add     x10, x19, #Node_config
    stp     x9, x10, [sp, #(L + 96)]
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    str     x0, [sp, #(L + 152)]
    ldr     x9, [x24]                       /* the scratch's size, back after the call */
    str     x9, [sp, #(L + 160)]
    mov     x2, x0
    mov     x0, x23
    mov     x1, x24
    bl      lantern_node_bid_data
    cbnz    x0, 8446f
    add     x9, sp, #(L + 168)              /* a ByteList view of the data's text */
    sub     x10, x1, x9
    add     x11, x10, x2
    stp     x11, x10, [x9]
    str     x2, [x9, #16]
    ldr     x15, [sp, #(L + 152)]
    mov     x0, x22
    add     x1, sp, #(L + 168)
    ldp     x2, x3, [sp, #(L + 96)]
    mov     x4, x24
    add     x5, x25, #NodeEvent_chunk
    FORK_CALL node_produce_bid
8446: ldr   x9, [sp, #(L + 160)]
    str     x9, [x24]
    b       8440b
8450: cmp   x9, #NODE_WORK_PUBLISH_DECODE
    b.ne    8460f
    cbz     x23, 837b                       /* PUBLISH_DECODE: lantern_node_publish_decode, the block as a ByteList at NodeEvent_chunk */
    cmp     x26, #(NodeEvent_chunk + 24)
    b.lo    8419b
    add     x9, x25, #NodeEvent_chunk
    sub     x10, x26, #NodeEvent_chunk
    mov     x11, #24
    stp     x10, x11, [x9]
    str     xzr, [x9, #16]
    ldr     x9, [x21, #NodeAction_arg]
    and     x15, x9, #255
    ubfx    x10, x9, #8, #1
    eor     x1, x10, #1                     /* JSON without the SSZ bit, + 2 for a blinded block, 4 an envelope, 8 its Contents */
    ubfx    x10, x9, #9, #3
    orr     x1, x1, x10, lsl #1
    mov     x0, x23
    mov     x2, x24
    add     x3, x25, #NodeEvent_chunk
    add     x4, sp, #(L + 96)               /* facts: the slot, the blob count, 0, a blinded block's root */
    FORK_CALL node_publish_decode
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8449b
    cbnz    x0, 8458f
    ldr     x9, [sp, #(L + 96)]
    str     x9, [x25, #NodeEvent_index]
    ldr     x9, [sp, #(L + 104)]
    str     x9, [x25, #NodeEvent_checkpoint]
    ldr     x9, [x21, #NodeAction_arg]      /* its root: a blinded block's or an envelope's beacon_block_root from the decode */
    tst     x9, #(3 << 9)
    b.eq    8457f
    add     x0, x25, #NodeEvent_root
    add     x1, sp, #(L + 120)
    COPY32  x0, x1
    b       8441b
8457: and   x15, x9, #255
    add     x0, x25, #NodeEvent_chunk
    mov     x1, x24
    add     x2, x25, #NodeEvent_root
    add     x3, sp, #(L + 112)
    add     x4, sp, #(L + 120)
    add     x5, x25, #NodeEvent_hash
    FORK_CALL node_block_root
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8449b
    cbnz    x0, 8458f
    ldr     x0, [sp, #(L + 112)]
    cbnz    x0, 8458f
    ldr     x9, [sp, #(L + 120)]            /* the blob count: the body's commitments; gloas: its bid's */
    str     x9, [x25, #NodeEvent_checkpoint]
    b       8441b
8458: str   x0, [x25, #NodeEvent_result]    /* a failed check: the result, no bytes */
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8460: cmp   x9, #NODE_WORK_PUBLISH_CHECK
    b.ne    8470f
    cbz     x22, 837b                       /* PUBLISH_CHECK: lantern_node_publish_check, then the block's bytes at NodeEvent_chunk */
    cbz     x23, 837b
    ldr     x9, [sp, #(L + 80)]
    cbz     x9, 837b
    ldr     x10, [x23, #16]
    ldr     x11, [x21, #NodeAction_arg]     /* a blinded block: room for its JSON and a cursor */
    tbz     x11, #8, 8461f
    lsl     x10, x10, #2
    MOVQ    x12, 4096 + JSON_CURSOR_SIZE
    add     x10, x10, x12
8461: add   x10, x10, #(NodeEvent_chunk + 24 + 7)
    cmp     x26, x10
    b.lo    8419b
    ldr     x10, [sp, #(L + 64)]            /* a NodeGossip at L+96, to subnet: seen, store, head, proposer, */
    stp     x10, x20, [sp, #(L + 96 + NodeGossip_seen)]  /* justified, settings, config, time_ms, topic, subnet */
    stp     x9, x22, [sp, #(L + 96 + NodeGossip_head)]
    ldr     x10, [sp, #(L + 88)]
    stp     xzr, x10, [sp, #(L + 96 + NodeGossip_justified)]
    add     x10, x19, #Node_config
    str     x10, [sp, #(L + 96 + NodeGossip_config)]
    ldr     x10, [x19, #Node_time_ms]
    str     x10, [sp, #(L + 96 + NodeGossip_time_ms)]
    stp     xzr, xzr, [sp, #(L + 96 + NodeGossip_topic)]
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    add     x9, sp, #(L + 96)               /* the NodeGossip: each input its own argument */
    ldr     x10, [sp, #(L + 72)]            /* the sidecars */
    ldr     x11, [x21, #NodeAction_arg]     /* the level */
    sub     sp, sp, #32                     /* the ninth to twelfth arguments: block, sidecars, level, scratch */
    stp     x23, x10, [sp]
    stp     x11, x24, [sp, #16]
    ldp     x0, x1, [x9, #NodeGossip_seen]
    add     x2, x9, #NodeGossip_time_ms
    ldp     x3, x4, [x9, #NodeGossip_head]
    ldp     x5, x6, [x9, #NodeGossip_justified]
    ldr     x7, [x9, #NodeGossip_config]
    FORK_CALL node_publish_check
    add     sp, sp, #32
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8449b
    cbnz    x0, 8458b
    ldr     x9, [x21, #NodeAction_arg]
    tbnz    x9, #8, 8462f
    add     x9, x25, #NodeEvent_chunk       /* the block's bytes */
    sub     x10, x26, #NodeEvent_chunk
    mov     x11, #24
    stp     x10, x11, [x9]
    ldr     x2, [x23, #16]
    str     x2, [x9, #16]
    add     x0, x9, #24
    ldr     x10, [x23, #8]
    add     x1, x23, x10
    bl      lantern_copy
    b       8441b
8462: MOVQ  x9, JSON_CURSOR_SIZE            /* a blinded block: its JSON, the cursor at the end of the event */
    sub     x10, x26, x9
    and     x10, x10, #~7
    add     x10, x25, x10
    str     x10, [sp, #(L + 176)]
    mov     x0, x10
    MOVQ    x1, JSON_CURSOR_SIZE
    ZERO_SPAN x0, x1, (L + 208)
    add     x9, x25, #NodeEvent_chunk
    ldr     x10, [sp, #(L + 176)]
    sub     x10, x10, x9
    mov     x11, #24
    stp     x10, x11, [x9]
    str     xzr, [x9, #16]
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, #NODE_JSON_BLINDED_BLOCK
    mov     x1, x23
    ldr     x2, [sp, #(L + 176)]
    add     x3, x25, #NodeEvent_chunk
    FORK_CALL node_json
    cbz     x0, 8441b
    mov     x0, #LANTERN_INVALID_ENCODING
    b       8458b
8470: cmp   x9, #NODE_WORK_PUBLISH_SIDECARS
    b.ne    8480f
    cbz     x23, 837b                       /* PUBLISH_SIDECARS: lantern_node_publish_sidecars of the fork arg & 255, into state_b */
    ldr     x3, [sp, #(L + 72)]
    cbz     x3, 837b
    ldr     x9, [x21, #NodeAction_arg]
    and     x15, x9, #255
    ubfx    x10, x9, #12, #1                /* + 2 with bit 12: the BlockContents of the produce cache */
    ubfx    x9, x9, #8, #1
    eor     x1, x9, #1                      /* JSON without the SSZ bit */
    orr     x1, x1, x10, lsl #1
    mov     x0, x23
    mov     x2, x24
    cmp     x15, #FORK_DENEB
    b.lo    837b
    cmp     x15, #FORK_ELECTRA
    b.hs    8471f
    CALL_GLOBAL lantern_deneb_node_publish_sidecars
    b       8473f
8471: cmp   x15, #FORK_FULU
    b.hs    8472f
    CALL_GLOBAL lantern_electra_node_publish_sidecars
    b       8473f
8472: cmp   x15, #FORK_GLOAS
    b.hs    8474f
    CALL_GLOBAL lantern_fulu_node_publish_sidecars
    b       8473f
8474: CALL_GLOBAL lantern_gloas_node_publish_sidecars
8473: cmp   x0, #LANTERN_BUFFER_TOO_SMALL
    b.eq    8449b
    cbnz    x0, 8458b
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8480: cmp   x9, #NODE_WORK_PUBLISH_SIDECAR
    b.ne    8490f
    ldr     x10, [sp, #(L + 72)]            /* PUBLISH_SIDECAR: the sidecar arg of state_b, as a ByteList at NodeEvent_chunk */
    cbz     x10, 837b
    ldr     x11, [x21, #NodeAction_arg]
    ldp     x12, x13, [x10, #8]
    add     x12, x10, x12                   /* the first sidecar's ByteList */
    add     x13, x12, x13                   /* their end */
8481: cmp   x12, x13
    b.hs    8483f
    cbz     x11, 8482f
    ldr     x14, [x12]
    add     x12, x12, x14
    sub     x11, x11, #1
    b       8481b
8482: ldr   x14, [x12, #16]                 /* its length */
    add     x15, x14, #(NodeEvent_chunk + 24 + 7)
    cmp     x26, x15
    b.lo    8419b
    ldr     x9, [x21, #NodeAction_target]   /* its block's root and slot: the entry's, or with no entry the reconstruction's */
    cmn     x9, #1
    b.ne    8484f
    add     x0, x25, #NodeEvent_root
    ADDQ    x1, x19, Node_recon_root
    COPY32  x0, x1
    LDQ     x10, x19, Node_recon_slot
    str     x10, [x25, #NodeEvent_checkpoint]
    b       8485f
8484: PART  x10, x11, x19, Node_api
    cmp     x9, x11
    b.hs    837b
    mov     x11, #NodeApi__mem
    madd    x9, x9, x11, x10
    add     x0, x25, #NodeEvent_root
    add     x1, x9, #NodeApi_root
    COPY32  x0, x1
    ldr     x10, [x9, #NodeApi_slot]
    str     x10, [x25, #NodeEvent_checkpoint]
8485:
    ldr     x10, [x12, #8]                  /* its index: the u64 at byte 0 of its bytes */
    ldr     x10, [x12, x10]
    str     x10, [x25, #NodeEvent_index]
    add     x9, x25, #NodeEvent_chunk
    sub     x10, x26, #NodeEvent_chunk
    mov     x11, #24
    stp     x10, x11, [x9]
    str     x14, [x9, #16]
    add     x0, x9, #24
    ldr     x1, [x12, #8]
    add     x1, x12, x1
    mov     x2, x14
    bl      lantern_copy
    b       8441b
8483: mov   x0, #LANTERN_INVALID_EVENT      /* past the last */
    b       8458b
8490:
89: cmp     x9, #NODE_WORK_SLOTS
    b.ne    90f
    ldr     x0, [x22, #NODE_STATE_SLOT]     /* SLOTS: process_slots of the fork of the state's slot, to arg */
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    mov     x0, x22
    add     x1, x21, #NodeAction_arg
    add     x2, x19, #Node_config
    mov     x3, x24
    add     x4, x25, #NodeEvent_result
    FORK_CALL process_slots
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
90: cmp     x9, #NODE_WORK_UPGRADE
    b.ne    97f
    ldr     x15, [x21, #NodeAction_arg]     /* UPGRADE: node_upgrade of the fork arg, of a state at its first slot */
    cmp     x15, #FORK_ALTAIR
    b.lo    19b
    cmp     x15, #FORK_GLOAS
    b.hi    19b
    add     x9, x19, #Node_config
    add     x9, x9, x15, lsl #4
    ldr     x9, [x9]
    mov     x10, #SLOTS_PER_EPOCH
    umulh   x11, x9, x10
    cbnz    x11, 19b
    mul     x9, x9, x10
    ldr     x10, [x22, #NODE_STATE_SLOT]
    cmp     x9, x10
    b.ne    19b
    mov     x0, x22
    ADDRESS x1, node_upgrade_room
    add     x2, x19, #Node_config
    mov     x3, x24
    ldr     x4, [sp, #(L + 72)]
    FORK_CALL node_upgrade
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
97: cmp     x9, #NODE_WORK_REPLAY
    b.ne    971f
    ldr     x9, [x23, #16]                  /* REPLAY: node_replay of the fork of the block's slot, of a state of that fork */
    cmp     x9, #(100 + 84)
    b.lo    18b
    ldr     x9, [x23, #8]
    add     x9, x23, x9
    ldr     x0, [x9, #100]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x28, x0
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x28
    b.ne    19b
    mov     x15, x28
    mov     x0, x23
    mov     x1, x22
    add     x2, x19, #Node_config
    mov     x3, x24
    add     x4, x25, #NodeEvent_result
    FORK_CALL node_replay
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
971: cmp    x9, #NODE_WORK_BLOCK_ATTESTATION
    ccmp    x9, #NODE_WORK_BLOCK_SLASHING, #4, ne
    ccmp    x9, #NODE_WORK_GOSSIP_VOTE, #4, ne
    b.ne    974f
    mov     x0, x9                          /* BLOCK_ATTESTATION, BLOCK_SLASHING */
    bl      lantern_node_run_vote
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
974: cmp    x9, #NODE_WORK_BACKFILL
    b.ne    975f
    ldr     x9, [x23, #16]                  /* BACKFILL: its root, then the signature with state_a */
    cmp     x9, #(100 + 84)
    b.lo    18b
    cbz     x22, 19b
    mov     x0, x23
    mov     x1, x22
    mov     x2, x24
    mov     x3, x25
    bl      lantern_node_run_backfill
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
975: cmp    x9, #NODE_WORK_API_ENCODE
    b.ne    976f
    mov     x0, x19                         /* API_ENCODE: the response of an answer; the seen in x8 */
    mov     x1, x20
    mov     x2, x21
    mov     x3, x22
    mov     x4, x23
    mov     x5, x24
    mov     x6, x25
    mov     x7, x26
    add     x8, sp, #(L + 64)               /* the seen, state_b and state_c */
    bl      lantern_node_api_run
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
976: cmp    x9, #NODE_WORK_API_CHUNK
    b.ne    977f
    mov     x0, x19                         /* API_CHUNK: the next chunk of a stream */
    mov     x1, x21
    mov     x2, x23
    mov     x3, x24
    mov     x4, x25
    mov     x5, x26
    mov     x6, x22
    bl      lantern_node_api_chunk_run
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
977: cmp    x9, #NODE_WORK_API_EVENT
    b.ne    978f
    mov     x0, x19                         /* API_EVENT: the text of an event */
    mov     x1, x21
    mov     x2, x22
    mov     x3, x23
    mov     x4, x24
    mov     x5, x25
    mov     x6, x26
    ldr     x7, [sp, #(L + 80)]
    bl      lantern_node_api_event_run
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
978: cmp    x9, #NODE_WORK_API_SUBMIT
    b.ne    979f
    mov     x0, x19                         /* API_SUBMIT: the operations of a body, checked */
    mov     x1, x20
    ldr     x2, [sp, #(L + 64)]
    mov     x3, x21
    mov     x4, x22
    mov     x5, x23
    mov     x6, x24
    mov     x7, x25
    mov     x8, x26
    bl      lantern_node_api_submit_run
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
979: cmp    x9, #NODE_WORK_POOL_CHECK
    b.ne    9780f
    cbz     x22, 8f                         /* POOL_CHECK: the gossip validation of the bytes, with an empty Seen */
    cbz     x23, 8f
    ldr     x9, [x21, #NodeAction_arg]
    cmp     x9, #GOSSIP_VOLUNTARY_EXIT
    ccmp    x9, #GOSSIP_PROPOSER_SLASHING, #4, ne
    ccmp    x9, #GOSSIP_ATTESTER_SLASHING, #4, ne
    ccmp    x9, #GOSSIP_BLS_TO_EXECUTION_CHANGE, #4, ne
    b.ne    8f
    ldr     x9, [x23, #16]                  /* its SeenRoom: a key for each 8 bytes, and 1 */
    lsr     x9, x9, #3
    add     x9, x9, #1
    stp     x9, xzr, [sp, #(L + 16)]
    stp     xzr, xzr, [sp, #(L + 32)]
    str     xzr, [sp, #(L + 48)]
    add     x0, sp, #(L + 16)
    add     x1, sp, #L
    bl      lantern_seen_size
    cbnz    x0, 9781f
    ldr     x9, [x24]                       /* the Seen at the end of scratch, with LANTERN_SCRATCH_FIXED before it */
    str     x9, [sp, #(L + 8)]
    ldr     x10, [sp, #L]
    subs    x11, x9, x10
    b.lo    9781f
    MOVQ    x12, LANTERN_SCRATCH_FIXED + 8
    cmp     x11, x12
    b.lo    9781f
    and     x11, x11, #~7
    str     x11, [x24]
    add     x27, x24, x11
    str     x10, [x27]
    add     x0, sp, #(L + 16)
    mov     x1, x27
    bl      lantern_seen_init
    cbnz    x0, 9782f
    mov     x0, x20
    NODE_CURRENT_SLOT (L + (208 + 16))
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    mov     x28, x0
    ldr     x0, [x22, #NODE_STATE_SLOT]     /* a head state of another fork: IGNORE, as for gossip */
    add     x1, x19, #Node_config
    NODE_FORK (L + ((208 + 16) + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x28
    b.ne    9782f
    str     x27, [sp, #(L + 96 + NodeGossip_seen)]
    str     x20, [sp, #(L + 96 + NodeGossip_store)]
    ldr     x9, [x19, #Node_time_ms]
    str     x9, [sp, #(L + 96 + NodeGossip_time_ms)]
    ldr     x9, [x21, #NodeAction_arg]
    str     x9, [sp, #(L + 96 + NodeGossip_topic)]
    str     xzr, [sp, #(L + 96 + NodeGossip_subnet)]
    str     x22, [sp, #(L + 96 + NodeGossip_head)]
    str     xzr, [sp, #(L + 96 + NodeGossip_proposer)]
    str     xzr, [sp, #(L + 96 + NodeGossip_justified)]
    str     xzr, [sp, #(L + 96 + NodeGossip_settings)]
    add     x9, x19, #Node_config
    str     x9, [sp, #(L + 96 + NodeGossip_config)]
    mov     x15, x28
    add     x9, sp, #(L + 96)               /* the NodeGossip: each input its own argument */
    sub     sp, sp, #48                     /* the ninth to thirteenth arguments: data, scratch, result, root, index */
    stp     x23, x24, [sp]
    add     x10, x25, #NodeEvent_result
    add     x11, x25, #NodeEvent_root
    stp     x10, x11, [sp, #16]
    add     x10, x25, #NodeEvent_index
    str     x10, [sp, #32]
    ldp     x0, x1, [x9, #NodeGossip_seen]
    add     x2, x9, #NodeGossip_time_ms
    ldp     x3, x4, [x9, #NodeGossip_head]
    ldp     x5, x6, [x9, #NodeGossip_justified]
    ldr     x7, [x9, #NodeGossip_config]
    FORK_CALL node_gossip
    add     sp, sp, #48
    ldr     x9, [sp, #(L + 8)]              /* scratch whole again; a short one: IGNORE */
    str     x9, [x24]
    cbz     x0, 9783f
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.ne    9784f
    b       9781f
9782: ldr   x9, [sp, #(L + 8)]
    str     x9, [x24]
9781: mov   x9, #LANTERN_GOSSIP_IGNORE
    str     x9, [x25, #NodeEvent_result]
9783: mov   x0, #LANTERN_OK
9784: LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
9780: cmp   x9, #NODE_WORK_API_LOOKUP
    b.ne    8f
    mov     x0, x19                         /* API_LOOKUP: the slot of a state root */
    mov     x1, x21
    mov     x2, x22
    mov     x3, x24
    mov     x4, x25
    bl      lantern_node_api_lookup_run
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
8:  mov     x0, #LANTERN_INVALID_EVENT
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
7:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + (208 + 16) + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_run

/* Normalize both list-reader results into the event view at NodeEvent_root.
 * The all-ones sentinel denotes an unavailable list. */
LOCAL_FUNCTION lantern_node_vote_counts
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    cmn     x9, #1
    csel    x9, xzr, x9, eq
    cmn     x10, #1
    csel    x10, xzr, x10, eq
    str     x9, [x1]
    str     x10, [x1, #(NodeEvent_index - NodeEvent_root)]
    mov     x0, #0
    ret
END_FUNCTION lantern_node_vote_counts

/*
 * The BLOCK_ATTESTATION or BLOCK_SLASHING work x0 of lantern_node_run (node.md): the item at
 * index arg of the block's body, as a ByteList at the end of scratch, then node_attestation with
 * is_from_block 1 of the fork of its slot, or node_attester_slashing of the fork of the store's
 * slot. The run's x19 node, x20 store, x21 work, x22 state_a, x23 data, x24 scratch, x25 event.
 * x26 the kind, x27 the scratch size, x28 the ByteList. Locals: L is_from_block.
 */
LOCAL_FUNCTION lantern_node_run_vote
    ENTER (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
    mov     x26, x0
    ldr     x27, [x24]
    cmp     x26, #NODE_WORK_GOSSIP_VOTE
    b.ne    1f
    mov     x0, x23                         /* GOSSIP_VOTE: the aggregate */
    add     x1, sp, #(L + 16)
    bl      lantern_node_aggregate
    cbnz    x0, 7f
    ldr     x1, [sp, #(L + 16)]
    ldr     x2, [sp, #(L + 24)]
    add     x1, x23, x1
    b       2f
1:  cmp     x26, #NODE_WORK_BLOCK_ATTESTATION
    cset    x9, eq
    lsl     x9, x9, #2
    ldr     x10, [x21, #NodeAction_arg]
    stp     x9, x10, [sp, #L]
    mov     x0, x23
    add     x1, sp, #L
    add     x2, sp, #(L + 16)
    bl      lantern_node_body_item
    cbnz    x0, 7f
    ldp     x1, x2, [sp, #(L + 24)]
    add     x1, x23, x1
2:  cbz     x2, 7f
    add     x9, x2, #(24 + 7)               /* the ByteList at the end of scratch */
    and     x9, x9, #~7
    subs    x10, x27, x9
    b.lo    8f
    str     x10, [x24]
    add     x28, x24, x10
    mov     x11, #24
    stp     x9, x11, [x28]
    str     x2, [x28, #16]
    add     x0, x28, #24
    bl      lantern_copy
    cmp     x26, #NODE_WORK_BLOCK_SLASHING
    b.eq    3f
    ldr     x9, [x28, #16]                  /* ATTESTATION: the fork of its slot */
    cmp     x9, #(4 + 128 + 96)
    b.lo    61f
    ldr     x0, [x28, #(24 + 4)]
    add     x1, x19, #Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    cmp     x26, #NODE_WORK_BLOCK_ATTESTATION   /* is_from_block: 1 for a block's, 0 for an aggregate's */
    cset    x9, eq
    str     x9, [sp, #L]
    mov     x0, x20
    mov     x1, x28
    add     x2, sp, #L
    mov     x3, x22
    mov     x4, x24
    add     x5, x25, #NodeEvent_result
    add     x6, x25, #NodeEvent_checkpoint
    FORK_CALL node_attestation
    b       9f
3:  mov     x0, x20                         /* SLASHING: the fork of the store's slot, a state of it */
    NODE_CURRENT_SLOT (L + 16)
    add     x1, x19, #Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    mov     x15, x0
    cbz     x22, 63f                        /* no post-state of the justified root */
    ldr     x0, [x22, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK (L + (16 + NODE_CURRENT_SLOT_BYTES))
    cmp     x0, x15
    b.ne    62f
4:  mov     x0, x20
    mov     x1, x28
    mov     x2, x22
    mov     x3, x24
    add     x4, x25, #NodeEvent_result
    FORK_CALL node_attester_slashing
    b       9f
61: mov     x9, #LANTERN_INVALID_ENCODING
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    b       9f
62: mov     x9, #LANTERN_GOSSIP_IGNORE
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    b       9f
63: mov     x9, #LANTERN_NEED_JUSTIFIED_STATE
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    b       9f
7:  mov     x9, #LANTERN_INVALID_ENCODING   /* no such item */
    str     x9, [x25, #NodeEvent_result]
    mov     x0, #LANTERN_OK
    LEAVE (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    LEAVE (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
9:  str     x27, [x24]
    LEAVE (NODE_FORK_LOCALS + 16 + NODE_CURRENT_SLOT_BYTES)
END_FUNCTION lantern_node_run_vote

/*
 * The BACKFILL work (node.md): node_block_root of the fork of the block's slot of data x0, its
 * root at NodeEvent_root of the event x3; then, for LANTERN_VALID, node_backfill of the fork of the
 * slot of the state x1, with scratch x2. x20 data, x21 state, x22 scratch, x23 event. Apart from
 * lantern_node_run, as FORK_CALL takes the labels 81 to 89.
 */
LOCAL_FUNCTION lantern_node_run_backfill
    ENTER NODE_FORK_LOCALS
    mov     x20, x0
    mov     x21, x1
    mov     x22, x2
    mov     x23, x3
    ldr     x9, [x20, #8]
    add     x9, x20, x9
    ldr     x0, [x9, #100]
    add     x1, x19, #Node_config
    NODE_FORK L
    mov     x15, x0
    mov     x0, x20
    mov     x1, x22
    add     x2, x23, #NodeEvent_root
    add     x3, x23, #NodeEvent_result
    add     x4, x23, #NodeEvent_index
    add     x5, x23, #NodeEvent_hash
    FORK_CALL node_block_root
    cbnz    x0, 1f
    ldr     x9, [x23, #NodeEvent_result]
    cbnz    x9, 1f
    ldr     x0, [x21, #NODE_STATE_SLOT]
    add     x1, x19, #Node_config
    NODE_FORK L
    mov     x15, x0
    mov     x0, x20
    mov     x1, x21
    add     x2, x19, #Node_config
    add     x3, x23, #NodeEvent_root
    mov     x4, x22
    add     x5, x23, #NodeEvent_result
    FORK_CALL node_backfill
1:  LEAVE NODE_FORK_LOCALS
END_FUNCTION lantern_node_run_backfill
