/*
 * lantern core for RISC-V (RV64GC, LP64D): the functions that read no fork's layouts, one object
 * (include/forks.inc). Requirements: docs/reference/. Layouts: include/.
 */
.set ISA_RISCV64, 1
.include "ssz.inc"
.include "crypto.inc"
.include "bls12381.inc"
.include "kzg.inc"
.include "preset.inc"
.include "lantern.inc"
.include "fork_numbers.inc"
.include "platform.inc"
.include "snappy.inc"
.include "libp2p.inc"
.include "discv5.inc"
.include "reqresp_protocols.inc"
.include "engine_text.inc"
.include "gossip_topics.inc"
.include "api_routes.inc"
.include "macros.s"

/* tmp is a 16-byte output. Retry consumes both words directly.
 * The other callers test whether the combined missing mask is zero. */
.macro NODE_COLUMNS_LOOKUP tmp, flag
    mv      a1, a0
    ld      a0, Node_blobs(s1)
    add     a0, s1, a0
    addi    a2, s1, Node_blobs
    addi    a3, sp, \tmp
    call    lantern_node_columns_held
    ld      t4, \tmp(sp)
    ld      t5, (\tmp + 8)(sp)
    .if \flag
    or      a0, t4, t5
    seqz    a0, a0
    .endif
.endm

/* Reuse 64 bytes of caller workspace for the 56-byte query and output.
 * Resolve a nonzero row number against the borrowed NodeBlob array. */
.macro NODE_BLOB_LOOKUP tmp
    .irp offset, 0, 8, 16, 24
    ld      t0, \offset(a0)
    sd      t0, (\tmp + \offset)(sp)
    .endr
    sd      a1, (\tmp + 48)(sp)
    ld      t0, (Node_blobs + 8)(s1)
    sd      t0, (\tmp + 32)(sp)
    li      t0, NodeBlob__mem
    sd      t0, (\tmp + 40)(sp)
    ld      a0, Node_blobs(s1)
    add     a0, s1, a0
    addi    a1, sp, \tmp
    addi    a2, sp, (\tmp + 56)
    call    lantern_node_blob_held
    ld      a0, (\tmp + 56)(sp)
    addi    t0, a0, -1
    li      t1, NodeBlob__mem
    mul     t0, t0, t1
    ld      t1, Node_blobs(s1)
    add     t0, t0, t1
    add     t0, s1, t0
    snez    a0, a0
    neg     a0, a0
    and     a0, a0, t0
.endm

/* ---------------------------------------------------------------- Functions */

.include "memory.s"
.include "config.s"
.include "options.s"
.include "api.s"
.include "json.s"
.include "http.s"
.include "route.s"
.include "seen_find.s"
.include "store.s"
.include "seen.s"
.include "topics.s"
.include "reqresp.s"
.include "engine.s"
.include "jsonrpc.s"
.include "node.s"
.include "lcstore.s"
.include "lcnode.s"
.include "builder.s"
.include "db.s"
.include "eth1.s"
.include "eth1node.s"
.include "metrics.s"
