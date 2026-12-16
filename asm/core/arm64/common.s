/*
 * lantern core for ARM64 (AAPCS64): the functions that read no fork's layouts, one object
 * (include/forks.inc). Requirements: docs/reference/. Layouts: include/.
 */
.set ISA_ARM64, 1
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
