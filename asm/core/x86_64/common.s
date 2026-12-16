/*
 * lantern core for x86-64 (System V AMD64 psABI). AT&T syntax: the functions that read no fork's layouts, one object
 * (include/forks.inc). Requirements: docs/reference/. Layouts: include/.
 */
.set ISA_X86_64, 1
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
    mov     %rdi, %rsi
    mov     Node_blobs(%rbx), %rdi
    add     %rbx, %rdi
    lea     Node_blobs(%rbx), %rdx
    lea     \tmp(%rsp), %rcx
    call    lantern_node_columns_held
    mov     \tmp(%rsp), %r9
    mov     (\tmp + 8)(%rsp), %rsi
    .if \flag
    mov     %r9, %rax
    or      %rsi, %rax
    sete    %al
    movzbl  %al, %eax
    .endif
.endm

/* Reuse 64 bytes of caller workspace for the 56-byte query and output.
 * Resolve a nonzero row number against the borrowed NodeBlob array. */
.macro NODE_BLOB_LOOKUP tmp
    .irp offset, 0, 8, 16, 24
    mov     \offset(%rdi), %rax
    mov     %rax, (\tmp + \offset)(%rsp)
    .endr
    mov     %rsi, (\tmp + 48)(%rsp)
    mov     (Node_blobs + 8)(%rbx), %rax
    mov     %rax, (\tmp + 32)(%rsp)
    movq    $NodeBlob__mem, (\tmp + 40)(%rsp)
    mov     Node_blobs(%rbx), %rdi
    add     %rbx, %rdi
    lea     \tmp(%rsp), %rsi
    lea     (\tmp + 56)(%rsp), %rdx
    call    lantern_node_blob_held
    mov     (\tmp + 56)(%rsp), %rax
    imul    $NodeBlob__mem, %rax, %rcx
    add     Node_blobs(%rbx), %rcx
    lea     -NodeBlob__mem(%rbx,%rcx), %rcx
    test    %rax, %rax
    cmovnz  %rcx, %rax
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
