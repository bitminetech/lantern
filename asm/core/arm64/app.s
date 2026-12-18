/*
 * The binary's startup and loop, ARM64: its own object, which only the binary links (entry.s calls
 * lantern_app_main). Requirements: docs/reference/app.md.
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
.include "libp2p.inc"
.include "discv5.inc"
.include "macros.s"
.include "memory.s"

/* The App, at x19; the constants and the RODATA. */
.include "app.inc"

/* AppMetrics field + 1. Uses x9, x16. */
.macro AM_INC field
    LDQ     x9, x19, APP_METRICS + AppMetrics_\field
    add     x9, x9, #1
    STQ     x9, x19, APP_METRICS + AppMetrics_\field
.endm

/* The u64 at AppMetrics field + 8 x index reg, + 1. Uses x10, x11, x16. */
.macro AM_INC_AT field, reg
    ADDQ    x10, x19, APP_METRICS + AppMetrics_\field
    ldr     x11, [x10, \reg, lsl #3]
    add     x11, x11, #1
    str     x11, [x10, \reg, lsl #3]
.endm


/* reg = the scratch buffer, its size written back into its first 8 bytes: a callee may leave it
 * invalid (ARCHITECTURE.md section 6). Uses x16. */
.macro SCRATCH reg
    ldr     \reg, [x19, #APP_SCRATCH]
    ldr     x16, [x19, #(APP_SCRATCH + 8)]
    str     x16, [\reg]
.endm

/* Spill the bound set and value into two available caller words and pass
 * the selected Histogram directly, without an implicit App argument. */
.macro APP_OBSERVE pos
    stp     x1, x2, [sp, #(L + \pos)]
    ADDQ    x9, x19, APP_METRICS
    add     x0, x9, x0
    add     x1, sp, #(L + \pos)
    add     x2, sp, #(L + \pos + 8)
    bl      lantern_app_met_obs
.endm

/* Read slot and the portable fork schedule prefix, write the active fork, return status 0. */
LOCAL_FUNCTION lantern_app_fork
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    lsr     x9, x9, #APP_FORK_EPOCH_SHIFT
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
END_FUNCTION lantern_app_fork

/* Compute the current slot from x0 and write it to x1. Return status 0. */
LOCAL_FUNCTION lantern_app_store_slot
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
END_FUNCTION lantern_app_store_slot

/* Compare the public byte strings using the pair of lengths. Write the flag and return OK. */
LOCAL_FUNCTION lantern_app_name_is
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #8]
    ldr     x1, [x1]
    cmp     x1, x9
    b.ne    2f
1:  cmp     x1, #0
    b.eq    3f
    ldrb    w9, [x0]
    ldrb    w10, [x2]
    cmp     x9, x10
    b.ne    2f
    add     x0, x0, #1
    add     x2, x2, #1
    sub     x1, x1, #1
    b       1b
2:  mov     x9, #0
    b       4f
3:  mov     x9, #1
4:  str     x9, [x3]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_name_is

/* x0 = memory of x0 bytes from lantern_shell_map, zeroed, or 0. Locals: the size, the address. */
LOCAL_FUNCTION lantern_app_map
    FRAME 16
    str     x0, [sp, #16]
    add     x0, sp, #16
    add     x1, sp, #24
    CALL_GLOBAL lantern_shell_map
    ldr     x0, [sp, #24]
    UNFRAME 16
END_FUNCTION lantern_app_map

/*
 * A StateCache, a CommitteeCache and a PubkeyCache for x0 / 121 + 65536 validators (x0 the anchor file's
 * bytes), at CONFIG_STATE_CACHE and CONFIG_COMMITTEE_CACHE of the app's config; none with no
 * memory. x19 the app.
 * Locals: sp+16 validators, sp+24 its bytes.
 */
LOCAL_FUNCTION lantern_app_state_cache
    FRAME 16
    mov     x9, #121
    udiv    x0, x0, x9
    MOVQ    x9, 65536
    add     x0, x0, x9
    str     x0, [sp, #16]
    add     x0, sp, #16
    add     x1, sp, #24
    ldr     x15, [x19, #APP_FORK]
    FORK_CALL state_cache_size
    ldr     x0, [sp, #24]
    bl      lantern_app_map
    cbz     x0, 1f
    ldr     x9, [sp, #24]
    str     x9, [x0]
    add     x10, x19, #APP_CONFIG
    str     x0, [x10, #CONFIG_STATE_CACHE]
    mov     x1, x0
    add     x0, sp, #16
    ldr     x15, [x19, #APP_FORK]
    FORK_CALL state_cache_init
1:  add     x0, sp, #16                     /* the CommitteeCache, for as many validators */
    add     x1, sp, #24
    ldr     x15, [x19, #APP_FORK]
    FORK_CALL committee_cache_size
    cbnz    x0, 2f
    ldr     x0, [sp, #24]
    bl      lantern_app_map
    cbz     x0, 2f
    ldr     x9, [sp, #24]
    str     x9, [x0]
    str     x0, [sp, #24]                  /* keep the mapping private through initialization */
    mov     x1, x0
    add     x0, sp, #16
    ldr     x15, [x19, #APP_FORK]
    FORK_CALL committee_cache_init
    cbnz    x0, 2f
    ldr     x0, [sp, #24]
    add     x10, x19, #APP_CONFIG
    str     x0, [x10, #CONFIG_COMMITTEE_CACHE]
2:  add     x0, sp, #16                     /* the PubkeyCache, for as many validators */
    add     x1, sp, #24
    ldr     x15, [x19, #APP_FORK]
    FORK_CALL pubkey_cache_size
    cbnz    x0, 3f
    ldr     x0, [sp, #24]
    bl      lantern_app_map
    cbz     x0, 3f
    ldr     x9, [sp, #24]
    str     x9, [x0]
    str     x0, [sp, #24]                 /* the pending cache pointer after writing its exact extent */
    mov     x1, x0
    add     x0, sp, #16
    ldr     x15, [x19, #APP_FORK]
    /* Exact sizing and the fresh allocation ensure success. */
    FORK_CALL pubkey_cache_init
    ldr     x9, [sp, #24]
    add     x10, x19, #APP_CONFIG
    str     x9, [x10, #CONFIG_PUBKEY_CACHE]
3:  mov     x0, #LANTERN_OK
    UNFRAME 16
END_FUNCTION lantern_app_state_cache

/*
 * The pool of --threads (app.md): its threads started, the StateCache hashes on it, and the anchor
 * state's keys are checked into the PubkeyCache with jobs of lantern_app_key_job. Locals: sp+16 a
 * FileOp, sp+32 a ShellJob.
 */
LOCAL_FUNCTION lantern_app_pool
    FRAME 48
    ADDQ    x0, x19, APP_THREADS
    ADDQ    x1, x19, (APP_OPTIONS + AppOptions_threads)
    add     x2, sp, #16
    CALL_GLOBAL lantern_shell_pool_start
    LDQ     x9, x19, (APP_CONFIG + CONFIG_STATE_CACHE)
    cbz     x9, 1f
    ADDQ    x10, x19, APP_THREADS
    str     x10, [x9, #StateCache_pool]
1:  LDQ     x9, x19, (APP_CONFIG + CONFIG_PUBKEY_CACHE)   /* the anchor state's keys checked on the pool */
    cbz     x9, 2f
    ldr     x10, [x19, #APP_STATE]
    cbz     x10, 2f
    LDQ     x11, x10, NODE_STATE_VALIDATORS
    add     x11, x10, x11
    LDQ     x12, x10, (NODE_STATE_VALIDATORS + 8)
    ADDQ    x13, x19, APP_KEYS
    stp     x11, x12, [x13]
    str     x9, [x13, #16]
    ADDRESS x14, lantern_app_key_job
    add     x15, x12, #(APP_KEY_JOB - 1)
    lsr     x15, x15, #APP_KEY_JOB_SHIFT
    stp     x14, x13, [sp, #32]
    str     x15, [sp, #48]
    ADDQ    x0, x19, APP_THREADS
    add     x1, sp, #32
    CALL_GLOBAL lantern_shell_pool_run
2:  UNFRAME 48
END_FUNCTION lantern_app_pool

/* A job of lantern_app_pool: crypto_bls_key_cache_fill of keys x1 * APP_KEY_JOB from the APP_KEYS record x0. */
LOCAL_FUNCTION lantern_app_key_job
    FRAME 0
    lsl     x1, x1, #APP_KEY_JOB_SHIFT
    ldp     x9, x10, [x0]                   /* keys, count */
    ldr     x3, [x0, #16]
    sub     x2, x10, x1
    mov     x11, #APP_KEY_JOB
    cmp     x2, x11
    csel    x2, x2, x11, lo
    mov     x0, x9
    CALL_GLOBAL crypto_bls_key_cache_fill
    UNFRAME 0
END_FUNCTION lantern_app_key_job

/* The pair at x19 + x0 goes back to lantern_shell_unmap and becomes 0, 0. */
LOCAL_FUNCTION lantern_app_unmap
    FRAME 16
    add     x9, x19, x0
    str     x9, [sp, #16]
    ldr     x10, [x9]
    cbz     x10, 1f
    mov     x0, x9
    add     x1, x9, #8
    CALL_GLOBAL lantern_shell_unmap
    ldr     x9, [sp, #16]
    stp     xzr, xzr, [x9]
1:  UNFRAME 16
END_FUNCTION lantern_app_unmap

/* The pair at x19 + x0 becomes new memory of x1 bytes, its first u64 the size: x0 = the memory, or 0. */
LOCAL_FUNCTION lantern_app_alloc
    ENTER 0
    add     x20, x19, x0
    mov     x21, x1
    mov     x0, x21
    bl      lantern_app_map
    cbz     x0, 1f
    str     x21, [x0]
    stp     x0, x21, [x20]
1:  LEAVE 0
END_FUNCTION lantern_app_alloc

/* Reserve timestamp and level space via the line length pointer. Return LANTERN_OK. */
LOCAL_FUNCTION lantern_app_line_start
    UNWIND_END_PROLOGUE
    mov     x9, #APP_LOG_PREFIX
    str     x9, [x0]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_line_start

/* Write exactly count decimal digits from right to left. */
LOCAL_FUNCTION lantern_app_digits
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x12, [x1]
    mov     x10, #10
1:  udiv    x14, x9, x10
    msub    x15, x14, x10, x9
    add     x15, x15, #48
    sub     x12, x12, #1
    add     x0, x2, x12
    strb    w15, [x0]
    add     x9, x14, #0
    cbnz    x12, 1b
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_digits

/* UTC time of the Unix milliseconds as YYYY-MM-DD HH:MM:SS.mmm.
 * Locals hold out, time of day, year, month, day, digit count, value
 * and an aligned digit buffer. Copy each field to its byte offset. */
LOCAL_FUNCTION lantern_app_time_text
    FRAME 64
    ldr     x0, [x0]
    MOVQ    x2, 86400000
    udiv    x3, x0, x2                      /* days */
    msub    x4, x3, x2, x0                  /* milliseconds of the day */
    MOVQ    x5, 719468
    add     x3, x3, x5                      /* z */
    MOVQ    x5, 146097
    udiv    x6, x3, x5                      /* era */
    msub    x7, x6, x5, x3                  /* day of the era */
    mov     x8, #1460
    udiv    x9, x7, x8
    sub     x10, x7, x9
    MOVQ    x8, 36524
    udiv    x9, x7, x8
    add     x10, x10, x9
    MOVQ    x8, 146096
    udiv    x9, x7, x8
    sub     x10, x10, x9
    mov     x8, #365
    udiv    x10, x10, x8                    /* year of the era */
    mov     x8, #400
    madd    x11, x6, x8, x10                /* the year, from March */
    mov     x8, #365
    mul     x12, x10, x8
    add     x12, x12, x10, lsr #2
    mov     x8, #100
    udiv    x13, x10, x8
    sub     x12, x12, x13
    sub     x12, x7, x12                    /* day of the year, from March 1 */
    mov     x8, #5
    mul     x13, x12, x8
    add     x13, x13, #2
    mov     x8, #153
    udiv    x13, x13, x8                    /* month, from March */
    mul     x14, x13, x8
    add     x14, x14, #2
    mov     x8, #5
    udiv    x14, x14, x8
    sub     x14, x12, x14
    add     x14, x14, #1                    /* day */
    cmp     x13, #10
    b.hs    1f
    add     x13, x13, #3                    /* month */
    b       2f
1:  sub     x13, x13, #9
2:  cmp     x13, #2
    cinc    x11, x11, ls                    /* the year: January and February are of the next */
    mov     w8, #0x2d                       /* the separators */
    strb    w8, [x1, #4]
    strb    w8, [x1, #7]
    mov     w8, #0x20
    strb    w8, [x1, #10]
    mov     w8, #0x3a
    strb    w8, [x1, #13]
    strb    w8, [x1, #16]
    mov     w8, #0x2e
    strb    w8, [x1, #19]
    stp     x1, x4, [sp, #16]
    stp     x11, x13, [sp, #32]
    str     x14, [sp, #48]
    /* year */
    mov     x9, #4
    str     x9, [sp, #56]
    add     x0, sp, #32
    add     x1, sp, #56
    add     x2, sp, #72
    bl      lantern_app_digits
    ldr     x1, [sp, #16]
    ldrb    w9, [sp, #72]
    strb    w9, [x1, #0]
    ldrb    w9, [sp, #73]
    strb    w9, [x1, #1]
    ldrb    w9, [sp, #74]
    strb    w9, [x1, #2]
    ldrb    w9, [sp, #75]
    strb    w9, [x1, #3]
    /* month */
    mov     x9, #2
    str     x9, [sp, #56]
    add     x0, sp, #40
    add     x1, sp, #56
    add     x2, sp, #72
    bl      lantern_app_digits
    ldr     x1, [sp, #16]
    ldrb    w9, [sp, #72]
    strb    w9, [x1, #5]
    ldrb    w9, [sp, #73]
    strb    w9, [x1, #6]
    /* day */
    mov     x9, #2
    str     x9, [sp, #56]
    add     x0, sp, #48
    add     x1, sp, #56
    add     x2, sp, #72
    bl      lantern_app_digits
    ldr     x1, [sp, #16]
    ldrb    w9, [sp, #72]
    strb    w9, [x1, #8]
    ldrb    w9, [sp, #73]
    strb    w9, [x1, #9]
    /* hours */
    ldr     x4, [sp, #24]
    MOVQ    x8, 3600000
    udiv    x0, x4, x8
    msub    x4, x0, x8, x4
    str     x4, [sp, #24]
    str     x0, [sp, #64]
    mov     x9, #2
    str     x9, [sp, #56]
    add     x0, sp, #64
    add     x1, sp, #56
    add     x2, sp, #72
    bl      lantern_app_digits
    ldr     x1, [sp, #16]
    ldrb    w9, [sp, #72]
    strb    w9, [x1, #11]
    ldrb    w9, [sp, #73]
    strb    w9, [x1, #12]
    /* minutes */
    ldr     x4, [sp, #24]
    MOVQ    x8, 60000
    udiv    x0, x4, x8
    msub    x4, x0, x8, x4
    str     x4, [sp, #24]
    str     x0, [sp, #64]
    mov     x9, #2
    str     x9, [sp, #56]
    add     x0, sp, #64
    add     x1, sp, #56
    add     x2, sp, #72
    bl      lantern_app_digits
    ldr     x1, [sp, #16]
    ldrb    w9, [sp, #72]
    strb    w9, [x1, #14]
    ldrb    w9, [sp, #73]
    strb    w9, [x1, #15]
    /* seconds */
    ldr     x4, [sp, #24]
    MOVQ    x8, 1000
    udiv    x0, x4, x8
    msub    x4, x0, x8, x4
    str     x4, [sp, #24]
    str     x0, [sp, #64]
    mov     x9, #2
    str     x9, [sp, #56]
    add     x0, sp, #64
    add     x1, sp, #56
    add     x2, sp, #72
    bl      lantern_app_digits
    ldr     x1, [sp, #16]
    ldrb    w9, [sp, #72]
    strb    w9, [x1, #17]
    ldrb    w9, [sp, #73]
    strb    w9, [x1, #18]
    /* milliseconds */
    mov     x9, #3
    str     x9, [sp, #56]
    add     x0, sp, #24
    add     x1, sp, #56
    add     x2, sp, #72
    bl      lantern_app_digits
    ldr     x1, [sp, #16]
    ldrb    w9, [sp, #72]
    strb    w9, [x1, #20]
    ldrb    w9, [sp, #73]
    strb    w9, [x1, #21]
    ldrb    w9, [sp, #74]
    strb    w9, [x1, #22]
    mov     x0, #LANTERN_OK
    UNFRAME 64
END_FUNCTION lantern_app_time_text

/* Join a directory span, a slash and a name span. Check each length
 * against the remaining room before adding the next one. */
.macro APP_JOIN_PATH
    ldr     x9, [x1, #8]
    mov     x10, #APP_PATH_MAX
    cmp     x9, x10
    b.hs    8f
    sub     x10, x10, x9
    ldr     x11, [x3, #8]
    cmp     x11, x10
    b.hs    8f
    add     x11, x11, #1
    add     x9, x9, x11
    str     x9, [x4]
    ldr     x12, [x1]
    add     x0, x0, x12
    ldr     x12, [x3]
    add     x2, x2, x12
1:  cmp     x9, x11
    b.eq    2f
    ldrb    w12, [x0]
    add     x0, x0, #1
    b       3f
2:  mov     w12, #47
    mov     x0, x2
3:  strb    w12, [x4, #8]
    add     x4, x4, #1
    sub     x9, x9, #1
    cbnz    x9, 1b
    mov     x0, #LANTERN_OK
    ret
8:  mov     x10, #(APP_PATH_MAX + 1)
    str     x10, [x4]
    mov     x0, #LANTERN_OK
    ret
.endm

.macro APP_MAKE_PATH
    ADDQ    x2, x19, APP_PATH
    MOVQ    x9, 24 + APP_PATH_MAX
    mov     x10, #24
    stp     x9, x10, [x2]
    add     x4, x2, #16
    ADDQ    x3, x19, (APP_TMP + 48)
    and     x9, x0, #7
    stp     x9, x1, [x3]
    and     x2, x0, #-8
    add     x1, x19, #(APP_OPTIONS + AppOptions_network_dir)
    ldr     x0, [x19, #APP_ARGS]
    bl      lantern_app_path
.endm

.macro APP_MAKE_DB_FILE
    MOVQ    x9, 24 + APP_PATH_MAX
    mov     x10, #24
    stp     x9, x10, [x2]
    add     x4, x2, #16
    ADDQ    x3, x19, (APP_TMP + 48)
    and     x9, x0, #7
    stp     x9, x1, [x3]
    and     x2, x0, #-8
    add     x1, x19, #(APP_OPTIONS + AppOptions_data_dir)
    ldr     x0, [x19, #APP_ARGS]
    bl      lantern_app_db_file
.endm

/* Pass the event span and payload capacity in APP_TMP[40:64].
 * The caller retains the size and offset words of the queue. */
.macro APP_DV_PUT
    and     x9, x0, #7
    and     x0, x0, #-8
    ldr     x2, [x19, #APP_DV_EVENTS]
    ldr     x10, [x2]
    sub     x10, x10, #24
    add     x2, x2, #16
    ADDQ    x11, x19, (APP_TMP + 40)
    stp     x9, x1, [x11]
    str     x10, [x11, #16]
    mov     x1, x11
    bl      lantern_app_dv_put
.endm

/* Borrow APP_TMP[48:64] for the byte offset and length. Pass the aligned
 * source base, this slice descriptor and the line from its length word. */
.macro APP_LINE_TEXT
    and     x9, x0, #7
    and     x0, x0, #-8
    ADDQ    x2, x19, APP_LINE + 16
    stp     x9, x1, [x2, #-32]
    sub     x1, x2, #32
    bl      lantern_app_line_text
.endm

/* Append the prefix fitting in the 512-byte payload. */
LOCAL_FUNCTION lantern_app_line_text
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #8]
    ldr     x11, [x2]
    mov     x10, #APP_LINE_MAX
    sub     x10, x10, x11
    cmp     x9, x10
    csel    x9, x9, x10, lo
    cbz     x9, 9f
    ldr     x12, [x1]
    add     x0, x0, x12
    add     x10, x11, x9
    str     x10, [x2]
    add     x2, x2, x11
1:  ldrb    w12, [x0]
    strb    w12, [x2, #8]
    add     x0, x0, #1
    add     x2, x2, #1
    sub     x9, x9, #1
    cbnz    x9, 1b
9:  mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_line_text

/* Count the decimal digits, then write backwards. Skip low digits
 * that lie beyond the remaining line capacity. */
LOCAL_FUNCTION lantern_app_line_u64
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x11, [x1]
    mov     x10, #10
    mov     x12, #0
1:  add     x12, x12, #1
    udiv    x9, x9, x10
    cbnz    x9, 1b
    ldr     x9, [x0]
    mov     x13, #512
    sub     x13, x13, x11
    cmp     x12, x13
    csel    x13, x12, x13, lo
    add     x14, x11, x13
    str     x14, [x1]
    add     x11, x1, x11
2:  udiv    x14, x9, x10
    cmp     x13, x12
    b.lo    3f
    msub    x15, x14, x10, x9
    add     x15, x15, #48
    add     x0, x11, x12
    strb    w15, [x0, #7]
3:  add     x9, x14, #0
    sub     x12, x12, #1
    cbnz    x12, 2b
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_line_u64

/* Append up to slice.digits hexadecimal characters. The shift alternates
 * between four and zero, advancing the input after each low nibble. */
LOCAL_FUNCTION lantern_app_line_hex
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #8]
    ldr     x11, [x2]
    mov     x10, #APP_LINE_MAX
    sub     x10, x10, x11
    cmp     x9, x10
    csel    x9, x9, x10, lo
    cbz     x9, 9f
    ldr     x12, [x1]
    add     x0, x0, x12
    add     x10, x11, x9
    str     x10, [x2]
    add     x2, x2, x11
    mov     x13, #4
1:  ldrb    w12, [x0]
    lsr     x12, x12, x13
    and     x12, x12, #15
    add     x14, x12, #39
    cmp     x12, #10
    csel    x12, x12, x14, lo
    add     x12, x12, #48
    strb    w12, [x2, #8]
    eor     x13, x13, #4
    lsr     x14, x13, #2
    add     x0, x0, x14
    add     x2, x2, #1
    sub     x9, x9, #1
    cbnz    x9, 1b
9:  mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_line_hex

/*
 * The log line of kind x0 (APP_LOG_INFO, ERROR, WARN or DEBUG), when its level is at most the
 * log level: its time and level before it, an LF after it, to the standard error for ERROR and
 * WARN, else the standard output. Locals: sp+16 the level, sp+24 the time, sp+32 an LF.
 */
LOCAL_FUNCTION lantern_app_line_end
    FRAME 32
    ADDRESS x9, app_log_rank
    ldrb    w10, [x9, x0]
    ldr     x11, [x19, #(APP_OPTIONS + AppOptions_log_level)]
    cmp     x10, x11
    b.hi    9f
    mov     x12, #1
    cmp     x10, #1
    b.hi    1f
    mov     x12, #2
1:  str     x12, [x19, #APP_STREAM]
    str     x10, [sp, #16]
    add     x0, sp, #24
    CALL_GLOBAL lantern_shell_time_ms
    add     x0, sp, #24
    ADDQ     x1, x19, APP_LINE + 24
    bl      lantern_app_time_text
    ADDQ     x9, x19, APP_LINE + 24
    mov     w10, #0x20
    strb    w10, [x9, #23]
    strb    w10, [x9, #29]
    ldr     x10, [sp, #16]
    ADDRESS x11, app_log_names
    add     x11, x11, x10, lsl #3
    ldr     w12, [x11]
    str     w12, [x9, #24]
    ldrb    w12, [x11, #4]
    strb    w12, [x9, #28]
    mov     w9, #10
    strb    w9, [sp, #32]
    add     x0, sp, #32
    mov     x1, #1
    APP_LINE_TEXT
    ldr     x12, [sp, #16]                  /* the metrics: the line by its level (0 error to 3 debug) */
    AM_INC_AT log_lines, x12
    add     x0, x19, #APP_STREAM
    ADDQ     x1, x19, APP_LINE
    CALL_GLOBAL lantern_shell_write
9:  UNFRAME 32
END_FUNCTION lantern_app_line_end

/*
 * The log lines of a work that ran (app.md, the log): DEBUG work <kind> result <n>; for a
 * block's import, INFO block <slot> imported, <a> attestations, or WARN block <slot> not imported:
 * result <n>. x24 the work's data entry, x26 its kind. Locals: sp+16 the result, sp+24 the slot.
 */
LOCAL_FUNCTION lantern_app_log_work
    FRAME 16
    ldr     x9, [x19, #APP_WORK_EVENT]
    ldr     x10, [x9, #NodeEvent_result]
    str     x10, [sp, #16]
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_log_work
    mov     x1, #app_m_log_work_len
    APP_LINE_TEXT
    mov     x0, x26
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_log_result
    mov     x1, #app_m_log_result_len
    APP_LINE_TEXT
    ldr     x0, [sp, #16]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_DEBUG
    bl      lantern_app_line_end
    cmp     x26, #NODE_WORK_IMPORT_BLOCK
    b.ne    9f
    ldr     x10, [sp, #16]
    cmp     x10, #LANTERN_NEED_JUSTIFIED_STATE
    b.eq    9f
    cbz     x24, 9f
    ldr     x9, [x24, #8]                   /* the block's bytes: its slot at byte 100 */
    ldr     x11, [x9, #16]
    cmp     x11, #108
    b.lo    9f
    ldr     x11, [x9, #8]
    add     x11, x9, x11
    ldr     x11, [x11, #100]
    str     x11, [sp, #24]
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_log_block
    mov     x1, #app_m_log_block_len
    APP_LINE_TEXT
    ldr     x0, [sp, #24]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ldr     x10, [sp, #16]
    cbnz    x10, 1f
    ADDRESS x0, app_m_log_imported
    mov     x1, #app_m_log_imported_len
    APP_LINE_TEXT
    ldr     x9, [x19, #APP_WORK_EVENT]
    ldr     x0, [x9, #NodeEvent_index]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_log_attestations
    mov     x1, #app_m_log_attestations_len
    APP_LINE_TEXT
    mov     x0, #APP_LOG_INFO
    bl      lantern_app_line_end
    b       9f
1:  ADDRESS x0, app_m_log_not
    mov     x1, #app_m_log_not_len
    APP_LINE_TEXT
    ldr     x0, [sp, #16]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_WARN
    bl      lantern_app_line_end
9:  UNFRAME 16
END_FUNCTION lantern_app_log_work

/* (args, dir, name, suffix, path) -> status. */
LOCAL_FUNCTION lantern_app_path
    UNWIND_END_PROLOGUE
    APP_JOIN_PATH
END_FUNCTION lantern_app_path

/* Append a path directly. Even an overlong path count is first bounded
 * by the space left in the line, at most 512 of the 4096 path bytes. */
LOCAL_FUNCTION lantern_app_line_path
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #16]
    ldr     x11, [x1]
    mov     x10, #APP_LINE_MAX
    sub     x10, x10, x11
    cmp     x9, x10
    csel    x9, x9, x10, lo
    cbz     x9, 9f
    ldr     x12, [x0, #8]
    add     x0, x0, x12
    add     x10, x11, x9
    str     x10, [x1]
    add     x1, x1, x11
1:  ldrb    w12, [x0]
    strb    w12, [x1, #8]
    add     x0, x0, #1
    add     x1, x1, #1
    sub     x9, x9, #1
    cbnz    x9, 1b
9:  mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_line_path

/* The file at APP_PATH, read into APP_FILE: x0 = 0, or 2 after a line on the standard error. */
LOCAL_FUNCTION lantern_app_read
    FRAME 0
    ADDQ    x0, x19, APP_PATH
    add     x1, x19, #APP_FILE
    CALL_GLOBAL lantern_shell_read_file
    ldr     x9, [x19, #APP_FILE]
    cbz     x9, 1f
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* cannot read <path>: error <n> */
    ADDRESS x0, app_m_read
    mov     x1, #app_m_read_len
    APP_LINE_TEXT
    ADDQ    x0, x19, APP_PATH
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_path
    ADDRESS x0, app_m_error
    mov     x1, #app_m_error_len
    APP_LINE_TEXT
    ldr     x0, [x19, #APP_FILE]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    UNFRAME 0
1:  mov     x0, #0
    UNFRAME 0
END_FUNCTION lantern_app_read

/* (args, arg, path) -> status. Store an excessive length for the shell on overflow. */
LOCAL_FUNCTION lantern_app_arg_path
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #8]
    mov     x10, #(APP_PATH_MAX + 1)
    cmp     x9, x10
    csel    x11, x9, x10, lo
    csel    x9, x9, xzr, lo
    str     x11, [x2]
    cbz     x9, 9f
    ldr     x12, [x1]
    add     x0, x0, x12
1:  ldrb    w12, [x0]
    strb    w12, [x2, #8]
    add     x0, x0, #1
    add     x2, x2, #1
    sub     x9, x9, #1
    cbnz    x9, 1b
9:  mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_arg_path

/*
 * The anchor of --checkpoint-state and --checkpoint-block in APP_FILE, in the form of
 * anchor.ssz: one ByteList of two, the state's bytes, then the block's message from byte 100 of
 * its SignedBeaconBlock: x0 = 0, or 2 after a line on the standard error. x20 the block file's
 * ByteList, x22 its bytes, x23 the state file's ByteList, x24 its bytes, x25 the buffer's size,
 * x26 the buffer. Locals: L the block file's address and mapped size.
 */
LOCAL_FUNCTION lantern_app_checkpoint
    ENTER 16
    add     x1, x19, #(APP_OPTIONS + AppOptions_checkpoint_block)
    ldr     x0, [x19, #APP_ARGS]
    ADDQ    x2, x19, (APP_PATH + 16)
    bl      lantern_app_arg_path
    bl      lantern_app_read
    cbnz    x0, 99f
    ldr     x20, [x19, #(APP_FILE + 8)]
    ldr     x22, [x19, #(APP_FILE + 16)]
    cmp     x22, #(100 + 84)                /* the offset and signature, then the message's fixed part */
    b.lo    90f
    ldr     x9, [x19, #(APP_FILE + 24)]
    stp     x20, x9, [sp, #L]
    str     xzr, [x19, #(APP_FILE + 8)]
    add     x1, x19, #(APP_OPTIONS + AppOptions_checkpoint_state)
    ldr     x0, [x19, #APP_ARGS]
    ADDQ    x2, x19, (APP_PATH + 16)
    bl      lantern_app_arg_path
    bl      lantern_app_read
    cbnz    x0, 98f
    ldr     x23, [x19, #(APP_FILE + 8)]
    ldr     x24, [x19, #(APP_FILE + 16)]
    add     x9, x24, #7                     /* three ByteList headers, the state to a multiple of 8, the message */
    and     x9, x9, #~7
    add     x9, x9, #72
    sub     x10, x22, #100
    add     x25, x9, x10
    mov     x0, x25
    bl      lantern_app_map
    cbz     x0, 97f
    mov     x26, x0
    mov     x9, #24
    sub     x10, x25, #24
    stp     x25, x9, [x26]                  /* the ByteList of both */
    str     x10, [x26, #16]
    add     x10, x24, #24                   /* the state's */
    stp     x10, x9, [x26, #24]
    str     x24, [x26, #40]
    add     x0, x26, #48
    add     x1, x23, #24
    mov     x2, x24
    bl      lantern_copy
    add     x11, x24, #7                    /* the message's, at the first multiple of 8 after the state */
    and     x11, x11, #~7
    add     x11, x11, #48
    add     x11, x26, x11
    sub     x12, x22, #100
    add     x10, x12, #24
    mov     x9, #24
    stp     x10, x9, [x11]
    str     x12, [x11, #16]
    add     x0, x11, #24
    add     x1, x20, #(24 + 100)
    mov     x2, x12
    bl      lantern_copy
    bl      lantern_app_file_free                   /* the files go; the buffer takes their place */
    add     x0, sp, #L
    add     x1, sp, #(L + 8)
    CALL_GLOBAL lantern_shell_unmap
    str     xzr, [x19, #APP_FILE]
    str     x26, [x19, #(APP_FILE + 8)]
    sub     x9, x25, #24
    str     x9, [x19, #(APP_FILE + 16)]
    str     x25, [x19, #(APP_FILE + 24)]
    mov     x0, #0
    LEAVE 16
90: bl      lantern_app_file_free                   /* <path>: too short */
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDQ    x0, x19, APP_PATH
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_path
    ADDRESS x0, app_m_short
    mov     x1, #app_m_short_len
    APP_LINE_TEXT
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    b       99f
97: bl      lantern_app_file_free                   /* no memory */
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_memory
    mov     x1, #app_m_memory_len
    APP_LINE_TEXT
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
98: add     x0, sp, #L                      /* the block file goes */
    add     x1, sp, #(L + 8)
    CALL_GLOBAL lantern_shell_unmap
99: mov     x0, #2
    LEAVE 16
END_FUNCTION lantern_app_checkpoint

/* The memory of APP_FILE goes back. */
LOCAL_FUNCTION lantern_app_file_free
    FRAME 16
    add     x9, x19, #APP_FILE
    ldr     x10, [x9, #8]
    cbz     x10, 1f
    add     x0, x9, #8
    add     x1, x9, #24
    CALL_GLOBAL lantern_shell_unmap
    str     xzr, [x19, #(APP_FILE + 8)]
1:  UNFRAME 16
END_FUNCTION lantern_app_file_free

/* A line "<x1 bytes at x0>: status <x2>" on the standard error, then x0 = 2. Locals: x0-x2. */
LOCAL_FUNCTION lantern_app_fail_status
    FRAME 32
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ldp     x0, x1, [sp, #16]
    APP_LINE_TEXT
    ADDRESS x0, app_m_status
    mov     x1, #app_m_status_len
    APP_LINE_TEXT
    ldr     x0, [sp, #32]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    UNFRAME 32
END_FUNCTION lantern_app_fail_status

/*
 * The start of docs/reference/app.md: the config, the anchor of genesis.ssz, the store, the
 * node and the Seen: x0 = 0, or 2 after a line on the standard error. x20 a ByteList, x21 the
 * file's size, x22 a size, x23 a size, x24 the tries. Locals: L a line number or a size.
 */
LOCAL_FUNCTION lantern_app_start
    ENTER 32
    /* the config: the pinned config of the preset, then the network's */
    ADDRESS x0, app_builtin_config
    add     x1, x19, #APP_CONFIG
    add     x2, sp, #L
    CALL_GLOBAL lantern_config_parse
    ADDRESS x0, app_config_name
    mov     x1, #app_config_name_len
    APP_MAKE_PATH
    bl      lantern_app_read
    cbnz    x0, 99f
    ldr     x0, [x19, #(APP_FILE + 8)]
    add     x1, x19, #APP_CONFIG
    add     x2, sp, #L
    CALL_GLOBAL lantern_config_parse
    mov     x20, x0
    bl      lantern_app_file_free
    cbz     x20, 1f
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* <path>: faulty line <n> */
    ADDQ    x0, x19, APP_PATH
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_path
    ADDRESS x0, app_m_line
    mov     x1, #app_m_line_len
    APP_LINE_TEXT
    ldr     x0, [sp, #L]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    b       98f
1:  mov     x25, #0                         /* with a data directory: its anchor.ssz, when there is one */
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_data_dir + 8)]
    cbz     x9, 11f
    ADDRESS x0, app_anchor_name
    mov     x1, #app_anchor_name_len
    ADDQ    x2, x19, APP_PATH
    APP_MAKE_DB_FILE
    ADDQ    x0, x19, APP_PATH
    add     x1, x19, #APP_FILE
    CALL_GLOBAL lantern_shell_read_file
    ldr     x9, [x19, #APP_FILE]
    cbnz    x9, 11f
    mov     x25, #1
    b       12f
11: ldr     x9, [x19, #(APP_OPTIONS + AppOptions_checkpoint_state + 8)]  /* else the checkpoint files */
    cbz     x9, 111f
    bl      lantern_app_checkpoint
    cbnz    x0, 99f
    mov     x25, #2
    b       12f
111: ADDRESS x0, app_genesis_name           /* else genesis.ssz: the fork of its slot */
    mov     x1, #app_genesis_name_len
    APP_MAKE_PATH
    bl      lantern_app_read
    cbnz    x0, 99f
12:
    ldr     x20, [x19, #(APP_FILE + 8)]
    ldr     x21, [x19, #(APP_FILE + 16)]
    cmp     x21, #(40 + 8)
    b.hs    2f
121: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDQ    x0, x19, APP_PATH
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_path
    ADDRESS x0, app_m_short
    mov     x1, #app_m_short_len
    APP_LINE_TEXT
    b       98f
2:  MOVQ    x9, APP_ANCHOR_FILE_MAX
    cmp     x21, x9
    b.hi    97f
    mov     x9, #0
    cbz     x25, 21f
    cmp     x21, #(24 + 40 + 8)              /* anchor state's ByteList then its slot */
    b.lo    121b
    ldr     x10, [x20, #(24 + 16)]
    cmp     x10, #(40 + 8)                   /* enough bytes in that state */
    b.lo    121b
    mov     x9, #24
21: add     x9, x20, x9
    add     x0, x9, #(24 + 40)               /* mapped file base and both offsets are aligned */
    add     x1, x19, #APP_CONFIG
    add     x2, x19, #APP_FORK
    bl      lantern_app_fork
    add     x0, x19, #APP_STATE_ROOM
    ADDRESS x1, app_state_room
    mov     x2, #80
    bl      lantern_copy
    add     x22, x21, x21, lsl #1           /* the state: 3 times the file and 16 MiB; scratch: 2 times and 64 MiB */
    MOVQ    x9, 1 << 24
    add     x22, x22, x9
    lsl     x23, x21, #1
    MOVQ    x9, 1 << 26
    add     x23, x23, x9
    add     x23, x23, #7
    and     x23, x23, #-8                   /* the allocation and its header use the aligned extent */
    mov     x24, #0
    /* the block: of genesis, or of anchor.ssz */
    MOVQ    x26, APP_BLOCK_BYTES
    cbz     x25, 3f
    MOVQ    x9, 1 << 20
    add     x26, x21, x9
3:  mov     x0, #APP_STATE
    mov     x1, x22
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x0, #APP_SCRATCH
    mov     x1, x23
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x0, #APP_BLOCK
    mov     x1, x26
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x0, x20
    add     x1, x19, #APP_STATE_ROOM
    SCRATCH x2
    ldr     x3, [x19, #APP_STATE]
    ldr     x4, [x19, #APP_BLOCK]
    ldr     x15, [x19, #APP_FORK]
    cbnz    x25, 31f
    FORK_CALL node_anchor
    b       32f
31: FORK_CALL node_anchor_block
32: cbz     x0, 4f
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.ne    96f
    orr     x9, x22, x23
    orr     x9, x9, x26
    tbnz    x9, #63, 96f
    mov     x0, #APP_STATE                  /* more room, a few times */
    bl      lantern_app_unmap
    mov     x0, #APP_SCRATCH
    bl      lantern_app_unmap
    mov     x0, #APP_BLOCK
    bl      lantern_app_unmap
    lsl     x22, x22, #1
    lsl     x23, x23, #1
    lsl     x26, x26, #1
    add     x24, x24, #1
    cmp     x24, #APP_TRIES
    b.lo    3b
    mov     x0, #LANTERN_BUFFER_TOO_SMALL
96: mov     x2, x0                          /* genesis.ssz or anchor.ssz: status <n> */
    ADDRESS x0, app_genesis_name
    mov     x1, #app_genesis_name_len
    cbz     x25, 961f
    ADDRESS x0, app_anchor_name
    mov     x1, #app_anchor_name_len
    cmp     x25, #1
    b.eq    961f
    ldp     x9, x1, [x19, #(APP_OPTIONS + AppOptions_checkpoint_state)]
    ldr     x10, [x19, #APP_ARGS]
    add     x0, x10, x9
961:
    bl      lantern_app_fail_status
    b       99f
4:  bl      lantern_app_file_free
    mov     x0, x21
    bl      lantern_app_state_cache
    bl      lantern_app_pool                       /* and the pool of --threads */
    mov     x9, #4096                       /* the store: nodes, and validators below the file's bytes / 121 */
    mov     x10, #121
    udiv    x10, x21, x10
    add     x10, x10, x9
    add     x11, x19, #APP_STORE_ROOM
    stp     x9, x10, [x11]
    mov     x24, #0
5:  add     x0, x19, #APP_STORE_ROOM
    add     x1, sp, #L
    CALL_GLOBAL lantern_store_size
    cbnz    x0, 95f
    mov     x0, #APP_STORE
    ldr     x1, [sp, #L]
    bl      lantern_app_alloc
    cbz     x0, 97f
    ldr     x0, [x19, #APP_STATE]
    ldr     x1, [x19, #APP_BLOCK]
    add     x2, x19, #APP_CONFIG
    add     x3, x19, #APP_STORE_ROOM
    SCRATCH x4
    ldr     x5, [x19, #APP_STORE]
    ldr     x15, [x19, #APP_FORK]
    FORK_CALL get_forkchoice_store
    cbz     x0, 6f
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.ne    95f
    mov     x0, #APP_STORE
    bl      lantern_app_unmap
    add     x11, x19, #APP_STORE_ROOM
    ldp     x9, x10, [x11]
    lsl     x9, x9, #1
    lsl     x10, x10, #1
    stp     x9, x10, [x11]
    add     x24, x24, #1
    cmp     x24, #APP_TRIES
    b.lo    5b
    mov     x0, #LANTERN_BUFFER_TOO_SMALL
95: mov     x2, x0                          /* the store: status <n> */
    ADDRESS x0, app_m_store
    mov     x1, #app_m_store_len
    bl      lantern_app_fail_status
    b       99f
6:  ldr     x9, [x19, #APP_STORE]           /* the node's anchor: the store's node 0, the state's root */
    ldr     x10, [x9, #Store_blocks]
    add     x1, x9, x10
    add     x0, x19, #APP_ANCHOR
    mov     x2, #32
    bl      lantern_copy
    ldr     x9, [x19, #APP_STORE]
    ldr     x10, [x9, #Store_blocks]
    add     x10, x9, x10
    ldr     x11, [x10, #BlockNode_slot]
    str     x11, [x19, #(APP_ANCHOR + 32)]
    str     x11, [x19, #(APP_ANCHOR + NodeAnchor_history_slot)]  /* anchor.ssz's history lowers it */
    add     x0, x19, #(APP_ANCHOR + 40)
    ldr     x1, [x19, #APP_STATE]
    add     x1, x1, #NODE_STATE_GVR
    mov     x2, #32
    bl      lantern_copy
    ldr     x9, [x19, #APP_FLAGS]           /* the shell runs discv5 for the node; the node keeps few post-states */
    orr     x9, x9, #NODE_FLAG_DISCV5
    orr     x9, x9, #NODE_FLAG_FEW_STATES
    ldr     x10, [x19, #(APP_OPTIONS + AppOptions_supernode)]   /* --supernode: every custody group */
    orr     x11, x9, #NODE_FLAG_SUPERNODE
    cmp     x10, #0
    csel    x9, x11, x9, ne
    str     x9, [x19, #APP_FLAGS]
    bl      lantern_app_engine_conf                 /* the execution engine */
    cbnz    x0, 99f
    bl      lantern_app_builder_conf                /* the builder */
    cbnz    x0, 99f
    bl      lantern_app_key                         /* the key, and the anchor's node ID */
    cbnz    x0, 94f
    add     x0, x19, #APP_NODE_ROOM         /* the node */
    ADDRESS x1, app_node_room
    mov     x2, #(8 * NODE_ROOM_FIELDS)
    bl      lantern_copy
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_target_peers)]
    str     x9, [x19, #(APP_NODE_ROOM + NodeRoom_peers)]
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_http_max_connections)]
    str     x9, [x19, #(APP_NODE_ROOM + NodeRoom_api_streams)]
    bl      lantern_app_db_start                    /* the history's files */
    cmp     x25, #1
    b.ne    13f
    /* Find the first block file and the end of the anchor run. */
    ldr     x21, [x19, #(APP_ANCHOR + 32)]
    lsr     x21, x21, #DB_SEGMENT_SHIFT
    add     x9, x21, #2
    lsr     x9, x9, #49
    cbnz    x9, 97f
    mov     x22, x21
    mov     x20, #0
1301:  cmp     x20, x21
    b.hi    1302f
    mov     x0, x20
    bl      lantern_app_db_exists
    cbnz    x0, 1311f
    add     x20, x20, #1
    b       1301b
1311: mov     x22, x20
1302:  mov     x23, x21
    add     x20, x21, #1
1303:  mov     x0, x20
    bl      lantern_app_db_exists
    cbz     x0, 1304f
    add     x9, x20, #2
    lsr     x9, x9, #49
    cbnz    x9, 97f
    mov     x23, x20
    add     x20, x20, #1
    b       1303b
1304: stp   x23, x22, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 16)
    bl      lantern_app_db_history
    cbnz    x0, 97f
    ldp     x10, x9, [sp, #(L + 16)]
    str     x10, [x19, #(APP_ANCHOR + NodeAnchor_history_slot)]
    str     x9, [x19, #(APP_NODE_ROOM + NodeRoom_db_slots)]
    lsl     x10, x9, #1
    clz     x11, x10
    mov     x12, #64
    sub     x11, x12, x11
    mov     x12, #1
    lsl     x10, x12, x11
    str     x10, [x19, #(APP_NODE_ROOM + NodeRoom_db_roots)]
13:
    add     x0, x19, #APP_NODE_ROOM
    add     x1, sp, #L
    CALL_GLOBAL lantern_node_size
    cbnz    x0, 94f
    mov     x0, #APP_NODE
    ldr     x1, [sp, #L]
    bl      lantern_app_alloc
    cbz     x0, 97f
    add     x0, x19, #APP_NODE_ROOM
    add     x1, x19, #APP_CONFIG
    add     x2, x19, #APP_ANCHOR
    add     x3, x19, #APP_FLAGS
    ldr     x4, [x19, #APP_NODE]
    CALL_GLOBAL lantern_node_init
    cbnz    x0, 94f
    cbz     x25, 14f
    cmp     x25, #1
    b.eq    141f
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* checkpoint at slot <n> */
    ADDRESS x0, app_m_checkpoint
    mov     x1, #app_m_checkpoint_len
    APP_LINE_TEXT
    ldr     x0, [x19, #(APP_ANCHOR + 32)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_INFO
    bl      lantern_app_line_end
    b       14f
    /* Anchor restart. Keep the original span fixed across reallocations. */
141: ldr    x9, [x19, #(APP_ANCHOR + NodeAnchor_history_slot)]
    ldr     x10, [x19, #(APP_NODE_ROOM + NodeRoom_db_slots)]
    adds    x9, x9, x10
    b.hs    97f
    ldr     x10, [x19, #APP_NODE]
    ldr     x11, [x10, #Node_db]
    add     x10, x10, x11
    ldr     x10, [x10, #Db_first_slot]
    subs    x9, x9, x10
    b.lo    97f
    str     x9, [sp, #(L + 16)]
142: ldr    x9, [x19, #(APP_NODE_ROOM + NodeRoom_db_roots)]
    ldr     x10, [x19, #(APP_NODE_ROOM + NodeRoom_db_slots)]
    stp     x9, x10, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 24)
    bl      lantern_app_db_fit
    cbnz    x0, 97f
    ldr     x9, [sp, #(L + 24)]
    cbz     x9, 144f
    cmp     x9, #1
    mov     x1, #NodeRoom_db_slots
    mov     x10, #NodeRoom_db_roots
    csel    x1, x1, x10, eq
    add     x10, x19, #APP_NODE_ROOM
    ldr     x9, [x10, x1]
    cmp     x9, #0
    b.le    97f
    mov     x0, #0
    bl      lantern_app_grow
    cbnz    x0, 97f
    b       142b
144:
    bl      lantern_app_db_scan_all                 /* the history's segments to the node */
    cbnz    x0, 99f
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* restart at slot <n> */
    ADDRESS x0, app_m_restart
    mov     x1, #app_m_restart_len
    APP_LINE_TEXT
    ldr     x0, [x19, #(APP_ANCHOR + 32)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_INFO
    bl      lantern_app_line_end
14:
    add     x0, x19, #APP_SEEN_ROOM         /* the Seen */
    ADDRESS x1, app_seen_room
    mov     x2, #SeenRoom__mem
    bl      lantern_copy
    add     x0, x19, #APP_SEEN_ROOM
    add     x1, sp, #L
    CALL_GLOBAL lantern_seen_size
    mov     x0, #APP_SEEN
    ldr     x1, [sp, #L]
    bl      lantern_app_alloc
    cbz     x0, 97f
    add     x0, x19, #APP_SEEN_ROOM
    ldr     x1, [x19, #APP_SEEN]
    CALL_GLOBAL lantern_seen_init
    cbnz    x0, 94f
    mov     x0, #APP_KZG                    /* the KZG trusted setup */
    MOVQ    x1, CRYPTO_KZG_SETTINGS_SIZE
    bl      lantern_app_alloc
    cbz     x0, 97f
    ADDRESS x0, app_kzg_g1_lagrange
    ADDRESS x1, app_kzg_g1_monomial
    ADDRESS x2, app_kzg_g2_monomial
    ldr     x3, [x19, #APP_KZG]
    CALL_GLOBAL crypto_kzg_trusted_setup_of_bytes
    cbnz    x0, 93f
    mov     x0, #(APP_BUF_ENTRY * APP_BUFS_CAP) /* BufferId 1: the anchor state */
    bl      lantern_app_map
    cbz     x0, 97f
    str     x0, [x19, #APP_BUFS]
    mov     x9, #1
    str     x9, [x0]
    add     x12, x19, #APP_STATE
    ldp     x10, x11, [x12]
    stp     x10, x11, [x0, #8]
    mov     x10, #APP_BUFS_CAP
    add     x12, x19, #(APP_BUFS + 8)
    stp     x9, x10, [x12]
    bl      lantern_app_lc_start                    /* BufferId 2: the light client store */
    cbnz    x0, 97f
    mov     x0, #APP_ACTIONS                /* the queues of a step */
    mov     x1, #APP_QUEUE_BYTES
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x0, #APP_EVENTS
    mov     x1, #APP_QUEUE_BYTES
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x9, #24
    stp     x9, xzr, [x0, #8]
    mov     x0, #APP_WORK_EVENT
    mov     x1, #APP_QUEUE_BYTES
    bl      lantern_app_alloc
    cbz     x0, 97f
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* started at slot <s>, fork <f>, head 0x<root> */
    ADDRESS x0, app_m_started
    mov     x1, #app_m_started_len
    APP_LINE_TEXT
    ldr     x0, [x19, #(APP_ANCHOR + 32)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_fork
    mov     x1, #app_m_fork_len
    APP_LINE_TEXT
    ldr     x0, [x19, #APP_FORK]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_head
    mov     x1, #app_m_head_len
    APP_LINE_TEXT
    add     x0, x19, #APP_ANCHOR
    ADDQ    x2, x19, APP_LINE + 16
    mov     x1, #64
    stp     xzr, x1, [x2, #-32]
    sub     x1, x2, #32
    bl      lantern_app_line_hex
    mov     x0, #APP_LOG_INFO
    bl      lantern_app_line_end
    mov     x0, #0
    LEAVE 32
93: mov     x2, x0                          /* the KZG trusted setup: status <n> */
    ADDRESS x0, app_m_kzg
    mov     x1, #app_m_kzg_len
    bl      lantern_app_fail_status
    b       99f
94: mov     x2, x0                          /* the node: status <n> */
    ADDRESS x0, app_m_node
    mov     x1, #app_m_node_len
    bl      lantern_app_fail_status
    b       99f
97: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* no memory */
    ADDRESS x0, app_m_memory
    mov     x1, #app_m_memory_len
    APP_LINE_TEXT
98: mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
99: mov     x0, #2
    LEAVE 32
END_FUNCTION lantern_app_start


/* Resolve the BufferId index to a native entry address, or zero if absent. */
.macro APP_FIND_BUF slot
    str     x0, [sp, #(\slot)]
    ldr     x9, [x19, #(APP_BUFS + 8)]
    ldr     x0, [x19, #APP_BUFS]
    mov     x10, #APP_BUF_ENTRY
    str     x9, [sp, #(\slot + 8)]
    str     x10, [sp, #(\slot + 16)]
    add     x1, sp, #(\slot)
    add     x2, sp, #(\slot + 24)
    bl      lantern_app_buf_find
    ldr     x9, [sp, #(\slot + 24)]
    cmn     x9, #1
    b.eq    887f
    ldr     x0, [x19, #APP_BUFS]
    mov     x10, #APP_BUF_ENTRY
    madd    x0, x9, x10, x0
887:
.endm

/* Resolve a one-based work reference using a 24-byte query and 8-byte
 * output in caller locals. Preserve both sentinels. */
.macro APP_WORK_LOOKUP slot
    str     x0, [sp, #(\slot)]
    ldr     x9, [x19, #(APP_BUFS + 8)]
    ldr     x0, [x19, #APP_BUFS]
    mov     x10, #APP_BUF_ENTRY
    str     x9, [sp, #(\slot + 8)]
    str     x10, [sp, #(\slot + 16)]
    add     x1, sp, #(\slot)
    add     x2, sp, #(\slot + 24)
    bl      lantern_app_work_entry
    ldr     x0, [sp, #(\slot + 24)]
    cbz     x0, 887f
    cmn     x0, #1
    b.eq    887f
    sub     x9, x0, #1
    ldr     x0, [x19, #APP_BUFS]
    mov     x10, #APP_BUF_ENTRY
    madd    x0, x9, x10, x0
887:
.endm

/* First matching BufferId index, or UINT64_MAX. Table, query and output pointers. */
LOCAL_FUNCTION lantern_app_buf_find
    UNWIND_END_PROLOGUE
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
END_FUNCTION lantern_app_buf_find

/* Copy bytes for live entries and mapping bytes for double capacity. */
LOCAL_FUNCTION lantern_app_buf_grow
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    add     x11, x10, x10
    add     x11, x11, x10
    add     x10, x9, x9
    add     x10, x10, x9
    lsl     x11, x11, #3
    lsl     x10, x10, #4
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_buf_grow

/* A table entry of the id x0 for the memory x1 of x2 bytes, the table twice as large when full: x0 = 0, or 1 for id 0, an id in use or no memory. */
LOCAL_FUNCTION lantern_app_buf_add
    FRAME 64
    stp     x0, x1, [sp, #16]
    str     x2, [sp, #32]
    cbz     x0, 9f
    APP_FIND_BUF (16 + 32)
    cbnz    x0, 9f
    add     x12, x19, #APP_BUFS
    ldp     x9, x10, [x12]
    ldr     x11, [x12, #16]
    cmp     x10, x11
    b.lo    1f
    /* Full table. Reuse the completed lookup's scratch for migration. */
    b.ne    9f
    cbz     x11, 9f
    MOVQ    x9, 0x0555555555555555
    cmp     x11, x9
    b.hi    9f
    stp     x11, x10, [sp, #48]
    add     x0, sp, #48
    add     x1, sp, #64
    bl      lantern_app_buf_grow
    cbnz    x0, 9f
    ldr     x0, [sp, #72]
    bl      lantern_app_map
    cbz     x0, 9f
    str     x0, [sp, #40]
    ldr     x1, [x19, #APP_BUFS]
    str     x1, [sp, #56]
    ldr     x2, [sp, #64]
    bl      lantern_copy
    ldp     x9, x10, [sp, #40]
    lsl     x10, x10, #1
    str     x9, [x19, #APP_BUFS]
    str     x10, [x19, #(APP_BUFS + 16)]
    add     x0, sp, #56
    add     x1, sp, #64
    CALL_GLOBAL lantern_shell_unmap
    add     x12, x19, #APP_BUFS
    ldp     x9, x10, [x12]
1:  mov     x11, #APP_BUF_ENTRY
    madd    x9, x10, x11, x9
    ldp     x13, x14, [sp, #16]
    stp     x13, x14, [x9]
    ldr     x13, [sp, #32]
    str     x13, [x9, #16]
    add     x10, x10, #1
    str     x10, [x12, #8]
    mov     x0, #0
    UNFRAME 64
9:  mov     x0, #1
    UNFRAME 64
END_FUNCTION lantern_app_buf_add

/*
 * NODE_ACT_BYTES_JOIN x0 (app.md): new memory with the ByteLists of the ids one after another,
 * each at a multiple of 8, kept as the new id's; with no memory or an id with no bytes, a ByteList
 * of no bytes. x20 the action, x21 the count, x22 the bytes, x23 an index, x24 the memory, x25 the
 * place, x26 a ByteList.
 */
LOCAL_FUNCTION lantern_app_bytes_join
    ENTER 32
    mov     x20, x0
    ldr     x21, [x20, #24]
    mov     x22, #0
    mov     x23, #0
1:  cmp     x23, x21
    b.hs    2f
    add     x9, x20, #32
    ldr     x0, [x9, x23, lsl #3]
    APP_FIND_BUF (L + 0)
    cbz     x0, 5f
    ldr     x9, [x0, #8]
    ldr     x9, [x9, #16]
    add     x9, x9, #(24 + 7)
    and     x9, x9, #~7
    add     x22, x22, x9
    add     x23, x23, #1
    b       1b
5:  mov     x22, #0                         /* an id with no bytes: none */
    mov     x21, #0
2:  add     x0, x22, #24
    bl      lantern_app_map
    cbz     x0, 9f
    mov     x24, x0
    add     x9, x22, #24
    mov     x10, #24
    stp     x9, x10, [x24]
    str     x22, [x24, #16]
    add     x25, x24, #24
    mov     x23, #0
3:  cmp     x23, x21
    b.hs    4f
    add     x9, x20, #32
    ldr     x0, [x9, x23, lsl #3]
    APP_FIND_BUF (L + 0)
    ldr     x26, [x0, #8]
    ldr     x9, [x26, #16]
    add     x10, x9, #24
    mov     x11, #24
    stp     x10, x11, [x25]
    str     x9, [x25, #16]
    add     x0, x25, #24
    ldr     x10, [x26, #8]
    add     x1, x26, x10
    mov     x2, x9
    bl      lantern_copy
    ldr     x9, [x26, #16]
    add     x9, x9, #(24 + 7)
    and     x9, x9, #~7
    add     x25, x25, x9
    add     x23, x23, #1
    b       3b
4:  ldr     x0, [x20, #16]
    mov     x1, x24
    add     x2, x22, #24
    bl      lantern_app_buf_add
9:  LEAVE 32
END_FUNCTION lantern_app_bytes_join

/* Decrement the count and replace the selected row with the final one. */
LOCAL_FUNCTION lantern_app_buf_drop
    UNWIND_END_PROLOGUE
    ldr     x13, [x1]
    sub     x9, x13, #1
    mov     x10, #APP_BUF_ENTRY
    madd    x11, x9, x10, x2
    ldr     x10, [x0]
    add     x12, x2, x10
    str     x9, [x1]
    .irp off, 0, 8, 16
    ldr     x9, [x11, #\off]
    str     x9, [x12, #\off]
    .endr
    mov     x0, #0
    ret
END_FUNCTION lantern_app_buf_drop

/*
 * x0 = new memory with a copy of the x1 bytes at x0, or 0. With a source at a multiple of 8,
 * a whole page of the source that is all zero bytes is not written: the new memory is zero
 * already, and the OS keeps no memory for a page nobody writes; the last part of a page is copied. x20 the source, x21 the
 * size, x22 the copy, x23 the page's offset, x24 its bytes.
 */
LOCAL_FUNCTION lantern_app_dup
    ENTER 0
    mov     x20, x0
    mov     x21, x1
    mov     x0, x21
    bl      lantern_app_map
    cbz     x0, 9f
    mov     x22, x0
    tst     x20, #7
    b.eq    1f
    mov     x1, x20                         /* a source not at a multiple of 8: all of it */
    mov     x2, x21
    bl      lantern_copy
    b       8f
1:  mov     x23, #0
2:  subs    x24, x21, x23                   /* the next page: all zero, or a copy */
    b.ls    8f
    add     x10, x20, x23
    mov     x9, #4096
    cmp     x24, x9
    b.lo    4f                              /* the last part of a page: a copy */
    mov     x24, x9
    mov     x11, #0
3:  ldr     x12, [x10, x11]
    cbnz    x12, 4f
    add     x11, x11, #8
    cmp     x11, x24
    b.lo    3b
    b       5f
4:  add     x0, x22, x23
    mov     x1, x10
    mov     x2, x24
    bl      lantern_copy
5:  add     x23, x23, x24
    b       2b
8:  mov     x0, x22
9:  LEAVE 0
END_FUNCTION lantern_app_dup

/*
 * The x1 bytes of the event at x0 join the events of the next step, which grow when full:
 * x0 = 0, or 1 with no memory. x20 the event, x21 its size, x22 the events, x23 a new size, x24 new memory.
 */
LOCAL_FUNCTION lantern_app_event_put
    ENTER 0
    mov     x20, x0
    mov     x21, x1
1:  ldr     x22, [x19, #APP_EVENTS]
    ldr     x9, [x22]
    ldr     x10, [x22, #16]
    add     x11, x10, x21
    add     x11, x11, #24
    cmp     x11, x9
    b.ls    2f
    lsl     x23, x9, #1                     /* twice the room, and the event */
    add     x23, x23, x21
    mov     x0, x23
    bl      lantern_app_map
    cbz     x0, 9f
    mov     x24, x0
    mov     x1, x22
    ldr     x2, [x22, #16]
    add     x2, x2, #24
    bl      lantern_copy
    str     x23, [x24]
    mov     x0, #APP_EVENTS
    bl      lantern_app_unmap
    add     x9, x19, #APP_EVENTS
    stp     x24, x23, [x9]
    b       1b
2:  add     x0, x22, #24
    add     x0, x0, x10
    mov     x1, x20
    mov     x2, x21
    bl      lantern_copy
    ldr     x22, [x19, #APP_EVENTS]
    ldr     x10, [x22, #16]
    add     x10, x10, x21
    str     x10, [x22, #16]
    mov     x0, #0
    LEAVE 0
9:  mov     x0, #1
    LEAVE 0
END_FUNCTION lantern_app_event_put

/*
 * The node (x0 = 0), the store (1) or the Seen (2) moves to new memory, with the field of its
 * room at byte offset x1 doubled, or each field for x1 = 2^64 - 1: x0 = 0, or 1. x20 the kind, x21 the pair, x22 the room, x23 the room's fields,
 * x24 the new memory. Locals: L a size, L+8 an address.
 */
LOCAL_FUNCTION lantern_app_grow
    ENTER 16
    mov     x20, x0
    mov     x9, #APP_NODE
    mov     x10, #APP_NODE_ROOM
    mov     x23, #NODE_ROOM_FIELDS
    cmp     x20, #1
    b.ne    1f
    mov     x9, #APP_STORE
    mov     x10, #APP_STORE_ROOM
    mov     x23, #2
1:  cmp     x20, #2
    b.ne    2f
    mov     x9, #APP_SEEN
    mov     x10, #APP_SEEN_ROOM
    mov     x23, #(SeenRoom__mem / 8)
2:  add     x21, x19, x9
    add     x22, x19, x10
    cmn     x1, #1                          /* one field: its offset, below the fields and a multiple of 8 */
    b.eq    31f
    lsl     x9, x23, #3
    cmp     x1, x9
    b.hs    9f
    tst     x1, #7
    b.ne    9f
    ldr     x10, [x22, x1]
    lsl     x10, x10, #1
    str     x10, [x22, x1]
    b       4f
31: mov     x9, #0
3:  cmp     x9, x23
    b.hs    4f
    ldr     x10, [x22, x9, lsl #3]
    lsl     x10, x10, #1
    str     x10, [x22, x9, lsl #3]
    add     x9, x9, #1
    b       3b
4:  mov     x0, x22                         /* its size */
    add     x1, sp, #L
    cbnz    x20, 41f
    CALL_GLOBAL lantern_node_size
    b       43f
41: cmp     x20, #1
    b.ne    42f
    CALL_GLOBAL lantern_store_size
    b       43f
42: CALL_GLOBAL lantern_seen_size
43: cbnz    x0, 9f
    ldr     x0, [sp, #L]
    bl      lantern_app_map
    cbz     x0, 9f
    mov     x24, x0
    ldr     x9, [sp, #L]
    str     x9, [x24]
    ldr     x0, [x21]                       /* the copy */
    mov     x1, x22
    mov     x2, x24
    cbnz    x20, 51f
    CALL_GLOBAL lantern_node_copy
    b       53f
51: cmp     x20, #1
    b.ne    52f
    CALL_GLOBAL lantern_store_copy
    b       53f
52: CALL_GLOBAL lantern_seen_copy
53: cbnz    x0, 8f
    sub     x0, x21, x19
    bl      lantern_app_unmap
    ldr     x9, [sp, #L]
    stp     x24, x9, [x21]
    mov     x0, #0
    LEAVE 16
8:  str     x24, [sp, #(L + 8)]             /* the copy failed: its memory goes back */
    add     x0, sp, #(L + 8)
    add     x1, sp, #L
    CALL_GLOBAL lantern_shell_unmap
9:  mov     x0, #1
    LEAVE 16
END_FUNCTION lantern_app_grow

/*
 * The state of the BufferId table entry x0 moves to new memory with twice the StateRoom of the
 * App: x0 = 0, or 1. x20 the entry, x21 the fork, x22 the new memory. Locals: L a size, L+8 an address.
 */
LOCAL_FUNCTION lantern_app_regrow
    ENTER 16
    mov     x20, x0
    add     x9, x19, #APP_STATE_ROOM
    mov     x10, #0
1:  ldr     x11, [x9, x10, lsl #3]
    lsl     x11, x11, #1
    str     x11, [x9, x10, lsl #3]
    add     x10, x10, #1
    cmp     x10, #10
    b.lo    1b
    ldr     x9, [x20, #8]                   /* the fork of the state's slot */
    add     x0, x9, #NODE_STATE_SLOT
    add     x1, x19, #APP_CONFIG
    add     x2, sp, #(L + 8)
    bl      lantern_app_fork
    ldr     x21, [sp, #(L + 8)]
    ldr     x0, [x20, #8]
    add     x1, x19, #APP_STATE_ROOM
    add     x2, sp, #L
    mov     x15, x21
    FORK_CALL beacon_state_copy_size
    cbnz    x0, 9f
    ldr     x0, [sp, #L]
    bl      lantern_app_map
    cbz     x0, 9f
    mov     x22, x0
    ldr     x9, [sp, #L]
    str     x9, [x22]
    ldr     x0, [x20, #8]
    add     x1, x19, #APP_STATE_ROOM
    mov     x2, x22
    mov     x15, x21
    FORK_CALL beacon_state_copy
    cbnz    x0, 9f
    add     x0, x20, #8
    add     x1, x20, #16
    CALL_GLOBAL lantern_shell_unmap
    ldr     x9, [sp, #L]
    stp     x22, x9, [x20, #8]
    mov     x0, #0
    LEAVE 16
9:  mov     x0, #1
    LEAVE 16
END_FUNCTION lantern_app_regrow

/*
 * x0 = 0 with the light client store as BufferId 2 (node.md, lantern_node_init: Caller must):
 * lantern_lc_store_init of the anchor state and block with the APP_LC_* capacities; else 1. x20
 * the store, x21 its size. APP_TMP: the LcRoom, then the size.
 */
LOCAL_FUNCTION lantern_app_lc_start
    ENTER 0
    ADDQ    x9, x19, APP_TMP
    mov     x10, #APP_LC_BLOCKS
    mov     x11, #APP_LC_FINALIZED
    stp     x10, x11, [x9]
    mov     x10, #APP_LC_PERIODS
    mov     x11, #APP_LC_BOOTSTRAPS
    stp     x10, x11, [x9, #16]
    mov     x10, #APP_LC_HEADERS
    mov     x11, #APP_LC_COMMITTEES
    stp     x10, x11, [x9, #32]
    mov     x10, #APP_LC_UPDATES
    str     x10, [x9, #48]
    mov     x0, x9
    add     x1, x9, #LcRoom__mem
    CALL_GLOBAL lantern_lc_store_size
    cbnz    x0, 9f
    ldr     x21, [x19, #(APP_TMP + LcRoom__mem)]
    mov     x0, x21
    bl      lantern_app_map
    cbz     x0, 9f
    mov     x20, x0
    str     x21, [x20]
    ADDQ    x0, x19, APP_TMP
    add     x1, x19, #APP_CONFIG
    ldr     x2, [x19, #APP_STATE]
    ldr     x3, [x19, #APP_BLOCK]
    SCRATCH x4
    mov     x5, x20
    CALL_GLOBAL lantern_lc_store_init
    cbnz    x0, 9f
    mov     x0, #NODE_LC_ID
    mov     x1, x20
    mov     x2, x21
    bl      lantern_app_buf_add
    cbnz    x0, 9f
    LEAVE 0
9:  mov     x0, #1
    LEAVE 0
END_FUNCTION lantern_app_lc_start

/*
 * x0 = 0 when the light client store of the table entry x0 is in a new buffer with twice the
 * capacities of each part (lantern_lc_store_copy); else 1. x20 the entry, x21 the new buffer, x22
 * its size. APP_TMP: the LcRoom, then the size.
 */
LOCAL_FUNCTION lantern_app_lc_grow
    ENTER 0
    mov     x20, x0
    ldr     x9, [x20, #8]
    ADDQ    x10, x19, APP_TMP
    mov     x11, #0
1:  add     x12, x9, #LcStore_room
    ldr     x12, [x12, x11, lsl #3]
    lsl     x12, x12, #1
    str     x12, [x10, x11, lsl #3]
    add     x11, x11, #1
    cmp     x11, #7
    b.lo    1b
    mov     x0, x10
    add     x1, x10, #LcRoom__mem
    CALL_GLOBAL lantern_lc_store_size
    cbnz    x0, 9f
    ldr     x22, [x19, #(APP_TMP + LcRoom__mem)]
    mov     x0, x22
    bl      lantern_app_map
    cbz     x0, 9f
    mov     x21, x0
    str     x22, [x21]
    ldr     x0, [x20, #8]
    ADDQ    x1, x19, APP_TMP
    mov     x2, x21
    CALL_GLOBAL lantern_lc_store_copy
    cbnz    x0, 8f
    add     x0, x20, #8                     /* the old buffer goes */
    add     x1, x20, #16
    CALL_GLOBAL lantern_shell_unmap
    stp     x21, x22, [x20, #8]
    mov     x0, #0
    LEAVE 0
8:  str     x21, [sp, #-16]!                /* the new one goes */
    str     x22, [sp, #8]
    mov     x0, sp
    add     x1, sp, #8
    CALL_GLOBAL lantern_shell_unmap
    add     sp, sp, #16
9:  mov     x0, #1
    LEAVE 0
END_FUNCTION lantern_app_lc_grow

/*
 * The WORK action x0, by lantern_node_run with its buffers, again with more room while it asks
 * for it; then its WORK_DONE event joins the next step's. x20 the action, x21-x24 the entries of
 * state_a, state_b, state_c and data (or 0), x25 the tries, x26 the kind.
 */
LOCAL_FUNCTION lantern_app_work
    ENTER 32
    mov     x20, x0
    ldr     x26, [x20, #NodeAction_work_kind]
    mov     x25, #0
    ldr     x0, [x20, #NodeAction_state_a]
    APP_WORK_LOOKUP L
    mov     x21, x0
    ldr     x0, [x20, #NodeAction_state_b]
    mov     x1, #1                          /* ARCHIVE_LOAD: state_b a NODE_DB_REF too */
    cmp     x26, #NODE_WORK_ARCHIVE_LOAD
    b.ne    101f
    bl      lantern_app_work_data
    b       102f
101: APP_WORK_LOOKUP L
102: mov    x22, x0
    ldr     x0, [x20, #NodeAction_state_c]
    APP_WORK_LOOKUP L
    mov     x23, x0
    ldr     x0, [x20, #NodeAction_data]
    mov     x1, #0
    bl      lantern_app_work_data
    mov     x24, x0
    cmn     x21, #1                         /* an id with no buffer */
    ccmn    x22, #1, #4, ne
    ccmn    x23, #1, #4, ne
    ccmn    x24, #1, #4, ne
    b.eq    90f
    mov     x9, #0                          /* the metrics: state_a's slot, and the start time */
    cbz     x21, 100f
    ldr     x9, [x21, #8]
    ldr     x9, [x9, #NODE_STATE_SLOT]
100: STQ    x9, x19, APP_MET_S0
    bl      lantern_app_met_us
    STQ     x0, x19, APP_MET_T0
    MOVQ    x10, NodeEvent_api_bytes + 24 + NODE_API_CHUNK
    cmp     x26, #NODE_WORK_API_CHUNK       /* API_CHUNK: room for a whole chunk */
    b.eq    15f
    cmp     x26, #NODE_WORK_PUBLISH_DECODE  /* PUBLISH_DECODE and PUBLISH_CHECK: room for the bytes of data */
    b.eq    16f
    cmp     x26, #NODE_WORK_PUBLISH_CHECK
    b.eq    16f
    cmp     x26, #NODE_WORK_PRODUCE_CHECK   /* PRODUCE_CHECK with data (produceBlockV4): the same */
    b.eq    16f
    cmp     x26, #NODE_WORK_GOSSIP          /* GOSSIP of a local message (node.md, Local messages): the same */
    b.ne    1f
    ldr     x9, [x20, #NodeAction_target]
    tbz     x9, #63, 1f
16: cbz     x24, 1f
    ldr     x10, [x24, #16]
    cmp     x26, #NODE_WORK_PUBLISH_CHECK   /* a blinded block's check: room for its JSON and a cursor */
    b.ne    161f
    ldr     x9, [x20, #NodeAction_arg]
    tbz     x9, #8, 161f
    lsl     x10, x10, #2
    MOVQ    x9, 4096 + JSON_CURSOR_SIZE + 24
    add     x10, x10, x9
161: add    x10, x10, #(NodeEvent_chunk + 7)
    and     x10, x10, #~7
15: ldr     x9, [x19, #(APP_WORK_EVENT + 8)]
    cmp     x9, x10
    b.hs    1f
    str     x10, [sp, #-16]!
    mov     x0, #APP_WORK_EVENT
    bl      lantern_app_unmap
    ldr     x1, [sp], #16
    mov     x0, #APP_WORK_EVENT
    bl      lantern_app_alloc
    cbz     x0, 91f
1:  ldr     x9, [x19, #APP_WORK_EVENT]      /* the event's room */
    ldr     x10, [x19, #(APP_WORK_EVENT + 8)]
    str     x10, [x9]
    sub     sp, sp, #32                     /* the ninth to twelfth arguments: settings, scratch, event, history */
    ldr     x9, [x19, #APP_KZG]
    str     x9, [sp]
    SCRATCH x9
    str     x9, [sp, #8]
    ldr     x9, [x19, #APP_WORK_EVENT]
    str     x9, [sp, #16]
    str     xzr, [sp, #24]                  /* the twelfth: no history of the Seen */
    ldr     x0, [x19, #APP_NODE]
    ldr     x1, [x19, #APP_STORE]
    ldr     x2, [x19, #APP_SEEN]
    mov     x3, x20
    mov     x4, #0
    cbz     x21, 11f
    ldr     x4, [x21, #8]
11: mov     x5, #0
    cbz     x22, 12f
    ldr     x5, [x22, #8]
12: mov     x6, #0
    cbz     x23, 13f
    ldr     x6, [x23, #8]
13: mov     x7, #0
    cbz     x24, 14f
    ldr     x7, [x24, #8]
14: CALL_GLOBAL lantern_node_run
    add     sp, sp, #32
    cbz     x0, 8f
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.ne    91f
    add     x25, x25, #1                    /* more room: as the runner's shell */
    cmp     x25, #APP_WORK_TRIES
    b.hs    91f
    cmp     x26, #NODE_WORK_SERVE           /* SERVE, NEW_PAYLOAD, FORKCHOICE: a larger event */
    b.eq    2f
    cmp     x26, #NODE_WORK_LC_SERVE
    b.eq    2f
    cmp     x26, #NODE_WORK_LC_PUBLISH
    b.eq    2f
    cmp     x26, #NODE_WORK_NEW_PAYLOAD
    b.eq    2f
    cmp     x26, #NODE_WORK_FORKCHOICE
    b.eq    2f
    cmp     x26, #NODE_WORK_API_ENCODE
    b.eq    2f
    cmp     x26, #NODE_WORK_API_CHUNK
    b.eq    2f
    cmp     x26, #NODE_WORK_API_EVENT
    b.eq    2f
    cmp     x26, #NODE_WORK_PREPARE_PAYLOAD
    b.eq    2f
    cmp     x26, #NODE_WORK_GET_PAYLOAD
    b.eq    2f
    cmp     x26, #NODE_WORK_PRODUCE_BLOCK
    b.eq    2f
    cmp     x26, #NODE_WORK_PRODUCE_BID
    b.eq    2f
    cmp     x26, #NODE_WORK_PUBLISH_DECODE
    b.eq    2f
    cmp     x26, #NODE_WORK_PUBLISH_SIDECAR
    b.eq    2f
    cmp     x26, #NODE_WORK_PUBLISH_CHECK   /* PUBLISH_CHECK: the Seen, and the parent's state */
    b.eq    31f
    cmp     x26, #NODE_WORK_API_SUBMIT      /* API_SUBMIT: the Seen, and a larger event */
    b.eq    7f
    cmp     x26, #NODE_WORK_GOSSIP          /* GOSSIP: the Seen, and the proposer state */
    b.eq    3f
    cmp     x26, #NODE_WORK_TARGET_STATE    /* TARGET_STATE, SLOTS, and IMPORT_BLOCK with store room: state_a */
    b.eq    4f
    cmp     x26, #NODE_WORK_SLOTS
    b.eq    4f
    cmp     x26, #NODE_WORK_REPLAY
    b.eq    4f
    cmp     x26, #NODE_WORK_UPGRADE         /* UPGRADE: state_b, the upgrade's buffer */
    b.eq    6f
    cmp     x26, #NODE_WORK_ARCHIVE_LOAD    /* ARCHIVE_LOAD: state_a, and twice the scratch */
    b.eq    18f
    cmp     x26, #NODE_WORK_RECONSTRUCT     /* RECONSTRUCT: twice the scratch */
    b.eq    181f
    cmp     x26, #NODE_WORK_LC_BLOCK        /* the light client works: state_c, the light client store */
    b.eq    17f
    cmp     x26, #NODE_WORK_LC_HEAD
    b.eq    17f
    cmp     x26, #NODE_WORK_IMPORT_BLOCK
    b.ne    5f
    ldr     x9, [x19, #APP_STORE]
    ldr     x9, [x9, #(Store_blocks + 8)]
    ldr     x10, [x19, #(APP_STORE_ROOM + StoreRoom_nodes)]
    cmp     x9, x10
    b.lo    4f
5:  mov     x0, #1                          /* else the store */
    mov     x1, #-1
    bl      lantern_app_grow
    cbnz    x0, 91f
    b       1b
2:  ldr     x9, [x19, #(APP_WORK_EVENT + 8)]
    lsl     x1, x9, #2
    mov     x0, #APP_WORK_EVENT
    str     x1, [sp, #-16]!
    bl      lantern_app_unmap
    ldr     x1, [sp], #16
    mov     x0, #APP_WORK_EVENT
    bl      lantern_app_alloc
    cbz     x0, 91f
    b       1b
3:  mov     x0, #2                          /* the Seen */
    mov     x1, #-1
    bl      lantern_app_grow
    cbnz    x0, 91f
    cbz     x22, 1b
    mov     x0, x22
    bl      lantern_app_regrow
    cbnz    x0, 91f
    b       1b
31: mov     x0, #2
    mov     x1, #-1
    bl      lantern_app_grow
    cbnz    x0, 91f
4:  cbz     x21, 91f
    mov     x0, x21
    bl      lantern_app_regrow
    cbnz    x0, 91f
    b       1b
6:  cbz     x22, 91f
    mov     x0, x22
    bl      lantern_app_regrow
    cbnz    x0, 91f
    b       1b
17: cbz     x23, 91f
    mov     x0, x23
    bl      lantern_app_lc_grow
    cbnz    x0, 91f
    b       1b
18: cbz     x21, 91f
    mov     x0, x21
    bl      lantern_app_regrow
    cbnz    x0, 91f
181: ldr    x9, [x19, #(APP_SCRATCH + 8)]
    adds    x9, x9, x9
    b.cs    91f
    str     x9, [sp, #-16]!
    mov     x0, #APP_SCRATCH
    bl      lantern_app_unmap
    ldr     x1, [sp], #16
    mov     x0, #APP_SCRATCH
    bl      lantern_app_alloc
    cbz     x0, 91f
    b       1b
7:  mov     x0, #2
    mov     x1, #-1
    bl      lantern_app_grow
    cbnz    x0, 91f
    b       2b
8:  mov     x0, x26
    mov     x1, x24
    bl      lantern_app_met_work
    bl      lantern_app_log_work
    ldr     x0, [x19, #APP_WORK_EVENT]      /* the WORK_DONE event */
    ldr     x1, [x0]
    bl      lantern_app_event_put
    LEAVE 32
90: ADDRESS x0, app_m_buffer                /* an action's BufferId: status 0 */
    mov     x1, #app_m_buffer_len
    mov     x2, #0
    bl      lantern_app_fail_status
    LEAVE 32
91: mov     x2, x0                          /* a work: status <n> */
    ADDRESS x0, app_m_work
    mov     x1, #app_m_work_len
    bl      lantern_app_fail_status
    LEAVE 32
END_FUNCTION lantern_app_work

/*
 * The history's files: no file open, no segment mapped; with a data directory, the node gets
 * NODE_FLAG_DB and room for a segment of slots, and the directory is made (one already there
 * will do; a failure shows at its first file). x27 the AppDb.
 */
LOCAL_FUNCTION lantern_app_db_start
    ENTER 0
    ADDQ    x27, x19, APP_DB
    mov     x9, #-1
    stp     x9, x9, [x27, #AppDb_segment]
    str     x9, [x27, #(AppDb_segment + 16)]
    mov     x10, #0
1:  add     x11, x27, #AppDb_maps
    add     x11, x11, x10, lsl #5
    str     x9, [x11]
    str     xzr, [x11, #8]
    add     x10, x10, #1
    cmp     x10, #APP_DB_MAP_COUNT
    b.lo    1b
    str     xzr, [x27, #AppDb_next_map]
    str     x9, [x27, #AppDb_anchor_slot]
    stp     xzr, xzr, [x27, #AppDb_custody]
    ldr     x10, [x19, #(APP_ANCHOR + 32)]  /* the Db from the anchor's slot */
    str     x10, [x19, #(APP_ANCHOR + NodeAnchor_history_slot)]
    ldr     x21, [x19, #(APP_OPTIONS + AppOptions_data_dir + 8)]
    cbz     x21, 9f
    ldr     x9, [x19, #APP_FLAGS]
    orr     x9, x9, #NODE_FLAG_DB
    str     x9, [x19, #APP_FLAGS]
    MOVQ    x9, DB_SEGMENT_SLOTS
    str     x9, [x19, #(APP_NODE_ROOM + NodeRoom_db_slots)]
    mov     x9, #APP_DB_ROOTS
    str     x9, [x19, #(APP_NODE_ROOM + NodeRoom_db_roots)]
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_archive)]  /* --archive: a state record each DB_ARCHIVE_DIFF slots */
    cmp     x9, #0
    mov     x9, #DB_ARCHIVE_DIFF
    csel    x9, x9, xzr, ne
    str     x9, [x19, #(APP_ANCHOR + NodeAnchor_archive_slots)]
    cmp     x21, #APP_PATH_MAX
    b.hi    9f
    ADDQ    x22, x19, APP_PATH              /* the directory's path */
    str     x21, [x22, #16]
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_data_dir)]
    ldr     x10, [x19, #APP_ARGS]
    add     x1, x10, x9
    add     x0, x22, #24
    mov     x2, x21
    bl      lantern_copy
    mov     x0, x22
    add     x1, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_mkdir
    ADDRESS x0, app_custody_name            /* custody.bin: the anchor's custody_count and custody_slot */
    mov     x1, #app_custody_name_len
    ADDQ    x2, x19, APP_PATH
    APP_MAKE_DB_FILE
    ADDQ    x0, x19, APP_PATH
    add     x1, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_read_file
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 9f
    ldr     x9, [x27, #(AppDb_op + 16)]
    cmp     x9, #16
    b.ne    8f
    ldr     x10, [x27, #(AppDb_op + 8)]
    ldp     x11, x12, [x10, #24]            /* the file's bytes, after the ByteList's 24 */
    ADDQ    x13, x19, APP_ANCHOR
    stp     x11, x12, [x13, #NodeAnchor_custody_count]
    stp     x11, x12, [x27, #AppDb_custody]
8:  add     x0, x27, #(AppDb_op + 8)
    add     x1, x27, #(AppDb_op + 24)
    CALL_GLOBAL lantern_shell_unmap_file
9:  LEAVE 0
END_FUNCTION lantern_app_db_start

/*
 * The custody_count and custody_slot of the NODE_ACT_DB_STATE x0, when they are not those of
 * AppDb_custody: <dir>/custody.bin gets them, 16 bytes, synced, and AppDb_custody takes them; a
 * failure gives a cannot write line. x20 the action, x27 the AppDb. Locals: L a ByteList header,
 * L+24 a u64, L+32 a file.
 */
LOCAL_FUNCTION lantern_app_db_custody
    ENTER 48
    mov     x20, x0
    ADDQ    x27, x19, APP_DB
    ldp     x9, x10, [x20, #40]
    ldp     x11, x12, [x27, #AppDb_custody]
    cmp     x9, x11
    ccmp    x10, x12, #0, eq
    b.eq    99f
    ADDRESS x0, app_custody_name
    mov     x1, #app_custody_name_len
    ADDQ    x2, x19, APP_PATH
    APP_MAKE_DB_FILE
    mov     x9, #1
    str     x9, [sp, #(L + 24)]
    ADDQ    x0, x19, APP_PATH
    add     x1, sp, #(L + 24)
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_open
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 90f
    ldr     x9, [x27, #(AppDb_op + 8)]
    str     x9, [sp, #(L + 32)]
    str     xzr, [sp, #(L + 24)]
    add     x0, sp, #(L + 32)
    add     x1, sp, #(L + 24)
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_truncate
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    add     x9, x20, #40                    /* the 16 bytes, a ByteList in place */
    add     x10, sp, #L
    sub     x9, x9, x10
    mov     x11, #24
    stp     x11, x9, [x10]
    mov     x11, #16
    str     x11, [x10, #16]
    add     x0, sp, #(L + 32)
    add     x1, sp, #L
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_append
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    add     x0, sp, #(L + 32)
    add     x1, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_sync
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    add     x0, sp, #(L + 32)
    CALL_GLOBAL lantern_shell_close
    ldp     x9, x10, [x20, #40]
    stp     x9, x10, [x27, #AppDb_custody]
99: LEAVE 48
89: ldr     x9, [x27, #AppDb_op]
    str     x9, [sp, #(L + 24)]
    add     x0, sp, #(L + 32)
    CALL_GLOBAL lantern_shell_close
    ldr     x9, [sp, #(L + 24)]
    str     x9, [x27, #AppDb_op]
90: ldr     x9, [x27, #AppDb_op]            /* cannot write <path>: error <n> */
    str     x9, [sp, #(L + 24)]
    AM_INC  db_failures
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_write
    mov     x1, #app_m_write_len
    APP_LINE_TEXT
    ADDQ    x0, x19, APP_PATH
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_path
    ADDRESS x0, app_m_error
    mov     x1, #app_m_error_len
    APP_LINE_TEXT
    ldr     x0, [sp, #(L + 24)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    LEAVE 48
END_FUNCTION lantern_app_db_custody

/* The path of segment x1 of blocks (x0 0), sidecars (1) or states (2) in the data directory, <dir>/b<n>.seg, <dir>/s<n>.seg or <dir>/a<n>.seg: a ByteList at APP_PATH. x20 the kind, x21 the segment, x22 the next byte. Locals: L 24 digits. */
LOCAL_FUNCTION lantern_app_db_path
    ENTER 32
    mov     x20, x0
    mov     x21, x1
    ADDQ    x22, x19, APP_PATH
    ldr     x2, [x19, #(APP_OPTIONS + AppOptions_data_dir + 8)]
    cmp     x2, #(APP_PATH_MAX - 32)
    b.hi    8f
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_data_dir)]
    ldr     x10, [x19, #APP_ARGS]
    add     x1, x10, x9
    add     x0, x22, #24
    add     x22, x0, x2
    bl      lantern_copy
    mov     w9, #0x2f                       /* / */
    strb    w9, [x22], #1
    mov     w9, #0x62                       /* b */
    mov     w10, #0x73                      /* s */
    cmp     x20, #0
    csel    w9, w10, w9, ne
    mov     w10, #0x61                      /* a */
    cmp     x20, #2
    csel    w9, w10, w9, eq
    strb    w9, [x22], #1
    add     x11, sp, #(L + 24)              /* the number's digits, from the last */
    mov     x12, x21
    mov     x13, #10
1:  udiv    x14, x12, x13
    msub    x15, x14, x13, x12
    add     w15, w15, #0x30
    strb    w15, [x11, #-1]!
    mov     x12, x14
    cbnz    x12, 1b
    add     x14, sp, #(L + 24)
2:  cmp     x11, x14
    b.hs    3f
    ldrb    w15, [x11], #1
    strb    w15, [x22], #1
    b       2b
3:  mov     w9, #0x2e                       /* .seg */
    strb    w9, [x22], #1
    mov     w9, #0x73
    strb    w9, [x22], #1
    mov     w9, #0x65
    strb    w9, [x22], #1
    mov     w9, #0x67
    strb    w9, [x22], #1
    ADDQ    x10, x19, APP_PATH
    add     x9, x10, #24
    sub     x9, x22, x9
    str     x9, [x10, #16]
    LEAVE 32
8:  ADDQ    x10, x19, APP_PATH              /* a count past the room: the shell gives its error */
    mov     x9, #(APP_PATH_MAX + 1)
    str     x9, [x10, #16]
    LEAVE 32
END_FUNCTION lantern_app_db_path

/* NODE_ACT_DB_APPEND x0: lantern_app_db_write of it with the table entry of its bytes. */
LOCAL_FUNCTION lantern_app_db_append
    FRAME 48
    str     x0, [sp, #16]
    ldr     x0, [x0, #16]
    APP_FIND_BUF (16 + 16)
    cbz     x0, 9f
    mov     x1, x0
    ldr     x0, [sp, #16]
    bl      lantern_app_db_write
9:  UNFRAME 48
END_FUNCTION lantern_app_db_append

/*
 * The record of a NODE_ACT_DB_APPEND x0 at the end of its segment file, with the bytes of the
 * table entry x1: its DbRecord, its bytes and zero bytes to a multiple of 8. A file that is not
 * the open one of its kind opens, and is cut to the record's offset first. A failure gives a line
 * on the standard error, and the file closes, so the next record opens it again: x0 = 0 written,
 * else 1. x20 the action, x21 the kind (0 blocks, 1 sidecars, 2 states), x22 the bytes' table
 * entry, x23 the file, x27 the AppDb. Locals: L a ByteList header, L+24 a u64, L+32 zero bytes.
 */
LOCAL_FUNCTION lantern_app_db_write
    ENTER 48
    mov     x20, x0
    mov     x22, x1
    ADDQ    x27, x19, APP_DB
    ldr     x21, [x20, #32]
    cmp     x21, #2
    b.hi    88f
    add     x23, x27, #AppDb_file
    add     x23, x23, x21, lsl #3
    add     x9, x27, #AppDb_segment
    ldr     x10, [x9, x21, lsl #3]
    ldr     x11, [x20, #24]
    cmp     x10, x11
    b.eq    2f
    cmn     x10, #1                         /* another file of the kind: it closes */
    b.eq    1f
    mov     x0, x23
    CALL_GLOBAL lantern_shell_close
    mov     x9, #-1
    add     x10, x27, #AppDb_segment
    str     x9, [x10, x21, lsl #3]
1:  mov     x0, x21                         /* the segment's file, to append to, cut to the offset */
    ldr     x1, [x20, #24]
    bl      lantern_app_db_path
    mov     x9, #1
    str     x9, [sp, #(L + 24)]
    ADDQ    x0, x19, APP_PATH
    add     x1, sp, #(L + 24)
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_open
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 90f
    ldr     x9, [x27, #(AppDb_op + 8)]
    str     x9, [x23]
    mov     x0, x23
    add     x1, x20, #40
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_truncate
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    ldr     x9, [x20, #24]
    add     x10, x27, #AppDb_segment
    str     x9, [x10, x21, lsl #3]
2:  add     x9, x20, #48                    /* the DbRecord: a ByteList of the action's 64 bytes */
    add     x10, sp, #L
    sub     x9, x9, x10
    mov     x11, #24
    stp     x11, x9, [x10]
    mov     x11, #DbRecord__mem
    str     x11, [x10, #16]
    mov     x0, x23
    add     x1, sp, #L
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_append
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    mov     x0, x23                         /* the bytes */
    ldr     x1, [x22, #8]
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_append
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    ldr     x9, [x22, #8]                   /* zero bytes to a multiple of 8 */
    ldr     x9, [x9, #16]
    neg     x9, x9
    and     x9, x9, #7
    cbz     x9, 99f
    add     x10, sp, #L
    str     xzr, [sp, #(L + 32)]
    mov     x11, #32
    mov     x12, #24
    stp     x12, x11, [x10]
    str     x9, [x10, #16]
    mov     x0, x23
    add     x1, sp, #L
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_append
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
99: mov     x0, #0
    LEAVE 48
88: mov     x0, #1
    LEAVE 48
89: mov     x0, x23                         /* the file closes */
    CALL_GLOBAL lantern_shell_close
    mov     x9, #-1
    add     x10, x27, #AppDb_segment
    str     x9, [x10, x21, lsl #3]
90: ldr     x9, [x27, #AppDb_op]            /* cannot write <path>: error <n> */
    str     x9, [sp, #(L + 24)]
    AM_INC  db_failures
    mov     x0, x21
    ldr     x1, [x20, #24]
    bl      lantern_app_db_path
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_write
    mov     x1, #app_m_write_len
    APP_LINE_TEXT
    ADDQ    x0, x19, APP_PATH
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_path
    ADDRESS x0, app_m_error
    mov     x1, #app_m_error_len
    APP_LINE_TEXT
    ldr     x0, [sp, #(L + 24)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #1
    LEAVE 48
END_FUNCTION lantern_app_db_write

/*
 * NODE_ACT_DB_ARCHIVE x0 (app.md): the state's SSZ bytes in new memory; above offset 0, the
 * diff of them against the record at offset 0 of the segment's file, in new memory too; the
 * record goes as a DB_APPEND's does, in the state segments' file; the memory is freed; then the
 * NODE_EV_DB_ARCHIVE of the segment, the offset and the record (kind 0 when none was written)
 * joins the next step's events. x20 the action, x21 the state's entry, x22 the full record's
 * ByteList, x23 the state's bytes, x24 their size, x25 the diff, x26 its size, x27 the AppDb, x28
 * 1 once written. Locals: L the event (NODE_EV_DB_ARCHIVE_SIZE), L+112 an action of the kind's
 * record (16 to 127), L+240 a table entry, L+264 a ByteList header, L+288 a size.
 */
LOCAL_FUNCTION lantern_app_db_archive
    ENTER 336
    mov     x20, x0
    ADDQ    x27, x19, APP_DB
    mov     x23, #0
    mov     x25, #0
    mov     x28, #0
    mov     x9, #NODE_EV_DB_ARCHIVE_SIZE    /* the event, and the action of its record */
    mov     x10, #NODE_EV_DB_ARCHIVE
    stp     x9, x10, [sp, #L]
    ldp     x9, x10, [x20, #24]             /* segment, offset */
    stp     x9, x10, [sp, #(L + 16)]
    str     x9, [sp, #(L + 112 + 24)]
    mov     x11, #2
    str     x11, [sp, #(L + 112 + 32)]
    str     x10, [sp, #(L + 112 + 40)]
    add     x0, sp, #(L + 112 + 48)
    add     x1, x20, #40
    mov     x2, #DbRecord__mem
    bl      lantern_copy
    ldr     x0, [x20, #16]                  /* the state's SSZ bytes */
    APP_FIND_BUF (L + 304)
    cbz     x0, 60f
    mov     x21, x0
    add     x0, x20, #(40 + DbRecord_slot)
    add     x1, x19, #APP_CONFIG
    add     x2, sp, #(L + 296)
    bl      lantern_app_fork
    mov     x9, #24
    str     x9, [sp, #(L + 264)]
    str     xzr, [sp, #(L + 288)]
    ldr     x15, [sp, #(L + 296)]
    ldr     x0, [x21, #8]
    SCRATCH x1
    add     x2, sp, #(L + 264)
    add     x3, sp, #(L + 288)
    FORK_CALL node_state_bytes
    ldr     x24, [sp, #(L + 288)]
    cmp     x24, #24
    b.ls    60f
    mov     x0, x24
    bl      lantern_app_map
    cbz     x0, 60f
    mov     x23, x0
    str     x24, [x23]
    ldr     x15, [sp, #(L + 296)]
    ldr     x0, [x21, #8]
    SCRATCH x1
    mov     x2, x23
    add     x3, sp, #(L + 288)
    FORK_CALL node_state_bytes
    cbnz    x0, 70f
    mov     x26, x23                        /* the record's bytes: the state's at offset 0 */
    ldr     x9, [x20, #32]
    cbz     x9, 50f
    ldr     x9, [x20, #24]                  /* else the diff against the full state at 0 */
    lsl     x0, x9, #NODE_DB_SEGMENT_SHIFT
    orr     x0, x0, #NODE_DB_REF
    orr     x0, x0, #NODE_DB_STATES
    mov     x1, #0
    bl      lantern_app_work_data
    cmn     x0, #1
    b.eq    70f
    ldr     x22, [x0, #8]
    mov     x9, #24
    str     x9, [sp, #(L + 264)]
    mov     x0, x22
    mov     x1, x23
    add     x2, sp, #(L + 264)
    add     x3, sp, #(L + 288)
    CALL_GLOBAL lantern_db_state_diff
    ldr     x26, [sp, #(L + 288)]
    mov     x0, x26
    bl      lantern_app_map
    cbz     x0, 70f
    mov     x25, x0
    str     x26, [x25]
    mov     x0, x22
    mov     x1, x23
    mov     x2, x25
    add     x3, sp, #(L + 288)
    CALL_GLOBAL lantern_db_state_diff
    cbnz    x0, 70f
    mov     x26, x25
50: ldr     x9, [x26, #16]                  /* the DbRecord: the ByteList header and length of the bytes */
    add     x10, x9, #24
    mov     x11, #24
    stp     x10, x11, [sp, #(L + 112 + 48 + DbRecord_bytes)]
    str     x9, [sp, #(L + 112 + 48 + DbRecord_length)]
    str     xzr, [sp, #(L + 240)]
    str     x26, [sp, #(L + 248)]
    ldr     x9, [x26]
    str     x9, [sp, #(L + 256)]
    add     x0, sp, #(L + 112)
    add     x1, sp, #(L + 240)
    bl      lantern_app_db_write
    cbnz    x0, 70f
    mov     x28, #1
70: cbz     x25, 71f                        /* the memory goes */
    ldr     x9, [x25]
    stp     x25, x9, [sp, #(L + 264)]
    add     x0, sp, #(L + 264)
    add     x1, sp, #(L + 272)
    CALL_GLOBAL lantern_shell_unmap
71: cbz     x23, 60f
    stp     x23, x24, [sp, #(L + 264)]
    add     x0, sp, #(L + 264)
    add     x1, sp, #(L + 272)
    CALL_GLOBAL lantern_shell_unmap
60: add     x0, sp, #(L + 32)               /* the event: the record, kind 0 when none */
    add     x1, sp, #(L + 112 + 48)
    mov     x2, #DbRecord__mem
    bl      lantern_copy
    cbnz    x28, 61f
    str     xzr, [sp, #(L + 32 + DbRecord_kind)]
61: add     x0, sp, #L
    mov     x1, #NODE_EV_DB_ARCHIVE_SIZE
    bl      lantern_app_event_put
    LEAVE 336
END_FUNCTION lantern_app_db_archive

/*
 * NODE_ACT_DB_DROP x0: the segment's file goes: the open file of its kind, when it is that
 * segment, closes; a map of it goes; then the file is deleted. x20 the action, x21 the kind (0
 * blocks, 1 sidecars), x22 the segment, x23 the map key, x25 a map's index, x26 a map, x27 the AppDb.
 */
LOCAL_FUNCTION lantern_app_db_drop
    ENTER 0
    mov     x20, x0
    ADDQ    x27, x19, APP_DB
    ldr     x21, [x20, #24]
    and     x21, x21, #1
    ldr     x22, [x20, #16]
    add     x9, x27, #AppDb_segment         /* the open file of its kind */
    ldr     x10, [x9, x21, lsl #3]
    cmp     x10, x22
    b.ne    1f
    add     x0, x27, #AppDb_file
    add     x0, x0, x21, lsl #3
    CALL_GLOBAL lantern_shell_close
    mov     x9, #-1
    add     x10, x27, #AppDb_segment
    str     x9, [x10, x21, lsl #3]
1:  lsl     x23, x21, #62                   /* its map */
    orr     x23, x23, x22
    mov     x25, #0
2:  cmp     x25, #APP_DB_MAP_COUNT
    b.hs    4f
    add     x26, x27, #AppDb_maps
    add     x26, x26, x25, lsl #5
    ldr     x9, [x26]
    cmp     x9, x23
    b.ne    3f
    ldr     x9, [x26, #8]
    cbz     x9, 21f
    add     x0, x26, #8
    add     x1, x26, #24
    CALL_GLOBAL lantern_shell_unmap_file
21: mov     x9, #-1
    str     x9, [x26]
    str     xzr, [x26, #8]
3:  add     x25, x25, #1
    b       2b
4:  mov     x0, x21                         /* the file */
    mov     x1, x22
    bl      lantern_app_db_path
    ADDQ    x0, x19, APP_PATH
    add     x1, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_remove
    LEAVE 0
END_FUNCTION lantern_app_db_drop

/* Check the record at a 44-bit BufferId offset. Read its ByteList
 * header only if it fits in the mapping. Publish the ByteList offset,
 * or zero so the caller can retry with a fresh mapping. */
LOCAL_FUNCTION lantern_app_db_record
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    mov     x14, #0
    add     x11, x9, #DbRecord__mem
    cmp     x10, x11
    b.lo    8f
    sub     x10, x10, x11
    add     x0, x1, x9
    ldr     x12, [x0, #DbRecord_length]
    cmp     x10, x12
    b.lo    8f
    ldr     x10, [x0, #DbRecord_bytes]
    ldr     x11, [x0, #(DbRecord_bytes + 8)]
    sub     x10, x10, x12
    sub     x10, x10, #24
    sub     x11, x11, #24
    orr     x10, x10, x11
    cbnz    x10, 8f
    add     x14, x9, #DbRecord_bytes
8:  str     x14, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_db_record

/*
 * x0 = the table entry of a work's data BufferId x0 as lantern_app_work_entry gives; for a
 * NODE_DB_REF, the AppDb's view entry x1 (0 data, 1 state_b) of its record in the segment, mapped
 * again when the file grew past the map, or 2^64 - 1 when the record is not there. x20 the
 * reference, x21 the kind (0 blocks, 1 sidecars, 2 states), x22 the segment, x23 the offset, x24
 * the map's key, x25 a map's index, x26 a map, x27 the AppDb, x28 the view.
 */
LOCAL_FUNCTION lantern_app_work_data
    ENTER 32
    tbnz    x0, #63, 1f
    APP_WORK_LOOKUP L
    LEAVE 32
1:  mov     x20, x0
    ADDQ    x27, x19, APP_DB
    ADDQ    x28, x19, APP_DB + AppDb_view
    mov     x9, #48
    madd    x28, x1, x9, x28
    ubfx    x21, x20, #62, #1
    ubfx    x9, x20, #61, #1
    tbz     x20, #62, 11f
    cbnz    x9, 8f                          /* both kinds: none */
11: add     x21, x21, x9, lsl #1
    ubfx    x22, x20, #NODE_DB_SEGMENT_SHIFT, #17
    and     x23, x20, #0xfffffffffff
    lsl     x24, x21, #62
    orr     x24, x24, x22
    mov     x25, #0                         /* the map of the segment */
2:  cmp     x25, #APP_DB_MAP_COUNT
    b.hs    5f
    add     x26, x27, #AppDb_maps
    add     x26, x26, x25, lsl #5
    ldr     x9, [x26]
    cmp     x9, x24
    b.eq    3f
    add     x25, x25, #1
    b       2b
3:  ldr     x1, [x26, #8]
    cbz     x1, 6f
    tst     x23, #7
    b.ne    8f
    ldr     x9, [x26, #16]
    stp     x23, x9, [sp, #L]
    add     x0, sp, #L
    add     x2, sp, #(L + 16)
    bl      lantern_app_db_record
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 6f
    ldr     x10, [x26, #8]
    add     x9, x10, x9
    str     x9, [x28, #8]
    mov     x0, x28
    b       9f
5:  ldr     x25, [x27, #AppDb_next_map]     /* else the next entry in turn */
    add     x9, x25, #1
    and     x9, x9, #(APP_DB_MAP_COUNT - 1)
    str     x9, [x27, #AppDb_next_map]
    add     x26, x27, #AppDb_maps
    add     x26, x26, x25, lsl #5
6:  ldr     x9, [x26, #8]                   /* its old map goes */
    cbz     x9, 7f
    add     x0, x26, #8
    add     x1, x26, #24
    CALL_GLOBAL lantern_shell_unmap_file
7:  mov     x9, #-1
    str     x9, [x26]
    str     xzr, [x26, #8]
    mov     x0, x21
    mov     x1, x22
    bl      lantern_app_db_path
    ADDQ    x0, x19, APP_PATH
    add     x1, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_map_file
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 8f
    ldr     x9, [x27, #(AppDb_op + 8)]
    cbz     x9, 8f
    str     x24, [x26]
    str     x9, [x26, #8]
    ldr     x9, [x27, #(AppDb_op + 16)]
    str     x9, [x26, #16]
    ldr     x9, [x27, #(AppDb_op + 24)]
    str     x9, [x26, #24]
    ldr     x1, [x26, #8]
    cbz     x1, 8f
    tst     x23, #7
    b.ne    8f
    ldr     x9, [x26, #16]
    stp     x23, x9, [sp, #L]
    add     x0, sp, #L
    add     x2, sp, #(L + 16)
    bl      lantern_app_db_record
    ldr     x9, [sp, #(L + 16)]
    cbz     x9, 8f
    ldr     x10, [x26, #8]
    add     x9, x10, x9
    str     x9, [x28, #8]
    mov     x0, x28
    b       9f
8:  mov     x0, #-1
9:  LEAVE 32
END_FUNCTION lantern_app_work_data

/* (args, dir, name, suffix, path) -> status. */
LOCAL_FUNCTION lantern_app_db_file
    UNWIND_END_PROLOGUE
    APP_JOIN_PATH
END_FUNCTION lantern_app_db_file

/* x0 = 1 when the block segment x0's file is there (it opens to read), else 0. x27 the AppDb. Locals: L the mode. */
LOCAL_FUNCTION lantern_app_db_exists
    ENTER 16
    ADDQ    x27, x19, APP_DB
    mov     x1, x0
    mov     x0, #0
    bl      lantern_app_db_path
    str     xzr, [sp, #L]
    ADDQ    x0, x19, APP_PATH
    add     x1, sp, #L
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_open
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 8f
    add     x0, x27, #(AppDb_op + 8)
    CALL_GLOBAL lantern_shell_close
    mov     x0, #1
    LEAVE 16
8:  mov     x0, #0
    LEAVE 16
END_FUNCTION lantern_app_db_exists

/* Last and first segments in, history_slot and slot capacity out. */
LOCAL_FUNCTION lantern_app_db_history
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    sub     x9, x9, x10
    add     x9, x9, #2
    lsl     x11, x10, #DB_SEGMENT_SHIFT
    lsl     x10, x9, #DB_SEGMENT_SHIFT
    str     x11, [x1]
    str     x10, [x1, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_db_history

/* Compare slots with saturating (roots - slots) to avoid doubling overflow. */
LOCAL_FUNCTION lantern_app_db_fit
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    mov     x11, #2
    subs    x9, x9, x10
    csel    x9, x9, xzr, hs
    cmp     x10, x9
    csel    x11, x11, xzr, hs
    ldr     x9, [x0, #16]
    mov     x12, #1
    cmp     x10, x9
    csel    x11, x11, x12, hs
    str     x11, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_db_fit

/*
 * For a start from anchor.ssz: each segment file there, the blocks', the sidecars', then the states', from
 * the segment of history_slot to the end of the Db's room, goes to lantern_node_db_scan; a file
 * with bytes after its last whole record is cut there: x0 = 0, or 2 after a line on the standard
 * error. x20 the kind, x21 the segment, x22 the end, x26 a status, x27 the AppDb. Locals: L a
 * ByteList header, L+24 valid, L+32 the segment, L+40 the kind, L+48 the file's size or a mode,
 * L+56 a file.
 */
LOCAL_FUNCTION lantern_app_db_scan_all
    ENTER 64
    ADDQ    x27, x19, APP_DB
    ldr     x9, [x19, #(APP_ANCHOR + NodeAnchor_history_slot)]
    lsr     x9, x9, #DB_SEGMENT_SHIFT
    ldr     x22, [x19, #(APP_NODE_ROOM + NodeRoom_db_slots)]
    lsr     x22, x22, #DB_SEGMENT_SHIFT
    add     x22, x22, x9
    mov     x20, #0
1:  ldr     x21, [x19, #(APP_ANCHOR + NodeAnchor_history_slot)]
    lsr     x21, x21, #DB_SEGMENT_SHIFT
2:  cmp     x21, x22
    b.hs    7f
    mov     x0, x20
    mov     x1, x21
    bl      lantern_app_db_path
    ADDQ    x0, x19, APP_PATH
    add     x1, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_map_file
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 6f                          /* not there */
    ldr     x9, [x27, #(AppDb_op + 8)]
    cbz     x9, 6f                          /* empty */
    add     x11, sp, #L                     /* its bytes: a ByteList of the map */
    sub     x12, x9, x11
    mov     x13, #24
    stp     x13, x12, [x11]
    ldr     x10, [x27, #(AppDb_op + 16)]
    str     x10, [x11, #16]
    str     x10, [sp, #(L + 48)]
    stp     x21, x20, [sp, #(L + 32)]
    ldr     x0, [x19, #APP_NODE]
    add     x1, sp, #(L + 32)
    add     x2, sp, #(L + 40)
    add     x3, sp, #L
    add     x4, sp, #(L + 24)
    CALL_GLOBAL lantern_node_db_scan
    mov     x26, x0
    add     x0, x27, #(AppDb_op + 8)
    add     x1, x27, #(AppDb_op + 24)
    CALL_GLOBAL lantern_shell_unmap_file
    cbnz    x26, 8f
    ldr     x9, [sp, #(L + 24)]             /* bytes after the last whole record: the file is cut there */
    ldr     x10, [sp, #(L + 48)]
    cmp     x9, x10
    b.hs    6f
    mov     x9, #1
    str     x9, [sp, #(L + 48)]
    ADDQ    x0, x19, APP_PATH
    add     x1, sp, #(L + 48)
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_open
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 6f
    ldr     x9, [x27, #(AppDb_op + 8)]
    str     x9, [sp, #(L + 56)]
    add     x0, sp, #(L + 56)
    add     x1, sp, #(L + 24)
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_truncate
    add     x0, sp, #(L + 56)
    CALL_GLOBAL lantern_shell_close
6:  add     x21, x21, #1
    b       2b
7:  add     x20, x20, #1
    cmp     x20, #3
    b.lo    1b
    mov     x0, #0
    LEAVE 64
8:  ADDQ    x9, x19, APP_PATH               /* <path>: status <n> */
    add     x0, x9, #24
    ldr     x1, [x9, #16]
    mov     x2, x26
    bl      lantern_app_fail_status
    LEAVE 64
END_FUNCTION lantern_app_db_scan_all

/*
 * NODE_ACT_DB_STATE x0 of a block at the first slot of its epoch (the anchor of
 * get_forkchoice_store), above the slot of the last anchor this run wrote: the open segment files are synced; <dir>/anchor.tmp gets two ByteLists, the second at the
 * first multiple of 8 after the first: the state's SSZ bytes, then those of its block's message;
 * it is synced and renamed over <dir>/anchor.ssz, and the directory is synced. A failure gives a
 * line on the standard error. x20 the action, x21 the state's entry, x22 the block's entry, x23
 * the state's ByteList, x24 its size, x27 the AppDb. Locals: L a ByteList header, L+24 a u64,
 * L+32 zero bytes, L+40 a size, L+48 the fork, L+56 the file, L+64 the message's ByteList header,
 * L+88 the microseconds at the start. A written anchor joins db_anchors, and its run time anchor_seconds.
 */
LOCAL_FUNCTION lantern_app_db_state
    ENTER 128
    mov     x20, x0
    ADDQ    x27, x19, APP_DB
    mov     x23, #0
    ldr     x9, [x20, #32]                  /* a block at the first slot of its epoch only */
    tst     x9, #(SLOTS_PER_EPOCH - 1)
    b.ne    99f
    ldr     x9, [x27, #AppDb_anchor_slot]   /* above the last anchor written: 2^64 - 1 is none */
    add     x9, x9, #1
    ldr     x10, [x20, #32]
    cmp     x10, x9
    b.lo    99f
    bl      lantern_app_met_us
    str     x0, [sp, #(L + 88)]
    ldr     x0, [x20, #16]
    APP_FIND_BUF (L + 96)
    cbz     x0, 99f
    mov     x21, x0
    ldr     x0, [x20, #24]
    APP_FIND_BUF (L + 96)
    cbz     x0, 99f
    mov     x22, x0
    mov     x9, #0                          /* the open segment files are synced */
2:  add     x10, x27, #AppDb_segment
    ldr     x11, [x10, x9, lsl #3]
    cmn     x11, #1
    b.eq    3f
    str     x9, [sp, #(L + 24)]
    add     x0, x27, #AppDb_file
    add     x0, x0, x9, lsl #3
    add     x1, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_sync
    ldr     x9, [sp, #(L + 24)]
3:  add     x9, x9, #1
    cmp     x9, #3
    b.lo    2b
    add     x0, x20, #32
    add     x1, x19, #APP_CONFIG
    add     x2, sp, #(L + 48)
    bl      lantern_app_fork
    mov     x9, #24
    str     x9, [sp, #L]
    str     xzr, [sp, #(L + 40)]
    ldr     x15, [sp, #(L + 48)]
    ldr     x0, [x21, #8]
    SCRATCH x1
    add     x2, sp, #L
    add     x3, sp, #(L + 40)
    FORK_CALL node_state_bytes
    ldr     x24, [sp, #(L + 40)]
    cmp     x24, #24
    b.ls    99f
    mov     x0, x24
    bl      lantern_app_map
    cbz     x0, 99f
    mov     x23, x0
    str     x24, [x23]
    ldr     x15, [sp, #(L + 48)]
    ldr     x0, [x21, #8]
    SCRATCH x1
    mov     x2, x23
    add     x3, sp, #(L + 40)
    FORK_CALL node_state_bytes
    cbnz    x0, 98f
    /* anchor.tmp, cut to 0 */
    ADDRESS x0, app_anchor_tmp_name
    mov     x1, #app_anchor_tmp_name_len
    ADDQ    x2, x19, APP_PATH
    APP_MAKE_DB_FILE
    mov     x9, #1
    str     x9, [sp, #(L + 24)]
    ADDQ    x0, x19, APP_PATH
    add     x1, sp, #(L + 24)
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_open
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 90f
    ldr     x9, [x27, #(AppDb_op + 8)]
    str     x9, [sp, #(L + 56)]
    str     xzr, [sp, #(L + 24)]
    add     x0, sp, #(L + 56)
    add     x1, sp, #(L + 24)
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_truncate
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    add     x10, sp, #L                     /* the state's ByteList, its header and bytes */
    sub     x9, x23, x10
    mov     x11, #24
    stp     x11, x9, [x10]
    str     x24, [x10, #16]
    add     x0, sp, #(L + 56)
    add     x1, sp, #L
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_append
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    neg     x9, x24                         /* zero bytes to a multiple of 8 */
    and     x9, x9, #7
    cbz     x9, 4f
    str     xzr, [sp, #(L + 32)]
    mov     x10, #24
    mov     x11, #32
    stp     x10, x11, [sp, #L]
    str     x9, [sp, #(L + 16)]
    add     x0, sp, #(L + 56)
    add     x1, sp, #L
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_append
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
4:  ldr     x9, [x22, #8]                   /* the message's ByteList: its header, then its bytes, from 100 of the SignedBeaconBlock */
    ldr     x9, [x9, #16]
    sub     x9, x9, #100
    add     x10, x9, #24
    mov     x11, #24
    stp     x10, x11, [sp, #(L + 64)]
    str     x9, [sp, #(L + 80)]
    mov     x12, #64
    stp     x11, x12, [sp, #L]
    str     x11, [sp, #(L + 16)]
    add     x0, sp, #(L + 56)
    add     x1, sp, #L
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_append
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    ldr     x9, [x22, #8]
    ldr     x10, [x9, #8]
    add     x10, x9, x10
    add     x10, x10, #100
    add     x11, sp, #L
    sub     x10, x10, x11
    mov     x12, #24
    stp     x12, x10, [x11]
    ldr     x10, [x9, #16]
    sub     x10, x10, #100
    str     x10, [x11, #16]
    add     x0, sp, #(L + 56)
    add     x1, sp, #L
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_append
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    add     x0, sp, #(L + 56)
    add     x1, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_sync
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 89f
    add     x0, sp, #(L + 56)
    CALL_GLOBAL lantern_shell_close
    /* over anchor.ssz, and the directory synced */
    ADDRESS x0, app_anchor_name
    mov     x1, #app_anchor_name_len
    ADDQ    x2, x19, APP_PATH2
    APP_MAKE_DB_FILE
    ADDQ    x0, x19, APP_PATH
    ADDQ    x1, x19, APP_PATH2
    add     x2, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_rename
    ldr     x9, [x27, #AppDb_op]
    cbnz    x9, 90f
    ADDRESS x0, app_anchor_name
    mov     x1, #0
    ADDQ    x2, x19, APP_PATH
    APP_MAKE_DB_FILE
    ADDQ    x0, x19, APP_PATH
    add     x1, x27, #AppDb_op
    CALL_GLOBAL lantern_shell_sync_dir
    ldr     x9, [x20, #32]
    str     x9, [x27, #AppDb_anchor_slot]
    AM_INC  db_anchors
    bl      lantern_app_met_us                      /* its run time */
    ldr     x9, [sp, #(L + 88)]
    sub     x2, x0, x9
    MOVQ    x0, AppMetrics_anchor_seconds
    mov     x1, #METRIC_BOUNDS_DEFAULT
    APP_OBSERVE 96
    b       98f
89: add     x0, sp, #(L + 56)               /* the file closes */
    CALL_GLOBAL lantern_shell_close
90: ldr     x9, [x27, #AppDb_op]            /* cannot write <path>: error <n> */
    str     x9, [sp, #(L + 24)]
    AM_INC  db_failures
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_write
    mov     x1, #app_m_write_len
    APP_LINE_TEXT
    ADDQ    x0, x19, APP_PATH
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_path
    ADDRESS x0, app_m_error
    mov     x1, #app_m_error_len
    APP_LINE_TEXT
    ldr     x0, [sp, #(L + 24)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
98: cbz     x23, 99f                        /* the bytes' memory goes back */
    str     x23, [sp, #(L + 24)]
    str     x24, [sp, #(L + 40)]
    add     x0, sp, #(L + 24)
    add     x1, sp, #(L + 40)
    CALL_GLOBAL lantern_shell_unmap
99: LEAVE 128
END_FUNCTION lantern_app_db_state

/* Work references distinguish an absent id (zero), a missing id (-1)
 * and a live buffer (one plus its record index). */
LOCAL_FUNCTION lantern_app_work_entry
    UNWIND_END_PROLOGUE
    mov     x9, #0
    ldr     x10, [x1]
    cbz     x10, 4f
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
2:  mov     x9, #-2
3:  add     x9, x9, #1
4:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_work_entry

/*
 * Before the actions of a step (app.md): the beacon_attestation messages of its GOSSIP works, their
 * signatures checked at once on the pool into the PubkeyCache's SigTable, which the works' checks
 * then read. Only with a PubkeyCache and workers. x20 the next action, x21 the end, x22 data, x23 an
 * action or a state, x24 the SigTable, x25 the first action, x26 the entries.
 */
LOCAL_FUNCTION lantern_app_sigs
    ENTER 32
    LDQ     x9, x19, (APP_CONFIG + CONFIG_PUBKEY_CACHE)
    cbz     x9, 99f
    LDQ     x10, x19, (APP_THREADS + ShellPool_workers)
    cbz     x10, 99f
    add     x24, x9, #PUBKEY_SIGS
    str     xzr, [x24, #SigTable_used]
    ldr     x20, [x19, #APP_ACTIONS]
    ldr     x21, [x20, #16]
    add     x20, x20, #24
    add     x21, x20, x21
    mov     x25, x20
    mov     x26, #0
1:  cmp     x20, x21
    b.hs    5f
    ldr     x9, [x20, #8]
    cmp     x9, #NODE_ACT_WORK
    b.ne    4f
    ldr     x9, [x20, #NodeAction_work_kind]
    cmp     x9, #NODE_WORK_GOSSIP
    b.ne    4f
    ldr     x9, [x20, #NodeAction_arg]
    and     x9, x9, #255
    cmp     x9, #GOSSIP_BEACON_ATTESTATION
    b.ne    4f
    ldp     x9, x10, [x24, #SigTable_used]  /* room for an entry of one key */
    add     x9, x9, #SIG_ENTRY_ONE
    cmp     x9, x10
    b.hi    5f
    ldr     x22, [x20, #NodeAction_data]    /* its bytes: the BYTES_PUT of its id before it */
    cbz     x22, 4f
    mov     x23, x25
2:  cmp     x23, x20
    b.hs    4f
    ldr     x9, [x23, #8]
    cmp     x9, #NODE_ACT_BYTES_PUT
    b.ne    3f
    ldr     x9, [x23, #16]
    cmp     x9, x22
    b.eq    31f
3:  ldr     x9, [x23]
    add     x23, x23, x9
    b       2b
31: add     x22, x23, #24
    ldr     x0, [x20, #NodeAction_state_a]  /* the head */
    APP_WORK_LOOKUP L
    cmn     x0, #1
    b.eq    4f
    cbz     x0, 4f
    ldr     x23, [x0, #8]
    ldr     x0, [x19, #APP_NODE]
    ldr     x1, [x19, #APP_STORE]
    mov     x2, x23
    mov     x3, x22
    SCRATCH x4
    ldr     x9, [x24, #SigTable_used]
    add     x5, x24, #SigTable_entries
    add     x5, x5, x9
    CALL_GLOBAL lantern_node_sig_input
    cbnz    x0, 4f
    cbz     x1, 4f
    ldr     x9, [x24, #SigTable_used]
    add     x9, x9, #SIG_ENTRY_ONE
    str     x9, [x24, #SigTable_used]
    add     x26, x26, #1
4:  ldr     x9, [x20]
    add     x20, x20, x9
    b       1b
5:  cmp     x26, #2                         /* two or more: the jobs */
    b.lo    99f
    LDQ     x9, x19, (APP_THREADS + ShellPool_workers)
    add     x9, x9, #1
    cmp     x9, x26
    csel    x9, x9, x26, lo
    cmp     x9, #APP_SIG_JOBS
    mov     x10, #APP_SIG_JOBS
    csel    x9, x9, x10, ls
    ADDQ    x10, x19, APP_SIGS
    stp     x24, x9, [x10]
    ADDRESS x11, lantern_app_sig_job
    stp     x11, x10, [sp, #L]
    str     x9, [sp, #(L + 16)]
    ADDQ    x0, x19, APP_THREADS
    add     x1, sp, #L
    CALL_GLOBAL lantern_shell_pool_run
99: LEAVE 32
END_FUNCTION lantern_app_sigs

/*
 * A job of lantern_app_sigs: of the APP_SIGS record x0 (the SigTable, the jobs n, then n scratches of
 * APP_SIG_SCRATCH bytes), each entry k with k mod n = x1: crypto_bls_verify of its key, message and
 * signature into its valid. x20 the record, x21 the job, x22 the next entry, x23 the end, x24 k,
 * x25 the scratch, x26 n.
 */
LOCAL_FUNCTION lantern_app_sig_job
    ENTER 0
    mov     x20, x0
    mov     x21, x1
    ldp     x9, x26, [x20]
    ldr     x10, [x9, #SigTable_used]
    add     x22, x9, #SigTable_entries
    add     x23, x22, x10
    MOVQ    x11, APP_SIG_SCRATCH
    madd    x25, x21, x11, x20
    add     x25, x25, #16
    mov     x24, #0
1:  cmp     x22, x23
    b.hs    9f
    udiv    x9, x24, x26
    msub    x9, x9, x26, x24
    cmp     x9, x21
    b.ne    2f
    MOVQ    x9, APP_SIG_SCRATCH
    str     x9, [x25]
    add     x0, x22, #SigEntry_key
    add     x1, x22, #SigEntry_message
    add     x2, x22, #SigEntry_signature
    mov     x3, x25
    add     x4, x22, #SigEntry_valid
    CALL_GLOBAL crypto_bls_verify
2:  ldr     x9, [x22, #SigEntry_keys]
    mov     x10, #48
    mul     x9, x9, x10
    add     x9, x9, #SigEntry_key
    add     x22, x22, x9
    add     x24, x24, #1
    b       1b
9:  mov     x0, #0
    LEAVE 0
END_FUNCTION lantern_app_sig_job

/*
 * The actions of the step, in order: BYTES_PUT, STATE_COPY, STATE_FREE and BYTES_FREE on the
 * BufferId table, WORK by lantern_app_work. x20 the next action, x21 the end, x22 its size, x23 an entry.
 */
LOCAL_FUNCTION lantern_app_actions
    ENTER 32
    bl      lantern_app_sigs                /* the gossip signatures at once, first */
    ldr     x20, [x19, #APP_ACTIONS]
    ldr     x21, [x20, #16]
    add     x20, x20, #24
    add     x21, x20, x21
1:  cmp     x20, x21
    b.hs    9f
    ldr     x22, [x20]
    ldr     x9, [x20, #8]
    cmp     x9, #NODE_ACT_DB_APPEND
    b.ne    11f
    ldr     x0, [x20, #16]                  /* the metrics: the record and its bytes, by kind */
    APP_FIND_BUF (L + 0)
    ldr     x12, [x20, #32]
    and     x12, x12, #1
    AM_INC_AT db_records, x12
    cbz     x0, 190f
    ldr     x13, [x0, #16]
    ADDQ    x10, x19, APP_METRICS + AppMetrics_db_bytes
    ldr     x11, [x10, x12, lsl #3]
    add     x11, x11, x13
    str     x11, [x10, x12, lsl #3]
190: mov    x0, x20                         /* DB_APPEND: the record in its segment file */
    bl      lantern_app_db_append
    b       8f
11: cmp     x9, #NODE_ACT_DB_DROP
    b.ne    12f
    AM_INC  db_drops
    mov     x0, x20                         /* DB_DROP: the segment's file goes */
    bl      lantern_app_db_drop
    b       8f
12: cmp     x9, #NODE_ACT_DB_STATE
    b.ne    120f
    mov     x0, x20                         /* DB_STATE: custody.bin, anchor.ssz */
    bl      lantern_app_db_custody
    mov     x0, x20
    bl      lantern_app_db_state
    b       8f
120: cmp    x9, #NODE_ACT_DB_ARCHIVE
    b.ne    10f
    mov     x12, #2
    AM_INC_AT db_records, x12
    mov     x0, x20                         /* DB_ARCHIVE: a state record */
    bl      lantern_app_db_archive
    b       8f
10: cmp     x9, #NODE_ACT_STATE_BYTES
    b.ne    13f
    mov     x0, x20                         /* STATE_BYTES: the state's SSZ bytes */
    bl      lantern_app_state_bytes
    b       8f
13: cmp     x9, #NODE_ACT_BYTES_PUT
    b.ne    131f
    add     x0, x20, #24                    /* BYTES_PUT: a copy of the ByteList */
    ldr     x1, [x20, #24]
    bl      lantern_app_dup
    cbz     x0, 8f
    mov     x1, x0
    ldr     x0, [x20, #16]
    ldr     x2, [x20, #24]
    bl      lantern_app_buf_add
    b       8f
131: cmp    x9, #NODE_ACT_BYTES_NEW
    b.ne    132f
    ldr     x0, [x20, #24]                  /* BYTES_NEW: a ByteList of the size, its bytes zero */
    bl      lantern_app_map
    cbz     x0, 8f
    ldr     x9, [x20, #24]
    sub     x10, x9, #24
    mov     x11, #24
    str     x9, [x0]
    stp     x11, x10, [x0, #8]
    mov     x1, x0
    ldr     x0, [x20, #16]
    ldr     x2, [x20, #24]
    bl      lantern_app_buf_add
    b       8f
132: cmp    x9, #NODE_ACT_BYTES_JOIN
    b.ne    2f
    mov     x0, x20                         /* BYTES_JOIN: the ByteLists of the ids, one after another */
    bl      lantern_app_bytes_join
    b       8f
2:  cmp     x9, #NODE_ACT_STATE_COPY
    b.ne    3f
    ldr     x0, [x20, #16]                  /* STATE_COPY: a copy of the source buffer */
    APP_FIND_BUF (L + 0)
    cbz     x0, 8f
    mov     x23, x0
    ldp     x0, x1, [x23, #8]
    bl      lantern_app_dup
    cbz     x0, 8f
    mov     x1, x0
    ldr     x0, [x20, #24]
    ldr     x2, [x23, #16]
    bl      lantern_app_buf_add
    b       8f
3:  cmp     x9, #NODE_ACT_STATE_FREE
    ccmp    x9, #NODE_ACT_BYTES_FREE, #4, ne
    b.ne    4f
    ldr     x0, [x20, #16]                  /* STATE_FREE, BYTES_FREE */
    APP_FIND_BUF (L + 0)
    cbz     x0, 8f
    ldr     x2, [x19, #APP_BUFS]
    sub     x9, x0, x2
    ldp     x10, x11, [x0, #8]
    str     x9, [sp, #L]
    stp     x10, x11, [sp, #(L + 8)]
    add     x0, sp, #L
    ADDQ    x1, x19, (APP_BUFS + 8)
    bl      lantern_app_buf_drop
    cbnz    x0, 8f
    add     x0, sp, #(L + 8)
    add     x1, sp, #(L + 16)
    CALL_GLOBAL lantern_shell_unmap
    b       8f
4:  cmp     x9, #NODE_ACT_WORK
    b.ne    5f
    mov     x0, x20
    bl      lantern_app_work
    b       8f
5:  cmp     x9, #NODE_ACT_ENGINE
    b.ne    51f
    mov     x0, x20
    bl      lantern_app_engine_request
    b       8f
51: cmp     x9, #NODE_ACT_BUILDER
    b.ne    6f
    mov     x0, x20
    bl      lantern_app_builder_request
    b       8f
6:  cmp     x9, #NODE_ACT_DISCV5
    b.ne    7f
    AM_INC  lookups
    ldr     x9, [x20, #(24 + 8)]            /* DISCV5: its events join discv5's */
    add     x0, x20, #24
    add     x0, x0, x9
    ldr     x1, [x20, #(24 + 16)]
    APP_DV_PUT
    b       8f
7:  cmp     x9, #NODE_ACT_P2P_LIST
    b.ne    71f
    ldr     x0, [x19, #APP_SHELL]           /* P2P_LIST: the shell requests of libp2p */
    add     x1, x20, #16
    ldr     x2, [x19, #APP_SHELL_EVENTS]
    CALL_GLOBAL libp2p_shell_perform
    b       8f
71: cmp     x9, #NODE_ACT_API_SEND
    ccmp    x9, #NODE_ACT_API_CLOSE, #4, ne
    b.ne    8f
    mov     x0, x20                         /* API_SEND, API_CLOSE: to the Beacon API's connection */
    bl      lantern_app_api_action
8:  add     x20, x20, x22
    b       1b
9:  bl      lantern_app_api_flush                   /* the answers go out now */
    LEAVE 32
END_FUNCTION lantern_app_actions

/*
 * lantern_node_step with the events of the App and the libp2p state x0 and Tick x1 (both 0 with
 * no network), again with a larger node and actions while it asks for them; then the accepted
 * events leave the queue and the actions run. x20 p2p, x21 tick, x22 the tries.
 */
LOCAL_FUNCTION lantern_app_step
    ENTER 16
    mov     x20, x0
    mov     x21, x1
    mov     x22, #0
1:  bl      lantern_app_met_us                      /* the step's run time (app.md, the metrics) */
    STQ     x0, x19, APP_MET_T1
    ldr     x9, [x19, #APP_ACTIONS]
    mov     x10, #24
    stp     x10, xzr, [x9, #8]
    ldr     x0, [x19, #APP_NODE]
    ldr     x1, [x19, #APP_STORE]
    mov     x2, x20
    mov     x3, x21
    ldr     x4, [x19, #APP_EVENTS]
    SCRATCH x5
    ldr     x6, [x19, #APP_ACTIONS]
    add     x7, x19, #APP_RESULT
    CALL_GLOBAL lantern_node_step
    STQ     x0, x19, APP_MET_ST
    bl      lantern_app_met_us
    LDQ     x9, x19, APP_MET_T1
    sub     x2, x0, x9
    MOVQ    x0, AppMetrics_step_seconds
    mov     x1, #METRIC_BOUNDS_WORK
    APP_OBSERVE 0
    LDQ     x0, x19, APP_MET_ST
    cbz     x0, 3f
    cmp     x0, #LANTERN_BUFFER_TOO_SMALL
    b.ne    2f
    add     x22, x22, #1
    cmp     x22, #APP_STEP_TRIES
    b.hs    21f
    ldr     x9, [x19, #(APP_RESULT + NodeStepResult_short)]   /* the buffer short of room grows */
    cmp     x9, #NODE_SHORT_NODE
    b.ne    11f
    mov     x0, #0                          /* the node: the field that is short */
    ldr     x1, [x19, #(APP_RESULT + NodeStepResult_room)]
    bl      lantern_app_grow
    cbnz    x0, 21f
    b       1b
11: mov     x23, #APP_ACTIONS               /* actions, or scratch: twice the room */
    cmp     x9, #NODE_SHORT_SCRATCH
    b.ne    12f
    mov     x23, #APP_SCRATCH
12: add     x9, x19, x23
    ldr     x9, [x9, #8]
    adds    x24, x9, x9
    b.cs    21f
    mov     x0, x23
    bl      lantern_app_unmap
    mov     x0, x23
    mov     x1, x24
    bl      lantern_app_alloc
    cbz     x0, 21f
    b       1b
21: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* a node step: no room in buffer <short> */
    ADDRESS x0, app_m_step
    mov     x1, #app_m_step_len
    APP_LINE_TEXT
    ADDRESS x0, app_m_room
    mov     x1, #app_m_room_len
    APP_LINE_TEXT
    ldr     x0, [x19, #(APP_RESULT + NodeStepResult_short)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    LEAVE 16
2:  mov     x2, x0                          /* a node step: status <n> */
    ADDRESS x0, app_m_step
    mov     x1, #app_m_step_len
    bl      lantern_app_fail_status
    LEAVE 16
3:  ldr     x9, [x19, #APP_EVENTS]          /* the accepted events leave the queue */
    ldr     x10, [x9, #16]
    add     x11, x9, #24
    mov     x12, #0
    ldr     x13, [x19, #APP_RESULT]
4:  cbz     x13, 5f
    cmp     x12, x10
    b.hs    5f
    ldr     x14, [x11, x12]
    add     x12, x12, x14
    sub     x13, x13, #1
    b       4b
5:  sub     x2, x10, x12
    str     x2, [x9, #16]
    mov     x0, x11
    add     x1, x11, x12
    bl      lantern_copy
    bl      lantern_app_actions
    LEAVE 16
END_FUNCTION lantern_app_step


/* Classify four public boot-record characters through the ETHLIB sextet
 * table. Bits 42, 36, 30 and 24 flag non-alphabet characters. */
LOCAL_FUNCTION lantern_app_base64url
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    lsr     x11, x9, #24
    and     x11, x11, #255
    lsl     x11, x11, #3
    add     x11, x1, x11
    ldr     x10, [x11]
    lsr     x11, x9, #16
    and     x11, x11, #255
    lsl     x11, x11, #3
    add     x11, x1, x11
    ldr     x11, [x11]
    lsl     x11, x11, #6
    orr     x10, x10, x11
    lsr     x11, x9, #8
    and     x11, x11, #255
    lsl     x11, x11, #3
    add     x11, x1, x11
    ldr     x11, [x11]
    lsl     x11, x11, #12
    orr     x10, x10, x11
    mov     x11, x9
    and     x11, x11, #255
    lsl     x11, x11, #3
    add     x11, x1, x11
    ldr     x11, [x11]
    lsl     x11, x11, #18
    orr     x10, x10, x11
    str     x10, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_base64url

/*
 * A NODE_EV_ENR event of each record of --boot-nodes, with commas between them; a line on
 * the standard error for one that is not "enr:" and lantern_base64url. x20 the next byte, x21 the end, x22
 * the record's start, x23 the record's number, x24 the event at APP_RECORD. Locals at L: length, then cursor, remaining, written, group, result and count (length reused).
 */
LOCAL_FUNCTION lantern_app_boot_nodes
    ENTER 48
    add     x24, x19, #APP_RECORD
    ldr     x9, [x19, #APP_ARGS]
    ldp     x10, x11, [x19, #(APP_OPTIONS + AppOptions_boot_nodes)]
    add     x20, x9, x10
    add     x21, x20, x11
    mov     x23, #0
1:  cmp     x20, x21
    b.hs    9f
    mov     x22, x20                        /* a record: to a comma or the end */
2:  cmp     x20, x21
    b.hs    3f
    ldrb    w9, [x20]
    cmp     w9, #0x2c
    b.eq    3f
    add     x20, x20, #1
    b       2b
3:  sub     x1, x20, x22
    add     x20, x20, #1                    /* past the comma */
    add     x23, x23, #1
    cmp     x1, #4
    b.lo    7f
    mov     x0, x22
    str     x1, [sp, #L]
    mov     x1, #4
    ADDRESS x2, app_enr_prefix
    mov     x3, #4
    add     x9, sp, #(L + 16)
    stp     x1, x3, [x9]
    mov     x1, x9
    add     x3, x9, #16
    bl      lantern_app_name_is
    ldr     x0, [sp, #(L + 32)]
    cbz     x0, 7f
    add     x0, x22, #4
    ldr     x1, [sp, #L]
    sub     x1, x1, #4
    stp     x0, x1, [sp, #L]
    str     xzr, [sp, #(L + 16)]
961: ldp     x0, x1, [sp, #L]
    mov     w9, #0x4141
    movk    w9, #0x4141, lsl #16
    str     x9, [sp, #(L + 24)]
    add     x10, sp, #(L + 24)
    mov     x11, #0
962: cbz     x1, 963f
    ldrb    w12, [x0], #1
    sub     x1, x1, #1
    cmp     w12, #0x3d
    b.eq    963f
    strb    w12, [x10, x11]
    add     x11, x11, #1
    cmp     x11, #4
    b.lo    962b
963: cbz     x11, 965f
    stp     x0, x1, [sp, #L]
    str     x11, [sp, #(L + 40)]
    mov     x0, x10
    ADDRESS x1, app_base64url_decode
    add     x2, sp, #(L + 32)
    bl      lantern_app_base64url
    cbnz    x0, 7f
    ldr     x9, [sp, #(L + 32)]
    lsr     x10, x9, #24
    cbnz    x10, 7f
    ldr     x11, [sp, #(L + 40)]
    ldr     x12, [sp, #(L + 16)]
    sub     x13, x11, #1
    add     x14, x12, x13
    cmp     x14, #APP_RECORD_MAX
    b.hi    7f
    str     x14, [sp, #(L + 16)]
    add     x12, x24, x12
    cmp     x13, #0
    b.eq    965f
    lsr     x10, x9, #16
    strb    w10, [x12, #48]
    cmp     x13, #1
    b.eq    965f
    lsr     x10, x9, #8
    strb    w10, [x12, #49]
    cmp     x13, #2
    b.eq    965f
    strb    w9, [x12, #50]
    b       961b
965: ldr     x0, [sp, #(L + 16)]
    add     x9, x0, #(48 + 7)               /* the event: size, NODE_EV_ENR, 0, then the ByteList */
    and     x9, x9, #~7
    mov     x10, #NODE_EV_ENR
    stp     x9, x10, [x24]
    sub     x11, x9, #24
    stp     xzr, x11, [x24, #16]
    mov     x12, #24
    stp     x12, x0, [x24, #32]
    mov     x0, x24
    mov     x1, x9
    bl      lantern_app_event_put
    ldr     x9, [x24, #40]                  /* and an ADD_NODE of discv5: size, kind, len, the record */
    add     x10, x9, #(DISCV5_EV_ADD_DATA + 7)
    and     x10, x10, #~7
    mov     x11, #DISCV5_EVENT_ADD_NODE
    stp     x10, x11, [x24, #24]
    str     x9, [x24, #(24 + DISCV5_EV_ADD_LEN)]
    add     x0, x24, #24
    mov     x1, x10
    APP_DV_PUT
    b       1b
7:  ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* boot node <n>: not an enr: record */
    ADDRESS x0, app_m_boot
    mov     x1, #app_m_boot_len
    APP_LINE_TEXT
    mov     x0, x23
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_not_enr
    mov     x1, #app_m_not_enr_len
    APP_LINE_TEXT
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    b       1b
9:  LEAVE 48
END_FUNCTION lantern_app_boot_nodes

/*
 * The network: a secp256k1 key, the libp2p state, the shell context with a TCP listener on
 * --port, and the boot nodes: x0 = 0, or 2 after a line on the standard error. x20 the config,
 * x21 the tries. Locals: L a size or a status, L+8 ShellParams, L+32 an Address, L+64 a ListenResult.
 */
/*
 * A new secp256k1 key at APP_KEY from fresh random bytes, below 2^255 and so below the order
 * of the curve (a zero key tries again, up to 4 times), and the anchor's node_id: keccak256 of
 * its point, x then y, in reverse byte order: x0 = 0, or a status. x21 the tries, x22 APP_KEY.
 * Locals: L the public key (40), L+48 the point (64), L+112 a ByteList of the point (88), L+200
 * the digest (32).
 */
LOCAL_FUNCTION lantern_app_key
    ENTER 240
    mov     x21, #0
    add     x22, x19, #APP_KEY
1:  add     x0, x19, #APP_TICK
    CALL_GLOBAL libp2p_shell_clock
    mov     x0, x22
    add     x1, x19, #(APP_TICK + LIBP2P_TICK_ENTROPY)
    mov     x2, #32
    bl      lantern_copy
    ldrb    w9, [x22]
    and     w9, w9, #0x7f
    strb    w9, [x22]
    mov     x0, x22
    add     x1, sp, #L
    CALL_GLOBAL crypto_secp256k1_public_key
    cbz     x0, 2f
    add     x21, x21, #1
    cmp     x21, #4
    b.lo    1b
    LEAVE 240
2:  add     x0, sp, #L
    add     x1, sp, #(L + 48)
    CALL_GLOBAL crypto_secp256k1_decompress
    cbnz    x0, 9f
    mov     x9, #(24 + 64)                  /* keccak256(x || y) */
    mov     x10, #24
    stp     x9, x10, [sp, #(L + 112)]
    mov     x9, #64
    str     x9, [sp, #(L + 128)]
    add     x0, sp, #(L + 136)
    add     x1, sp, #(L + 48)
    mov     x2, #64
    bl      lantern_copy
    add     x0, sp, #(L + 112)
    add     x1, sp, #(L + 200)
    CALL_GLOBAL crypto_keccak256
    cbnz    x0, 9f
    add     x10, sp, #(L + 200)             /* the NodeID: the digest's bytes in reverse order */
    add     x11, x19, #(APP_ANCHOR + NodeAnchor_node_id + 31)
    mov     x9, #32
3:  ldrb    w12, [x10], #1
    strb    w12, [x11], #-1
    subs    x9, x9, #1
    b.ne    3b
    mov     x0, #0
9:  LEAVE 240
END_FUNCTION lantern_app_key

LOCAL_FUNCTION lantern_app_net
    ENTER 112
    mov     x0, #APP_P2P_CONFIG             /* the config: the template, then the protocols */
    MOVQ    x1, LIBP2P_CFG_FIXED + 24 + APP_PROTOCOLS_MAX * LIBP2P_PROTO_SIZE
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x20, x0
    ADDRESS x1, app_p2p_config
    mov     x2, #LIBP2P_CFG_FIXED
    bl      lantern_copy
    add     x0, x20, #LIBP2P_CFG_FIXED
    MOVQ    x9, 24 + APP_PROTOCOLS_MAX * LIBP2P_PROTO_SIZE
    mov     x10, #24
    stp     x9, x10, [x0]
    str     xzr, [x0, #16]
    add     x1, sp, #L
    CALL_GLOBAL lantern_node_protocols
    cbnz    x0, 96f
    ldr     x9, [sp, #L]
    mov     x10, #(LIBP2P_CFG_FIXED + 24)
    stp     x10, x9, [x20, #208]            /* protocols, protocols_count */
    mov     x11, #LIBP2P_PROTO_SIZE
    madd    x9, x9, x11, x10
    str     x9, [x20]
    add     x0, x20, #16                    /* the key of lantern_app_key */
    add     x1, x19, #APP_KEY
    mov     x2, #32
    bl      lantern_copy
    add     x0, x19, #APP_TICK              /* the DRBG's entropy, and the time */
    CALL_GLOBAL libp2p_shell_clock
    add     x0, x20, #48
    add     x1, x19, #(APP_TICK + LIBP2P_TICK_ENTROPY)
    mov     x2, #32
    bl      lantern_copy
    ldr     x9, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    str     x9, [x20, #80]
    mov     x0, x20                         /* the libp2p state */
    add     x1, sp, #L
    CALL_GLOBAL libp2p_state_size
    cbnz    x0, 96f
    mov     x0, #APP_P2P
    ldr     x1, [sp, #L]
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x1, x0
    mov     x0, x20
    CALL_GLOBAL libp2p_init
    cbnz    x0, 96f
    ldr     x9, [x20, #88]                  /* the shell: a slot for each connection, one for the execution engine, and the builder's */
    add     x9, x9, #(1 + APP_BUILDER_SLOTS)
    ldr     x10, [x20, #160]
    stp     x9, x10, [sp, #(L + 8)]
    add     x0, sp, #(L + 8)
    add     x1, sp, #L
    CALL_GLOBAL libp2p_shell_size
    cbnz    x0, 96f
    mov     x0, #APP_SHELL
    ldr     x1, [sp, #L]
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x1, x0
    add     x0, sp, #(L + 8)
    CALL_GLOBAL libp2p_shell_init
    cbnz    x0, 96f
    mov     x0, #APP_SHELL_EVENTS
    MOVQ    x1, APP_SHELL_EVENT_BYTES
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x9, #24
    stp     x9, xzr, [x0, #8]
    ldr     x9, [x20, #160]                 /* the engine's action: a SEND of up to send_window bytes */
    add     x1, x9, #(24 + LIBP2P_ACT_SEND_DATA + 8)
    mov     x0, #APP_ENGINE_ACT
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x9, #24
    stp     x9, xzr, [x0, #8]
    mov     x9, #4                          /* listen: TCP --port on every IPv4 address */
    ldr     x10, [x19, #(APP_OPTIONS + AppOptions_port)]
    stp     x9, x10, [sp, #(L + 32)]
    stp     xzr, xzr, [sp, #(L + 48)]
    ldr     x0, [x19, #APP_SHELL]
    add     x1, sp, #(L + 32)
    add     x2, sp, #(L + 64)
    CALL_GLOBAL libp2p_shell_listen
    ldr     x9, [sp, #(L + 64)]
    cbz     x9, 3f
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* listen on TCP port <p>: error <n> */
    ADDRESS x0, app_m_listen
    mov     x1, #app_m_listen_len
    APP_LINE_TEXT
    ldr     x0, [x19, #(APP_OPTIONS + AppOptions_port)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_error
    mov     x1, #app_m_error_len
    APP_LINE_TEXT
    ldr     x0, [sp, #(L + 64)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    LEAVE 112
3:  bl      lantern_app_api_start
    cbnz    x0, 99f
    bl      lantern_app_met_start
    cbnz    x0, 99f
    bl      lantern_app_dv_start
    cbnz    x0, 99f
    bl      lantern_app_boot_nodes
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* listening on TCP port <p> */
    ADDRESS x0, app_m_listening
    mov     x1, #app_m_listening_len
    APP_LINE_TEXT
    ldr     x0, [x19, #(APP_OPTIONS + AppOptions_port)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_INFO
    bl      lantern_app_line_end
    mov     x0, #0
    LEAVE 112
99: LEAVE 112
96: mov     x2, x0                          /* libp2p: status <n> */
    ADDRESS x0, app_m_p2p
    mov     x1, #app_m_p2p_len
    bl      lantern_app_fail_status
    LEAVE 112
97: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* no memory */
    ADDRESS x0, app_m_memory
    mov     x1, #app_m_memory_len
    APP_LINE_TEXT
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    LEAVE 112
END_FUNCTION lantern_app_net

/* Parse nonempty ASCII decimal digits. Pointers: text, byte count, u64 output. */
LOCAL_FUNCTION lantern_app_number
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    cmp     x1, #0
    b.eq    9f
    mov     x9, #0
    mov     x11, #10
1:  ldrb    w10, [x0]
    sub     x10, x10, #48
    cmp     x10, #9
    b.hi    9f
    umulh   x12, x9, x11
    cmp     x12, #0
    b.ne    9f
    mul     x9, x9, x11
    adds    x9, x9, x10
    b.cs    9f
    add     x0, x0, #1
    sub     x1, x1, #1
    cmp     x1, #0
    b.ne    1b
    str     x9, [x2]
    mov     x0, #0
    ret
9:  mov     x0, #LANTERN_INVALID_OPTION
    ret
END_FUNCTION lantern_app_number

/* Parse four decimal octets from an aligned text buffer and its length word.
 * Write the packed address only on success. Locals in each caller use L for
 * up to 15 bytes, L+16 for the result and L+24 for the length. */
LOCAL_FUNCTION lantern_app_dotted
    UNWIND_END_PROLOGUE
    ldr     x1, [x1]
    mov     x9, #0
    mov     x10, #0
1:  mov     x11, #0
    mov     x12, #0
2:  cbz     x1, 3f
    ldrb    w13, [x0]
    cmp     x13, #46
    b.eq    3f
    sub     x13, x13, #48
    cmp     x13, #10
    b.hs    9f
    cmp     x12, #3
    b.hs    9f
    add     x11, x11, x11, lsl #2
    lsl     x11, x11, #1
    add     x11, x11, x13
    add     x12, x12, #1
    add     x0, x0, #1
    sub     x1, x1, #1
    b       2b
3:  cbz     x12, 9f
    cmp     x11, #256
    b.hs    9f
    lsr     x9, x9, #8
    lsl     x11, x11, #24
    add     x9, x9, x11
    cbz     x1, 4f
    cmp     x10, #3
    b.hs    9f
    add     x10, x10, #1
    add     x0, x0, #1
    sub     x1, x1, #1
    b       1b
4:  cmp     x10, #3
    b.ne    9f
    str     x9, [x2]
    mov     x0, #LANTERN_OK
    ret
9:  mov     x0, #LANTERN_INVALID_OPTION
    ret
END_FUNCTION lantern_app_dotted

/*
 * With --execution-endpoint, the engine: its Address, the anchor's engine_host and the
 * jwt_secret of --jwt-secret, and NODE_FLAG_ENGINE: x0 = 0, or 2 after a line on the standard
 * error. x20 the endpoint's bytes, x21 their count, x22 the colon, x23 the secret's next byte, x24
 * its end.
 */
LOCAL_FUNCTION lantern_app_engine_conf
    ENTER 64
    ldp     x20, x21, [x19, #(APP_OPTIONS + AppOptions_execution)]
    cbz     x21, 8f
    ldr     x9, [x19, #APP_ARGS]
    add     x20, x9, x20
    cmp     x21, #NODE_ENGINE_HOST_MAX      /* the Host of each request */
    b.hi    90f
    str     x21, [x19, #(APP_ANCHOR + NodeAnchor_engine_host_len)]
    add     x0, x19, #(APP_ANCHOR + NodeAnchor_engine_host)
    mov     x1, x20
    mov     x2, x21
    bl      lantern_copy
    mov     x22, x21                        /* the last colon */
1:  cbz     x22, 90f
    sub     x22, x22, #1
    ldrb    w9, [x20, x22]
    cmp     w9, #0x3a
    b.ne    1b
    add     x0, x20, x22                    /* the port */
    add     x0, x0, #1
    add     x1, x20, x21
    sub     x1, x1, x0
    str     x1, [sp, #L]
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    bl      lantern_app_number
    cbnz    x0, 90f
    ldr     x1, [sp, #(L + 8)]
    cbz     x1, 90f
    mov     x9, #65535
    cmp     x1, x9
    b.hi    90f
    mov     x9, #4
    add     x10, x19, #APP_ENGINE_ADDR
    stp     x9, x1, [x10]
    stp     xzr, xzr, [x10, #16]
    mov     x0, x20                         /* the host: localhost, or an IPv4 address */
    mov     x1, x22
    ADDRESS x2, app_localhost
    mov     x3, #9
    add     x9, sp, #(L + 32)
    stp     x1, x3, [x9]
    mov     x1, x9
    add     x3, x9, #16
    bl      lantern_app_name_is
    ldr     x0, [sp, #(L + 48)]
    MOVQ    x1, 0x0100007f                  /* 127.0.0.1 */
    cbnz    x0, 2f
    mov     x0, x20
    add     x1, x20, x22
    sub     x1, x1, x0
    cmp     x1, #15
    b.hi    90f
    add     x9, sp, #L
    mov     x10, #0
81: cmp     x10, x1
    b.hs    82f
    ldrb    w11, [x0, x10]
    strb    w11, [x9, x10]
    add     x10, x10, #1
    b       81b
82: mov     x0, x9
    str     x1, [sp, #(L + 24)]
    add     x1, sp, #(L + 24)
    add     x2, sp, #(L + 16)
    bl      lantern_app_dotted
    cbnz    x0, 90f
    ldr     x1, [sp, #(L + 16)]
2:  str     w1, [x19, #(APP_ENGINE_ADDR + 16)]
    ldp     x9, x10, [x19, #(APP_OPTIONS + AppOptions_jwt_secret)]  /* the secret's path */
    cbz     x10, 91f
    mov     x11, #APP_PATH_MAX
    cmp     x10, x11
    b.hi    91f
    ADDQ    x11, x19, APP_PATH
    str     x10, [x11, #16]
    add     x0, x11, #24
    ldr     x12, [x19, #APP_ARGS]
    add     x1, x12, x9
    mov     x2, x10
    bl      lantern_copy
    bl      lantern_app_read
    cbnz    x0, 99f
    ldr     x9, [x19, #(APP_FILE + 8)]      /* 64 hex digits, after 0x or not, with white space around them */
    ldr     x10, [x9, #16]
    add     x23, x9, #24
    add     x24, x23, x10
    ldr     x0, [x19, #(APP_FILE + 8)]
    add     x0, x0, #24
    sub     x9, x23, x0
    sub     x10, x24, x0
    stp     x9, x10, [sp, #L]
    add     x1, sp, #L
    add     x2, sp, #(L + 16)
    bl      lantern_app_space
    ldr     x9, [sp, #(L + 16)]
    ldr     x23, [x19, #(APP_FILE + 8)]
    add     x23, x23, #24
    add     x23, x23, x9
    sub     x9, x24, x23
    cmp     x9, #2
    b.lo    3f
    ldrb    w9, [x23]
    ldrb    w10, [x23, #1]
    cmp     w9, #0x30
    b.ne    3f
    cmp     w10, #0x78
    b.ne    3f
    add     x23, x23, #2
3:  mov     x22, #0
4:  cmp     x22, #32
    b.hs    5f
    sub     x9, x24, x23
    cmp     x9, #2
    b.lo    92f
    ldrb    w9, [x23]
    str     x9, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 8)
    bl      lantern_app_hex_digit
    ldrb    w9, [x23, #1]
    str     x9, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 16)
    bl      lantern_app_hex_digit
    ldr     x10, [sp, #(L + 8)]
    ldr     x0, [sp, #(L + 16)]
    stp     xzr, xzr, [sp, #L]
    str     xzr, [sp, #(L + 16)]
    orr     x9, x0, x10
    cmp     x9, #15
    b.hi    92f
    orr     x10, x0, x10, lsl #4
    add     x11, x19, #(APP_ANCHOR + NodeAnchor_jwt_secret)
    strb    w10, [x11, x22]
    add     x23, x23, #2
    add     x22, x22, #1
    b       4b
5:
    ldr     x0, [x19, #(APP_FILE + 8)]
    add     x0, x0, #24
    sub     x9, x23, x0
    sub     x10, x24, x0
    stp     x9, x10, [sp, #L]
    add     x1, sp, #L
    add     x2, sp, #(L + 16)
    bl      lantern_app_space
    ldr     x9, [sp, #(L + 16)]
    ldr     x23, [x19, #(APP_FILE + 8)]
    add     x23, x23, #24
    add     x23, x23, x9
    cmp     x23, x24
    b.ne    92f
    bl      lantern_app_file_free
    ldr     x9, [x19, #APP_FLAGS]
    orr     x9, x9, #NODE_FLAG_ENGINE       /* and the eth1 follower on its connection */
    orr     x9, x9, #NODE_FLAG_ETH1
    str     x9, [x19, #APP_FLAGS]
8:  mov     x0, #0
    LEAVE 64
90: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* the endpoint's form */
    ADDRESS x0, app_m_endpoint
    mov     x1, #app_m_endpoint_len
    APP_LINE_TEXT
    b       98f
91: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* no secret */
    ADDRESS x0, app_m_jwt
    mov     x1, #app_m_jwt_len
    APP_LINE_TEXT
    b       98f
92: bl      lantern_app_file_free                   /* <path>: not 32 bytes in hex */
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDQ    x0, x19, APP_PATH
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_path
    ADDRESS x0, app_m_hex
    mov     x1, #app_m_hex_len
    APP_LINE_TEXT
98: mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
99: mov     x0, #2
    LEAVE 64
END_FUNCTION lantern_app_engine_conf

/* text, [start,end), output index. Match only space, HT, LF and CR. */
LOCAL_FUNCTION lantern_app_space
    UNWIND_END_PROLOGUE
    ldr     x3, [x1]
    ldr     x4, [x1, #8]
    add     x0, x0, x3
1:  cmp     x3, x4
    b.eq    2f
    ldrb    w9, [x0]
    cmp     x9, #32
    b.eq    3f
    cmp     x9, #9
    b.eq    3f
    cmp     x9, #10
    b.eq    3f
    cmp     x9, #13
    b.ne    2f
3:  add     x0, x0, #1
    add     x3, x3, #1
    b       1b
2:  str     x3, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_space

/* Decode a zero-extended secret byte without data-dependent control flow. */
LOCAL_FUNCTION lantern_app_hex_digit
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    mov     x11, #48
    sub     x10, x9, x11
    mov     x11, #32
    orr     x9, x9, x11
    mov     x11, #97
    sub     x9, x9, x11
    mov     x11, #10
    add     x12, x9, x11
    mov     x13, #6
    cmp     x9, x13
    mov     x9, #16
    csel    x9, x12, x9, lo
    cmp     x10, x11
    csel    x9, x10, x9, lo
    str     x9, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_hex_digit

/* Pack the engine connection from max_connections, slot offset and generation. */
LOCAL_FUNCTION lantern_app_engine_handle
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    add     x9, x9, x10
    ldr     x10, [x0, #16]
    lsl     x10, x10, #32
    orr     x9, x9, x10
    str     x9, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_engine_handle

/*
 * One shell action, the x1 bytes at x0, in the ByteList at APP_ENGINE_ACT, through
 * libp2p_shell_perform; its results join the shell's events.
 */
LOCAL_FUNCTION lantern_app_engine_perform
    FRAME 0
    ldr     x9, [x19, #APP_ENGINE_ACT]
    str     x1, [x9, #16]
    ldr     x0, [x19, #APP_SHELL]
    mov     x1, x9
    ldr     x2, [x19, #APP_SHELL_EVENTS]
    CALL_GLOBAL libp2p_shell_perform
    UNFRAME 0
END_FUNCTION lantern_app_engine_perform

/*
 * The next bytes of the request on the open connection, as far as the shell's send buffer has
 * room. x20 the action, x21 the bytes.
 */
LOCAL_FUNCTION lantern_app_engine_send
    ENTER 32
    ldr     x9, [x19, #APP_ENGINE]
    cmp     x9, #2
    b.ne    9f
    ldr     x9, [x19, #APP_ENGINE_LEN]
    ldr     x10, [x19, #APP_ENGINE_SENT]
    sub     x21, x9, x10
    cbz     x21, 9f
    ldr     x11, [x19, #APP_P2P_CONFIG]
    ldr     x11, [x11, #160]                /* send_window */
    ldr     x12, [x19, #APP_ENGINE_FLIGHT]
    subs    x11, x11, x12
    b.ls    9f
    cmp     x21, x11
    csel    x21, x21, x11, ls
    ldr     x20, [x19, #APP_ENGINE_ACT]     /* SEND: connection, count, the bytes */
    add     x20, x20, #24
    add     x9, x21, #(LIBP2P_ACT_SEND_DATA + 7)
    and     x9, x9, #~7
    mov     x10, #LIBP2P_ACTION_SEND
    stp     x9, x10, [x20]
    ldr     x9, [x19, #APP_P2P_CONFIG]
    ldr     x9, [x9, #88]
    stp     x9, xzr, [sp, #L]
    ldr     x9, [x19, #APP_ENGINE_GEN]
    str     x9, [sp, #(L + 16)]
    add     x0, sp, #L
    add     x1, sp, #(L + 24)
    bl      lantern_app_engine_handle
    ldr     x0, [sp, #(L + 24)]
    stp     x0, x21, [x20, #LIBP2P_ACT_CONN]
    add     x0, x20, #LIBP2P_ACT_SEND_DATA
    ldr     x1, [x19, #APP_ENGINE_OUT]
    ldr     x9, [x19, #APP_ENGINE_SENT]
    add     x1, x1, x9
    mov     x2, x21
    bl      lantern_copy
    ldr     x9, [x19, #APP_ENGINE_SENT]
    add     x9, x9, x21
    str     x9, [x19, #APP_ENGINE_SENT]
    ldr     x9, [x19, #APP_ENGINE_FLIGHT]
    add     x9, x9, x21
    str     x9, [x19, #APP_ENGINE_FLIGHT]
    mov     x0, x20
    ldr     x1, [x20]
    bl      lantern_app_engine_perform
9:  LEAVE 32
END_FUNCTION lantern_app_engine_send

/*
 * The NODE_ACT_ENGINE x0: its request bytes wait in APP_ENGINE_OUT; they go on the open
 * connection, or after a DIAL of the engine's Address. x20 the ByteList, x21 the count.
 */
LOCAL_FUNCTION lantern_app_engine_request
    ENTER 32
    add     x20, x0, #24
    ldr     x21, [x20, #16]
    ldr     x9, [x19, #(APP_ENGINE_OUT + 8)]   /* room for the request */
    cmp     x21, x9
    b.ls    1f
    mov     x0, #APP_ENGINE_OUT
    bl      lantern_app_unmap
    mov     x0, #APP_ENGINE_OUT
    mov     x1, x21
    bl      lantern_app_alloc
    cbz     x0, 9f
1:  ldr     x0, [x19, #APP_ENGINE_OUT]
    ldr     x9, [x20, #8]
    add     x1, x20, x9
    mov     x2, x21
    bl      lantern_copy
    str     x21, [x19, #APP_ENGINE_LEN]
    str     xzr, [x19, #APP_ENGINE_SENT]
    ldr     x9, [x19, #APP_ENGINE]
    cmp     x9, #2
    b.ne    2f
    bl      lantern_app_engine_send
    LEAVE 32
2:  cbnz    x9, 9f                          /* no connection: a DIAL */
    ldr     x9, [x19, #APP_ENGINE_GEN]
    add     x9, x9, #1
    str     x9, [x19, #APP_ENGINE_GEN]
    mov     x9, #1
    str     x9, [x19, #APP_ENGINE]
    str     xzr, [x19, #APP_ENGINE_FLIGHT]
    ldr     x20, [x19, #APP_ENGINE_ACT]
    add     x20, x20, #24
    mov     x9, #LIBP2P_ACT_DIAL_SIZE
    mov     x10, #LIBP2P_ACTION_DIAL
    stp     x9, x10, [x20]
    ldr     x9, [x19, #APP_P2P_CONFIG]
    ldr     x9, [x9, #88]
    stp     x9, xzr, [sp, #L]
    ldr     x9, [x19, #APP_ENGINE_GEN]
    str     x9, [sp, #(L + 16)]
    add     x0, sp, #L
    add     x1, sp, #(L + 24)
    bl      lantern_app_engine_handle
    ldr     x0, [sp, #(L + 24)]
    str     x0, [x20, #LIBP2P_ACT_CONN]
    add     x0, x20, #LIBP2P_ACT_DIAL_ADDR
    add     x1, x19, #APP_ENGINE_ADDR
    mov     x2, #32
    bl      lantern_copy
    mov     x0, x20
    mov     x1, #LIBP2P_ACT_DIAL_SIZE
    bl      lantern_app_engine_perform
9:  LEAVE 32
END_FUNCTION lantern_app_engine_request

/*
 * x0 = 1 when the shell event x0 is of the engine's connection, which it then takes: CONNECTED
 * opens it, SENT frees its buffer, RECEIVED gives a NODE_EV_ENGINE of the bytes, DIAL_FAILED and
 * CLOSED end it with a NODE_EV_ENGINE of failure while the node waits for an answer; else 0.
 * x20 the event, x21 its kind. Locals: L the header of an event.
 */
LOCAL_FUNCTION lantern_app_engine_event
    ENTER 48
    mov     x20, x0
    ldr     x21, [x20, #8]
    cmp     x21, #LIBP2P_EVENT_CONNECTED
    b.lo    8f
    cmp     x21, #LIBP2P_EVENT_CLOSED
    b.hi    8f
    ldr     x9, [x19, #APP_ENGINE]
    cbz     x9, 8f
    ldr     x9, [x19, #APP_P2P_CONFIG]
    ldr     x9, [x9, #88]
    stp     x9, xzr, [sp, #L]
    ldr     x9, [x19, #APP_ENGINE_GEN]
    str     x9, [sp, #(L + 16)]
    add     x0, sp, #L
    add     x1, sp, #(L + 24)
    bl      lantern_app_engine_handle
    ldr     x0, [sp, #(L + 24)]
    ldr     x9, [x20, #LIBP2P_EV_CONN]
    cmp     x9, x0
    b.ne    8f
    cmp     x21, #LIBP2P_EVENT_CONNECTED
    b.ne    1f
    mov     x9, #2
    str     x9, [x19, #APP_ENGINE]
    str     xzr, [x19, #APP_ENGINE_FLIGHT]
    mov     x9, #1
    str     x9, [x19, #APP_ENGINE_DUE]
    b       9f
1:  cmp     x21, #LIBP2P_EVENT_SENT
    b.ne    2f
    ldr     x9, [x19, #APP_ENGINE_FLIGHT]
    ldr     x10, [x20, #LIBP2P_EV_COUNT]
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    str     x9, [x19, #APP_ENGINE_FLIGHT]
    mov     x9, #1
    str     x9, [x19, #APP_ENGINE_DUE]
    b       9f
2:  cmp     x21, #LIBP2P_EVENT_RECEIVED
    b.ne    3f
    ldr     x9, [x20, #LIBP2P_EV_COUNT]     /* NODE_EV_ENGINE 0: size, kind, 0, a ByteList, the bytes */
    add     x10, x9, #(48 + 7)
    and     x10, x10, #~7
    mov     x11, #NODE_EV_ENGINE
    stp     x10, x11, [sp, #L]
    sub     x11, x10, #24
    stp     xzr, x11, [sp, #(L + 16)]
    mov     x12, #24
    stp     x12, x9, [sp, #(L + 32)]
    add     x0, sp, #L
    mov     x1, #48
    bl      lantern_app_event_put
    add     x0, x20, #LIBP2P_EV_DATA
    ldr     x1, [x20, #LIBP2P_EV_COUNT]
    add     x1, x1, #7
    and     x1, x1, #~7
    bl      lantern_app_event_put
    b       9f
3:  str     xzr, [x19, #APP_ENGINE]         /* DIAL_FAILED, CLOSED */
    str     xzr, [x19, #APP_ENGINE_LEN]
    str     xzr, [x19, #APP_ENGINE_SENT]
    ldr     x9, [x19, #APP_NODE]
    ldr     x9, [x9, #Node_engine_method]
    cbz     x9, 9f
    mov     x9, #24                         /* NODE_EV_ENGINE 1 */
    mov     x10, #NODE_EV_ENGINE
    stp     x9, x10, [sp, #L]
    mov     x9, #1
    str     x9, [sp, #(L + 16)]
    add     x0, sp, #L
    mov     x1, #24
    bl      lantern_app_event_put
9:  mov     x0, #1
    LEAVE 48
8:  mov     x0, #0
    LEAVE 48
END_FUNCTION lantern_app_engine_event

/*
 * With --builder, the builder: its Address, the anchor's builder_host, and NODE_FLAG_BUILDER
 * (app.md): x0 = 0, or 2 after a line on the standard error. x20 the endpoint's bytes, x21 their
 * count, x22 the colon.
 */
LOCAL_FUNCTION lantern_app_builder_conf
    ENTER 32
    ldp     x20, x21, [x19, #(APP_OPTIONS + AppOptions_builder)]
    cbz     x21, 8f
    ldr     x9, [x19, #APP_ARGS]
    add     x20, x9, x20
    cmp     x21, #NODE_ENGINE_HOST_MAX      /* the Host of each request */
    b.hi    90f
    str     x21, [x19, #(APP_ANCHOR + NodeAnchor_builder_host_len)]
    add     x0, x19, #(APP_ANCHOR + NodeAnchor_builder_host)
    mov     x1, x20
    mov     x2, x21
    bl      lantern_copy
    mov     x22, x21                        /* the last colon */
1:  cbz     x22, 90f
    sub     x22, x22, #1
    ldrb    w9, [x20, x22]
    cmp     w9, #0x3a
    b.ne    1b
    add     x0, x20, x22                    /* the port */
    add     x0, x0, #1
    add     x1, x20, x21
    sub     x1, x1, x0
    str     x1, [sp, #L]
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    bl      lantern_app_number
    cbnz    x0, 90f
    ldr     x1, [sp, #(L + 8)]
    cbz     x1, 90f
    mov     x9, #65535
    cmp     x1, x9
    b.hi    90f
    mov     x9, #4
    ADDQ    x10, x19, APP_BUILDER
    stp     x9, x1, [x10]
    stp     xzr, xzr, [x10, #16]
    mov     x0, x20                         /* the host: localhost, or an IPv4 address */
    mov     x1, x22
    ADDRESS x2, app_localhost
    mov     x3, #9
    add     x9, sp, #(L + 0)
    stp     x1, x3, [x9]
    mov     x1, x9
    add     x3, x9, #16
    bl      lantern_app_name_is
    ldr     x0, [sp, #(L + 16)]
    MOVQ    x1, 0x0100007f                  /* 127.0.0.1 */
    cbnz    x0, 2f
    mov     x0, x20
    add     x1, x20, x22
    sub     x1, x1, x0
    cmp     x1, #15
    b.hi    90f
    add     x9, sp, #L
    mov     x10, #0
81: cmp     x10, x1
    b.hs    82f
    ldrb    w11, [x0, x10]
    strb    w11, [x9, x10]
    add     x10, x10, #1
    b       81b
82: mov     x0, x9
    str     x1, [sp, #(L + 24)]
    add     x1, sp, #(L + 24)
    add     x2, sp, #(L + 16)
    bl      lantern_app_dotted
    cbnz    x0, 90f
    ldr     x1, [sp, #(L + 16)]
2:  ADDQ    x10, x19, APP_BUILDER
    str     w1, [x10, #16]
    ldr     x9, [x19, #APP_FLAGS]
    orr     x9, x9, #NODE_FLAG_BUILDER
    str     x9, [x19, #APP_FLAGS]
8:  mov     x0, #0
    LEAVE 32
90: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* the endpoint's form */
    ADDRESS x0, app_m_builder
    mov     x1, #app_m_builder_len
    APP_LINE_TEXT
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    LEAVE 32
END_FUNCTION lantern_app_builder_conf

/* Pack the builder connection from max_connections, slot offset and generation. */
LOCAL_FUNCTION lantern_app_builder_handle
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    add     x9, x9, x10
    ldr     x10, [x0, #16]
    lsl     x10, x10, #32
    orr     x9, x9, x10
    str     x9, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_builder_handle

/* Encode one failed builder call in a disjoint fixed-size event.
 * The caller owns the queue and submits this event only after success. */
LOCAL_FUNCTION lantern_app_builder_fail
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    mov     x10, #256
    orr     x9, x9, x10
    mov     x10, #24
    str     x10, [x1]
    mov     x10, #NODE_EV_BUILDER
    str     x10, [x1, #8]
    str     x9, [x1, #16]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_builder_fail

/*
 * The NODE_EV_BUILDER of the slot x0 (fields x1) joins the next step's events: the call, with the
 * bytes the builder sent, or with the failure bit when it sent none; the slot is free. Locals: L the
 * event's head.
 */
LOCAL_FUNCTION lantern_app_builder_answer
    FRAME 64
    str     x1, [sp, #64]
    ldr     x9, [x1, #AppBuilder_got]
    ldr     x10, [x1, #AppBuilder_call]
    mov     x11, #NODE_EV_BUILDER
    cbnz    x9, 1f
    add     x0, x1, #AppBuilder_call
    add     x1, sp, #16
    bl      lantern_app_builder_fail
    cbnz    x0, 9f
    add     x0, sp, #16
    mov     x1, #24
    bl      lantern_app_event_put
    b       9f
1:  add     x12, x9, #(48 + 7)              /* size, kind, the call, a ByteList, the bytes */
    and     x12, x12, #~7
    stp     x12, x11, [sp, #16]
    sub     x13, x12, #24
    stp     x10, x13, [sp, #32]
    mov     x13, #24
    stp     x13, x9, [sp, #48]
    add     x0, sp, #16
    mov     x1, #48
    bl      lantern_app_event_put
    ldr     x1, [sp, #64]
    ldr     x0, [x1, #AppBuilder_buf]
    ldr     x9, [x1, #AppBuilder_len]
    add     x0, x0, x9
    ldr     x1, [x1, #AppBuilder_got]
    add     x1, x1, #7
    and     x1, x1, #~7
    bl      lantern_app_event_put
9:  ldr     x1, [sp, #64]
    str     xzr, [x1, #AppBuilder_state]
    UNFRAME 64
END_FUNCTION lantern_app_builder_answer

/*
 * The NODE_ACT_BUILDER x0 (app.md): a free slot takes its request and dials the builder; with
 * none, or no memory, its NODE_EV_BUILDER of failure. x20 the action, x21 the slot, x22 its fields,
 * x23 the request's bytes, x24 their count.
 */
LOCAL_FUNCTION lantern_app_builder_request
    ENTER 32
    mov     x20, x0
    add     x9, x20, #24
    ldr     x10, [x9, #8]
    add     x23, x9, x10
    ldr     x24, [x9, #16]
    mov     x21, #0
    ADDQ    x22, x19, APP_BUILDER_SLOT0
1:  cmp     x21, #APP_BUILDER_SLOTS
    b.hs    7f
    ldr     x9, [x22, #AppBuilder_state]
    cbz     x9, 2f
    add     x22, x22, #APP_BUILDER_SLOT
    add     x21, x21, #1
    b       1b
2:  ldr     x9, [x20, #16]                  /* the call */
    str     x9, [x22, #AppBuilder_call]
    stp     xzr, xzr, [x22, #AppBuilder_sent]
    str     xzr, [x22, #AppBuilder_got]
    MOVQ    x9, APP_BUILDER_BUFFER + 8      /* room for the request and the answer */
    add     x9, x9, x24
    ldr     x10, [x22, #(AppBuilder_buf + 8)]
    cmp     x10, x9
    b.hs    3f
    sub     x0, x22, x19
    add     x0, x0, #AppBuilder_buf
    bl      lantern_app_unmap
    sub     x0, x22, x19
    add     x0, x0, #AppBuilder_buf
    MOVQ    x1, APP_BUILDER_BUFFER + 8
    add     x1, x1, x24
    bl      lantern_app_alloc
    cbz     x0, 8f
3:  ldr     x0, [x22, #AppBuilder_buf]
    mov     x1, x23
    mov     x2, x24
    bl      lantern_copy
    str     x24, [x22, #AppBuilder_len]
    ldr     x9, [x22, #AppBuilder_gen]
    add     x9, x9, #1
    str     x9, [x22, #AppBuilder_gen]
    mov     x9, #1
    str     x9, [x22, #AppBuilder_state]
    ldr     x9, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    str     x9, [x22, #AppBuilder_start]
    ldr     x20, [x19, #APP_ENGINE_ACT]     /* the DIAL */
    add     x20, x20, #24
    mov     x9, #LIBP2P_ACT_DIAL_SIZE
    mov     x10, #LIBP2P_ACTION_DIAL
    stp     x9, x10, [x20]
    ldr     x9, [x19, #APP_P2P_CONFIG]
    ldr     x9, [x9, #88]
    add     x10, x21, #1
    stp     x9, x10, [sp, #L]
    ldr     x9, [x22, #AppBuilder_gen]
    str     x9, [sp, #(L + 16)]
    add     x0, sp, #L
    add     x1, sp, #(L + 24)
    bl      lantern_app_builder_handle
    ldr     x0, [sp, #(L + 24)]
    str     x0, [x20, #LIBP2P_ACT_CONN]
    add     x0, x20, #LIBP2P_ACT_DIAL_ADDR
    ADDQ    x1, x19, APP_BUILDER
    mov     x2, #32
    bl      lantern_copy
    mov     x0, x20
    mov     x1, #LIBP2P_ACT_DIAL_SIZE
    bl      lantern_app_engine_perform
    LEAVE 32
7:  add     x0, x20, #16
    add     x1, sp, #L
    bl      lantern_app_builder_fail
    cbnz    x0, 6f
    add     x0, sp, #L
    mov     x1, #24
    bl      lantern_app_event_put
6:  LEAVE 32
8:  str     xzr, [x22, #AppBuilder_got]
    mov     x0, x21
    mov     x1, x22
    bl      lantern_app_builder_answer
    LEAVE 32
END_FUNCTION lantern_app_builder_request

/*
 * x0 = 1 when the shell event x0 is of a builder slot's connection, which it then takes:
 * CONNECTED opens it, SENT frees its buffer, RECEIVED keeps the bytes (a full buffer closes it),
 * DIAL_FAILED and CLOSED give the call's NODE_EV_BUILDER; else 0. An event of an older connection
 * of a slot is dropped. x20 the event, x21 its kind, x22 the slot, x23 its fields.
 */
LOCAL_FUNCTION lantern_app_builder_event
    ENTER 0
    mov     x20, x0
    ldr     x21, [x20, #8]
    cmp     x21, #LIBP2P_EVENT_CONNECTED
    b.lo    8f
    cmp     x21, #LIBP2P_EVENT_CLOSED
    b.hi    8f
    ldr     x9, [x20, #LIBP2P_EV_CONN]
    mov     w10, w9                         /* its index, past libp2p's and the engine's */
    ldr     x11, [x19, #APP_P2P_CONFIG]
    ldr     x11, [x11, #88]
    add     x11, x11, #1
    subs    x22, x10, x11
    b.lo    8f
    cmp     x22, #APP_BUILDER_SLOTS
    b.hs    8f
    ADDQ    x23, x19, APP_BUILDER_SLOT0
    mov     x12, #APP_BUILDER_SLOT
    madd    x23, x22, x12, x23
    ldr     x12, [x23, #AppBuilder_state]
    cbz     x12, 9f
    ldr     x12, [x23, #AppBuilder_gen]
    cmp     x12, x9, lsr #32
    b.ne    9f
    cmp     x21, #LIBP2P_EVENT_CONNECTED
    b.ne    1f
    mov     x9, #2
    str     x9, [x23, #AppBuilder_state]
    b       9f
1:  cmp     x21, #LIBP2P_EVENT_SENT
    b.ne    2f
    ldr     x9, [x23, #AppBuilder_flight]
    ldr     x10, [x20, #LIBP2P_EV_COUNT]
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    str     x9, [x23, #AppBuilder_flight]
    b       9f
2:  cmp     x21, #LIBP2P_EVENT_RECEIVED
    b.ne    3f
    ldr     x9, [x23, #(AppBuilder_buf + 8)]    /* the room after the request and the bytes so far */
    ldp     x10, x11, [x23, #AppBuilder_len]
    ldr     x12, [x23, #AppBuilder_got]
    sub     x9, x9, x10
    sub     x9, x9, x12
    sub     x9, x9, #8
    ldr     x2, [x20, #LIBP2P_EV_COUNT]
    cmp     x2, x9
    b.ls    21f
    mov     x2, x9                          /* full: the rest goes, and the connection closes */
    mov     x9, #3
    str     x9, [x23, #AppBuilder_state]
21: ldr     x0, [x23, #AppBuilder_buf]
    add     x0, x0, x10
    add     x0, x0, x12
    add     x12, x12, x2
    str     x12, [x23, #AppBuilder_got]
    add     x1, x20, #LIBP2P_EV_DATA
    bl      lantern_copy
    b       9f
3:  mov     x0, x22                         /* DIAL_FAILED, CLOSED: the answer */
    mov     x1, x23
    bl      lantern_app_builder_answer
9:  mov     x0, #1
    LEAVE 0
8:  mov     x0, #0
    LEAVE 0
END_FUNCTION lantern_app_builder_event

/*
 * After the shell's events (app.md): for each slot, a call past APP_BUILDER_MS closes; an open
 * one sends its request's next bytes as the shell's send buffer has room; one to close (state 3)
 * gets its CLOSE, then waits for CLOSED (state 4). x20 the action, x21 the slot, x22 its fields,
 * x23 the bytes.
 */
LOCAL_FUNCTION lantern_app_builder_due
    ENTER 32
    mov     x21, #0
    ADDQ    x22, x19, APP_BUILDER_SLOT0
1:  cmp     x21, #APP_BUILDER_SLOTS
    b.hs    9f
    ldr     x9, [x22, #AppBuilder_state]
    cbz     x9, 7f
    cmp     x9, #2
    b.hi    3f
    ldr     x10, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]   /* the time limit */
    ldr     x11, [x22, #AppBuilder_start]
    sub     x10, x10, x11
    MOVQ    x11, APP_BUILDER_MS
    cmp     x10, x11
    b.lo    2f
    mov     x9, #3
    str     x9, [x22, #AppBuilder_state]
    b       3f
2:  cmp     x9, #2
    b.ne    7f
    ldp     x10, x11, [x22, #AppBuilder_len]    /* open: the next bytes, as the send buffer has room */
    sub     x23, x10, x11
    cbz     x23, 7f
    ldr     x12, [x19, #APP_P2P_CONFIG]
    ldr     x12, [x12, #160]                /* send_window */
    ldr     x13, [x22, #AppBuilder_flight]
    subs    x12, x12, x13
    b.ls    7f
    cmp     x23, x12
    csel    x23, x23, x12, ls
    ldr     x20, [x19, #APP_ENGINE_ACT]     /* SEND: connection, count, the bytes */
    add     x20, x20, #24
    add     x9, x23, #(LIBP2P_ACT_SEND_DATA + 7)
    and     x9, x9, #~7
    mov     x10, #LIBP2P_ACTION_SEND
    stp     x9, x10, [x20]
    ldr     x9, [x19, #APP_P2P_CONFIG]
    ldr     x9, [x9, #88]
    add     x10, x21, #1
    stp     x9, x10, [sp, #L]
    ldr     x9, [x22, #AppBuilder_gen]
    str     x9, [sp, #(L + 16)]
    add     x0, sp, #L
    add     x1, sp, #(L + 24)
    bl      lantern_app_builder_handle
    ldr     x0, [sp, #(L + 24)]
    stp     x0, x23, [x20, #LIBP2P_ACT_CONN]
    add     x0, x20, #LIBP2P_ACT_SEND_DATA
    ldr     x1, [x22, #AppBuilder_buf]
    ldr     x9, [x22, #AppBuilder_sent]
    add     x1, x1, x9
    mov     x2, x23
    bl      lantern_copy
    ldp     x9, x10, [x22, #AppBuilder_sent]
    add     x9, x9, x23
    add     x10, x10, x23
    stp     x9, x10, [x22, #AppBuilder_sent]
    mov     x0, x20
    ldr     x1, [x20]
    bl      lantern_app_engine_perform
    b       7f
3:  cmp     x9, #3                          /* to close: the CLOSE */
    b.ne    7f
    mov     x9, #4
    str     x9, [x22, #AppBuilder_state]
    ldr     x20, [x19, #APP_ENGINE_ACT]
    add     x20, x20, #24
    mov     x9, #LIBP2P_ACT_CLOSE_SIZE
    mov     x10, #LIBP2P_ACTION_CLOSE
    stp     x9, x10, [x20]
    ldr     x9, [x19, #APP_P2P_CONFIG]
    ldr     x9, [x9, #88]
    add     x10, x21, #1
    stp     x9, x10, [sp, #L]
    ldr     x9, [x22, #AppBuilder_gen]
    str     x9, [sp, #(L + 16)]
    add     x0, sp, #L
    add     x1, sp, #(L + 24)
    bl      lantern_app_builder_handle
    ldr     x0, [sp, #(L + 24)]
    str     x0, [x20, #LIBP2P_ACT_CONN]
    mov     x0, x20
    mov     x1, #LIBP2P_ACT_CLOSE_SIZE
    bl      lantern_app_engine_perform
7:  add     x22, x22, #APP_BUILDER_SLOT
    add     x21, x21, #1
    b       1b
9:  LEAVE 32
END_FUNCTION lantern_app_builder_due

/* Append the unpadded record. L holds the cursor, length, group, byte count and encoded word. */
.macro APP_RECORD_GROUPS
    stp     x0, x1, [sp, #L]
961:  ldp     x0, x1, [sp, #L]
    cbz     x1, 969f
    mov     x9, #0                          /* up to 3 bytes: 24 bits, from the top */
    mov     x10, #0
962:  cmp     x10, #3
    b.hs    963f
    cbz     x1, 963f
    ldrb    w11, [x0], #1
    sub     x1, x1, #1
    lsl     x12, x10, #3
    mov     x13, #16
    sub     x12, x13, x12
    lsl     x11, x11, x12
    orr     x9, x9, x11
    add     x10, x10, #1
    b       962b
963:  stp     x0, x1, [sp, #L]
    stp     x9, x10, [sp, #(L + 16)]
    add     x0, sp, #(L + 16)
    ADDRESS x1, app_base64url_words
    add     x2, sp, #(L + 32)
    bl      lantern_app_line_base64url
    cbnz    x0, 969f
    ldr     x1, [sp, #(L + 24)]
    add     x1, x1, #1
    add     x0, sp, #(L + 32)
    APP_LINE_TEXT
    b       961b
969:
.endm

/* Encode the four sextets of a zero-extended group into a little-endian word. */
LOCAL_FUNCTION lantern_app_line_base64url
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    lsr     x11, x9, #18
    and     x11, x11, #63
    lsl     x11, x11, #3
    add     x11, x1, x11
    ldr     x10, [x11]
    lsr     x11, x9, #12
    and     x11, x11, #63
    lsl     x11, x11, #3
    add     x11, x1, x11
    ldr     x11, [x11]
    lsl     x11, x11, #8
    orr     x10, x10, x11
    lsr     x11, x9, #6
    and     x11, x11, #63
    lsl     x11, x11, #3
    add     x11, x1, x11
    ldr     x11, [x11]
    lsl     x11, x11, #16
    orr     x10, x10, x11
    mov     x11, x9
    and     x11, x11, #63
    lsl     x11, x11, #3
    add     x11, x1, x11
    ldr     x11, [x11]
    lsl     x11, x11, #24
    orr     x10, x10, x11
    str     x10, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_line_base64url

/* (bytes, slice, events) -> status. Reject overflow before any write. */
LOCAL_FUNCTION lantern_app_dv_put
    UNWIND_END_PROLOGUE
    ldr     x9, [x1, #8]
    ldr     x11, [x2]
    ldr     x10, [x1, #16]
    sub     x10, x10, x11
    cmp     x9, x10
    b.hi    8f
    cbz     x9, 9f
    ldr     x12, [x1]
    add     x0, x0, x12
    add     x10, x11, x9
    str     x10, [x2]
    add     x2, x2, x11
1:  ldrb    w12, [x0]
    strb    w12, [x2, #8]
    add     x0, x0, #1
    add     x2, x2, #1
    sub     x9, x9, #1
    cbnz    x9, 1b
9:  mov     x0, #LANTERN_OK
    ret
8:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
END_FUNCTION lantern_app_dv_put

/*
 * discv5 with the key of libp2p: its state, with --enr-address and --port in the record, its UDP
 * socket on --port, and the record entry tcp: x0 = 0, or 2 after a line on the standard error.
 * Locals: L the Config (152), then an Address and a BindResult, and the tcp event.
 */
LOCAL_FUNCTION lantern_app_dv_start
    ENTER (256 + 16)
    mov     x0, #APP_DV
    MOVQ    x1, DISCV5_STATE_SIZE
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x0, #APP_DV_SCRATCH
    MOVQ    x1, DISCV5_SCRATCH_SIZE
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x0, #APP_DV_EVENTS
    MOVQ    x1, APP_DV_EVENT_BYTES
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x9, #24
    stp     x9, xzr, [x0, #8]
    mov     x0, #APP_DV_ACTIONS
    MOVQ    x1, DISCV5_BL_FIXED + DISCV5_ACTIONS_BASE + 64 * DISCV5_ACTIONS_PER_EVENT
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x0, #APP_DV_OUT
    MOVQ    x1, APP_DV_OUT_BYTES
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x9, #24
    stp     x9, xzr, [x0, #8]
    add     x0, sp, #L                      /* the config: key, seq, entropy, now, endpoint, limits */
    mov     x1, #DISCV5_CFG_SIZE
    ZERO_ALIGNED x0, x1, (L + 256)
    add     x0, sp, #(L + DISCV5_CFG_KEY)
    add     x1, x19, #APP_KEY
    mov     x2, #32
    bl      lantern_copy
    add     x0, sp, #(L + DISCV5_CFG_SEQ)   /* seq: the Unix time in ms, so a restart gives a later record */
    CALL_GLOBAL lantern_shell_time_ms
    add     x0, x19, #APP_TICK
    CALL_GLOBAL libp2p_shell_clock
    add     x0, sp, #(L + DISCV5_CFG_ENTROPY)
    add     x1, x19, #(APP_TICK + LIBP2P_TICK_ENTROPY)
    mov     x2, #32
    bl      lantern_copy
    ldr     x9, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    str     x9, [sp, #(L + DISCV5_CFG_NOW)]
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_port)]
    str     x9, [sp, #(L + DISCV5_CFG_PORT)]
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_enr_address)]
    cbz     x9, 1f
    mov     x10, #4
    str     x10, [sp, #(L + DISCV5_CFG_FAMILY)]
    str     w9, [sp, #(L + DISCV5_CFG_ADDRESS)]
1:  mov     x9, #2
    str     x9, [sp, #(L + DISCV5_CFG_BUCKET_IP_LIMIT)]
    mov     x9, #10
    str     x9, [sp, #(L + DISCV5_CFG_TABLE_IP_LIMIT)]
    mov     x9, #24
    str     x9, [sp, #(L + DISCV5_CFG_SUBNET4)]
    mov     x9, #64
    str     x9, [sp, #(L + DISCV5_CFG_SUBNET6)]
    add     x0, sp, #L
    ldr     x1, [x19, #APP_DV]
    CALL_GLOBAL discv5_init
    cbnz    x0, 96f
    mov     x9, #4                          /* its UDP socket */
    ldr     x10, [x19, #(APP_OPTIONS + AppOptions_port)]
    stp     x9, x10, [sp, #(L + 152)]
    stp     xzr, xzr, [sp, #(L + 168)]
    ldr     x0, [x19, #APP_SHELL]
    add     x1, sp, #(L + 152)
    add     x2, sp, #(L + 184)
    CALL_GLOBAL libp2p_shell_bind
    ldr     x9, [sp, #(L + 184 + LIBP2P_BR_ERROR)]
    cbnz    x9, 95f
    ldr     x9, [sp, #(L + 184 + LIBP2P_BR_SOCKET)]
    str     x9, [x19, #APP_DV_SOCKET]
    str     xzr, [x19, #APP_DV_WAKE]
    add     x0, sp, #L                      /* the entry tcp: --port, big endian */
    mov     x1, #56
    ZERO_ALIGNED x0, x1, (L + 256)
    mov     x9, #56
    mov     x10, #DISCV5_EVENT_SET_ENTRY
    stp     x9, x10, [sp, #L]
    mov     x9, #3
    MOVQ    x10, 0x706374                   /* tcp */
    stp     x9, x10, [sp, #(L + 16)]
    mov     x9, #2
    str     x9, [sp, #(L + 40)]
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_port)]
    rev16   w9, w9
    strh    w9, [sp, #(L + 48)]
    add     x0, sp, #L
    mov     x1, #56
    APP_DV_PUT
    mov     x0, #0
    LEAVE (256 + 16)
95: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* bind UDP port <p>: error <n> */
    ADDRESS x0, app_m_bind
    mov     x1, #app_m_bind_len
    APP_LINE_TEXT
    ldr     x0, [x19, #(APP_OPTIONS + AppOptions_port)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_error
    mov     x1, #app_m_error_len
    APP_LINE_TEXT
    ldr     x0, [sp, #(L + 184)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    LEAVE (256 + 16)
96: mov     x2, x0                          /* discv5: status <n> */
    AM_INC  dv_failures
    ADDRESS x0, app_m_discv5
    mov     x1, #app_m_discv5_len
    bl      lantern_app_fail_status
    LEAVE (256 + 16)
97: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_memory
    mov     x1, #app_m_memory_len
    APP_LINE_TEXT
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    LEAVE (256 + 16)
END_FUNCTION lantern_app_dv_start

/* (event, socket, events, taken) -> status. A shell datagram has a
 * 64-byte header and a padded payload. The discv5 header is 8 bytes shorter.
 * Reorder port and family, then copy IP, length and payload together. */
LOCAL_FUNCTION lantern_app_dv_datagram
    UNWIND_END_PROLOGUE
    ldr     x9, [x0, #8]
    cmp     x9, #LIBP2P_EVENT_DATAGRAM
    b.ne    8f
    ldr     x9, [x0, #LIBP2P_EV_DG_SOCKET]
    ldr     x10, [x1]
    cmp     x9, x10
    b.ne    8f
    ldr     x9, [x0, #LIBP2P_EV_DG_COUNT]
    cmp     x9, #APP_DV_DATAGRAM_MAX
    b.hi    7f
    ldr     x11, [x0]
    sub     x11, x11, #8
    ldr     x13, [x2, #16]
    ldr     x9, [x2]
    sub     x9, x9, #24
    sub     x9, x9, x13
    cmp     x9, x11
    b.lo    9f
    add     x14, x2, x13
    add     x14, x14, #24
    str     x11, [x14]
    mov     x9, #DISCV5_EVENT_DATAGRAM
    str     x9, [x14, #8]
    ldr     x9, [x0, #(LIBP2P_EV_DG_ADDR + LIBP2P_ADDR_PORT)]
    str     x9, [x14, #16]
    ldr     x9, [x0, #(LIBP2P_EV_DG_ADDR + LIBP2P_ADDR_FAMILY)]
    str     x9, [x14, #24]
    mov     x15, #32
1:  add     x12, x0, x15
    ldr     x9, [x12, #8]
    add     x16, x14, x15
    str     x9, [x16]
    add     x15, x15, #8
    cmp     x15, x11
    b.ne    1b
    add     x13, x13, x11
    str     x13, [x2, #16]
7:  mov     x9, #1
    str     x9, [x3]
    mov     x0, #0
    ret
8:  mov     x9, #0
    str     x9, [x3]
    mov     x0, #0
    ret
9:  mov     x0, #LANTERN_BUFFER_TOO_SMALL
    ret
END_FUNCTION lantern_app_dv_datagram

/*
 * A discv5 step when it has events or its WAKEUP is due; then its actions: SEND as the shell's
 * SEND_DATAGRAM, NODE_FOUND as a NODE_EV_ENR of the next node step, RECORD as a log line, WAKEUP
 * as the next time. x20 the next action, x21 the end, x22 the datagrams, x23 an event count.
 * Locals: L the header of an event.
 */
LOCAL_FUNCTION lantern_app_discv5
    ENTER 64
    ldr     x9, [x19, #APP_DV_EVENTS]
    ldr     x10, [x9, #16]
    cbnz    x10, 1f
    ldr     x11, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    ldr     x12, [x19, #APP_DV_WAKE]
    cmp     x11, x12
    b.lo    99f
1:  mov     x23, #0                         /* the action room for the events */
    add     x11, x9, #24
    add     x12, x11, x10
2:  cmp     x11, x12
    b.hs    3f
    ldr     x13, [x11]
    add     x11, x11, x13
    add     x23, x23, #1
    b       2b
3:  MOVQ    x9, DISCV5_ACTIONS_PER_EVENT
    MOVQ    x10, DISCV5_BL_FIXED + DISCV5_ACTIONS_BASE  /* the room is past the ActionList's header */
    madd    x23, x23, x9, x10
    ldr     x9, [x19, #(APP_DV_ACTIONS + 8)]
    cmp     x23, x9
    b.ls    4f
    mov     x0, #APP_DV_ACTIONS
    bl      lantern_app_unmap
    mov     x0, #APP_DV_ACTIONS
    mov     x1, x23
    bl      lantern_app_alloc
    cbz     x0, 98f
4:  ldr     x9, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]    /* the Tick: now and fresh bytes */
    str     x9, [x19, #APP_DV_TICK]
    add     x0, x19, #(APP_DV_TICK + 8)
    add     x1, x19, #(APP_TICK + LIBP2P_TICK_ENTROPY)
    mov     x2, #32
    bl      lantern_copy
    ldr     x9, [x19, #APP_DV_ACTIONS]
    ldr     x10, [x19, #(APP_DV_ACTIONS + 8)]
    str     x10, [x9]
    ldr     x9, [x19, #APP_DV_SCRATCH]
    ldr     x10, [x19, #(APP_DV_SCRATCH + 8)]
    str     x10, [x9]
    ldr     x0, [x19, #APP_DV]
    add     x1, x19, #APP_DV_TICK
    ldr     x2, [x19, #APP_DV_EVENTS]
    ldr     x3, [x19, #APP_DV_SCRATCH]
    ldr     x4, [x19, #APP_DV_ACTIONS]
    CALL_GLOBAL discv5_step
    ldr     x9, [x19, #APP_DV_EVENTS]
    str     xzr, [x9, #16]
    cbz     x0, 5f
    mov     x2, x0                          /* discv5: status <n>; its events are dropped */
    AM_INC  dv_failures
    ADDRESS x0, app_m_discv5
    mov     x1, #app_m_discv5_len
    bl      lantern_app_fail_status
    ldr     x9, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    add     x9, x9, #1000
    str     x9, [x19, #APP_DV_WAKE]
    b       99f
5:  ldr     x9, [x19, #APP_DV_ACTIONS]
    ldr     x10, [x9, #8]
    ldr     x11, [x9, #16]
    add     x20, x9, x10
    add     x21, x20, x11
    ldr     x22, [x19, #APP_DV_OUT]
6:  cmp     x20, x21
    b.hs    90f
    ldr     x9, [x20, #8]
    cmp     x9, #DISCV5_ACTION_SEND
    b.ne    7f
    ldr     x10, [x20, #DISCV5_ACT_SEND_LEN]    /* SEND: a SEND_DATAGRAM of the socket */
    add     x11, x10, #(LIBP2P_ACT_DG_DATA + 7)
    and     x11, x11, #~7
    ldr     x12, [x22, #16]
    add     x13, x12, x11
    add     x13, x13, #24
    ldr     x14, [x22]
    cmp     x13, x14
    b.hi    80f
    add     x0, x22, #24
    add     x0, x0, x12
    sub     x13, x13, #24
    str     x13, [x22, #16]
    mov     x12, #LIBP2P_ACTION_SEND_DATAGRAM
    stp     x11, x12, [x0]
    ldr     x12, [x19, #APP_DV_SOCKET]
    str     x12, [x0, #LIBP2P_ACT_DG_SOCKET]
    ldp     x12, x13, [x20, #DISCV5_ACT_SEND_TO]    /* port, family */
    add     x14, x0, #LIBP2P_ACT_DG_ADDR
    stp     x13, x12, [x14]
    ldp     x12, x13, [x20, #(DISCV5_ACT_SEND_TO + 16)]
    stp     x12, x13, [x14, #16]
    str     x10, [x0, #LIBP2P_ACT_DG_COUNT]
    add     x0, x0, #LIBP2P_ACT_DG_DATA
    add     x1, x20, #DISCV5_ACT_SEND_DATA
    mov     x2, x10
    bl      lantern_copy
    AM_INC  dv_out
    b       80f
7:  cmp     x9, #DISCV5_ACTION_NODE_FOUND
    b.ne    71f
    AM_INC  records
    ldr     x10, [x20, #DISCV5_ACT_FOUND_LEN]   /* NODE_FOUND: NODE_EV_ENR with the record */
    add     x11, x10, #(48 + 7)
    and     x11, x11, #~7
    mov     x12, #NODE_EV_ENR
    stp     x11, x12, [sp, #L]
    sub     x12, x11, #24
    stp     xzr, x12, [sp, #(L + 16)]
    mov     x12, #24
    stp     x12, x10, [sp, #(L + 32)]
    add     x0, sp, #L
    mov     x1, #48
    bl      lantern_app_event_put
    add     x0, x20, #DISCV5_ACT_FOUND_DATA
    ldr     x9, [sp, #L]
    sub     x1, x9, #48
    bl      lantern_app_event_put
    b       80f
71: cmp     x9, #DISCV5_ACTION_RECORD
    b.ne    72f
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_clear                  /* the view's enr: enr:<lantern_base64url> */
    ADDRESS x0, app_t_enr
    mov     x1, #4
    APP_LINE_TEXT
    add     x0, x20, #DISCV5_ACT_RECORD_DATA
    ldr     x1, [x20, #DISCV5_ACT_RECORD_LEN]
    APP_RECORD_GROUPS
    ldr     x0, [x19, #APP_IDENTITY]
    add     x0, x0, #(48 + ApiIdentity_enr)
    mov     x2, x0
    ADDQ    x0, x19, APP_LINE + 16
    sub     x1, x0, #32
    mov     x9, #512
    str     x9, [x1]
    bl      lantern_app_line_to
    ldr     x0, [x19, #APP_IDENTITY]
    bl      lantern_app_identity_put
    cbnz    x0, 981f
    ldr     x0, [x19, #APP_IDENTITY]
    mov     x1, #(48 + API_IDENTITY_SIZE)
    bl      lantern_app_event_put
981:
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* record enr:<lantern_base64url> */
    ADDRESS x0, app_m_record
    mov     x1, #app_m_record_len
    APP_LINE_TEXT
    add     x0, x20, #DISCV5_ACT_RECORD_DATA
    ldr     x1, [x20, #DISCV5_ACT_RECORD_LEN]
    APP_RECORD_GROUPS
    mov     x0, #APP_LOG_INFO
    bl      lantern_app_line_end
    b       80f
72: cmp     x9, #DISCV5_ACTION_WAKEUP
    b.ne    80f
    ldr     x10, [x20, #DISCV5_ACT_WAKEUP_AT]
    str     x10, [x19, #APP_DV_WAKE]
80: ldr     x9, [x20]
    add     x20, x20, x9
    b       6b
90: ldr     x22, [x19, #APP_DV_OUT]         /* the datagrams go out */
    ldr     x9, [x22, #16]
    cbz     x9, 99f
    ldr     x0, [x19, #APP_SHELL]
    mov     x1, x22
    ldr     x2, [x19, #APP_SHELL_EVENTS]
    CALL_GLOBAL libp2p_shell_perform
    ldr     x22, [x19, #APP_DV_OUT]
    str     xzr, [x22, #16]
    b       99f
98: ldr     x9, [x19, #APP_DV_EVENTS]
    str     xzr, [x9, #16]
99: LEAVE 64
END_FUNCTION lantern_app_discv5

/*
 * x0 = the base58btc text of the x1 bytes at x0 (at most 48), written at x2: a 1 for each
 * leading zero byte, then the digits. x3: a work area of 72 bytes. Uses x4, x9-x15.
 */
LOCAL_FUNCTION lantern_app_base58
    UNWIND_END_PROLOGUE
    mov     x9, #0                          /* the leading zero bytes */
1:  cmp     x9, x1
    b.hs    2f
    ldrb    w10, [x0, x9]
    cbnz    w10, 2f
    add     x9, x9, #1
    b       1b
2:  mov     x15, x9
    mov     x11, #0                         /* the digits so far, least significant at x3 + 71 */
    mov     x12, x9
3:  cmp     x12, x1                         /* each byte: digits * 256 + byte */
    b.hs    6f
    ldrb    w13, [x0, x12]
    mov     x14, #0
4:  cmp     x14, x11
    b.hs    5f
    mov     x10, #71
    sub     x10, x10, x14
    ldrb    w9, [x3, x10]
    add     x13, x13, x9, lsl #8
    mov     x9, #58
    udiv    x4, x13, x9
    msub    x9, x4, x9, x13
    strb    w9, [x3, x10]
    mov     x13, x4
    add     x14, x14, #1
    b       4b
5:  cbz     x13, 51f
    mov     x9, #58
    udiv    x4, x13, x9
    msub    x9, x4, x9, x13
    mov     x10, #71
    sub     x10, x10, x11
    strb    w9, [x3, x10]
    add     x11, x11, #1
    mov     x13, x4
    b       5b
51: add     x12, x12, #1
    b       3b
6:  mov     x0, #0                          /* the text: the ones, then the digits */
    ADDRESS x13, app_base58_digits
7:  cbz     x15, 8f
    ldrb    w9, [x13]
    strb    w9, [x2, x0]
    add     x0, x0, #1
    sub     x15, x15, #1
    b       7b
8:  cbz     x11, 9f
    mov     x10, #72
    sub     x10, x10, x11
    ldrb    w9, [x3, x10]
    ldrb    w9, [x13, x9]
    strb    w9, [x2, x0]
    add     x0, x0, #1
    sub     x11, x11, #1
    b       8b
9:  ret
END_FUNCTION lantern_app_base58

/* Clear the line length through its u64 output pointer. Return LANTERN_OK. */
LOCAL_FUNCTION lantern_app_line_clear
    UNWIND_END_PROLOGUE
    str     xzr, [x0]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_line_clear

/* Copy the log line into a bounded identity field. The caller provides
 * the capacity word in APP_TMP[48:56], outside both buffers. */
LOCAL_FUNCTION lantern_app_line_to
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x1]
    cmp     x9, x10
    csel    x9, x9, x10, lo
    str     x9, [x2]
    cbz     x9, 9f
    add     x0, x0, #8
1:  ldrb    w12, [x0]
    strb    w12, [x2, #8]
    add     x0, x0, #1
    add     x2, x2, #1
    sub     x9, x9, #1
    cbnz    x9, 1b
9:  mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_line_to

/* Append four low-order address bytes to the line, in memory order. Pack
 * each octet's decimal digits and optional dot in a register, low byte first.
 * Stop at the line limit even in the middle of a group. */
LOCAL_FUNCTION lantern_app_line_ip4
    UNWIND_END_PROLOGUE
    ldr     x11, [x1]
    mov     x10, #10
    mov     x12, #0
1:  add     x13, x0, x12
    ldrb    w9, [x13]
    add     x12, x12, #1
    mov     x13, #0
    cmp     x12, #4
    b.eq    2f
    mov     x13, #46
2:  udiv    x14, x9, x10
    msub    x15, x14, x10, x9
    add     x15, x15, #48
    lsl     x13, x13, #8
    add     x13, x13, x15
    add     x9, x14, #0
    cbnz    x9, 2b
3:  cmp     x11, #512
    b.hs    4f
    add     x14, x1, x11
    strb    w13, [x14, #8]
    add     x11, x11, #1
    lsr     x13, x13, #8
    cbnz    x13, 3b
    cmp     x12, #4
    b.lo    1b
4:  str     x11, [x1]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_line_ip4

/* A multiaddr /ip4/<--enr-address>/<x0: tcp or udp text>/<--port>/p2p/<peer id> to the view's field at x1, or length 0 with no --enr-address. Locals: x0, x1. */
LOCAL_FUNCTION lantern_app_multiaddr
    FRAME 16
    stp     x0, x1, [sp, #16]
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_enr_address)]
    cbnz    x9, 1f
    str     xzr, [x1]
    UNFRAME 16
1:  ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_clear
    ADDRESS x0, app_t_ip4
    mov     x1, #5
    APP_LINE_TEXT
    ADDQ    x0, x19, APP_OPTIONS + AppOptions_enr_address
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_ip4
    ldr     x0, [sp, #16]
    mov     x1, #5
    APP_LINE_TEXT
    ldr     x0, [x19, #(APP_OPTIONS + AppOptions_port)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_t_p2p
    mov     x1, #5
    APP_LINE_TEXT
    ldr     x9, [x19, #APP_IDENTITY]
    add     x9, x9, #(48 + ApiIdentity_peer_id)
    ldr     x1, [x9], #8
    mov     x0, x9
    APP_LINE_TEXT
    ldr     x0, [sp, #24]
    mov     x2, x0
    ADDQ    x0, x19, APP_LINE + 16
    sub     x1, x0, #32
    mov     x9, #128
    str     x9, [x1]
    bl      lantern_app_line_to
    UNFRAME 16
END_FUNCTION lantern_app_multiaddr

/*
 * The Beacon API: a shell context with --http-max-connections slots that listens on
 * --http-address and --http-port, the slots' buffers, and the identity's texts: the peer id, the
 * addresses and the version, in a NODE_EV_API_IDENTITY: x0 = 0, or 2 after a line on the standard
 * error. Locals: L ShellParams or an Address, L+32 a ListenResult or the public key, L+80 the peer
 * id's multihash, L+128 base58's work area.
 */
LOCAL_FUNCTION lantern_app_api_start
    ENTER 208
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_http_max_connections)]
    MOVQ    x10, APP_API_SEND_WINDOW
    stp     x9, x10, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 32)
    CALL_GLOBAL libp2p_shell_size
    cbnz    x0, 97f
    mov     x0, #APP_API_SHELL
    ldr     x1, [sp, #(L + 32)]
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x1, x0
    add     x0, sp, #L
    CALL_GLOBAL libp2p_shell_init
    cbnz    x0, 97f
    mov     x0, #APP_API_EVENTS
    MOVQ    x1, APP_API_EVENT_BYTES
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x9, #24
    stp     x9, xzr, [x0, #8]
    mov     x0, #APP_API_ACT
    MOVQ    x1, APP_API_ACT_BYTES
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x9, #24
    stp     x9, xzr, [x0, #8]
    mov     x0, #APP_API_EVENT
    MOVQ    x1, 48 + HTTP_REQUEST_FIXED + APP_API_BUFFER + 64
    bl      lantern_app_alloc
    cbz     x0, 97f
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_http_max_connections)]
    MOVQ    x10, APP_API_SLOT_BYTES
    mul     x1, x9, x10
    mov     x0, #APP_API_BUF
    bl      lantern_app_alloc
    cbz     x0, 97f
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_http_max_connections)]
    mov     x10, #APP_API_SLOT
    mul     x1, x9, x10
    mov     x0, #APP_API_SLOTS
    bl      lantern_app_alloc
    cbz     x0, 97f
    str     xzr, [x0]
    mov     x0, #APP_IDENTITY
    mov     x1, #(48 + API_IDENTITY_SIZE)
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x9, #4                          /* listen: TCP --http-address, --http-port */
    ldr     x10, [x19, #(APP_OPTIONS + AppOptions_http_port)]
    stp     x9, x10, [sp, #L]
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_http_address)]
    stp     x9, xzr, [sp, #(L + 16)]
    ldr     x0, [x19, #APP_API_SHELL]
    add     x1, sp, #L
    add     x2, sp, #(L + 32)
    CALL_GLOBAL libp2p_shell_listen
    ldr     x9, [sp, #(L + 32)]
    cbnz    x9, 96f
    add     x0, x19, #APP_KEY               /* the peer id: base58btc of the identity multihash of the key */
    add     x1, sp, #(L + 32)
    CALL_GLOBAL crypto_secp256k1_public_key
    cbnz    x0, 97f
    MOVQ    x9, 0x0000211202082500
    str     x9, [sp, #(L + 80)]
    add     x0, sp, #(L + 86)
    add     x1, sp, #(L + 32)
    mov     x2, #33
    bl      lantern_copy
    add     x0, sp, #(L + 80)
    mov     x1, #39
    ldr     x2, [x19, #APP_IDENTITY]
    add     x2, x2, #(48 + ApiIdentity_peer_id + 8)
    add     x3, sp, #(L + 128)
    bl      lantern_app_base58
    ldr     x9, [x19, #APP_IDENTITY]
    str     x0, [x9, #(48 + ApiIdentity_peer_id)]
    ldr     x0, [x19, #APP_IDENTITY]        /* the version */
    MOVQ    x9, 48 + ApiIdentity_version
    add     x0, x0, x9
    mov     x9, #app_version_text_len
    str     x9, [x0], #8
    ADDRESS x1, app_version_text
    mov     x2, #app_version_text_len
    bl      lantern_copy
    ldr     x9, [x19, #APP_IDENTITY]        /* the build's commit */
    MOVQ    x10, 48 + ApiIdentity_commit
    MOVQ    x11, APP_COMMIT
    str     x11, [x9, x10]
    ADDRESS x0, app_t_tcp                   /* the addresses */
    ldr     x1, [x19, #APP_IDENTITY]
    MOVQ    x9, 48 + ApiIdentity_p2p_address
    add     x1, x1, x9
    bl      lantern_app_multiaddr
    ADDRESS x0, app_t_udp
    ldr     x1, [x19, #APP_IDENTITY]
    MOVQ    x9, 48 + ApiIdentity_discovery_address
    add     x1, x1, x9
    bl      lantern_app_multiaddr
    ldr     x0, [x19, #APP_IDENTITY]
    bl      lantern_app_identity_put
    cbnz    x0, 981f
    ldr     x0, [x19, #APP_IDENTITY]
    mov     x1, #(48 + API_IDENTITY_SIZE)
    bl      lantern_app_event_put
981:
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* Beacon API on TCP <address>:<port>, peer id <id> */
    ADDRESS x0, app_m_api
    mov     x1, #app_m_api_len
    APP_LINE_TEXT
    ADDQ    x0, x19, APP_OPTIONS + AppOptions_http_address
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_ip4
    ADDRESS x0, app_t_colon
    mov     x1, #1
    APP_LINE_TEXT
    ldr     x0, [x19, #(APP_OPTIONS + AppOptions_http_port)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_peer_id
    mov     x1, #app_m_peer_id_len
    APP_LINE_TEXT
    ldr     x9, [x19, #APP_IDENTITY]
    add     x9, x9, #(48 + ApiIdentity_peer_id)
    ldr     x1, [x9], #8
    mov     x0, x9
    APP_LINE_TEXT
    mov     x0, #APP_LOG_INFO
    bl      lantern_app_line_end
    mov     x0, #0
    LEAVE 208
96: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* listen on TCP port <p>: error <n> */
    ADDRESS x0, app_m_listen
    mov     x1, #app_m_listen_len
    APP_LINE_TEXT
    ldr     x0, [x19, #(APP_OPTIONS + AppOptions_http_port)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_error
    mov     x1, #app_m_error_len
    APP_LINE_TEXT
    ldr     x0, [sp, #(L + 32)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    LEAVE 208
97: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_memory
    mov     x1, #app_m_memory_len
    APP_LINE_TEXT
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    LEAVE 208
END_FUNCTION lantern_app_api_start

/* Finish a fixed NODE_EV_API_IDENTITY in place. The caller owns publication. */
LOCAL_FUNCTION lantern_app_identity_put
    UNWIND_END_PROLOGUE
    mov     x9, #(48 + API_IDENTITY_SIZE)
    str     x9, [x0, #0]
    mov     x9, #NODE_EV_API_IDENTITY
    str     x9, [x0, #8]
    mov     x9, #0
    str     x9, [x0, #16]
    mov     x9, #(24 + API_IDENTITY_SIZE)
    str     x9, [x0, #24]
    mov     x9, #24
    str     x9, [x0, #32]
    mov     x9, #API_IDENTITY_SIZE
    str     x9, [x0, #40]
    mov     x0, #LANTERN_OK
    ret
END_FUNCTION lantern_app_identity_put

/* The caller resolves a relative offset only after a successful lookup. */
.macro APP_LOOKUP_SLOT lookup, api, slot, miss
    str     x0, [sp, #(\slot)]
    .if \api
    ldr     x9, [x19, #(APP_OPTIONS + AppOptions_http_max_connections)]
    ldr     x0, [x19, #APP_API_SLOTS]
    mov     x10, #APP_API_SLOT
    .else
    mov     x9, #APP_MET_CONNS
    ADDQ    x0, x19, APP_MET_SLOT0
    mov     x10, #APP_MET_SLOT
    .endif
    str     x9, [sp, #(\slot + 8)]
    str     x10, [sp, #(\slot + 16)]
    add     x1, sp, #(\slot)
    add     x2, sp, #(\slot + 24)
    bl      \lookup
    ldr     x0, [sp, #(\slot + 24)]
    cmn     x0, #1
    b.eq    \miss
    .if \api
    ldr     x9, [x19, #APP_API_SLOTS]
    .else
    ADDQ    x9, x19, APP_MET_SLOT0
    .endif
    add     x0, x9, x0
.endm

/* A byte offset for an open slot of this generation, or UINT64_MAX.
 * Pointers in ABI order: slot table, connection/count/stride, output word. */
LOCAL_FUNCTION lantern_app_api_slot
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    lsl     x9, x9, #32
    lsr     x9, x9, #32
    ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    9f
    ldr     x10, [x1, #16]
    mul     x9, x9, x10
    add     x0, x0, x9
    ldr     x10, [x0]
    ldr     x11, [x1]
    lsr     x11, x11, #32
    cmp     x10, x11
    b.ne    9f
    ldr     x10, [x0, #8]
    cbnz    x10, 8f
9:  mov     x9, #-1
8:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_api_slot

/* The Beacon API's shell actions go out; their results come at the next poll. */
LOCAL_FUNCTION lantern_app_api_flush
    FRAME 0
    ldr     x9, [x19, #APP_API_ACT]
    cbz     x9, 9f
    ldr     x10, [x9, #16]
    cbz     x10, 9f
    ldr     x0, [x19, #APP_API_SHELL]
    mov     x1, x9
    ldr     x2, [x19, #APP_API_EVENTS]
    CALL_GLOBAL libp2p_shell_perform
    ldr     x9, [x19, #APP_API_ACT]
    str     xzr, [x9, #16]
9:  UNFRAME 0
END_FUNCTION lantern_app_api_flush

/* (capacity, used, request) -> payload offset. Status 1 if too large. */
LOCAL_FUNCTION lantern_app_api_room
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    ldr     x11, [x0, #16]
    mov     x12, #1
    subs    x9, x9, x11
    csel    x12, x12, xzr, lo
    cmp     x9, x10
    csel    x10, xzr, x10, lo
    str     x10, [x1]
    add     x0, x12, #0
    ret
END_FUNCTION lantern_app_api_room

/* Scratch holds the three inputs and one output. Flush only for a
 * successful reservation that restarts a nonempty action list. */
.macro APP_API_RESERVE loc, miss
    ldr     x9, [x19, #APP_API_ACT]
    ldr     x10, [x9]
    sub     x10, x10, #24
    ldr     x11, [x9, #16]
    str     x0, [sp, #(\loc + 16)]
    add     x0, sp, #\loc
    stp     x10, x11, [x0]
    add     x1, x0, #24
    bl      lantern_app_api_room
    cbnz    x0, \miss
    ldr     x9, [sp, #(\loc + 8)]
    ldr     x10, [sp, #(\loc + 24)]
    cmp     x9, x10
    b.eq    771f
    bl      lantern_app_api_flush
771:
    ldr     x9, [x19, #APP_API_ACT]
    ldr     x10, [sp, #(\loc + 24)]
    ldr     x11, [sp, #(\loc + 16)]
    add     x11, x10, x11
    str     x11, [x9, #16]
    add     x0, x9, #24
    add     x0, x0, x10
.endm

/* Encode an already reserved CLOSE and retain the slot until CLOSED.
 * Inputs in ABI order: connection, slot mode, action output. */
LOCAL_FUNCTION lantern_app_api_close
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    mov     x10, #LIBP2P_ACT_CLOSE_SIZE
    mov     x11, #LIBP2P_ACTION_CLOSE
    mov     x12, #APP_API_CLOSING
    str     x10, [x2]
    str     x11, [x2, #8]
    str     x9, [x2, #LIBP2P_ACT_CONN]
    str     x12, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_api_close

/* Keep the connection and mode address across the reservation. The lookup
 * and reservation use the same last 32 bytes of the caller's scratch. */
.macro APP_API_REQUEST_CLOSE
    str     x0, [sp, #L]
    APP_LOOKUP_SLOT lantern_app_api_slot, 1, (L + 16), 772f
    add     x0, x0, #8
    str     x0, [sp, #(L + 8)]
    mov     x0, #LIBP2P_ACT_CLOSE_SIZE
    APP_API_RESERVE (L + 16), 772f
    mov     x2, x0
    ldr     x1, [sp, #(L + 8)]
    add     x0, sp, #L
    bl      lantern_app_api_close
772:
.endm

/*
 * The slot x0, when it waits for no answer: lantern_http_request of its bytes, then a
 * NODE_EV_API of the request, or of a fault's status (413 for a full buffer with no whole
 * request); the request's bytes leave the buffer, and the slot waits for the answer. x22 the slot,
 * x23 its ByteList, x24 its bytes, x25 its index, x26 the event, x27 the HttpRequest's room.
 * Locals: L HttpLimits.
 */
LOCAL_FUNCTION lantern_app_api_read
    ENTER 16
    mov     x25, x0
    ldr     x22, [x19, #APP_API_SLOTS]
    mov     x9, #APP_API_SLOT
    madd    x22, x25, x9, x22
    ldr     x9, [x22, #8]
    cmp     x9, #APP_API_READING
    b.ne    99f
    ldr     x23, [x19, #APP_API_BUF]
    MOVQ    x9, APP_API_SLOT_BYTES
    madd    x23, x25, x9, x23
    ldr     x24, [x22, #16]
    cbz     x24, 99f
    mov     x10, #24
    stp     x9, x10, [x23]
    str     x24, [x23, #16]
    mov     x9, #APP_API_HEAD_MAX
    MOVQ    x10, APP_API_BODY_MAX
    stp     x9, x10, [sp, #L]
    ldr     x26, [x19, #APP_API_EVENT]
    add     x27, x24, #(HTTP_REQUEST_FIXED + 56 + 7)
    and     x27, x27, #~7
    str     x27, [x26, #48]
    mov     x0, x23
    add     x1, sp, #L
    add     x2, x26, #48
    CALL_GLOBAL lantern_http_request
    cbz     x0, 4f
    cmp     x0, #LANTERN_INVALID_HTTP
    b.eq    3f
    mov     x9, #400                        /* no room: a request too large to read */
    cmp     x0, #LANTERN_HTTP_MORE
    b.ne    2f
    /* more to come, unless the buffer is full */
    MOVQ    x10, APP_API_BUFFER
    cmp     x24, x10
    b.lo    99f
    mov     x9, #413
2:  str     x9, [x26, #(48 + HttpRequest_status)]
3:  mov     x27, #HTTP_REQUEST_FIXED        /* a fault: the fixed part, with its status; the bytes go */
    str     x27, [x26, #48]
    str     xzr, [x22, #16]
    b       5f
4:  ldr     x9, [x26, #(48 + HttpRequest_used)]     /* the request's bytes leave the buffer */
    sub     x2, x24, x9
    str     x2, [x22, #16]
    add     x0, x23, #24
    add     x1, x0, x9
    bl      lantern_copy
5:  add     x9, x27, #48                    /* the event: size, kind, connection, a ByteList of the HttpRequest */
    mov     x10, #NODE_EV_API
    stp     x9, x10, [x26]
    ldr     x11, [x22]
    orr     x11, x25, x11, lsl #32
    add     x12, x27, #24
    stp     x11, x12, [x26, #16]
    mov     x10, #24
    stp     x10, x27, [x26, #32]
    mov     x0, x26
    add     x1, x27, #48
    bl      lantern_app_event_put
    mov     x9, #APP_API_ANSWERING
    str     x9, [x22, #8]
    /* the metrics: a request, its answer's first bytes owed */
    AM_INC  api_requests
    mov     x9, #1
    str     x9, [x22, #48]
99: LEAVE 16
END_FUNCTION lantern_app_api_read

/*
 * The NODE_ACT_API_SEND or NODE_ACT_API_CLOSE x0 of the node: a SEND of its bytes, or the
 * close, on its connection; after the bytes with last 1, the slot's next request. An action of a
 * connection no longer open goes. x20 the action, x22 the slot, x23 the shell action.
 */
LOCAL_FUNCTION lantern_app_api_action
    ENTER 48
    mov     x20, x0
    ldr     x0, [x20, #16]
    APP_LOOKUP_SLOT lantern_app_api_slot, 1, (L + 0), 99f
    mov     x22, x0
    ldr     x9, [x22, #8]
    cmp     x9, #APP_API_CLOSING            /* closing or draining: no more actions */
    b.hs    99f
    ldr     x9, [x20, #8]
    cmp     x9, #NODE_ACT_API_CLOSE
    b.ne    1f
    ldr     x9, [x22, #32]                  /* CLOSE: at once with no bytes in flight, else after them */
    cbnz    x9, 2f
    ldr     x0, [x20, #16]
    APP_API_REQUEST_CLOSE
    b       99f
2:  mov     x9, #APP_API_DRAINING
    ldr     x10, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    str     x9, [x22, #8]
    str     x10, [x22, #24]
    b       99f
1:  ldr     x9, [x20, #48]                  /* SEND: size, kind, connection, count, the bytes */
    add     x0, x9, #(LIBP2P_ACT_SEND_DATA + 7)
    and     x0, x0, #~7
    APP_API_RESERVE L, 98f
    mov     x23, x0
    ldr     x9, [x20, #48]
    add     x10, x9, #(LIBP2P_ACT_SEND_DATA + 7)
    and     x10, x10, #~7
    mov     x11, #LIBP2P_ACTION_SEND
    stp     x10, x11, [x23]
    ldr     x10, [x20, #16]
    stp     x10, x9, [x23, #LIBP2P_ACT_CONN]
    add     x0, x23, #LIBP2P_ACT_SEND_DATA
    add     x1, x20, #56
    mov     x2, x9
    bl      lantern_copy
    ldr     x9, [x22, #48]                  /* the metrics: an answer's first bytes give its status class */
    cbz     x9, 96f
    str     xzr, [x22, #48]
    ldr     x9, [x20, #48]
    cmp     x9, #12
    b.lo    96f
    ldrb    w12, [x20, #(56 + 9)]
    sub     x12, x12, #0x32
    cmp     x12, #3
    b.hi    96f
    AM_INC_AT api_classes, x12
    cbnz    x12, 96f
    AM_INC  api_successes
96: ldr     x9, [x22, #32]                  /* its bytes are in flight */
    ldr     x10, [x20, #48]
    add     x9, x9, x10
    str     x9, [x22, #32]
    ldr     x9, [x20, #24]                  /* last: the slot reads its next request */
    cbnz    x9, 97f
    mov     x9, #1                          /* else an API_SENT is owed */
    str     x9, [x22, #40]
    add     x0, x22, #32
    add     x1, sp, #L
    bl      lantern_app_api_due
    cbnz    x0, 99f
    ldr     x9, [sp, #L]
    cbz     x9, 99f
    mov     x0, #NODE_EV_API_SENT
    ldr     x1, [x20, #16]
    stp     x0, x1, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 16)
    bl      lantern_app_api_note
    cbnz    x0, 99f
    add     x0, sp, #(L + 16)
    mov     x1, #24
    bl      lantern_app_event_put
    b       99f
97:
    mov     x9, #APP_API_READING
    str     x9, [x22, #8]
    ldr     x9, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    str     x9, [x22, #24]
    ldr     x0, [x20, #16]
    and     x0, x0, #0xffffffff
    bl      lantern_app_api_read
    b       99f
98: ldr     x0, [x20, #16]                  /* bytes that never fit: the connection closes */
    APP_API_REQUEST_CLOSE
99: LEAVE 48
END_FUNCTION lantern_app_api_action

/* Encode (kind, connection) as a 24-byte node event in caller storage. */
LOCAL_FUNCTION lantern_app_api_note
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    mov     x11, #24
    str     x11, [x1]
    str     x9, [x1, #8]
    str     x10, [x1, #16]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_api_note

/* The public in-flight count and pending word are adjacent at slot + 32.
 * Transfer the pending word to the caller if another whole chunk fits. */
LOCAL_FUNCTION lantern_app_api_due
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    cmp     x9, #(APP_API_SEND_WINDOW - NODE_API_CHUNK)
    csel    x11, x10, xzr, ls
    csel    x10, xzr, x10, ls
    str     x11, [x1]
    str     x10, [x0, #8]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_api_due

/*
 * The NODE_ACT_STATE_BYTES x0: lantern_node_state_bytes of the fork of the state's slot in new
 * memory, kept as the bytes of the new id; with no memory, a ByteList of no bytes. x20 the action,
 * x21 the state's entry, x22 the bytes' size, x23 the memory. Locals: L a ByteList, L+24 the size,
 * L+32 the fork.
 */
LOCAL_FUNCTION lantern_app_state_bytes
    ENTER 80
    mov     x20, x0
    ldr     x0, [x20, #16]
    APP_FIND_BUF (L + 48)
    cbz     x0, 9f
    mov     x21, x0
    ldr     x9, [x21, #8]
    add     x0, x9, #NODE_STATE_SLOT
    add     x1, x19, #APP_CONFIG
    add     x2, sp, #(L + 32)
    bl      lantern_app_fork
    mov     x9, #24                         /* the size first */
    str     x9, [sp, #L]
    str     xzr, [sp, #(L + 24)]
    ldr     x15, [sp, #(L + 32)]
    ldr     x0, [x21, #8]
    SCRATCH x1
    add     x2, sp, #L
    add     x3, sp, #(L + 24)
    FORK_CALL node_state_bytes
    ldr     x22, [sp, #(L + 24)]
    cmp     x22, #24
    b.ls    8f
    mov     x0, x22
    bl      lantern_app_map
    cbz     x0, 8f
    mov     x23, x0
    str     x22, [x23]
    ldr     x15, [sp, #(L + 32)]
    ldr     x0, [x21, #8]
    SCRATCH x1
    mov     x2, x23
    add     x3, sp, #(L + 24)
    FORK_CALL node_state_bytes
    cbz     x0, 7f
    mov     x9, #24                         /* no bytes */
    stp     x9, xzr, [x23, #8]
7:  ldr     x0, [x20, #24]
    mov     x1, x23
    mov     x2, x22
    bl      lantern_app_buf_add
    LEAVE 80
8:  mov     x9, #24                         /* no memory: a ByteList of no bytes */
    stp     x9, x9, [sp, #L]
    str     xzr, [sp, #(L + 16)]
    add     x0, sp, #L
    mov     x1, #24
    bl      lantern_app_dup
    cbz     x0, 9f
    mov     x1, x0
    ldr     x0, [x20, #24]
    mov     x2, #24
    bl      lantern_app_buf_add
9:  LEAVE 80
END_FUNCTION lantern_app_state_bytes

/*
 * The Beacon API's sockets, without waiting: ACCEPTED takes a free slot (ADOPT) or a REFUSE,
 * RECEIVED joins its slot's buffer and the slot reads it, SENT ends a slot's draining once its bytes
 * are out, CLOSED frees the slot; a slot that waits for no answer with no bytes for
 * APP_API_IDLE_MS closes, as does a draining one; then the shell actions go out. x20 the
 * next event, x21 the end, x22 a slot, x23 its ByteList or an index, x24 the connection. Locals: L
 * the wait, L+8 an action.
 */
LOCAL_FUNCTION lantern_app_api_poll
    ENTER 96
    str     xzr, [sp, #L]
    ldr     x0, [x19, #APP_API_SHELL]
    add     x1, sp, #L
    ldr     x2, [x19, #APP_API_EVENTS]
    CALL_GLOBAL libp2p_shell_wait
    ldr     x9, [x19, #APP_API_EVENTS]
    ldr     x10, [x9, #8]
    ldr     x11, [x9, #16]
    add     x20, x9, x10
    add     x21, x20, x11
1:  cmp     x20, x21
    b.hs    80f
    ldr     x9, [x20, #8]
    cmp     x9, #LIBP2P_EVENT_ACCEPTED
    b.ne    3f
    ldr     x22, [x19, #APP_API_SLOTS]      /* ACCEPTED: a free slot, or REFUSE */
    ldr     x23, [x19, #(APP_OPTIONS + AppOptions_http_max_connections)]
    mov     x10, #0
2:  cmp     x10, x23
    b.hs    21f
    ldr     x11, [x22, #8]
    cbz     x11, 22f
    add     x22, x22, #APP_API_SLOT
    add     x10, x10, #1
    b       2b
21: mov     x0, #LIBP2P_ACT_REFUSE_SIZE
    APP_API_RESERVE L, 79f
    mov     x9, #LIBP2P_ACT_REFUSE_SIZE
    mov     x11, #LIBP2P_ACTION_REFUSE
    stp     x9, x11, [x0]
    ldr     x9, [x20, #LIBP2P_EV_TOKEN]
    str     x9, [x0, #LIBP2P_ACT_TOKEN]
    b       79f
22: ldr     x11, [x22]                      /* a new generation, reading, no bytes, the time now */
    add     x11, x11, #1
    mov     x12, #APP_API_READING
    stp     x11, x12, [x22]
    ldr     x12, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    stp     xzr, x12, [x22, #16]
    stp     xzr, xzr, [x22, #32]            /* no bytes in flight, no API_SENT owed, no first bytes owed */
    str     xzr, [x22, #48]
    orr     x24, x10, x11, lsl #32
    mov     x0, #LIBP2P_ACT_ADOPT_SIZE
    APP_API_RESERVE L, 79f
    mov     x9, #LIBP2P_ACT_ADOPT_SIZE
    mov     x11, #LIBP2P_ACTION_ADOPT
    stp     x9, x11, [x0]
    ldr     x9, [x20, #LIBP2P_EV_TOKEN]
    stp     x9, x24, [x0, #LIBP2P_ACT_TOKEN]
    b       79f
3:  cmp     x9, #LIBP2P_EVENT_SENT          /* SENT: fewer bytes in flight, and an API_SENT once owed */
    b.ne    31f
    ldr     x24, [x20, #LIBP2P_EV_CONN]
    mov     x0, x24
    APP_LOOKUP_SLOT lantern_app_api_slot, 1, (L + 64), 79f
    ldr     x9, [x0, #32]
    ldr     x10, [x20, #LIBP2P_EV_COUNT]
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    str     x9, [x0, #32]
    ldr     x10, [x0, #8]
    cmp     x10, #APP_API_DRAINING
    b.ne    32f
    ldr     x10, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]   /* draining: bytes went out; with none left, the close */
    str     x10, [x0, #24]
    cbnz    x9, 79f
    mov     x0, x24
    APP_API_REQUEST_CLOSE
    b       79f
32: add     x0, x0, #32
    add     x1, sp, #L
    bl      lantern_app_api_due
    cbnz    x0, 79f
    ldr     x9, [sp, #L]
    cbz     x9, 79f
    mov     x0, #NODE_EV_API_SENT
    mov     x1, x24
    stp     x0, x1, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 16)
    bl      lantern_app_api_note
    cbnz    x0, 79f
    add     x0, sp, #(L + 16)
    mov     x1, #24
    bl      lantern_app_event_put
    b       79f
31: cmp     x9, #LIBP2P_EVENT_RECEIVED
    ccmp    x9, #LIBP2P_EVENT_CLOSED, #4, ne
    b.ne    79f
    ldr     x24, [x20, #LIBP2P_EV_CONN]     /* the slot of the connection, at its generation */
    mov     x0, x24
    APP_LOOKUP_SLOT lantern_app_api_slot, 1, (L + 64), 79f
    mov     x22, x0
    ldr     x9, [x20, #8]
    cmp     x9, #LIBP2P_EVENT_CLOSED
    b.ne    4f
    mov     x0, #NODE_EV_API_CLOSED         /* CLOSED: the node's stream ends, and the slot is free */
    mov     x1, x24
    stp     x0, x1, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 16)
    bl      lantern_app_api_note
    cbnz    x0, 79f
    add     x0, sp, #(L + 16)
    mov     x1, #24
    bl      lantern_app_event_put
    stp     xzr, xzr, [x22, #8]
    b       79f
4:  ldr     x11, [x22, #8]                  /* RECEIVED, unless closing or draining: the bytes join the buffer */
    cmp     x11, #APP_API_CLOSING
    b.hs    79f
    ldr     x12, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    str     x12, [x22, #24]
    and     x23, x24, #0xffffffff
    ldr     x9, [x22, #16]
    ldr     x2, [x20, #LIBP2P_EV_COUNT]
    add     x10, x9, x2
    MOVQ    x11, APP_API_BUFFER
    cmp     x10, x11
    b.ls    5f
    ldr     x12, [x22, #8]                  /* no room: while reading, what fits (then 413); else the connection closes */
    cmp     x12, #APP_API_READING
    b.ne    6f
    sub     x2, x11, x9
    mov     x10, x11
5:  str     x10, [x22, #16]
    ldr     x0, [x19, #APP_API_BUF]
    MOVQ    x10, APP_API_SLOT_BYTES
    madd    x0, x23, x10, x0
    add     x0, x0, #24
    add     x0, x0, x9
    add     x1, x20, #LIBP2P_EV_DATA
    bl      lantern_copy
    mov     x0, x23
    bl      lantern_app_api_read
    b       79f
6:  mov     x0, x24
    APP_API_REQUEST_CLOSE
79: ldr     x9, [x20]
    add     x20, x20, x9
    b       1b
80: ldr     x9, [x19, #APP_API_EVENTS]      /* the idle connections close */
    str     xzr, [x9, #16]
    ldr     x22, [x19, #APP_API_SLOTS]
    mov     x23, #0
81: ldr     x9, [x19, #(APP_OPTIONS + AppOptions_http_max_connections)]
    cmp     x23, x9
    b.hs    85f
    ldr     x10, [x22, #8]                  /* reading, or draining, with no bytes for APP_API_IDLE_MS */
    cmp     x10, #APP_API_READING
    b.eq    82f
    cmp     x10, #APP_API_DRAINING
    b.ne    84f
82: ldr     x10, [x22, #24]
    MOVQ    x11, APP_API_IDLE_MS
    add     x10, x10, x11
    ldr     x12, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    cmp     x12, x10
    b.lo    84f
    ldr     x9, [x22]
    orr     x0, x23, x9, lsl #32
    APP_API_REQUEST_CLOSE
84: add     x22, x22, #APP_API_SLOT
    add     x23, x23, #1
    b       81b
85: bl      lantern_app_api_flush
    LEAVE 96
END_FUNCTION lantern_app_api_poll

/* x0 = the monotonic microseconds of libp2p_shell_clock. */
LOCAL_FUNCTION lantern_app_met_us
    FRAME 0
    ADDQ    x0, x19, APP_MET_TICK
    CALL_GLOBAL libp2p_shell_clock
    LDQ     x0, x19, APP_MET_TICK + LIBP2P_TICK_US
    UNFRAME 0
END_FUNCTION lantern_app_met_us

/* The caller supplies the histogram and pointers to selector and sample. */
LOCAL_FUNCTION lantern_app_met_obs
    FRAME 0
    CALL_GLOBAL lantern_metrics_observe
    UNFRAME 0
END_FUNCTION lantern_app_met_obs

/* (slot, duration, now, genesis) in a four-word view. Subtract with a
 * zero floor and saturate both products before publishing microseconds. */
LOCAL_FUNCTION lantern_app_met_delay
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    umulh   x11, x9, x10
    mul     x12, x9, x10
    mov     x13, #-1
    cmp     x11, #0
    csel    x12, x12, x13, eq
    ldr     x9, [x0, #16]
    ldr     x10, [x0, #24]
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    subs    x9, x9, x12
    csel    x9, xzr, x9, lo
    mov     x10, #1000
    umulh   x11, x9, x10
    mul     x12, x9, x10
    cmp     x11, #0
    csel    x12, x12, x13, eq
    str     x12, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_met_delay

/*
 * The metrics of a work that ran (app.md, the metrics): its run time since APP_MET_T0 and a
 * result other than LANTERN_OK, by kind; then by kind: gossip by topic and result, the requests
 * served by method, the column times and counts, a published block, an epoch crossed. x0 its
 * kind, x1 its data's table entry or 0. x20 the kind, x21 the data entry, x22 the microseconds,
 * x23 the WORK_DONE event, x24 the kind's slot, x25 a topic, x26 a result's index.
 */
LOCAL_FUNCTION lantern_app_met_work
    ENTER 48
    mov     x20, x0
    mov     x21, x1
    bl      lantern_app_met_us
    LDQ     x9, x19, APP_MET_T0
    sub     x22, x0, x9
    LDQ     x23, x19, APP_WORK_EVENT
    cmp     x20, #NODE_WORK_RECONSTRUCT
    b.hi    99f
    ADDRESS x9, app_work_slots
    ldrb    w24, [x9, x20]
    mov     x9, #Histogram__mem             /* its run time and failures, by kind */
    MOVQ    x0, AppMetrics_work_seconds
    madd    x0, x24, x9, x0
    mov     x1, #METRIC_BOUNDS_WORK
    mov     x2, x22
    APP_OBSERVE 16
    ldr     x9, [x23, #NodeEvent_result]
    cbz     x9, 1f
    AM_INC_AT work_failures, x24
1:  cmp     x20, #NODE_WORK_GOSSIP
    b.ne    20f
    ldrb    w25, [x23, #NodeAction_arg]     /* GOSSIP: by topic and result (accept, ignore, reject) */
    cmp     x25, #GOSSIP_NAMES
    csel    x25, x25, xzr, ls
    ldr     x9, [x23, #NodeEvent_result]
    mov     x26, #0
    cbz     x9, 3f
    mov     x26, #2
    cmp     x9, #LANTERN_GOSSIP_REJECT
    b.eq    3f
    mov     x26, #1
3:  add     x12, x25, x25, lsl #1
    add     x12, x12, x26
    AM_INC_AT gossip_results, x12
    cmp     x26, #2
    b.ne    4f
    AM_INC  validation_failures
4:  mov     x9, #Histogram__mem
    MOVQ    x0, AppMetrics_gossip_seconds
    madd    x0, x25, x9, x0
    mov     x1, #METRIC_BOUNDS_WORK
    mov     x2, x22
    APP_OBSERVE 16
    cmp     x25, #GOSSIP_DATA_COLUMN_SIDECAR
    b.ne    5f
    AM_INC  column_requests
    cbnz    x26, 41f
    AM_INC  column_successes
41: MOVQ    x0, AppMetrics_gossip_verification
    mov     x1, #METRIC_BOUNDS_DEFAULT
    mov     x2, x22
    APP_OBSERVE 16
    b       99f
5:  cmp     x25, #GOSSIP_BEACON_AGGREGATE_AND_PROOF
    b.ne    6f
    AM_INC  aggregates_received
    b       99f
6:  cmp     x25, #GOSSIP_BEACON_ATTESTATION
    b.ne    7f
    AM_INC  attestations_received
    cbnz    x26, 99f
    /* a valid one: its delay, its slot at NodeEvent_root */
    ldr     x1, [x23, #NodeEvent_root]
    LDQ     x10, x19, APP_CONFIG + CONFIG_SLOT_DURATION_MS
    stp     x1, x10, [sp, #L]
    LDQ     x9, x19, APP_STORE
    ldr     x10, [x9, #Store_time_ms]
    ldr     x11, [x9, #Store_genesis_time_ms]
    stp     x10, x11, [sp, #(L + 16)]
    add     x0, sp, #L
    add     x1, sp, #(L + 32)
    bl      lantern_app_met_delay
    cbnz    x0, 99f
    MOVQ    x0, AppMetrics_attestation_delay
    mov     x1, #METRIC_BOUNDS_DELAY
    ldr     x2, [sp, #(L + 32)]
    APP_OBSERVE 16
    b       99f
7:  cmp     x25, #GOSSIP_ATTESTER_SLASHING
    b.ne    8f
    AM_INC  attester_slashings_received
    b       99f
8:  cmp     x25, #GOSSIP_BEACON_BLOCK
    b.ne    99f
    cbnz    x26, 99f
    AM_INC  gossip_blocks_imported
    cbz     x21, 99f
    ldr     x9, [x21, #8]                   /* its delay: its slot at bytes 100 to 108 of the SignedBeaconBlock */
    ldr     x10, [x9, #16]
    cmp     x10, #108
    b.lo    99f
    ldr     x10, [x9, #8]
    add     x10, x9, x10
    ldr     x1, [x10, #100]
    LDQ     x10, x19, APP_CONFIG + CONFIG_SLOT_DURATION_MS
    stp     x1, x10, [sp, #L]
    LDQ     x9, x19, APP_STORE
    ldr     x10, [x9, #Store_time_ms]
    ldr     x11, [x9, #Store_genesis_time_ms]
    stp     x10, x11, [sp, #(L + 16)]
    add     x0, sp, #L
    add     x1, sp, #(L + 32)
    bl      lantern_app_met_delay
    cbnz    x0, 99f
    MOVQ    x0, AppMetrics_block_delay
    mov     x1, #METRIC_BOUNDS_DELAY
    ldr     x2, [sp, #(L + 32)]
    APP_OBSERVE 16
    b       99f
20: cmp     x20, #NODE_WORK_SERVE
    b.ne    30f
    ldrb    w12, [x23, #(NodeAction_arg + 1)]   /* SERVE: by method */
    cmp     x12, #REQRESP_METHODS
    csel    x12, x12, xzr, ls
    AM_INC_AT served, x12
    b       99f
30: cmp     x20, #NODE_WORK_RECONSTRUCT
    b.ne    40f
    MOVQ    x0, AppMetrics_reconstruction
    mov     x1, #METRIC_BOUNDS_DEFAULT
    mov     x2, x22
    APP_OBSERVE 16
    ldr     x9, [x23, #NodeEvent_result]
    cbnz    x9, 99f
    cbz     x21, 99f
    ldr     x9, [x21, #8]                   /* the columns it rebuilt: NUMBER_OF_COLUMNS less the ByteLists of data */
    ldr     x10, [x21, #16]
    add     x10, x9, x10
    mov     x11, #NUMBER_OF_COLUMNS
31: add     x12, x9, #24
    cmp     x12, x10
    b.hi    32f
    ldr     x12, [x9]
    cmp     x12, #24
    b.lo    32f
    add     x12, x12, #7
    and     x12, x12, #~7
    add     x9, x9, x12
    subs    x11, x11, #1
    b.ne    31b
32: LDQ     x12, x19, APP_METRICS + AppMetrics_reconstructed_columns
    add     x12, x12, x11
    STQ     x12, x19, APP_METRICS + AppMetrics_reconstructed_columns
    b       99f
40: cmp     x20, #NODE_WORK_PUBLISH_SIDECARS
    b.ne    50f
    MOVQ    x0, AppMetrics_computation
    mov     x1, #METRIC_BOUNDS_DEFAULT
    mov     x2, x22
    APP_OBSERVE 16
    b       99f
50: cmp     x20, #NODE_WORK_BLOB            /* BLOB of a column sidecar from a response: its check */
    b.ne    60f
    ldr     x9, [x23, #NodeAction_arg]
    cmp     x9, #1
    b.ne    99f
    MOVQ    x0, AppMetrics_kzg_batch
    mov     x1, #METRIC_BOUNDS_KZG
    mov     x2, x22
    APP_OBSERVE 16
    b       99f
60: cmp     x20, #NODE_WORK_PUBLISH_CHECK
    b.ne    70f
    ldr     x9, [x23, #NodeEvent_result]
    cbnz    x9, 99f
    AM_INC  blocks_proposed
    b       99f
    /* SLOTS to its arg and IMPORT_BLOCK to its block's slot: across an epoch boundary from its state's slot */
70: cmp     x20, #NODE_WORK_SLOTS
    b.ne    71f
    ldr     x11, [x23, #NodeAction_arg]
    b       72f
71: cmp     x20, #NODE_WORK_IMPORT_BLOCK
    b.ne    99f
    cbz     x21, 99f
    ldr     x9, [x21, #8]
    ldr     x10, [x9, #16]
    cmp     x10, #108
    b.lo    99f
    ldr     x10, [x9, #8]
    add     x10, x9, x10
    ldr     x11, [x10, #100]
72: LDQ     x9, x19, APP_MET_S0
    mov     x10, #SLOTS_PER_EPOCH
    udiv    x9, x9, x10
    udiv    x11, x11, x10
    cmp     x11, x9
    b.ls    99f
    AM_INC  epoch_transitions
    MOVQ    x0, AppMetrics_epoch_seconds
    mov     x1, #METRIC_BOUNDS_WORK
    mov     x2, x22
    APP_OBSERVE 16
99: LEAVE 48
END_FUNCTION lantern_app_met_work

/*
 * The metrics server (app.md): with --metrics categories, a shell context of APP_MET_CONNS
 * connections that listens on --metrics-address and --metrics-port, and its buffers: x0 = 0, or 2
 * after a line on the standard error. Locals: L ShellParams or an Address, L+32 a size or a
 * ListenResult (LIBP2P_LR_SIZE, 40 bytes).
 */
.if 32 + LIBP2P_LR_SIZE > 80
.error "app_met_start: its locals hold no ListenResult"
.endif
LOCAL_FUNCTION lantern_app_met_start
    ENTER 80
    bl      lantern_app_met_us                      /* the start, for the uptime */
    STQ     x0, x19, APP_MET_START_US
    LDQ     x9, x19, APP_MET_TICK + LIBP2P_TICK_UNIX
    STQ     x9, x19, APP_MET_START_S
    LDQ     x9, x19, APP_OPTIONS + AppOptions_metrics
    cbz     x9, 8f
    mov     x9, #APP_MET_CONNS
    MOVQ    x10, APP_MET_WINDOW
    stp     x9, x10, [sp, #L]
    add     x0, sp, #L
    add     x1, sp, #(L + 32)
    CALL_GLOBAL libp2p_shell_size
    cbnz    x0, 97f
    MOVQ    x0, APP_MET_SHELL
    ldr     x1, [sp, #(L + 32)]
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x1, x0
    add     x0, sp, #L
    CALL_GLOBAL libp2p_shell_init
    cbnz    x0, 97f
    MOVQ    x0, APP_MET_EVENTS
    MOVQ    x1, APP_MET_EVENT_BYTES
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x9, #24
    stp     x9, xzr, [x0, #8]
    MOVQ    x0, APP_MET_ACT
    MOVQ    x1, APP_MET_ACT_BYTES
    bl      lantern_app_alloc
    cbz     x0, 97f
    mov     x9, #24
    stp     x9, xzr, [x0, #8]
    /* the empty ByteList, and each slot's request ByteList */
    ADDQ    x10, x19, APP_MET_EMPTY
    stp     x9, x9, [x10]
    str     xzr, [x10, #16]
    ADDQ    x10, x19, APP_MET_SLOT0
    MOVQ    x11, 24 + METRICS_HEAD_MAX
    mov     x12, #APP_MET_CONNS
1:  stp     x11, x9, [x10, #APP_MET_REQUEST]
    str     xzr, [x10, #(APP_MET_REQUEST + 16)]
    ADDQ    x10, x10, APP_MET_SLOT
    subs    x12, x12, #1
    b.ne    1b
    mov     x9, #4                          /* listen: TCP --metrics-address, --metrics-port */
    LDQ     x10, x19, APP_OPTIONS + AppOptions_metrics_port
    stp     x9, x10, [sp, #L]
    LDQ     x9, x19, APP_OPTIONS + AppOptions_metrics_address
    stp     x9, xzr, [sp, #(L + 16)]
    LDQ     x0, x19, APP_MET_SHELL
    add     x1, sp, #L
    add     x2, sp, #(L + 32)
    CALL_GLOBAL libp2p_shell_listen
    ldr     x9, [sp, #(L + 32)]
    cbnz    x9, 96f
    /* metrics on TCP <address>:<port> */
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_metrics
    mov     x1, #app_m_metrics_len
    APP_LINE_TEXT
    ADDQ    x0, x19, APP_OPTIONS + AppOptions_metrics_address
    ADDQ    x1, x19, APP_LINE + 16
    bl      lantern_app_line_ip4
    ADDRESS x0, app_t_colon
    mov     x1, #1
    APP_LINE_TEXT
    LDQ     x0, x19, APP_OPTIONS + AppOptions_metrics_port
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_INFO
    bl      lantern_app_line_end
8:  mov     x0, #0
    LEAVE 80
    /* listen on TCP port <p>: error <n> */
96: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_listen
    mov     x1, #app_m_listen_len
    APP_LINE_TEXT
    LDQ     x0, x19, APP_OPTIONS + AppOptions_metrics_port
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_error
    mov     x1, #app_m_error_len
    APP_LINE_TEXT
    ldr     x0, [sp, #(L + 32)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    LEAVE 80
97: ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start
    ADDRESS x0, app_m_memory
    mov     x1, #app_m_memory_len
    APP_LINE_TEXT
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #2
    LEAVE 80
END_FUNCTION lantern_app_met_start

/* A byte offset for an open slot of this generation, or UINT64_MAX.
 * Pointers in ABI order: slot table, connection/count/stride, output word. */
LOCAL_FUNCTION lantern_app_met_slot
    UNWIND_END_PROLOGUE
    ldr     x9, [x1]
    lsl     x9, x9, #32
    lsr     x9, x9, #32
    ldr     x10, [x1, #8]
    cmp     x9, x10
    b.hs    9f
    ldr     x10, [x1, #16]
    mul     x9, x9, x10
    add     x0, x0, x9
    ldr     x10, [x0]
    ldr     x11, [x1]
    lsr     x11, x11, #32
    cmp     x10, x11
    b.ne    9f
    ldr     x10, [x0, #8]
    cbnz    x10, 8f
9:  mov     x9, #-1
8:  str     x9, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_met_slot

/* The metrics server's shell actions go out; their results come at the next poll. */
LOCAL_FUNCTION lantern_app_met_flush
    FRAME 0
    LDQ     x9, x19, APP_MET_ACT
    ldr     x10, [x9, #16]
    cbz     x10, 9f
    LDQ     x0, x19, APP_MET_SHELL
    mov     x1, x9
    LDQ     x2, x19, APP_MET_EVENTS
    CALL_GLOBAL libp2p_shell_perform
    LDQ     x9, x19, APP_MET_ACT
    str     xzr, [x9, #16]
9:  UNFRAME 0
END_FUNCTION lantern_app_met_flush

/* (capacity, used, request) -> payload offset. Status 1 if too large. */
LOCAL_FUNCTION lantern_app_met_room
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x10, [x0, #8]
    ldr     x11, [x0, #16]
    mov     x12, #1
    subs    x9, x9, x11
    csel    x12, x12, xzr, lo
    cmp     x9, x10
    csel    x10, xzr, x10, lo
    str     x10, [x1]
    add     x0, x12, #0
    ret
END_FUNCTION lantern_app_met_room

/* Scratch holds the three inputs and one output. Flush only for a
 * successful reservation that restarts a nonempty action list. */
.macro APP_MET_RESERVE loc, miss
    ldr     x9, [x19, #APP_MET_ACT]
    ldr     x10, [x9]
    sub     x10, x10, #24
    ldr     x11, [x9, #16]
    str     x0, [sp, #(\loc + 16)]
    add     x0, sp, #\loc
    stp     x10, x11, [x0]
    add     x1, x0, #24
    bl      lantern_app_met_room
    cbnz    x0, \miss
    ldr     x9, [sp, #(\loc + 8)]
    ldr     x10, [sp, #(\loc + 24)]
    cmp     x9, x10
    b.eq    771f
    bl      lantern_app_met_flush
771:
    ldr     x9, [x19, #APP_MET_ACT]
    ldr     x10, [sp, #(\loc + 24)]
    ldr     x11, [sp, #(\loc + 16)]
    add     x11, x10, x11
    str     x11, [x9, #16]
    add     x0, x9, #24
    add     x0, x0, x10
.endm

/* Encode an already reserved CLOSE and retain the slot until CLOSED.
 * Inputs in ABI order: connection, slot mode, action output. */
LOCAL_FUNCTION lantern_app_met_close
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    mov     x10, #LIBP2P_ACT_CLOSE_SIZE
    mov     x11, #LIBP2P_ACTION_CLOSE
    mov     x12, #APP_MET_CLOSING
    str     x10, [x2]
    str     x11, [x2, #8]
    str     x9, [x2, #LIBP2P_ACT_CONN]
    str     x12, [x1]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_met_close

/* Keep the connection and mode address across the reservation. The lookup
 * and reservation use the same last 32 bytes of the caller's scratch. */
.macro APP_MET_REQUEST_CLOSE
    str     x0, [sp, #L]
    APP_LOOKUP_SLOT lantern_app_met_slot, 0, (L + 16), 772f
    add     x0, x0, #8
    str     x0, [sp, #(L + 8)]
    mov     x0, #LIBP2P_ACT_CLOSE_SIZE
    APP_MET_RESERVE (L + 16), 772f
    mov     x2, x0
    ldr     x1, [sp, #(L + 8)]
    add     x0, sp, #L
    bl      lantern_app_met_close
772:
.endm

/*
 * The sources of the metrics (app.md): lantern_metrics_node of the node and the store; the head
 * state's values by lantern_<fork>_metrics_state, again only for a new head state; the node's
 * counters; the app's run times. x20 MetricsSources. Locals: L the state, L+8 the block.
 */
LOCAL_FUNCTION lantern_app_met_sources
    ENTER 64
    LDQ     x0, x19, APP_NODE
    LDQ     x1, x19, APP_STORE
    ADDQ    x2, x19, APP_MET_NODE
    CALL_GLOBAL lantern_metrics_node
    LDQ     x0, x19, APP_MET_NODE + MetricsNode_head_state_id
    LDQ     x9, x19, APP_MET_STATE_ID
    cmp     x0, x9
    b.eq    5f
    STQ     xzr, x19, APP_MET_STATE_ID
    STQ     xzr, x19, APP_MET_STATE + MetricsState_present
    APP_FIND_BUF (L + 32)
    cbz     x0, 5f
    ldr     x9, [x0, #8]
    /* the head block's bytes, or none */
    ADDQ    x10, x19, APP_MET_EMPTY
    stp     x9, x10, [sp, #L]
    LDQ     x0, x19, APP_MET_NODE + MetricsNode_head_block_id
    APP_FIND_BUF (L + 32)
    cbz     x0, 3f
    ldr     x9, [x0, #8]
    str     x9, [sp, #(L + 8)]
3:  ldr     x9, [sp, #L]
    add     x0, x9, #NODE_STATE_SLOT
    ADDQ    x1, x19, APP_CONFIG
    add     x2, sp, #(L + 16)
    bl      lantern_app_fork
    ldr     x15, [sp, #(L + 16)]
    ldp     x0, x1, [sp, #L]
    ADDQ    x2, x19, APP_MET_STATE
    FORK_CALL metrics_state
    LDQ     x9, x19, APP_MET_NODE + MetricsNode_head_state_id
    STQ     x9, x19, APP_MET_STATE_ID
    /* MetricsSources */
5:  ADDQ    x20, x19, APP_MET_SOURCES
    ADDQ    x9, x19, APP_MET_STATE
    ADDQ    x10, x19, APP_MET_NODE
    stp     x9, x10, [x20, #MetricsSources_state]
    LDQ     x9, x19, APP_NODE
    ADDQ    x9, x9, Node_metrics
    ADDQ    x10, x19, APP_METRICS
    stp     x9, x10, [x20, #MetricsSources_counters]
    /* MetricsProcess: the shell's values, the buffers, the times */
    ADDQ    x0, x19, APP_MET_SHELLP
    CALL_GLOBAL lantern_shell_process
    ADDQ    x21, x19, APP_MET_PROCESS
    ADDQ    x9, x19, APP_MET_SHELLP
    ldp     x10, x11, [x9]
    ldr     x12, [x9, #16]
    str     x10, [x21, #MetricsProcess_cpu_us]
    str     x11, [x21, #MetricsProcess_max_rss_bytes]
    str     x12, [x21, #MetricsProcess_max_fds]
    ADDQ    x9, x19, APP_BUFS
    ldp     x10, x11, [x9]
    str     x11, [x21, #MetricsProcess_buffers]
    mov     x12, #0
6:  cbz     x11, 7f
    ldr     x13, [x10, #16]
    add     x12, x12, x13
    add     x10, x10, #APP_BUF_ENTRY
    sub     x11, x11, #1
    b       6b
7:  str     x12, [x21, #MetricsProcess_buffer_bytes]
    LDQ     x9, x19, APP_MET_START_S
    str     x9, [x21, #MetricsProcess_start_s]
    bl      lantern_app_met_us
    LDQ     x9, x19, APP_MET_START_US
    sub     x0, x0, x9
    str     x0, [x21, #MetricsProcess_uptime_us]
    LDQ     x9, x19, APP_ENGINE
    str     x9, [x21, #MetricsProcess_engine]
    mov     x12, #0                         /* the Beacon API's connections open */
    LDQ     x10, x19, APP_API_SLOTS
    LDQ     x11, x19, APP_OPTIONS + AppOptions_http_max_connections
    cbz     x10, 9f
8:  cbz     x11, 9f
    ldr     x13, [x10, #8]
    cmp     x13, #0
    cinc    x12, x12, ne
    add     x10, x10, #APP_API_SLOT
    sub     x11, x11, #1
    b       8b
9:  str     x12, [x21, #MetricsProcess_api_open]
    stp     x21, xzr, [x20, #MetricsSources_process]
    str     xzr, [x20, #MetricsSources_profile]
    LEAVE 64
END_FUNCTION lantern_app_met_sources

/*
 * The slot index x0 sends more of its answer, while the shell's send buffer has room, in SENDs
 * of at most APP_MET_PIECE bytes; with the last bytes out and none in flight, the connection
 * closes. x20 the slot, x21 the connection, x22 the bytes of a SEND, x23 its action.
 */
LOCAL_FUNCTION lantern_app_met_send
    ENTER 48
    ADDQ    x20, x19, APP_MET_SLOT0
    mov     x9, #APP_MET_SLOT
    madd    x20, x0, x9, x20
    ldr     x21, [x20]
    orr     x21, x0, x21, lsl #32
    ldr     x9, [x20, #8]
    cmp     x9, #APP_MET_SENDING
    b.ne    9f
1:  ldp     x9, x10, [x20, #40]             /* the bytes left, the room of the window, a piece */
    subs    x22, x9, x10
    b.eq    5f
    MOVQ    x9, APP_MET_WINDOW
    ldr     x10, [x20, #56]
    subs    x9, x9, x10
    b.ls    9f
    cmp     x22, x9
    csel    x22, x22, x9, ls
    MOVQ    x9, APP_MET_PIECE
    cmp     x22, x9
    csel    x22, x22, x9, ls
    add     x0, x22, #(LIBP2P_ACT_SEND_DATA + 7)
    and     x0, x0, #-8
    APP_MET_RESERVE L, 8f
    mov     x23, x0
    add     x9, x22, #(LIBP2P_ACT_SEND_DATA + 7)
    and     x9, x9, #-8
    mov     x10, #LIBP2P_ACTION_SEND
    stp     x9, x10, [x23]
    stp     x21, x22, [x23, #LIBP2P_ACT_CONN]
    add     x0, x23, #LIBP2P_ACT_SEND_DATA
    ldr     x1, [x20, #24]
    ldr     x9, [x20, #48]
    add     x1, x1, x9
    add     x1, x1, #24
    mov     x2, x22
    bl      lantern_copy
    ldp     x9, x10, [x20, #48]
    add     x9, x9, x22
    add     x10, x10, x22
    stp     x9, x10, [x20, #48]
    b       1b
5:  ldr     x9, [x20, #56]                  /* all out: the close once none is in flight */
    cbnz    x9, 9f
8:  mov     x0, x21
    APP_MET_REQUEST_CLOSE
9:  LEAVE 48
END_FUNCTION lantern_app_met_send

/*
 * The slot index x0, while it reads: lantern_metrics_answer of its request bytes, in its
 * answer's memory, which doubles while short (APP_MET_TRIES times); then the answer goes. x20 the
 * slot, x21 the index, x22 the tries, x23 the pair's offset in the App. Locals: L a size.
 */
LOCAL_FUNCTION lantern_app_met_answer
    ENTER 48
    mov     x21, x0
    ADDQ    x20, x19, APP_MET_SLOT0
    mov     x9, #APP_MET_SLOT
    madd    x20, x21, x9, x20
    MOVQ    x23, APP_MET_SLOT0 + 24
    madd    x23, x21, x9, x23
    ldr     x9, [x20, #8]
    cmp     x9, #APP_MET_READING
    b.ne    9f
    bl      lantern_app_met_sources
    mov     x22, #0
1:  ldr     x9, [x20, #24]                  /* the answer's memory: APP_MET_OUT at first */
    cbnz    x9, 2f
    mov     x0, x23
    MOVQ    x1, APP_MET_OUT
    bl      lantern_app_alloc
    cbz     x0, 8f
2:  ldp     x9, x10, [x20, #24]
    str     x10, [x9]
    ADDQ    x11, x19, APP_MET_SOURCES       /* each source an argument */
    sub     sp, sp, #16                     /* the ninth and tenth arguments: profile, out */
    ldr     x10, [x11, #MetricsSources_profile]
    stp     x10, x9, [sp]
    add     x0, x20, #APP_MET_REQUEST
    ADDQ    x1, x19, APP_OPTIONS + AppOptions_metrics
    ldp     x2, x3, [x11, #MetricsSources_state]
    ldp     x4, x5, [x11, #MetricsSources_counters]
    ldp     x6, x7, [x11, #MetricsSources_process]
    CALL_GLOBAL lantern_metrics_answer
    add     sp, sp, #16
    cmp     x0, #LANTERN_HTTP_MORE
    b.eq    9f
    cbz     x0, 4f
    add     x22, x22, #1                    /* short: twice the memory */
    cmp     x22, #APP_MET_TRIES
    b.hs    8f
    ldr     x9, [x20, #32]
    lsl     x9, x9, #1
    str     x9, [sp, #L]
    mov     x0, x23
    bl      lantern_app_unmap
    mov     x0, x23
    ldr     x1, [sp, #L]
    bl      lantern_app_alloc
    cbz     x0, 8f
    b       2b
4:  ldr     x9, [x20, #24]                  /* the answer goes */
    ldr     x9, [x9, #16]
    stp     x9, xzr, [x20, #40]
    mov     x9, #APP_MET_SENDING
    str     x9, [x20, #8]
    mov     x0, x21
    bl      lantern_app_met_send
    b       9f
8:  ldr     x0, [x20]                       /* no memory: the connection closes */
    orr     x0, x21, x0, lsl #32
    APP_MET_REQUEST_CLOSE
9:  LEAVE 48
END_FUNCTION lantern_app_met_answer

/*
 * The metrics server's sockets, without waiting (app.md): ACCEPTED takes a free slot (ADOPT) or
 * a REFUSE; RECEIVED joins a reading slot's request bytes, and the slot answers; SENT sends more of
 * the answer; CLOSED frees the slot; a slot with no bytes for APP_API_IDLE_MS closes; then the
 * shell actions go out. x20 the next event, x21 the end, x22 a slot, x23 an index, x24 the
 * connection. Locals: L the wait.
 */
LOCAL_FUNCTION lantern_app_met_poll
    ENTER 48
    LDQ     x9, x19, APP_MET_SHELL
    cbz     x9, 99f
    str     xzr, [sp, #L]
    mov     x0, x9
    add     x1, sp, #L
    LDQ     x2, x19, APP_MET_EVENTS
    CALL_GLOBAL libp2p_shell_wait
    LDQ     x9, x19, APP_MET_EVENTS
    ldp     x10, x11, [x9, #8]
    add     x20, x9, x10
    add     x21, x20, x11
1:  cmp     x20, x21
    b.hs    80f
    ldr     x9, [x20, #8]
    cmp     x9, #LIBP2P_EVENT_ACCEPTED
    b.ne    3f
    /* ACCEPTED: a free slot, or REFUSE */
    ADDQ    x22, x19, APP_MET_SLOT0
    mov     x23, #0
2:  cmp     x23, #APP_MET_CONNS
    b.hs    21f
    ldr     x9, [x22, #8]
    cbz     x9, 22f
    ADDQ    x22, x22, APP_MET_SLOT
    add     x23, x23, #1
    b       2b
21: mov     x0, #LIBP2P_ACT_REFUSE_SIZE
    APP_MET_RESERVE L, 79f
    mov     x9, #LIBP2P_ACT_REFUSE_SIZE
    mov     x10, #LIBP2P_ACTION_REFUSE
    stp     x9, x10, [x0]
    ldr     x9, [x20, #LIBP2P_EV_TOKEN]
    str     x9, [x0, #LIBP2P_ACT_TOKEN]
    b       79f
22: ldr     x9, [x22]                       /* a new generation, reading, no bytes, the time now */
    add     x9, x9, #1
    mov     x10, #APP_MET_READING
    stp     x9, x10, [x22]
    LDQ     x10, x19, APP_TICK + LIBP2P_TICK_NOW
    str     x10, [x22, #16]
    str     xzr, [x22, #56]
    str     xzr, [x22, #(APP_MET_REQUEST + 16)]
    orr     x24, x23, x9, lsl #32
    mov     x0, #LIBP2P_ACT_ADOPT_SIZE
    APP_MET_RESERVE L, 79f
    mov     x9, #LIBP2P_ACT_ADOPT_SIZE
    mov     x10, #LIBP2P_ACTION_ADOPT
    stp     x9, x10, [x0]
    ldr     x9, [x20, #LIBP2P_EV_TOKEN]
    stp     x9, x24, [x0, #LIBP2P_ACT_TOKEN]
    b       79f
    /* the others: the slot of the connection, at its generation */
3:  ldr     x24, [x20, #LIBP2P_EV_CONN]
    mov     x0, x24
    APP_LOOKUP_SLOT lantern_app_met_slot, 0, (L + 16), 79f
    mov     x22, x0
    and     x23, x24, #0xffffffff
    ldr     x9, [x20, #8]
    cmp     x9, #LIBP2P_EVENT_CLOSED        /* CLOSED: the slot is free */
    b.ne    4f
    str     xzr, [x22, #8]
    b       79f
4:  LDQ     x10, x19, APP_TICK + LIBP2P_TICK_NOW
    cmp     x9, #LIBP2P_EVENT_SENT          /* SENT: fewer bytes in flight, then more */
    b.ne    5f
    str     x10, [x22, #16]
    ldr     x9, [x22, #56]
    ldr     x10, [x20, #LIBP2P_EV_COUNT]
    subs    x9, x9, x10
    csel    x9, xzr, x9, lo
    str     x9, [x22, #56]
    mov     x0, x23
    bl      lantern_app_met_send
    b       79f
5:  cmp     x9, #LIBP2P_EVENT_RECEIVED      /* RECEIVED while reading: what fits joins the request bytes */
    b.ne    79f
    ldr     x9, [x22, #8]
    cmp     x9, #APP_MET_READING
    b.ne    79f
    str     x10, [x22, #16]
    ldr     x9, [x22, #(APP_MET_REQUEST + 16)]
    MOVQ    x2, METRICS_HEAD_MAX
    sub     x2, x2, x9
    ldr     x10, [x20, #LIBP2P_EV_COUNT]
    cmp     x10, x2
    csel    x2, x10, x2, lo
    add     x10, x9, x2
    str     x10, [x22, #(APP_MET_REQUEST + 16)]
    add     x0, x22, #(APP_MET_REQUEST + 24)
    add     x0, x0, x9
    add     x1, x20, #LIBP2P_EV_DATA
    bl      lantern_copy
    mov     x0, x23
    bl      lantern_app_met_answer
79: ldr     x9, [x20]
    add     x20, x20, x9
    b       1b
    /* the idle connections close */
80: LDQ     x9, x19, APP_MET_EVENTS
    str     xzr, [x9, #16]
    ADDQ    x22, x19, APP_MET_SLOT0
    mov     x23, #0
81: cmp     x23, #APP_MET_CONNS
    b.hs    85f
    ldr     x9, [x22, #8]
    cmp     x9, #APP_MET_READING
    b.eq    82f
    cmp     x9, #APP_MET_SENDING
    b.ne    84f
82: ldr     x9, [x22, #16]
    MOVQ    x10, APP_API_IDLE_MS
    add     x9, x9, x10
    LDQ     x10, x19, APP_TICK + LIBP2P_TICK_NOW
    cmp     x9, x10
    b.hi    84f
    ldr     x0, [x22]
    orr     x0, x23, x0, lsl #32
    APP_MET_REQUEST_CLOSE
84: ADDQ    x22, x22, APP_MET_SLOT
    add     x23, x23, #1
    b       81b
85: bl      lantern_app_met_flush
99: LEAVE 48
END_FUNCTION lantern_app_met_poll

/* Each event of the shell becomes a NODE_EV_P2P event of the next step, but those of the engine's connection. x20 the next event, x21 the end. Locals: L the header. */
LOCAL_FUNCTION lantern_app_p2p_events
    ENTER 16
    ldr     x9, [x19, #APP_SHELL_EVENTS]
    ldr     x10, [x9, #8]
    ldr     x11, [x9, #16]
    add     x20, x9, x10
    add     x21, x20, x11
1:  cmp     x20, x21
    b.hs    9f
    mov     x0, x20                         /* a datagram of discv5 */
    add     x1, x19, #APP_DV_SOCKET
    ldr     x2, [x19, #APP_DV_EVENTS]
    add     x3, sp, #L
    bl      lantern_app_dv_datagram
    cbnz    x0, 10f
    ldr     x9, [sp, #L]
    cbz     x9, 11f
10:
    AM_INC  dv_in
    b       2f
11:
    mov     x0, x20                         /* the engine's connection */
    bl      lantern_app_engine_event
    cbnz    x0, 2f
    mov     x0, x20                         /* a builder call's connection */
    bl      lantern_app_builder_event
    cbnz    x0, 2f
    ldr     x12, [x20, #8]                  /* the metrics of the transport (app.md) */
    ldr     x13, [x20, #LIBP2P_EV_COUNT]
    cmp     x12, #LIBP2P_EVENT_RECEIVED
    b.ne    31f
    LDQ     x14, x19, APP_METRICS + AppMetrics_rx_bytes
    add     x14, x14, x13
    STQ     x14, x19, APP_METRICS + AppMetrics_rx_bytes
    b       39f
31: cmp     x12, #LIBP2P_EVENT_SENT
    b.ne    32f
    LDQ     x14, x19, APP_METRICS + AppMetrics_tx_bytes
    add     x14, x14, x13
    STQ     x14, x19, APP_METRICS + AppMetrics_tx_bytes
    b       39f
32: cmp     x12, #LIBP2P_EVENT_ACCEPTED
    b.ne    33f
    mov     x12, #0
    AM_INC_AT connections, x12
    b       39f
33: cmp     x12, #LIBP2P_EVENT_CONNECTED
    b.ne    34f
    mov     x12, #1
    AM_INC_AT connections, x12
    b       39f
34: cmp     x12, #LIBP2P_EVENT_DIAL_FAILED
    b.ne    35f
    AM_INC  dial_failures
    b       39f
35: cmp     x12, #LIBP2P_EVENT_CLOSED
    b.ne    39f
    AM_INC  closed
39:
    ldr     x9, [x20]
    add     x10, x9, #16
    mov     x11, #NODE_EV_P2P
    stp     x10, x11, [sp, #L]
    add     x0, sp, #L
    mov     x1, #16
    bl      lantern_app_event_put
    mov     x0, x20
    ldr     x1, [x20]
    bl      lantern_app_event_put
2:  ldr     x9, [x20]
    add     x20, x20, x9
    b       1b
9:  ldr     x9, [x19, #APP_SHELL_EVENTS]
    str     xzr, [x9, #16]
    bl      lantern_app_builder_due                 /* the builder calls: their bytes, ends and time limits */
    ldr     x9, [x19, #APP_ENGINE_DUE]      /* then more bytes of the request */
    cbz     x9, 10f
    str     xzr, [x19, #APP_ENGINE_DUE]
    bl      lantern_app_engine_send
10: LEAVE 16
END_FUNCTION lantern_app_p2p_events

/*
 * The loop: the clock, a NODE_EV_TICK of the time and the shell's events, lantern_node_step
 * with libp2p, a line at each new slot, then a wait for the sockets until the node's wakeup, at
 * most APP_WAIT_MS. Locals: L the time, L+8 the slot or wait.
 */
LOCAL_FUNCTION lantern_app_loop
    ENTER 16
1:  add     x0, x19, #APP_TICK              /* the clocks */
    CALL_GLOBAL libp2p_shell_clock
    add     x0, sp, #L
    CALL_GLOBAL lantern_shell_time_ms
    mov     x9, #24                         /* NODE_EV_TICK of the Unix time */
    mov     x10, #NODE_EV_TICK
    stp     x9, x10, [sp, #-32]!
    ldr     x11, [sp, #(32 + L)]
    str     x11, [sp, #16]
    mov     x0, sp
    mov     x1, #24
    bl      lantern_app_event_put
    add     sp, sp, #32
    bl      lantern_app_p2p_events
    ldr     x0, [x19, #APP_P2P]
    add     x1, x19, #APP_TICK
    bl      lantern_app_step
    bl      lantern_app_discv5
    ldr     x0, [x19, #APP_STORE]           /* a line at each new slot */
    add     x0, x0, #Store_time_ms
    add     x1, sp, #(L + 8)
    bl      lantern_app_store_slot
    ldr     x0, [sp, #(L + 8)]
    ldr     x9, [x19, #APP_LAST_SLOT]
    cmp     x0, x9
    b.eq    3f
    str     x0, [x19, #APP_LAST_SLOT]
    LDQ     x0, x19, APP_SEEN               /* the Seen: the entries of past epochs and slots go */
    LDQ     x1, x19, APP_STORE
    CALL_GLOBAL lantern_seen_prune
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* slot <s>, head 0x<root>, finalized epoch <e> */
    ADDRESS x0, app_m_slot
    mov     x1, #app_m_slot_len
    APP_LINE_TEXT
    ldr     x0, [sp, #(L + 8)]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_head
    mov     x1, #app_m_head_len
    APP_LINE_TEXT
    ldr     x0, [x19, #APP_NODE]
    add     x0, x0, #Node_head_root
    ADDQ    x2, x19, APP_LINE + 16
    mov     x1, #16
    stp     xzr, x1, [x2, #-32]
    sub     x1, x2, #32
    bl      lantern_app_line_hex
    ADDRESS x0, app_m_finalized
    mov     x1, #app_m_finalized_len
    APP_LINE_TEXT
    ldr     x0, [x19, #APP_STORE]
    ldr     x0, [x0, #Store_finalized_checkpoint]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    ADDRESS x0, app_m_earliest              /* the first slot the node serves blocks and sidecars from: the backfill's */
    mov     x1, #app_m_earliest_len
    APP_LINE_TEXT
    ldr     x0, [x19, #APP_NODE]
    ldr     x0, [x0, #Node_earliest_slot]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_INFO
    bl      lantern_app_line_end
3:  ldr     x9, [x19, #APP_NODE]            /* a line when the count of connected peers changes */
    ldr     x9, [x9, #(Node_peers + 8)]
    ldr     x10, [x19, #APP_PEERS]
    cmp     x9, x10
    b.eq    4f
    str     x9, [x19, #APP_PEERS]
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* peers <n> */
    ADDRESS x0, app_m_peers
    mov     x1, #app_m_peers_len
    APP_LINE_TEXT
    ldr     x0, [x19, #APP_PEERS]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_INFO
    bl      lantern_app_line_end
4:  ldr     x9, [x19, #(APP_RESULT + 8)]    /* the wait: to the node's or discv5's wakeup, at most APP_WAIT_MS */
    ldr     x13, [x19, #APP_DV_WAKE]
    cmp     x13, x9
    csel    x9, x13, x9, lo
    ldr     x10, [x19, #(APP_TICK + LIBP2P_TICK_NOW)]
    subs    x11, x9, x10
    csel    x11, xzr, x11, ls
    mov     x12, #APP_WAIT_MS
    cmp     x11, x12
    csel    x11, x11, x12, lo
    ldr     x12, [x19, #APP_API_SLOTS]      /* an open Beacon API connection: at most APP_API_WAIT_MS */
    ldr     x13, [x19, #(APP_OPTIONS + AppOptions_http_max_connections)]
    cbz     x12, 43f
41: cbz     x13, 43f
    ldr     x14, [x12, #8]
    cbnz    x14, 42f
    add     x12, x12, #APP_API_SLOT
    sub     x13, x13, #1
    b       41b
42: mov     x12, #APP_API_WAIT_MS
    cmp     x11, x12
    csel    x11, x11, x12, lo
43: ADDQ    x12, x19, APP_MET_SLOT0         /* an open metrics connection: at most APP_API_WAIT_MS too */
    mov     x13, #APP_MET_CONNS
44: ldr     x14, [x12, #8]
    cbz     x14, 45f
    mov     x14, #APP_API_WAIT_MS
    cmp     x11, x14
    csel    x11, x11, x14, lo
45: ADDQ    x12, x12, APP_MET_SLOT
    subs    x13, x13, #1
    b.ne    44b
    ldr     x9, [x19, #APP_EVENTS]          /* no wait while events wait for the next step */
    ldr     x9, [x9, #16]
    cmp     x9, #0
    csel    x11, xzr, x11, ne
    str     x11, [sp, #(L + 8)]
    ldr     x0, [x19, #APP_SHELL]
    add     x1, sp, #(L + 8)
    ldr     x2, [x19, #APP_SHELL_EVENTS]
    CALL_GLOBAL libp2p_shell_wait
    bl      lantern_app_api_poll
    bl      lantern_app_met_poll
    b       1b
END_FUNCTION lantern_app_loop

/* (args): docs/reference/app.md. x19 the App, x20 args. Locals: L the fault. */
FUNCTION lantern_app_main
    ENTER 16
    mov     x20, x0
    MOVQ    x0, APP_SIZE
    bl      lantern_app_map
    cbz     x0, 9f
    mov     x19, x0
    str     x20, [x19, #APP_ARGS]
    MOVQ    x9, 24 + APP_LINE_MAX
    mov     x10, #24
    ADDQ     x11, x19, APP_LINE
    stp     x9, x10, [x11]
    MOVQ    x9, 24 + APP_PATH_MAX
    ADDQ    x11, x19, APP_PATH
    stp     x9, x10, [x11]
    mov     x0, x20
    add     x1, x19, #APP_OPTIONS
    add     x2, sp, #L
    CALL_GLOBAL lantern_app_options
    cbz     x0, 1f
    ADDQ    x0, x19, (APP_LINE + 16)
    bl      lantern_app_line_start                  /* faulty option at argument <n> */
    ADDRESS x0, app_m_option
    mov     x1, #app_m_option_len
    APP_LINE_TEXT
    ldr     x0, [sp, #L]
    ADDQ    x1, x19, APP_LINE + 16
    str     x0, [x1, #-24]
    sub     x0, x1, #24
    bl      lantern_app_line_u64
    mov     x0, #APP_LOG_ERROR
    bl      lantern_app_line_end
    mov     x0, #1
    LEAVE 16
1:  bl      lantern_app_start
    cbnz    x0, 8f
    bl      lantern_app_net
    cbnz    x0, 8f
    bl      lantern_app_loop
8:  LEAVE 16
9:  mov     x0, #2
    LEAVE 16
END_FUNCTION lantern_app_main
