/*
 * The command line options of the binary, ARM64: in the common object. Requirements: docs/reference/app.md, lantern_app_options.
 */

    RODATA
.include "app_options.inc"

/* Parse nonempty ASCII decimal digits. Pointers: text, byte count, u64 output. */
LOCAL_FUNCTION lantern_app_decimal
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
END_FUNCTION lantern_app_decimal

/* Parse four decimal octets from an aligned text buffer and its length word.
 * Write the packed address only on success. Locals in each caller use L for
 * up to 15 bytes, L+16 for the result and L+24 for the length. */
LOCAL_FUNCTION lantern_app_ipv4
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
END_FUNCTION lantern_app_ipv4

/* Select a row mask by comparing the complete padded key, including length. */
LOCAL_FUNCTION lantern_app_categories
    UNWIND_END_PROLOGUE
    ldr     x9, [x0]
    ldr     x11, [x1, #8]
    eor     x9, x9, x11
    ldr     x10, [x0, #8]
    ldr     x11, [x1, #16]
    eor     x10, x10, x11
    orr     x9, x9, x10
    ldr     x10, [x0, #16]
    ldr     x11, [x1, #24]
    eor     x10, x10, x11
    orr     x9, x9, x10
    ldr     x10, [x0, #24]
    ldr     x11, [x1, #32]
    eor     x10, x10, x11
    orr     x9, x9, x10
    ldr     x12, [x1]
    mov     x13, #0
    cmp     x9, #0
    csel    x12, x12, x13, eq
    str     x12, [x2]
    mov     x0, #0
    ret
END_FUNCTION lantern_app_categories

/*
 * (args, options, fault): docs/reference/app.md. x19 args, x20 options, x21 fault, x22 the
 * argument count, x23 the next argument, x24 the Arg entries, x25 an option record, x26 the
 * value's start, x27 its length, x28 the argument that holds it. Locals: L the name's start,
 * L+8 its length, L+16 the option's argument, L+24 a log level.
 */
FUNCTION lantern_app_options
    ENTER 112
    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    mov     x0, x20                         /* the defaults */
    mov     x1, #AppOptions__size
    ZERO_ALIGNED x0, x1, (L + 32)
    mov     x9, #APP_DEFAULT_PORT
    str     x9, [x20, #AppOptions_port]
    mov     x9, #APP_DEFAULT_HTTP_PORT
    str     x9, [x20, #AppOptions_http_port]
    mov     x9, #APP_DEFAULT_TARGET_PEERS
    str     x9, [x20, #AppOptions_target_peers]
    mov     x9, #APP_DEFAULT_THREADS
    str     x9, [x20, #AppOptions_threads]
    mov     x9, #APP_DEFAULT_LOG_LEVEL
    str     x9, [x20, #AppOptions_log_level]
    MOVQ    x9, APP_DEFAULT_HTTP_ADDRESS
    str     x9, [x20, #AppOptions_http_address]
    mov     x9, #APP_DEFAULT_HTTP_CONNECTIONS
    str     x9, [x20, #AppOptions_http_max_connections]
    mov     x9, #APP_DEFAULT_METRICS
    str     x9, [x20, #AppOptions_metrics]
    MOVQ    x9, APP_DEFAULT_METRICS_ADDRESS
    str     x9, [x20, #AppOptions_metrics_address]
    mov     x9, #APP_DEFAULT_METRICS_PORT
    str     x9, [x20, #AppOptions_metrics_port]
    ldr     x22, [x19, #(ArgList_args + 8)]
    ldr     x9, [x19, #ArgList_args]
    add     x24, x19, x9
    mov     x23, #0
1:  cmp     x23, x22                        /* the next option: --name value or --name=value */
    b.hs    50f
    str     x23, [sp, #(L + 16)]
    mov     x28, x23
    add     x9, x24, x23, lsl #4
    ldp     x10, x11, [x9]
    cmp     x11, #3
    b.lo    91f
    add     x12, x19, x10
    ldrb    w13, [x12]
    ldrb    w14, [x12, #1]
    cmp     w13, #0x2d
    b.ne    91f
    cmp     w14, #0x2d
    b.ne    91f
    add     x10, x10, #2
    sub     x11, x11, #2
    str     x10, [sp, #L]
    add     x12, x19, x10
    mov     x13, #0
2:  cmp     x13, x11                        /* the name: up to = or the end */
    b.hs    3f
    ldrb    w14, [x12, x13]
    cmp     w14, #0x3d                      /* = */
    b.eq    3f
    add     x13, x13, #1
    b       2b
3:  str     x13, [sp, #(L + 8)]
    mov     x26, x13                        /* x26: where = is, x27: the length of the name and value */
    mov     x27, x11
    ADDRESS x25, app_options
6:  ADDRESS x9, app_options_end
    cmp     x25, x9
    b.hs    91f                             /* not an option */
    ldp     x0, x1, [sp, #L]
    add     x0, x19, x0
    add     x2, x25, #24
    ldr     x3, [x25]
    bl      lantern_config_name_is
    cbnz    x0, 4f
    add     x25, x25, #APP_OPTION_BYTES
    b       6b
4:  ldr     x9, [x25, #16]
    cmp     x9, #APP_OPTION_FLAG
    b.ne    5f
    cmp     x26, x27                        /* a flag: no value, 1 */
    b.ne    90f
    add     x23, x23, #1
    mov     x1, #1
    b       23f
5:  cmp     x26, x27
    b.ne    51f
    add     x28, x23, #1                    /* --name value: the value is the next argument */
    cmp     x28, x22
    b.hs    91f
    add     x9, x24, x28, lsl #4
    ldp     x26, x27, [x9]
    add     x23, x23, #2
    b       7f
51: ldr     x10, [sp, #L]                   /* --name=value */
    add     x10, x10, x26
    add     x10, x10, #1
    sub     x27, x27, x26
    sub     x27, x27, #1
    mov     x26, x10
    add     x23, x23, #1
7:  ldr     x9, [x25, #16]
    cmp     x9, #APP_OPTION_CATEGORIES
    b.eq    27f
    cbz     x27, 90f                        /* an empty value */
    cmp     x9, #APP_OPTION_ENDPOINT
    b.hi    20f
    b.ne    8f
    cmp     x27, #7                         /* the endpoint: without http:// */
    b.lo    8f
    add     x0, x19, x26
    mov     x1, #7
    ADDRESS x2, app_http
    mov     x3, #7
    bl      lantern_config_name_is
    cbz     x0, 8f
    add     x26, x26, #7
    sub     x27, x27, #7
    cbz     x27, 90f
8:  ldr     x10, [x25, #8]                  /* a text: its Arg */
    add     x10, x20, x10
    stp     x26, x27, [x10]
    b       1b
20: cmp     x9, #APP_OPTION_LEVEL
    b.eq    24f
    add     x0, x19, x26                    /* a number, or an address */
    add     x1, x0, x27
    cmp     x9, #APP_OPTION_ADDRESS
    b.eq    21f
    sub     x1, x1, x0
    str     x1, [sp, #L]
    add     x1, sp, #L
    add     x2, sp, #(L + 8)
    bl      lantern_app_decimal
    cbnz    x0, 90f
    ldr     x1, [sp, #(L + 8)]
    cbz     x1, 90f
    ldr     x9, [x25, #16]
    mov     x10, #65535
    cmp     x9, #APP_OPTION_PORT
    b.eq    22f
    mov     x10, #APP_MAX_TARGET_PEERS
    cmp     x9, #APP_OPTION_CONNECTIONS
    b.ne    22f
    mov     x10, #APP_MAX_HTTP_CONNECTIONS
22: cmp     x1, x10
    b.hi    90f
    b       23f
21: sub     x1, x1, x0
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
    bl      lantern_app_ipv4
    cbnz    x0, 90f
    ldr     x1, [sp, #(L + 16)]
23: ldr     x10, [x25, #8]
    str     x1, [x20, x10]
    b       1b
24: str     xzr, [sp, #(L + 24)]            /* a log level: one of the names of app_levels */
25: ldr     x9, [sp, #(L + 24)]
    cmp     x9, #4
    b.hs    90f
    ADDRESS x2, app_levels
    add     x2, x2, x9, lsl #3
    ADDRESS x3, app_level_lengths
    ldrb    w3, [x3, x9]
    add     x0, x19, x26
    mov     x1, x27
    bl      lantern_config_name_is
    cbnz    x0, 26f
    ldr     x9, [sp, #(L + 24)]
    add     x9, x9, #1
    str     x9, [sp, #(L + 24)]
    b       25b
26: ldr     x1, [sp, #(L + 24)]
    b       23b
27: add     x9, x19, x26
    add     x10, x9, x27
    str     x10, [sp, #(L + 40)]
    str     xzr, [sp, #(L + 48)]
    cbz     x27, 289f
281: stp     xzr, xzr, [sp, #(L + 72)]
    str     xzr, [sp, #(L + 88)]
    add     x11, sp, #(L + 72)
    mov     x12, #0
282: cmp     x9, x10
    b.hs    283f
    ldrb    w13, [x9]
    cmp     w13, #44
    b.eq    283f
    cmp     x12, #24
    b.hs    90f
    strb    w13, [x11, x12]
    add     x12, x12, #1
    add     x9, x9, #1
    b       282b
283: cbz     x12, 90f
    str     x9, [sp, #(L + 32)]
    str     x12, [sp, #(L + 64)]
    ADDRESS x1, app_categories_table
284: ADDRESS x10, app_categories_end
    cmp     x1, x10
    b.hs    90f
    str     x1, [sp, #(L + 56)]
    add     x0, sp, #(L + 64)
    add     x2, sp, #(L + 96)
    bl      lantern_app_categories
    cbnz    x0, 90f
    ldr     x9, [sp, #(L + 96)]
    cbnz    x9, 285f
    ldr     x1, [sp, #(L + 56)]
    add     x1, x1, #APP_CATEGORY_BYTES
    b       284b
285: ldr     x10, [sp, #(L + 48)]
    orr     x10, x10, x9
    str     x10, [sp, #(L + 48)]
    ldp     x9, x10, [sp, #(L + 32)]
    cmp     x9, x10
    b.hs    289f
    add     x9, x9, #1
    b       281b
289: ldr     x1, [sp, #(L + 48)]
    b       23b
50: ldr     x9, [x20, #(AppOptions_network_dir + 8)]    /* --network-dir is required */
    mov     x28, x22
    cbz     x9, 90f
    ldr     x9, [x20, #(AppOptions_checkpoint_state + 8)]   /* --checkpoint-state and --checkpoint-block go together */
    ldr     x10, [x20, #(AppOptions_checkpoint_block + 8)]
    cmp     x9, #0
    cset    x9, eq
    cmp     x10, #0
    cset    x10, eq
    cmp     x9, x10
    b.ne    90f
    ldr     x9, [x20, #AppOptions_archive]  /* --archive needs --data-dir */
    cbz     x9, 51f
    ldr     x9, [x20, #(AppOptions_data_dir + 8)]
    cbz     x9, 90f
51: str     xzr, [x21]
    mov     x0, #LANTERN_OK
    LEAVE 112
91: ldr     x28, [sp, #(L + 16)]            /* a fault of the option's argument */
90: str     x28, [x21]                      /* a fault of the value's argument */
    mov     x0, #LANTERN_INVALID_OPTION
    LEAVE 112
END_FUNCTION lantern_app_options
