/*
 * The command line options of the binary, RISC-V: in the common object. Requirements: docs/reference/app.md, lantern_app_options.
 */

    RODATA
.include "app_options.inc"

/* Parse nonempty ASCII decimal digits. Pointers: text, byte count, u64 output. */
LOCAL_FUNCTION lantern_app_decimal
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a1, 0(a1)
    beqz    a1, 9f
    li      t0, 0
    li      t1, 10
1:  lbu     t2, 0(a0)
    addi    t2, t2, -48
    li      t3, 9
    bltu    t3, t2, 9f
    mulhu   t3, t0, t1
    bnez    t3, 9f
    mul     t0, t0, t1
    add     t3, t0, t2
    bltu    t3, t0, 9f
    mv      t0, t3
    addi    a0, a0, 1
    addi    a1, a1, -1
    bnez    a1, 1b
    sd      t0, 0(a2)
    li      a0, 0
    .option pop
    ret
9:  li      a0, LANTERN_INVALID_OPTION
    ret
END_FUNCTION lantern_app_decimal

/* Parse four decimal octets from an aligned text buffer and its length word.
 * Write the packed address only on success. Locals in each caller use L for
 * up to 15 bytes, L+16 for the result and L+24 for the length. */
LOCAL_FUNCTION lantern_app_ipv4
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      a1, 0(a1)
    li      t0, 0
    li      t1, 0
1:  li      t2, 0
    li      t3, 0
2:  beqz    a1, 3f
    lbu     t4, 0(a0)
    li      t5, 46
    beq     t4, t5, 3f
    addi    t4, t4, -48
    li      t5, 10
    bgeu    t4, t5, 9f
    li      t5, 3
    bgeu    t3, t5, 9f
    slli    t5, t2, 2
    add     t2, t2, t5
    slli    t2, t2, 1
    add     t2, t2, t4
    addi    t3, t3, 1
    addi    a0, a0, 1
    addi    a1, a1, -1
    beq     zero, zero, 2b
3:  beqz    t3, 9f
    li      t5, 256
    bgeu    t2, t5, 9f
    srli    t0, t0, 8
    slli    t2, t2, 24
    add     t0, t0, t2
    beqz    a1, 4f
    li      t5, 3
    bgeu    t1, t5, 9f
    addi    t1, t1, 1
    addi    a0, a0, 1
    addi    a1, a1, -1
    beq     zero, zero, 1b
4:  li      t5, 3
    bne     t1, t5, 9f
    sd      t0, 0(a2)
    li      a0, LANTERN_OK
    .option pop
    ret
9:  li      a0, LANTERN_INVALID_OPTION
    ret
END_FUNCTION lantern_app_ipv4

/* Select a row mask by comparing the complete padded key, including length. */
LOCAL_FUNCTION lantern_app_categories
    UNWIND_END_PROLOGUE
    .option push
    .option norvc
    ld      t0, 0(a0)
    ld      t2, 8(a1)
    xor     t0, t0, t2
    ld      t1, 8(a0)
    ld      t2, 16(a1)
    xor     t1, t1, t2
    or      t0, t0, t1
    ld      t1, 16(a0)
    ld      t2, 24(a1)
    xor     t1, t1, t2
    or      t0, t0, t1
    ld      t1, 24(a0)
    ld      t2, 32(a1)
    xor     t1, t1, t2
    or      t0, t0, t1
    ld      t1, 0(a1)
    sltu    t0, zero, t0
    addi    t0, t0, -1
    and     t0, t1, t0
    sd      t0, 0(a2)
    li      a0, 0
    ret
    .option pop
END_FUNCTION lantern_app_categories

/*
 * (args, options, fault): docs/reference/app.md. s1 args, s2 options, s3 fault, s4 the argument
 * count, s5 the next argument, s6 the Arg entries, s7 an option record, s8 the value's start, s9
 * its length, s10 the argument that holds it. Locals: L the name's start, L+8 its length, L+16
 * the option's argument, L+24 a log level.
 */
FUNCTION lantern_app_options
    ENTER 112
    mv      s1, a0
    mv      s2, a1
    mv      s3, a2
    mv      a0, s2                          # the defaults
    li      a1, AppOptions__size
    ZERO_ALIGNED a0, a1, (88 + 112)
    li      t0, APP_DEFAULT_PORT
    sd      t0, AppOptions_port(s2)
    li      t0, APP_DEFAULT_HTTP_PORT
    sd      t0, AppOptions_http_port(s2)
    li      t0, APP_DEFAULT_TARGET_PEERS
    sd      t0, AppOptions_target_peers(s2)
    li      t0, APP_DEFAULT_THREADS
    sd      t0, AppOptions_threads(s2)
    li      t0, APP_DEFAULT_LOG_LEVEL
    STQ     t0, s2, AppOptions_log_level
    li      t0, APP_DEFAULT_HTTP_ADDRESS
    STQ     t0, s2, AppOptions_http_address
    li      t0, APP_DEFAULT_HTTP_CONNECTIONS
    STQ     t0, s2, AppOptions_http_max_connections
    li      t0, APP_DEFAULT_METRICS
    STQ     t0, s2, AppOptions_metrics
    li      t0, APP_DEFAULT_METRICS_ADDRESS
    STQ     t0, s2, AppOptions_metrics_address
    li      t0, APP_DEFAULT_METRICS_PORT
    STQ     t0, s2, AppOptions_metrics_port
    ld      s4, (ArgList_args + 8)(s1)
    ld      t0, ArgList_args(s1)
    add     s6, s1, t0
    li      s5, 0
1:  bgeu    s5, s4, 50f                     # the next option: --name value or --name=value
    sd      s5, (L + 16)(sp)
    mv      s10, s5
    slli    t0, s5, 4
    add     t0, s6, t0
    ld      t1, 0(t0)
    ld      t2, 8(t0)
    li      t3, 3
    bltu    t2, t3, 91f
    add     t3, s1, t1
    lbu     t4, 0(t3)
    li      t5, 0x2d
    bne     t4, t5, 91f
    lbu     t4, 1(t3)
    bne     t4, t5, 91f
    addi    t1, t1, 2
    addi    t2, t2, -2
    sd      t1, L(sp)
    add     t3, s1, t1
    li      t4, 0
2:  bgeu    t4, t2, 3f                      # the name: up to = or the end
    add     t5, t3, t4
    lbu     t5, 0(t5)
    li      t6, 0x3d                        # =
    beq     t5, t6, 3f
    addi    t4, t4, 1
    j       2b
3:  sd      t4, (L + 8)(sp)
    mv      s8, t4                          # s8: where = is, s9: the length of the name and value
    mv      s9, t2
    ADDRESS s7, app_options
6:  ADDRESS t0, app_options_end
    bgeu    s7, t0, 91f                     # not an option
    ld      a0, L(sp)
    add     a0, s1, a0
    ld      a1, (L + 8)(sp)
    addi    a2, s7, 24
    ld      a3, 0(s7)
    call    lantern_config_name_is
    bnez    a0, 4f
    addi    s7, s7, APP_OPTION_BYTES
    j       6b
4:  ld      t0, 16(s7)
    li      t1, APP_OPTION_FLAG
    bne     t0, t1, 5f
    bne     s8, s9, 90f                     # a flag: no value, 1
    addi    s5, s5, 1
    li      a1, 1
    j       23f
5:  bne     s8, s9, 51f
    addi    s10, s5, 1                      # --name value: the value is the next argument
    bgeu    s10, s4, 91f
    slli    t0, s10, 4
    add     t0, s6, t0
    ld      s8, 0(t0)
    ld      s9, 8(t0)
    addi    s5, s5, 2
    j       7f
51: sub     s9, s9, s8                      # --name=value
    addi    s9, s9, -1
    ld      t0, L(sp)
    add     s8, t0, s8
    addi    s8, s8, 1
    addi    s5, s5, 1
7:  ld      t0, 16(s7)
    li      t1, APP_OPTION_CATEGORIES
    beq     t0, t1, 27f
    beqz    s9, 90f                         # an empty value
    li      t1, APP_OPTION_ENDPOINT
    bgtu    t0, t1, 20f
    bne     t0, t1, 8f
    li      t1, 7                           # the endpoint: without http://
    bltu    s9, t1, 8f
    add     a0, s1, s8
    li      a1, 7
    ADDRESS a2, app_http
    li      a3, 7
    call    lantern_config_name_is
    beqz    a0, 8f
    addi    s8, s8, 7
    addi    s9, s9, -7
    beqz    s9, 90f
8:  ld      t0, 8(s7)                       # a text: its Arg
    add     t0, s2, t0
    sd      s8, 0(t0)
    sd      s9, 8(t0)
    j       1b
20: li      t1, APP_OPTION_LEVEL
    beq     t0, t1, 24f
    add     a0, s1, s8                      # a number, or an address
    add     a1, a0, s9
    li      t1, APP_OPTION_ADDRESS
    beq     t0, t1, 21f
    sub     a1, a1, a0
    sd      a1, L(sp)
    addi    a1, sp, L
    addi    a2, sp, (L + 8)
    call    lantern_app_decimal
    bnez    a0, 90f
    ld      a1, (L + 8)(sp)
    beqz    a1, 90f
    ld      t0, 16(s7)
    li      t1, 65535
    li      t2, APP_OPTION_PORT
    beq     t0, t2, 22f
    li      t1, APP_MAX_TARGET_PEERS
    li      t2, APP_OPTION_CONNECTIONS
    bne     t0, t2, 22f
    li      t1, APP_MAX_HTTP_CONNECTIONS
22: bgtu    a1, t1, 90f
    j       23f
21: sub     a1, a1, a0
    li      t0, 15
    bgtu    a1, t0, 90f
    addi    t0, sp, L
    li      t1, 0
81: bgeu    t1, a1, 82f
    add     t2, a0, t1
    lbu     t2, 0(t2)
    add     t3, t0, t1
    sb      t2, 0(t3)
    addi    t1, t1, 1
    j       81b
82: mv      a0, t0
    sd      a1, (L + 24)(sp)
    addi    a1, sp, (L + 24)
    addi    a2, sp, (L + 16)
    call    lantern_app_ipv4
    bnez    a0, 90f
    ld      a1, (L + 16)(sp)
23: ld      t0, 8(s7)
    add     t0, s2, t0
    sd      a1, 0(t0)
    j       1b
24: sd      zero, (L + 24)(sp)              # a log level: one of the names of app_levels
25: ld      t0, (L + 24)(sp)
    li      t1, 4
    bgeu    t0, t1, 90f
    add     a0, s1, s8
    mv      a1, s9
    ADDRESS a2, app_levels
    slli    t1, t0, 3
    add     a2, a2, t1
    ADDRESS a3, app_level_lengths
    add     a3, a3, t0
    lbu     a3, 0(a3)
    call    lantern_config_name_is
    bnez    a0, 26f
    ld      t0, (L + 24)(sp)
    addi    t0, t0, 1
    sd      t0, (L + 24)(sp)
    j       25b
26: ld      a1, (L + 24)(sp)
    j       23b
27: add     t0, s1, s8
    add     t1, t0, s9
    sd      t1, (L + 40)(sp)
    sd      zero, (L + 48)(sp)
    beqz    s9, 289f
281: sd      zero, (L + 72)(sp)
    sd      zero, (L + 80)(sp)
    sd      zero, (L + 88)(sp)
    addi    t2, sp, (L + 72)
    li      t3, 0
282: bgeu    t0, t1, 283f
    lbu     t4, 0(t0)
    li      t5, 44
    beq     t4, t5, 283f
    li      t5, 24
    bgeu    t3, t5, 90f
    add     t5, t2, t3
    sb      t4, 0(t5)
    addi    t3, t3, 1
    addi    t0, t0, 1
    j       282b
283: beqz    t3, 90f
    sd      t0, (L + 32)(sp)
    sd      t3, (L + 64)(sp)
    ADDRESS a1, app_categories_table
284: ADDRESS t1, app_categories_end
    bgeu    a1, t1, 90f
    sd      a1, (L + 56)(sp)
    addi    a0, sp, (L + 64)
    addi    a2, sp, (L + 96)
    call    lantern_app_categories
    bnez    a0, 90f
    ld      t0, (L + 96)(sp)
    bnez    t0, 285f
    ld      a1, (L + 56)(sp)
    addi    a1, a1, APP_CATEGORY_BYTES
    j       284b
285: ld      t1, (L + 48)(sp)
    or      t1, t1, t0
    sd      t1, (L + 48)(sp)
    ld      t0, (L + 32)(sp)
    ld      t1, (L + 40)(sp)
    bgeu    t0, t1, 289f
    addi    t0, t0, 1
    j       281b
289: ld      a1, (L + 48)(sp)
    j       23b
50: mv      s10, s4                         # --network-dir is required
    ld      t0, (AppOptions_network_dir + 8)(s2)
    beqz    t0, 90f
    ld      t0, (AppOptions_checkpoint_state + 8)(s2)   # --checkpoint-state and --checkpoint-block go together
    ld      t1, (AppOptions_checkpoint_block + 8)(s2)
    seqz    t0, t0
    seqz    t1, t1
    bne     t0, t1, 90f
    ld      t0, AppOptions_archive(s2)      # --archive needs --data-dir
    beqz    t0, 51f
    ld      t0, (AppOptions_data_dir + 8)(s2)
    beqz    t0, 90f
51: sd      zero, 0(s3)
    li      a0, LANTERN_OK
    LEAVE 112
91: ld      s10, (L + 16)(sp)               # a fault of the option's argument
90: sd      s10, 0(s3)                      # a fault of the value's argument
    li      a0, LANTERN_INVALID_OPTION
    LEAVE 112
END_FUNCTION lantern_app_options
