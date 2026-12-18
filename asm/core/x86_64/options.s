/*
 * The command line options of the binary, x86-64: in the common object. Requirements: docs/reference/app.md, lantern_app_options.
 */

    RODATA
.include "app_options.inc"

/* Parse nonempty ASCII decimal digits. Pointers: text, byte count, u64 output. */
LOCAL_FUNCTION lantern_app_decimal
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    test    %rsi, %rsi
    jz      9f
    mov     %rdx, %r10
    mov     $0, %eax
    mov     $10, %r9d
1:  movzbl  (%rdi), %ecx
    sub     $48, %rcx
    cmp     $9, %rcx
    ja      9f
    mul     %r9
    jc      9f
    add     %rcx, %rax
    jc      9f
    add     $1, %rdi
    sub     $1, %rsi
    jnz     1b
    mov     %rax, (%r10)
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_INVALID_OPTION, %eax
    ret
END_FUNCTION lantern_app_decimal

/* Parse four decimal octets from an aligned text buffer and its length word.
 * Write the packed address only on success. Locals in each caller use L for
 * up to 15 bytes, L+16 for the result and L+24 for the length. */
LOCAL_FUNCTION lantern_app_ipv4
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rsi
    xor     %eax, %eax
    xor     %r8d, %r8d
1:  xor     %r9d, %r9d
    xor     %r10d, %r10d
2:  test    %rsi, %rsi
    jz      3f
    movzbl  (%rdi), %ecx
    cmp     $46, %rcx
    je      3f
    sub     $48, %rcx
    cmp     $10, %rcx
    jae     9f
    cmp     $3, %r10
    jae     9f
    lea     (%r9,%r9,4), %r9
    add     %r9, %r9
    add     %rcx, %r9
    add     $1, %r10
    add     $1, %rdi
    sub     $1, %rsi
    jmp     2b
3:  test    %r10, %r10
    jz      9f
    cmp     $256, %r9
    jae     9f
    shr     $8, %rax
    shl     $24, %r9
    add     %r9, %rax
    test    %rsi, %rsi
    jz      4f
    cmp     $3, %r8
    jae     9f
    add     $1, %r8
    add     $1, %rdi
    sub     $1, %rsi
    jmp     1b
4:  cmp     $3, %r8
    jne     9f
    mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_INVALID_OPTION, %eax
    ret
END_FUNCTION lantern_app_ipv4

/* Select a row mask by comparing the complete padded key, including length. */
LOCAL_FUNCTION lantern_app_categories
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rsi), %r9
    xor     %r9, %rax
    mov     8(%rdi), %rcx
    mov     16(%rsi), %r9
    xor     %r9, %rcx
    or      %rcx, %rax
    mov     16(%rdi), %rcx
    mov     24(%rsi), %r9
    xor     %r9, %rcx
    or      %rcx, %rax
    mov     24(%rdi), %rcx
    mov     32(%rsi), %r9
    xor     %r9, %rcx
    or      %rcx, %rax
    mov     (%rsi), %r8
    xor     %r9d, %r9d
    test    %rax, %rax
    cmovne  %r9, %r8
    mov     %r8, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_categories

/*
 * (args, options, fault): docs/reference/app.md. rbx args, rbp options, r12 fault, r13 the
 * argument count, r14 the next argument, r15 the Arg entries, S7 an option record, S8 the
 * value's start, S9 its length, S10 the argument that holds it. Locals: L the name's start,
 * L+8 its length, L+16 the option's argument, L+24 a log level.
 */
FUNCTION lantern_app_options
    ENTER 112
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rbp, %rdi                      # the defaults
    mov     $AppOptions__size, %esi
    ZERO_ALIGNED %rdi, %rsi, (L + 32)
    movq    $APP_DEFAULT_PORT, AppOptions_port(%rbp)
    movq    $APP_DEFAULT_HTTP_PORT, AppOptions_http_port(%rbp)
    movq    $APP_DEFAULT_TARGET_PEERS, AppOptions_target_peers(%rbp)
    movq    $APP_DEFAULT_THREADS, AppOptions_threads(%rbp)
    movq    $APP_DEFAULT_LOG_LEVEL, AppOptions_log_level(%rbp)
    movq    $APP_DEFAULT_HTTP_ADDRESS, AppOptions_http_address(%rbp)
    movq    $APP_DEFAULT_HTTP_CONNECTIONS, AppOptions_http_max_connections(%rbp)
    movq    $APP_DEFAULT_METRICS, AppOptions_metrics(%rbp)
    movq    $APP_DEFAULT_METRICS_ADDRESS, AppOptions_metrics_address(%rbp)
    movq    $APP_DEFAULT_METRICS_PORT, AppOptions_metrics_port(%rbp)
    mov     (ArgList_args + 8)(%rbx), %r13
    mov     ArgList_args(%rbx), %r15
    add     %rbx, %r15
    xor     %r14d, %r14d
1:  cmp     %r13, %r14                      # the next option: --name value or --name=value
    jae     50f
    mov     %r14, (L + 16)(%rsp)
    mov     %r14, S10(%rsp)
    mov     %r14, %rax
    shl     $4, %rax
    mov     (%r15,%rax), %r10
    mov     8(%r15,%rax), %r11
    cmp     $3, %r11
    jb      91f
    cmpb    $0x2d, (%rbx,%r10)
    jne     91f
    cmpb    $0x2d, 1(%rbx,%r10)
    jne     91f
    add     $2, %r10
    sub     $2, %r11
    mov     %r10, L(%rsp)
    xor     %ecx, %ecx
2:  cmp     %r11, %rcx                      # the name: up to = or the end
    jae     3f
    lea     (%rbx,%r10), %rax
    cmpb    $0x3d, (%rax,%rcx)              # =
    je      3f
    inc     %rcx
    jmp     2b
3:  mov     %rcx, (L + 8)(%rsp)
    mov     %rcx, S8(%rsp)                  # S8: where = is, S9: the length of the name and value
    mov     %r11, S9(%rsp)
    lea     app_options(%rip), %rax
    mov     %rax, S7(%rsp)
6:  mov     S7(%rsp), %rdx
    lea     app_options_end(%rip), %rax
    cmp     %rax, %rdx
    jae     91f                             # not an option
    mov     L(%rsp), %rdi
    add     %rbx, %rdi
    mov     (L + 8)(%rsp), %rsi
    mov     (%rdx), %rcx
    add     $24, %rdx
    call    lantern_config_name_is
    test    %rax, %rax
    jnz     4f
    addq    $APP_OPTION_BYTES, S7(%rsp)
    jmp     6b
4:  mov     S7(%rsp), %rax
    cmpq    $APP_OPTION_FLAG, 16(%rax)
    jne     5f
    mov     S8(%rsp), %rax                  # a flag: no value, 1
    cmp     S9(%rsp), %rax
    jne     90f
    inc     %r14
    mov     $1, %edx
    jmp     23f
5:  mov     S8(%rsp), %rax
    cmp     S9(%rsp), %rax
    jne     51f
    lea     1(%r14), %rax                   # --name value: the value is the next argument
    mov     %rax, S10(%rsp)
    cmp     %r13, %rax
    jae     91f
    shl     $4, %rax
    mov     (%r15,%rax), %rcx
    mov     %rcx, S8(%rsp)
    mov     8(%r15,%rax), %rcx
    mov     %rcx, S9(%rsp)
    add     $2, %r14
    jmp     7f
51: mov     S9(%rsp), %rax                  # --name=value
    sub     S8(%rsp), %rax
    dec     %rax
    mov     %rax, S9(%rsp)
    mov     L(%rsp), %rax
    add     S8(%rsp), %rax
    inc     %rax
    mov     %rax, S8(%rsp)
    inc     %r14
7:  mov     S7(%rsp), %rax
    mov     16(%rax), %rax
    cmp     $APP_OPTION_CATEGORIES, %rax
    je      27f
    cmpq    $0, S9(%rsp)                    # an empty value
    je      90f
    cmp     $APP_OPTION_ENDPOINT, %rax
    ja      20f
    jne     8f
    cmpq    $7, S9(%rsp)                    # the endpoint: without http://
    jb      8f
    mov     S8(%rsp), %rdi
    add     %rbx, %rdi
    mov     $7, %esi
    lea     app_http(%rip), %rdx
    mov     $7, %ecx
    call    lantern_config_name_is
    test    %rax, %rax
    jz      8f
    addq    $7, S8(%rsp)
    subq    $7, S9(%rsp)
    jz      90f
8:  mov     S7(%rsp), %rax                  # a text: its Arg
    mov     8(%rax), %rax
    mov     S8(%rsp), %rcx
    mov     %rcx, (%rbp,%rax)
    mov     S9(%rsp), %rcx
    mov     %rcx, 8(%rbp,%rax)
    jmp     1b
20: cmp     $APP_OPTION_LEVEL, %rax
    je      24f
    mov     S8(%rsp), %rdi                  # a number, or an address
    add     %rbx, %rdi
    mov     S9(%rsp), %rsi
    add     %rdi, %rsi
    cmp     $APP_OPTION_ADDRESS, %rax
    je      21f
    sub     %rdi, %rsi
    mov     %rsi, L(%rsp)
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_app_decimal
    test    %rax, %rax
    jnz     90f
    mov     (L + 8)(%rsp), %rdx
    test    %rdx, %rdx
    jz      90f
    mov     S7(%rsp), %rax
    mov     $65535, %ecx
    cmpq    $APP_OPTION_PORT, 16(%rax)
    je      22f
    mov     $APP_MAX_TARGET_PEERS, %ecx
    cmpq    $APP_OPTION_CONNECTIONS, 16(%rax)
    jne     22f
    mov     $APP_MAX_HTTP_CONNECTIONS, %ecx
22: cmp     %rcx, %rdx
    ja      90f
    jmp     23f
21: sub     %rdi, %rsi
    cmp     $15, %rsi
    ja      90f
    lea     L(%rsp), %r8
    xor     %ecx, %ecx
81: cmp     %rsi, %rcx
    jae     82f
    movzbl  (%rdi,%rcx), %eax
    mov     %al, (%r8,%rcx)
    add     $1, %rcx
    jmp     81b
82: mov     %r8, %rdi
    mov     %rsi, (L + 24)(%rsp)
    lea     (L + 24)(%rsp), %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_app_ipv4
    test    %rax, %rax
    jnz     90f
    mov     (L + 16)(%rsp), %rdx
23: mov     S7(%rsp), %rax
    mov     8(%rax), %rax
    mov     %rdx, (%rbp,%rax)
    jmp     1b
24: movq    $0, (L + 24)(%rsp)              # a log level: one of the names of app_levels
25: mov     (L + 24)(%rsp), %rcx
    cmp     $4, %rcx
    jae     90f
    mov     S8(%rsp), %rdi
    add     %rbx, %rdi
    mov     S9(%rsp), %rsi
    ADDRESS %rdx, app_levels
    lea     (%rdx,%rcx,8), %rdx
    ADDRESS %rax, app_level_lengths
    movzbl  (%rax,%rcx), %ecx
    call    lantern_config_name_is
    test    %rax, %rax
    jnz     26f
    incq    (L + 24)(%rsp)
    jmp     25b
26: mov     (L + 24)(%rsp), %rdx
    jmp     23b
27: mov     S8(%rsp), %rdi
    add     %rbx, %rdi
    mov     S9(%rsp), %rsi
    add     %rdi, %rsi
    mov     %rsi, (L + 40)(%rsp)
    movq    $0, (L + 48)(%rsp)
    cmp     %rsi, %rdi
    je      289f
281: movq    $0, (L + 72)(%rsp)
    movq    $0, (L + 80)(%rsp)
    movq    $0, (L + 88)(%rsp)
    xor     %ecx, %ecx
282: cmp     %rsi, %rdi
    jae     283f
    movzbl  (%rdi), %eax
    cmp     $44, %al
    je      283f
    cmp     $24, %rcx
    jae     90f
    mov     %al, (L + 72)(%rsp,%rcx)
    inc     %rcx
    inc     %rdi
    jmp     282b
283: test    %rcx, %rcx
    jz      90f
    mov     %rdi, (L + 32)(%rsp)
    mov     %rcx, (L + 64)(%rsp)
    ADDRESS %rsi, app_categories_table
284: ADDRESS %rax, app_categories_end
    cmp     %rax, %rsi
    jae     90f
    mov     %rsi, (L + 56)(%rsp)
    lea     (L + 64)(%rsp), %rdi
    lea     (L + 96)(%rsp), %rdx
    call    lantern_app_categories
    test    %rax, %rax
    jnz     90f
    mov     (L + 96)(%rsp), %rax
    test    %rax, %rax
    jnz     285f
    mov     (L + 56)(%rsp), %rsi
    add     $APP_CATEGORY_BYTES, %rsi
    jmp     284b
285: or      %rax, (L + 48)(%rsp)
    mov     (L + 32)(%rsp), %rdi
    mov     (L + 40)(%rsp), %rsi
    cmp     %rsi, %rdi
    jae     289f
    inc     %rdi
    jmp     281b
289: mov     (L + 48)(%rsp), %rdx
    jmp     23b
50: mov     %r13, S10(%rsp)                 # --network-dir is required
    cmpq    $0, (AppOptions_network_dir + 8)(%rbp)
    je      90f
    cmpq    $0, (AppOptions_checkpoint_state + 8)(%rbp) # --checkpoint-state and --checkpoint-block go together
    sete    %al
    cmpq    $0, (AppOptions_checkpoint_block + 8)(%rbp)
    sete    %cl
    cmp     %al, %cl
    jne     90f
    cmpq    $0, AppOptions_archive(%rbp)    # --archive needs --data-dir
    je      51f
    cmpq    $0, (AppOptions_data_dir + 8)(%rbp)
    je      90f
51: movq    $0, (%r12)
    xor     %eax, %eax
    LEAVE 112
91: mov     (L + 16)(%rsp), %rax            # a fault of the option's argument
    mov     %rax, S10(%rsp)
90: mov     S10(%rsp), %rax                 # a fault of the value's argument
    mov     %rax, (%r12)
    mov     $LANTERN_INVALID_OPTION, %eax
    LEAVE 112
END_FUNCTION lantern_app_options
