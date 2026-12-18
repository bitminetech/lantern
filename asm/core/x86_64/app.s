/*
 * The binary's startup and loop, x86-64: its own object, which only the binary links (entry.s calls
 * lantern_app_main). Requirements: docs/reference/app.md. The same steps as asm/core/arm64/app.s:
 * rbx holds the App (x19 there); rbp, r12, r13, r14 and r15 hold x20 to x24; the slots S7 and S8
 * hold x25 and x26; rdi, rsi, rdx, rcx, r8 and r9 hold the arguments x0 to x5.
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
.include "libp2p.inc"
.include "discv5.inc"
.include "macros.s"
.include "memory.s"

/* The App, at rbx; the constants and the RODATA. */
.include "app.inc"

.macro AM_INC field
    incq    (APP_METRICS + AppMetrics_\field)(%rbx)
.endm


/* reg = the scratch buffer, its size written back into its first 8 bytes: a callee may leave it
 * invalid (ARCHITECTURE.md section 6). Uses r11. */
.macro SCRATCH reg
    mov     APP_SCRATCH(%rbx), \reg
    mov     (APP_SCRATCH + 8)(%rbx), %r11
    mov     %r11, (\reg)
.endm

/* Spill the bound set and value into two available caller words and pass
 * the selected Histogram directly, without an implicit App argument. */
.macro APP_OBSERVE pos
    mov     %rsi, (L + \pos)(%rsp)
    mov     %rdx, (L + \pos + 8)(%rsp)
    lea     APP_METRICS(%rbx,%rdi), %rdi
    lea     (L + \pos)(%rsp), %rsi
    lea     (L + \pos + 8)(%rsp), %rdx
    call    lantern_app_met_obs
.endm

/* Read slot and the portable fork schedule prefix, write the active fork, return status 0. */
LOCAL_FUNCTION lantern_app_fork
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    shr     $APP_FORK_EPOCH_SHIFT, %rax     # slot's epoch
    mov     $CONFIG_GLOAS_FORK_EPOCH, %ecx
1:  test    %rcx, %rcx
    jz      2f
    cmp     (%rsi,%rcx), %rax
    jae     2f
    sub     $16, %rcx
    jmp     1b
2:  shr     $4, %rcx
    mov     %rcx, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_fork

/* Compute the current slot from rdi and write it to rsi. Return status 0. */
LOCAL_FUNCTION lantern_app_store_slot
    UNWIND_END_PROLOGUE
    xor     %edx, %edx
    mov     StoreTimeView_time_ms(%rdi), %rax
    sub     StoreTimeView_genesis_time_ms(%rdi), %rax
    jb      3f
    mov     StoreTimeView_slot_duration_ms(%rdi), %r8
    test    %r8, %r8
    jz      3f
    xor     %edi, %edi
    mov     $64, %ecx
    # Restore the remainder whenever the new prefix is smaller than the divisor.
1:  mov     %rax, %r9
    shr     $63, %r9
    add     %rax, %rax
    add     %rdi, %rdi
    add     %r9, %rdi
    add     %rdx, %rdx
    cmp     %r8, %rdi
    jb      2f
    sub     %r8, %rdi
    add     $1, %rdx
2:  sub     $1, %rcx
    jne     1b
3:  mov     %rdx, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_store_slot

/* Compare the public byte strings using the pair of lengths. Write the flag and return OK. */
LOCAL_FUNCTION lantern_app_name_is
    UNWIND_END_PROLOGUE
    mov     8(%rsi), %rax
    mov     (%rsi), %rsi
    cmp     %rax, %rsi
    jne     2f
1:  test    %rsi, %rsi
    jz      3f
    movzbl  (%rdi), %eax
    movzbl  (%rdx), %r8d
    cmp     %r8, %rax
    jne     2f
    add     $1, %rdi
    add     $1, %rdx
    sub     $1, %rsi
    jmp     1b
2:  mov     $0, %eax
    jmp     4f
3:  mov     $1, %eax
4:  mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_name_is

/* rax = memory of rdi bytes from lantern_shell_map, zeroed, or 0. Locals: the size, the address. */
LOCAL_FUNCTION lantern_app_map
    FRAME 16
    mov     %rdi, (%rsp)
    mov     %rsp, %rdi
    lea     8(%rsp), %rsi
    CALL_GLOBAL lantern_shell_map
    mov     8(%rsp), %rax
    UNFRAME 16
END_FUNCTION lantern_app_map

/*
 * A StateCache, a CommitteeCache and a PubkeyCache for rdi / 121 + 65536 validators (rdi the anchor file's
 * bytes), at CONFIG_STATE_CACHE and CONFIG_COMMITTEE_CACHE of the app's config; none with no
 * memory. rbx the app.
 * Locals: rsp+0 validators, rsp+8 its bytes.
 */
LOCAL_FUNCTION lantern_app_state_cache
    FRAME 16
    mov     %rdi, %rax
    xor     %edx, %edx
    mov     $121, %ecx
    div     %rcx
    add     $65536, %rax
    mov     %rax, (%rsp)
    mov     %rsp, %rdi
    lea     8(%rsp), %rsi
    mov     APP_FORK(%rbx), %r10
    FORK_CALL state_cache_size
    mov     8(%rsp), %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      1f
    mov     8(%rsp), %rcx
    mov     %rcx, (%rax)
    mov     %rax, (APP_CONFIG + CONFIG_STATE_CACHE)(%rbx)
    mov     %rax, %rsi
    mov     %rsp, %rdi
    mov     APP_FORK(%rbx), %r10
    FORK_CALL state_cache_init
1:  mov     %rsp, %rdi                      # the CommitteeCache, for as many validators
    lea     8(%rsp), %rsi
    mov     APP_FORK(%rbx), %r10
    FORK_CALL committee_cache_size
    test    %rax, %rax
    jnz     2f
    mov     8(%rsp), %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      2f
    mov     8(%rsp), %rcx
    mov     %rcx, (%rax)
    mov     %rax, 8(%rsp)                   # keep the mapping private through initialization
    mov     %rax, %rsi
    mov     %rsp, %rdi
    mov     APP_FORK(%rbx), %r10
    FORK_CALL committee_cache_init
    test    %rax, %rax
    jnz     2f
    mov     8(%rsp), %rax
    mov     %rax, (APP_CONFIG + CONFIG_COMMITTEE_CACHE)(%rbx)
2:  mov     %rsp, %rdi                      # the PubkeyCache, for as many validators
    lea     8(%rsp), %rsi
    mov     APP_FORK(%rbx), %r10
    FORK_CALL pubkey_cache_size
    test    %rax, %rax
    jnz     3f
    mov     8(%rsp), %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      3f
    mov     8(%rsp), %rcx
    mov     %rcx, (%rax)
    mov     %rax, 8(%rsp)                  # the pending cache pointer after writing its exact extent
    mov     %rax, %rsi
    mov     %rsp, %rdi
    mov     APP_FORK(%rbx), %r10
    # Exact sizing and the fresh allocation ensure success.
    FORK_CALL pubkey_cache_init
    mov     8(%rsp), %rax
    mov     %rax, (APP_CONFIG + CONFIG_PUBKEY_CACHE)(%rbx)
3:  xor     %eax, %eax
    UNFRAME 16
END_FUNCTION lantern_app_state_cache

/*
 * The pool of --threads (app.md): its threads started, the StateCache hashes on it, and the anchor
 * state's keys are checked into the PubkeyCache with jobs of lantern_app_key_job. Locals: (%rsp) a
 * FileOp, 16(%rsp) a ShellJob.
 */
LOCAL_FUNCTION lantern_app_pool
    FRAME 48
    lea     APP_THREADS(%rbx), %rdi
    lea     (APP_OPTIONS + AppOptions_threads)(%rbx), %rsi
    mov     %rsp, %rdx
    CALL_GLOBAL lantern_shell_pool_start
    mov     (APP_CONFIG + CONFIG_STATE_CACHE)(%rbx), %rax
    test    %rax, %rax
    jz      1f
    lea     APP_THREADS(%rbx), %rcx
    mov     %rcx, StateCache_pool(%rax)
1:  mov     (APP_CONFIG + CONFIG_PUBKEY_CACHE)(%rbx), %r8   # the anchor state's keys checked on the pool
    test    %r8, %r8
    jz      2f
    mov     APP_STATE(%rbx), %rax
    test    %rax, %rax
    jz      2f
    mov     NODE_STATE_VALIDATORS(%rax), %rcx
    add     %rax, %rcx
    mov     (NODE_STATE_VALIDATORS + 8)(%rax), %rdx
    lea     APP_KEYS(%rbx), %rsi
    mov     %rcx, (%rsi)
    mov     %rdx, 8(%rsi)
    mov     %r8, 16(%rsi)
    lea     lantern_app_key_job(%rip), %rax
    mov     %rax, 16(%rsp)
    mov     %rsi, 24(%rsp)
    add     $(APP_KEY_JOB - 1), %rdx
    shr     $APP_KEY_JOB_SHIFT, %rdx
    mov     %rdx, 32(%rsp)
    lea     APP_THREADS(%rbx), %rdi
    lea     16(%rsp), %rsi
    CALL_GLOBAL lantern_shell_pool_run
2:  UNFRAME 48
END_FUNCTION lantern_app_pool

/* A job of lantern_app_pool: crypto_bls_key_cache_fill of keys rsi * APP_KEY_JOB from the APP_KEYS record rdi. */
LOCAL_FUNCTION lantern_app_key_job
    FRAME 0
    mov     %rsi, %rax
    shl     $APP_KEY_JOB_SHIFT, %rax
    mov     8(%rdi), %rdx                   # count left, at most APP_KEY_JOB
    sub     %rax, %rdx
    mov     $APP_KEY_JOB, %ecx
    cmp     %rcx, %rdx
    cmova   %rcx, %rdx
    mov     16(%rdi), %rcx
    mov     (%rdi), %rdi
    mov     %rax, %rsi
    CALL_GLOBAL crypto_bls_key_cache_fill
    UNFRAME 0
END_FUNCTION lantern_app_key_job

/* The pair at rbx + rdi goes back to lantern_shell_unmap and becomes 0, 0. */
LOCAL_FUNCTION lantern_app_unmap
    FRAME 16
    lea     (%rbx,%rdi), %rax
    mov     %rax, (%rsp)
    cmpq    $0, (%rax)
    je      1f
    mov     %rax, %rdi
    lea     8(%rax), %rsi
    CALL_GLOBAL lantern_shell_unmap
    mov     (%rsp), %rax
    movq    $0, (%rax)
    movq    $0, 8(%rax)
1:  UNFRAME 16
END_FUNCTION lantern_app_unmap

/* The pair at rbx + rdi becomes new memory of rsi bytes, its first u64 the size: rax = the memory, or 0. */
LOCAL_FUNCTION lantern_app_alloc
    ENTER 0
    lea     (%rbx,%rdi), %rbp
    mov     %rsi, %r12
    mov     %rsi, %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      1f
    mov     %r12, (%rax)
    mov     %rax, (%rbp)
    mov     %r12, 8(%rbp)
1:  LEAVE 0
END_FUNCTION lantern_app_alloc

/* Reserve timestamp and level space via the line length pointer. Return LANTERN_OK. */
LOCAL_FUNCTION lantern_app_line_start
    UNWIND_END_PROLOGUE
    mov     $APP_LOG_PREFIX, %eax
    mov     %rax, (%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_line_start

/* Write exactly count decimal digits from right to left. */
LOCAL_FUNCTION lantern_app_digits
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     (%rsi), %r9
    mov     %rdx, %r8
    mov     $10, %ecx
1:  xor     %edx, %edx
    div     %rcx
    add     $48, %rdx
    mov     %dl, -1(%r8,%r9)
    sub     $1, %r9
    jnz     1b
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_digits

/* UTC time of the Unix milliseconds as YYYY-MM-DD HH:MM:SS.mmm.
 * Locals hold out, time of day, year, month, day, digit count, value
 * and an aligned digit buffer. Copy each field to its byte offset. */
LOCAL_FUNCTION lantern_app_time_text
    FRAME 64
    mov     %rsi, (%rsp)
    mov     (%rdi), %rax
    xor     %edx, %edx
    mov     $86400000, %ecx
    div     %rcx                            # days, and the milliseconds of the day
    mov     %rdx, 8(%rsp)
    add     $719468, %rax                   # z
    xor     %edx, %edx
    mov     $146097, %ecx
    div     %rcx
    mov     %rax, %r8                       # era
    mov     %rdx, %r9                       # day of the era
    mov     %r9, %rax
    xor     %edx, %edx
    mov     $1460, %ecx
    div     %rcx
    mov     %r9, %r10
    sub     %rax, %r10
    mov     %r9, %rax
    xor     %edx, %edx
    mov     $36524, %ecx
    div     %rcx
    add     %rax, %r10
    mov     %r9, %rax
    xor     %edx, %edx
    mov     $146096, %ecx
    div     %rcx
    sub     %rax, %r10
    mov     %r10, %rax
    xor     %edx, %edx
    mov     $365, %ecx
    div     %rcx
    mov     %rax, %r10                      # year of the era
    imul    $400, %r8, %r11
    add     %r10, %r11                      # the year, from March
    imul    $365, %r10, %rsi
    mov     %r10, %rcx
    shr     $2, %rcx
    add     %rcx, %rsi
    mov     %r10, %rax
    xor     %edx, %edx
    mov     $100, %ecx
    div     %rcx
    sub     %rax, %rsi
    mov     %r9, %rdi
    sub     %rsi, %rdi                      # day of the year, from March 1
    imul    $5, %rdi, %rax
    add     $2, %rax
    xor     %edx, %edx
    mov     $153, %ecx
    div     %rcx
    mov     %rax, %r8                       # month, from March
    imul    $153, %r8, %rax
    add     $2, %rax
    xor     %edx, %edx
    mov     $5, %ecx
    div     %rcx
    sub     %rax, %rdi
    inc     %rdi                            # day
    mov     %rdi, 32(%rsp)
    lea     3(%r8), %rax
    lea     -9(%r8), %rcx
    cmp     $10, %r8
    cmovae  %rcx, %rax                      # month
    mov     %rax, 24(%rsp)
    lea     1(%r11), %rcx
    cmp     $2, %rax
    cmovbe  %rcx, %r11                      # the year: January and February are of the next
    mov     %r11, 16(%rsp)
    mov     (%rsp), %rsi                    # the separators
    movb    $0x2d, 4(%rsi)
    movb    $0x2d, 7(%rsi)
    movb    $0x20, 10(%rsi)
    movb    $0x3a, 13(%rsi)
    movb    $0x3a, 16(%rsi)
    movb    $0x2e, 19(%rsi)
    /* year */
    movq    $4, 40(%rsp)
    lea     16(%rsp), %rdi
    lea     40(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    lantern_app_digits
    mov     (%rsp), %rsi
    mov     56(%rsp), %al
    mov     %al, 0(%rsi)
    mov     57(%rsp), %al
    mov     %al, 1(%rsi)
    mov     58(%rsp), %al
    mov     %al, 2(%rsi)
    mov     59(%rsp), %al
    mov     %al, 3(%rsi)
    /* month */
    movq    $2, 40(%rsp)
    lea     24(%rsp), %rdi
    lea     40(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    lantern_app_digits
    mov     (%rsp), %rsi
    mov     56(%rsp), %al
    mov     %al, 5(%rsi)
    mov     57(%rsp), %al
    mov     %al, 6(%rsi)
    /* day */
    movq    $2, 40(%rsp)
    lea     32(%rsp), %rdi
    lea     40(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    lantern_app_digits
    mov     (%rsp), %rsi
    mov     56(%rsp), %al
    mov     %al, 8(%rsi)
    mov     57(%rsp), %al
    mov     %al, 9(%rsi)
    /* hours */
    mov     8(%rsp), %rax
    xor     %edx, %edx
    mov     $3600000, %ecx
    div     %rcx
    mov     %rdx, 8(%rsp)
    mov     %rax, 48(%rsp)
    movq    $2, 40(%rsp)
    lea     48(%rsp), %rdi
    lea     40(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    lantern_app_digits
    mov     (%rsp), %rsi
    mov     56(%rsp), %al
    mov     %al, 11(%rsi)
    mov     57(%rsp), %al
    mov     %al, 12(%rsi)
    /* minutes */
    mov     8(%rsp), %rax
    xor     %edx, %edx
    mov     $60000, %ecx
    div     %rcx
    mov     %rdx, 8(%rsp)
    mov     %rax, 48(%rsp)
    movq    $2, 40(%rsp)
    lea     48(%rsp), %rdi
    lea     40(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    lantern_app_digits
    mov     (%rsp), %rsi
    mov     56(%rsp), %al
    mov     %al, 14(%rsi)
    mov     57(%rsp), %al
    mov     %al, 15(%rsi)
    /* seconds */
    mov     8(%rsp), %rax
    xor     %edx, %edx
    mov     $1000, %ecx
    div     %rcx
    mov     %rdx, 8(%rsp)
    mov     %rax, 48(%rsp)
    movq    $2, 40(%rsp)
    lea     48(%rsp), %rdi
    lea     40(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    lantern_app_digits
    mov     (%rsp), %rsi
    mov     56(%rsp), %al
    mov     %al, 17(%rsi)
    mov     57(%rsp), %al
    mov     %al, 18(%rsi)
    /* milliseconds */
    movq    $3, 40(%rsp)
    lea     8(%rsp), %rdi
    lea     40(%rsp), %rsi
    lea     56(%rsp), %rdx
    call    lantern_app_digits
    mov     (%rsp), %rsi
    mov     56(%rsp), %al
    mov     %al, 20(%rsi)
    mov     57(%rsp), %al
    mov     %al, 21(%rsi)
    mov     58(%rsp), %al
    mov     %al, 22(%rsi)
    xor     %eax, %eax
    UNFRAME 64
END_FUNCTION lantern_app_time_text

/* Join a directory span, a slash and a name span. Check each length
 * against the remaining room before adding the next one. */
.macro APP_JOIN_PATH
    mov     8(%rsi), %rax
    mov     $APP_PATH_MAX, %r9d
    cmp     %rax, %r9
    jbe     8f
    sub     %rax, %r9
    mov     8(%rcx), %r10
    cmp     %r10, %r9
    jbe     8f
    add     $(1), %r10
    add     %r10, %rax
    mov     %rax, (%r8)
    mov     (%rsi), %rsi
    add     %rsi, %rdi
    mov     (%rcx), %rcx
    add     %rcx, %rdx
1:  cmp     %r10, %rax
    je      2f
    movzbl  (%rdi), %ecx
    add     $(1), %rdi
    jmp     3f
2:  mov     $(47), %ecx
    mov     %rdx, %rdi
3:  mov     %cl, 8(%r8)
    add     $(1), %r8
    sub     $(1), %rax
    jnz     1b
    xor     %eax, %eax
    ret
8:  mov     $(APP_PATH_MAX + 1), %eax
    mov     %rax, (%r8)
    xor     %eax, %eax
    ret
.endm

.macro APP_MAKE_PATH
    lea     APP_PATH(%rbx), %rdx
    movq    $(24 + APP_PATH_MAX), (%rdx)
    movq    $(24), 8(%rdx)
    lea     16(%rdx), %r8
    lea     (APP_TMP + 48)(%rbx), %rcx
    mov     %rdi, %rax
    and     $(7), %eax
    mov     %rax, (%rcx)
    mov     %rsi, 8(%rcx)
    mov     %rdi, %rdx
    and     $-8, %rdx
    lea     (APP_OPTIONS + AppOptions_network_dir)(%rbx), %rsi
    mov     APP_ARGS(%rbx), %rdi
    call    lantern_app_path
.endm

.macro APP_MAKE_DB_FILE
    movq    $(24 + APP_PATH_MAX), (%rdx)
    movq    $(24), 8(%rdx)
    lea     16(%rdx), %r8
    lea     (APP_TMP + 48)(%rbx), %rcx
    mov     %rdi, %rax
    and     $(7), %eax
    mov     %rax, (%rcx)
    mov     %rsi, 8(%rcx)
    mov     %rdi, %rdx
    and     $-8, %rdx
    lea     (APP_OPTIONS + AppOptions_data_dir)(%rbx), %rsi
    mov     APP_ARGS(%rbx), %rdi
    call    lantern_app_db_file
.endm

/* Pass the event span and payload capacity in APP_TMP[40:64].
 * The caller retains the size and offset words of the queue. */
.macro APP_DV_PUT
    mov     %rdi, %rax
    and     $(7), %eax
    and     $-8, %rdi
    mov     APP_DV_EVENTS(%rbx), %rdx
    mov     (%rdx), %rcx
    sub     $(24), %rcx
    add     $(16), %rdx
    mov     %rax, (APP_TMP + 40)(%rbx)
    mov     %rsi, (APP_TMP + 48)(%rbx)
    mov     %rcx, (APP_TMP + 56)(%rbx)
    lea     (APP_TMP + 40)(%rbx), %rsi
    call    lantern_app_dv_put
.endm

/* Borrow APP_TMP[48:64] for the byte offset and length. Pass the aligned
 * source base, this slice descriptor and the line from its length word. */
.macro APP_LINE_TEXT
    mov     %rdi, %rax
    and     $(7), %eax
    and     $-8, %rdi
    lea     (APP_LINE + 16)(%rbx), %rdx
    mov     %rax, -32(%rdx)
    mov     %rsi, -24(%rdx)
    lea     -32(%rdx), %rsi
    call    lantern_app_line_text
.endm

/* Append the prefix fitting in the 512-byte payload. */
LOCAL_FUNCTION lantern_app_line_text
    UNWIND_END_PROLOGUE
    mov     8(%rsi), %rax
    mov     (%rdx), %r8
    mov     $APP_LINE_MAX, %ecx
    sub     %r8, %rcx
    cmp     %rcx, %rax
    cmova   %rcx, %rax
    test    %rax, %rax
    jz      9f
    mov     (%rsi), %rcx
    add     %rcx, %rdi
    mov     %rax, %rcx
    add     %r8, %rcx
    mov     %rcx, (%rdx)
    add     %r8, %rdx
1:  movzbl  (%rdi), %ecx
    mov     %cl, 8(%rdx)
    add     $1, %rdi
    add     $1, %rdx
    sub     $1, %rax
    jnz     1b
9:  xor     %eax, %eax
    ret
END_FUNCTION lantern_app_line_text

/* Count the decimal digits, then write backwards. Skip low digits
 * that lie beyond the remaining line capacity. */
LOCAL_FUNCTION lantern_app_line_u64
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     (%rsi), %r8
    mov     $10, %ecx
    mov     $0, %r9d
1:  add     $1, %r9
    xor     %edx, %edx
    div     %rcx
    test    %rax, %rax
    jnz     1b
    mov     (%rdi), %rax
    mov     $512, %edi
    sub     %r8, %rdi
    cmp     %r9, %rdi
    cmova   %r9, %rdi
    mov     %r8, %rdx
    add     %rdi, %rdx
    mov     %rdx, (%rsi)
    add     %rsi, %r8
2:  xor     %edx, %edx
    div     %rcx
    cmp     %r9, %rdi
    jb      3f
    add     $48, %rdx
    mov     %dl, 7(%r8,%r9)
3:  sub     $1, %r9
    jnz     2b
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_line_u64

/* Append up to slice.digits hexadecimal characters. The shift alternates
 * between four and zero, advancing the input after each low nibble. */
LOCAL_FUNCTION lantern_app_line_hex
    UNWIND_END_PROLOGUE
    mov     8(%rsi), %rax
    mov     (%rdx), %r8
    mov     $APP_LINE_MAX, %ecx
    sub     %r8, %rcx
    cmp     %rcx, %rax
    cmova   %rcx, %rax
    test    %rax, %rax
    jz      9f
    mov     (%rsi), %rcx
    add     %rcx, %rdi
    mov     %rax, %rcx
    add     %r8, %rcx
    mov     %rcx, (%rdx)
    add     %r8, %rdx
    mov     $4, %ecx
1:  movzbl  (%rdi), %r8d
    shr     %cl, %r8
    and     $15, %r8
    lea     39(%r8), %rsi
    cmp     $10, %r8
    cmovae  %rsi, %r8
    add     $48, %r8
    mov     %r8b, 8(%rdx)
    xor     $4, %rcx
    mov     %rcx, %r8
    shr     $2, %r8
    add     %r8, %rdi
    add     $1, %rdx
    sub     $1, %rax
    jnz     1b
9:  xor     %eax, %eax
    ret
END_FUNCTION lantern_app_line_hex

/*
 * The log line of kind rdi (APP_LOG_INFO, ERROR, WARN or DEBUG), when its level is at most the
 * log level: its time and level before it, an LF after it, to the standard error for ERROR and
 * WARN, else the standard output. Locals: rsp+0 the level, +8 the time, +16 an LF.
 */
LOCAL_FUNCTION lantern_app_line_end
    FRAME 32
    ADDRESS %rax, app_log_rank
    movzbl  (%rax,%rdi), %eax
    cmp     (APP_OPTIONS + AppOptions_log_level)(%rbx), %rax
    ja      9f
    mov     $2, %ecx
    mov     $1, %edx
    cmp     $1, %rax
    cmova   %rdx, %rcx
    mov     %rcx, APP_STREAM(%rbx)
    mov     %rax, (%rsp)
    lea     8(%rsp), %rdi
    CALL_GLOBAL lantern_shell_time_ms
    lea     8(%rsp), %rdi
    lea     (APP_LINE + 24)(%rbx), %rsi
    call    lantern_app_time_text
    lea     (APP_LINE + 24)(%rbx), %rdi
    movb    $0x20, 23(%rdi)
    movb    $0x20, 29(%rdi)
    mov     (%rsp), %rax
    ADDRESS %rcx, app_log_names
    mov     (%rcx,%rax,8), %edx
    mov     %edx, 24(%rdi)
    movb    4(%rcx,%rax,8), %dl
    mov     %dl, 28(%rdi)
    movb    $10, 16(%rsp)
    lea     16(%rsp), %rdi
    mov     $1, %esi
    APP_LINE_TEXT
    mov     (%rsp), %rax                    # the metrics: the line, by its level (0 error to 3 debug)
    incq    (APP_METRICS + AppMetrics_log_lines)(%rbx,%rax,8)
    lea     APP_STREAM(%rbx), %rdi
    lea     APP_LINE(%rbx), %rsi
    CALL_GLOBAL lantern_shell_write
9:  UNFRAME 32
END_FUNCTION lantern_app_line_end

/*
 * The log lines of a work that ran (app.md, the log): DEBUG work <kind> result <n>; for a
 * block's import, INFO block <slot> imported, <a> attestations, or WARN block <slot> not imported:
 * result <n>. rdi its kind, rsi its data entry or 0. Locals: rsp+0 kind, +8 entry, +16 result,
 * +24 slot.
 */
LOCAL_FUNCTION lantern_app_log_work
    FRAME 32
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     APP_WORK_EVENT(%rbx), %rax
    mov     NodeEvent_result(%rax), %rax
    mov     %rax, 16(%rsp)
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    ADDRESS %rdi, app_m_log_work
    mov     $app_m_log_work_len, %esi
    APP_LINE_TEXT
    mov     (%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_log_result
    mov     $app_m_log_result_len, %esi
    APP_LINE_TEXT
    mov     16(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_DEBUG, %edi
    call    lantern_app_line_end
    cmpq    $NODE_WORK_IMPORT_BLOCK, (%rsp)
    jne     9f
    cmpq    $LANTERN_NEED_JUSTIFIED_STATE, 16(%rsp)
    je      9f
    mov     8(%rsp), %rax
    test    %rax, %rax
    jz      9f
    mov     8(%rax), %rax                   # the block's bytes: its slot at byte 100
    cmpq    $108, 16(%rax)
    jb      9f
    mov     8(%rax), %rcx
    mov     100(%rax,%rcx), %rcx
    mov     %rcx, 24(%rsp)
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    ADDRESS %rdi, app_m_log_block
    mov     $app_m_log_block_len, %esi
    APP_LINE_TEXT
    mov     24(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    cmpq    $0, 16(%rsp)
    jne     1f
    ADDRESS %rdi, app_m_log_imported
    mov     $app_m_log_imported_len, %esi
    APP_LINE_TEXT
    mov     APP_WORK_EVENT(%rbx), %rax
    mov     NodeEvent_index(%rax), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_log_attestations
    mov     $app_m_log_attestations_len, %esi
    APP_LINE_TEXT
    mov     $APP_LOG_INFO, %edi
    call    lantern_app_line_end
    jmp     9f
1:  ADDRESS %rdi, app_m_log_not
    mov     $app_m_log_not_len, %esi
    APP_LINE_TEXT
    mov     16(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_WARN, %edi
    call    lantern_app_line_end
9:  UNFRAME 32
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
    mov     16(%rdi), %rax
    mov     (%rsi), %r8
    mov     $APP_LINE_MAX, %ecx
    sub     %r8, %rcx
    cmp     %rcx, %rax
    cmova   %rcx, %rax
    test    %rax, %rax
    jz      9f
    mov     8(%rdi), %rcx
    add     %rcx, %rdi
    mov     %rax, %rcx
    add     %r8, %rcx
    mov     %rcx, (%rsi)
    add     %r8, %rsi
1:  movzbl  (%rdi), %ecx
    mov     %cl, 8(%rsi)
    add     $1, %rdi
    add     $1, %rsi
    sub     $1, %rax
    jnz     1b
9:  xor     %eax, %eax
    ret
END_FUNCTION lantern_app_line_path

/* The file at APP_PATH, read into APP_FILE: rax = 0, or 2 after a line on the standard error. */
LOCAL_FUNCTION lantern_app_read
    FRAME 0
    lea     APP_PATH(%rbx), %rdi
    lea     APP_FILE(%rbx), %rsi
    CALL_GLOBAL lantern_shell_read_file
    cmpq    $0, APP_FILE(%rbx)
    je      1f
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # cannot read <path>: error <n>
    ADDRESS %rdi, app_m_read
    mov     $app_m_read_len, %esi
    APP_LINE_TEXT
    lea     APP_PATH(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_path
    ADDRESS %rdi, app_m_error
    mov     $app_m_error_len, %esi
    APP_LINE_TEXT
    mov     APP_FILE(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    mov     $2, %eax
    UNFRAME 0
1:  xor     %eax, %eax
    UNFRAME 0
END_FUNCTION lantern_app_read

/* (args, arg, path) -> status. Store an excessive length for the shell on overflow. */
LOCAL_FUNCTION lantern_app_arg_path
    UNWIND_END_PROLOGUE
    mov     8(%rsi), %rax
    mov     $(APP_PATH_MAX + 1), %ecx
    xor     %r8d, %r8d
    cmp     %rax, %rcx
    cmova   %rax, %rcx
    cmova   %rax, %r8
    mov     %rcx, (%rdx)
    mov     %r8, %rax
    test    %rax, %rax
    jz      9f
    mov     (%rsi), %rcx
    add     %rcx, %rdi
1:  movzbl  (%rdi), %ecx
    mov     %cl, 8(%rdx)
    add     $1, %rdi
    add     $1, %rdx
    sub     $1, %rax
    jnz     1b
9:  xor     %eax, %eax
    ret
END_FUNCTION lantern_app_arg_path

/*
 * The anchor of --checkpoint-state and --checkpoint-block in APP_FILE, in the form of
 * anchor.ssz: one ByteList of two, the state's bytes, then the block's message from byte 100 of
 * its SignedBeaconBlock: rax = 0, or 2 after a line on the standard error. rbp the block file's
 * ByteList, r13 its bytes, r14 the state file's ByteList, r15 its bytes, S7 the buffer's size, S8
 * the buffer. Locals: L the block file's address and mapped size.
 */
LOCAL_FUNCTION lantern_app_checkpoint
    ENTER 16
    lea     (APP_OPTIONS + AppOptions_checkpoint_block)(%rbx), %rsi
    mov     APP_ARGS(%rbx), %rdi
    lea     (APP_PATH + 16)(%rbx), %rdx
    call    lantern_app_arg_path
    call    lantern_app_read
    test    %rax, %rax
    jnz     99f
    mov     (APP_FILE + 8)(%rbx), %rbp
    mov     (APP_FILE + 16)(%rbx), %r13
    cmp     $(100 + 84), %r13               # the offset and signature, then the message's fixed part
    jb      90f
    mov     %rbp, L(%rsp)
    mov     (APP_FILE + 24)(%rbx), %rax
    mov     %rax, (L + 8)(%rsp)
    movq    $0, (APP_FILE + 8)(%rbx)
    lea     (APP_OPTIONS + AppOptions_checkpoint_state)(%rbx), %rsi
    mov     APP_ARGS(%rbx), %rdi
    lea     (APP_PATH + 16)(%rbx), %rdx
    call    lantern_app_arg_path
    call    lantern_app_read
    test    %rax, %rax
    jnz     98f
    mov     (APP_FILE + 8)(%rbx), %r14
    mov     (APP_FILE + 16)(%rbx), %r15
    lea     7(%r15), %rax                   # three ByteList headers, the state to a multiple of 8, the message
    and     $-8, %rax
    lea     72(%rax,%r13), %rax
    sub     $100, %rax
    mov     %rax, S7(%rsp)
    mov     %rax, %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      97f
    mov     %rax, S8(%rsp)
    mov     S7(%rsp), %rcx                  # the ByteList of both
    mov     %rcx, (%rax)
    movq    $24, 8(%rax)
    sub     $24, %rcx
    mov     %rcx, 16(%rax)
    lea     24(%r15), %rcx                  # the state's
    mov     %rcx, 24(%rax)
    movq    $24, 32(%rax)
    mov     %r15, 40(%rax)
    lea     48(%rax), %rdi
    lea     24(%r14), %rsi
    mov     %r15, %rdx
    call    lantern_copy
    lea     7(%r15), %rax                   # the message's, at the first multiple of 8 after the state
    and     $-8, %rax
    add     $48, %rax
    add     S8(%rsp), %rax
    lea     -100(%r13), %rcx
    lea     24(%rcx), %rdx
    mov     %rdx, (%rax)
    movq    $24, 8(%rax)
    mov     %rcx, 16(%rax)
    lea     24(%rax), %rdi
    lea     (24 + 100)(%rbp), %rsi
    mov     %rcx, %rdx
    call    lantern_copy
    call    lantern_app_file_free                   # the files go; the buffer takes their place
    lea     L(%rsp), %rdi
    lea     (L + 8)(%rsp), %rsi
    CALL_GLOBAL lantern_shell_unmap
    movq    $0, APP_FILE(%rbx)
    mov     S8(%rsp), %rax
    mov     %rax, (APP_FILE + 8)(%rbx)
    mov     S7(%rsp), %rax
    mov     %rax, (APP_FILE + 24)(%rbx)
    sub     $24, %rax
    mov     %rax, (APP_FILE + 16)(%rbx)
    xor     %eax, %eax
    LEAVE 16
90: call    lantern_app_file_free                   # <path>: too short
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    lea     APP_PATH(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_path
    ADDRESS %rdi, app_m_short
    mov     $app_m_short_len, %esi
    APP_LINE_TEXT
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    jmp     99f
97: call    lantern_app_file_free                   # no memory
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    ADDRESS %rdi, app_m_memory
    mov     $app_m_memory_len, %esi
    APP_LINE_TEXT
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
98: lea     L(%rsp), %rdi                   # the block file goes
    lea     (L + 8)(%rsp), %rsi
    CALL_GLOBAL lantern_shell_unmap
99: mov     $2, %eax
    LEAVE 16
END_FUNCTION lantern_app_checkpoint

/* The memory of APP_FILE goes back. */
LOCAL_FUNCTION lantern_app_file_free
    FRAME 16
    cmpq    $0, (APP_FILE + 8)(%rbx)
    je      1f
    lea     (APP_FILE + 8)(%rbx), %rdi
    lea     (APP_FILE + 24)(%rbx), %rsi
    CALL_GLOBAL lantern_shell_unmap
    movq    $0, (APP_FILE + 8)(%rbx)
1:  UNFRAME 16
END_FUNCTION lantern_app_file_free

/* A line "<rsi bytes at rdi>: status <rdx>" on the standard error, then rax = 2. Locals: rdi, rsi, rdx. */
LOCAL_FUNCTION lantern_app_fail_status
    FRAME 32
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    mov     (%rsp), %rdi
    mov     8(%rsp), %rsi
    APP_LINE_TEXT
    ADDRESS %rdi, app_m_status
    mov     $app_m_status_len, %esi
    APP_LINE_TEXT
    mov     16(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    mov     $2, %eax
    UNFRAME 32
END_FUNCTION lantern_app_fail_status

/* rax = 2 after a line "lantern: no memory" on the standard error. */
LOCAL_FUNCTION lantern_app_no_memory
    FRAME 0
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    ADDRESS %rdi, app_m_memory
    mov     $app_m_memory_len, %esi
    APP_LINE_TEXT
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    mov     $2, %eax
    UNFRAME 0
END_FUNCTION lantern_app_no_memory

/*
 * The start of docs/reference/app.md: the config, the anchor of genesis.ssz, the store, the
 * node and the Seen: rax = 0, or 2 after a line on the standard error. rbp a ByteList, r12 the
 * file's size, r13 a size, r14 a size, r15 the tries. Locals: L a line number or a size.
 */
LOCAL_FUNCTION lantern_app_start
    ENTER 32
    ADDRESS %rdi, app_builtin_config        # the config: the pinned config of the preset, then the network's
    lea     APP_CONFIG(%rbx), %rsi
    lea     L(%rsp), %rdx
    CALL_GLOBAL lantern_config_parse
    ADDRESS %rdi, app_config_name
    mov     $app_config_name_len, %esi
    APP_MAKE_PATH
    call    lantern_app_read
    test    %rax, %rax
    jnz     99f
    mov     (APP_FILE + 8)(%rbx), %rdi
    lea     APP_CONFIG(%rbx), %rsi
    lea     L(%rsp), %rdx
    CALL_GLOBAL lantern_config_parse
    mov     %rax, %rbp
    call    lantern_app_file_free
    test    %rbp, %rbp
    jz      1f
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # <path>: faulty line <n>
    lea     APP_PATH(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_path
    ADDRESS %rdi, app_m_line
    mov     $app_m_line_len, %esi
    APP_LINE_TEXT
    mov     L(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    jmp     98f
1:  movq    $0, S7(%rsp)                    # with a data directory: its anchor.ssz, when there is one
    cmpq    $0, (APP_OPTIONS + AppOptions_data_dir + 8)(%rbx)
    je      11f
    ADDRESS %rdi, app_anchor_name
    mov     $app_anchor_name_len, %esi
    lea     APP_PATH(%rbx), %rdx
    APP_MAKE_DB_FILE
    lea     APP_PATH(%rbx), %rdi
    lea     APP_FILE(%rbx), %rsi
    CALL_GLOBAL lantern_shell_read_file
    cmpq    $0, APP_FILE(%rbx)
    jne     11f
    movq    $1, S7(%rsp)
    jmp     12f
11: cmpq    $0, (APP_OPTIONS + AppOptions_checkpoint_state + 8)(%rbx)  # else the checkpoint files
    je      111f
    call    lantern_app_checkpoint
    test    %rax, %rax
    jnz     99f
    movq    $2, S7(%rsp)
    jmp     12f
111: ADDRESS %rdi, app_genesis_name         # else genesis.ssz: the fork of its slot
    mov     $app_genesis_name_len, %esi
    APP_MAKE_PATH
    call    lantern_app_read
    test    %rax, %rax
    jnz     99f
12:
    mov     (APP_FILE + 8)(%rbx), %rbp
    mov     (APP_FILE + 16)(%rbx), %r12
    cmp     $(40 + 8), %r12
    jae     2f
121: lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    lea     APP_PATH(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_path
    ADDRESS %rdi, app_m_short
    mov     $app_m_short_len, %esi
    APP_LINE_TEXT
    jmp     98f
2:  movabs  $APP_ANCHOR_FILE_MAX, %rax
    cmp     %rax, %r12
    ja      97f
    xor     %eax, %eax
    cmpq    $0, S7(%rsp)
    je      21f
    cmp     $(24 + 40 + 8), %r12             # anchor state's ByteList then its slot
    jb      121b
    cmpq    $(40 + 8), (24 + 16)(%rbp)       # enough bytes in that state
    jb      121b
    mov     $24, %eax
21: lea     (24 + 40)(%rbp,%rax), %rdi       # mapped file base and both offsets are aligned
    lea     APP_CONFIG(%rbx), %rsi
    lea     APP_FORK(%rbx), %rdx
    call    lantern_app_fork
    lea     APP_STATE_ROOM(%rbx), %rdi
    ADDRESS %rsi, app_state_room
    mov     $80, %edx
    call    lantern_copy
    lea     (%r12,%r12,2), %r13             # the state: 3 times the file and 16 MiB; scratch: 2 times and 64 MiB
    add     $(1 << 24), %r13
    lea     (%r12,%r12), %r14
    add     $((1 << 26) + 7), %r14
    and     $-8, %r14                       # use the aligned extent for the allocation and its header
    xor     %r15d, %r15d
    movq    $APP_BLOCK_BYTES, S8(%rsp)      # the block: of genesis, or of anchor.ssz
    cmpq    $0, S7(%rsp)
    je      3f
    lea     (1 << 20)(%r12), %rax
    mov     %rax, S8(%rsp)
3:  mov     $APP_STATE, %edi
    mov     %r13, %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     $APP_SCRATCH, %edi
    mov     %r14, %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     $APP_BLOCK, %edi
    mov     S8(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     %rbp, %rdi
    lea     APP_STATE_ROOM(%rbx), %rsi
    SCRATCH %rdx
    mov     APP_STATE(%rbx), %rcx
    mov     APP_BLOCK(%rbx), %r8
    mov     APP_FORK(%rbx), %r10
    cmpq    $0, S7(%rsp)
    jne     31f
    FORK_CALL node_anchor
    jmp     32f
31: FORK_CALL node_anchor_block
32: test    %rax, %rax
    jz      4f
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    jne     96f
    mov     %r13, %rcx
    or      %r14, %rcx
    or      S8(%rsp), %rcx
    js      96f
    mov     $APP_STATE, %edi                # more room, a few times
    call    lantern_app_unmap
    mov     $APP_SCRATCH, %edi
    call    lantern_app_unmap
    mov     $APP_BLOCK, %edi
    call    lantern_app_unmap
    shl     $1, %r13
    shl     $1, %r14
    shlq    $1, S8(%rsp)
    inc     %r15
    cmp     $APP_TRIES, %r15
    jb      3b
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
96: mov     %rax, %rdx                      # genesis.ssz or anchor.ssz: status <n>
    ADDRESS %rdi, app_genesis_name
    mov     $app_genesis_name_len, %esi
    cmpq    $0, S7(%rsp)
    je      961f
    ADDRESS %rdi, app_anchor_name
    mov     $app_anchor_name_len, %esi
    cmpq    $1, S7(%rsp)
    je      961f
    mov     (APP_OPTIONS + AppOptions_checkpoint_state)(%rbx), %rdi
    add     APP_ARGS(%rbx), %rdi
    mov     (APP_OPTIONS + AppOptions_checkpoint_state + 8)(%rbx), %rsi
961:
    call    lantern_app_fail_status
    jmp     99f
4:  call    lantern_app_file_free
    mov     %r12, %rdi
    call    lantern_app_state_cache
    call    lantern_app_pool                       # and the pool of --threads
    mov     %r12, %rax                      # the store: nodes, and validators below the file's bytes / 121
    xor     %edx, %edx
    mov     $121, %ecx
    div     %rcx
    add     $4096, %rax
    movq    $4096, APP_STORE_ROOM(%rbx)
    mov     %rax, (APP_STORE_ROOM + 8)(%rbx)
    xor     %r15d, %r15d
5:  lea     APP_STORE_ROOM(%rbx), %rdi
    lea     L(%rsp), %rsi
    CALL_GLOBAL lantern_store_size
    test    %rax, %rax
    jnz     95f
    mov     $APP_STORE, %edi
    mov     L(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     APP_STATE(%rbx), %rdi
    mov     APP_BLOCK(%rbx), %rsi
    lea     APP_CONFIG(%rbx), %rdx
    lea     APP_STORE_ROOM(%rbx), %rcx
    SCRATCH %r8
    mov     APP_STORE(%rbx), %r9
    mov     APP_FORK(%rbx), %r10
    FORK_CALL get_forkchoice_store
    test    %rax, %rax
    jz      6f
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    jne     95f
    mov     $APP_STORE, %edi
    call    lantern_app_unmap
    shlq    $1, APP_STORE_ROOM(%rbx)
    shlq    $1, (APP_STORE_ROOM + 8)(%rbx)
    inc     %r15
    cmp     $APP_TRIES, %r15
    jb      5b
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
95: mov     %rax, %rdx                      # the store: status <n>
    ADDRESS %rdi, app_m_store
    mov     $app_m_store_len, %esi
    call    lantern_app_fail_status
    jmp     99f
6:  mov     APP_STORE(%rbx), %rax           # the node's anchor: the store's node 0, the state's root
    mov     Store_blocks(%rax), %rsi
    add     %rax, %rsi
    lea     APP_ANCHOR(%rbx), %rdi
    mov     $32, %edx
    call    lantern_copy
    mov     APP_STORE(%rbx), %rax
    mov     Store_blocks(%rax), %rcx
    add     %rax, %rcx
    mov     BlockNode_slot(%rcx), %rcx
    mov     %rcx, (APP_ANCHOR + 32)(%rbx)
    mov     %rcx, (APP_ANCHOR + NodeAnchor_history_slot)(%rbx)  # anchor.ssz's history lowers it
    lea     (APP_ANCHOR + 40)(%rbx), %rdi
    mov     APP_STATE(%rbx), %rsi
    add     $NODE_STATE_GVR, %rsi
    mov     $32, %edx
    call    lantern_copy
    orq     $(NODE_FLAG_DISCV5 | NODE_FLAG_FEW_STATES), APP_FLAGS(%rbx)  # the shell runs discv5 for the node; the node keeps few post-states
    cmpq    $0, (APP_OPTIONS + AppOptions_supernode)(%rbx)  # --supernode: every custody group
    je      1f
    orq     $NODE_FLAG_SUPERNODE, APP_FLAGS(%rbx)
1:
    call    lantern_app_engine_conf                 # the execution engine
    test    %rax, %rax
    jnz     99f
    call    lantern_app_builder_conf                # the builder
    test    %rax, %rax
    jnz     99f
    call    lantern_app_key                         # the key, and the anchor's node ID
    test    %rax, %rax
    jnz     94f
    lea     APP_NODE_ROOM(%rbx), %rdi       # the node
    ADDRESS %rsi, app_node_room
    mov     $(8 * NODE_ROOM_FIELDS), %edx
    call    lantern_copy
    mov     (APP_OPTIONS + AppOptions_target_peers)(%rbx), %rax
    mov     %rax, (APP_NODE_ROOM + NodeRoom_peers)(%rbx)
    mov     (APP_OPTIONS + AppOptions_http_max_connections)(%rbx), %rax
    mov     %rax, (APP_NODE_ROOM + NodeRoom_api_streams)(%rbx)
    call    lantern_app_db_start                    # the history's files
    cmpq    $1, S7(%rsp)
    jne     13f
    /* Find the first block file and the end of the anchor run. */
    mov     (APP_ANCHOR + 32)(%rbx), %r12
    shr     $DB_SEGMENT_SHIFT, %r12
    lea     2(%r12), %rax
    shr     $49, %rax
    jnz     97f
    mov     %r12, %r13
    xor     %ebp, %ebp
1301:  cmp     %r12, %rbp
    ja      1302f
    mov     %rbp, %rdi
    call    lantern_app_db_exists
    test    %rax, %rax
    jnz     1311f
    inc     %rbp
    jmp     1301b
1311: mov     %rbp, %r13
1302:  mov     %r12, %r14
    lea     1(%r12), %rbp
1303:  mov     %rbp, %rdi
    call    lantern_app_db_exists
    test    %rax, %rax
    jz      1304f
    lea     2(%rbp), %rax
    shr     $49, %rax
    jnz     97f
    mov     %rbp, %r14
    inc     %rbp
    jmp     1303b
1304: mov   %r14, L(%rsp)
    mov     %r13, L+8(%rsp)
    lea     L(%rsp), %rdi
    lea     L+16(%rsp), %rsi
    call    lantern_app_db_history
    test    %rax, %rax
    jnz     97f
    mov     L+16(%rsp), %rax
    mov     %rax, (APP_ANCHOR + NodeAnchor_history_slot)(%rbx)
    mov     L+24(%rsp), %rax
    mov     %rax, (APP_NODE_ROOM + NodeRoom_db_slots)(%rbx)
    add     %rax, %rax
    bsr     %rax, %rcx
    inc     %ecx
    mov     $1, %eax
    shl     %cl, %rax
    mov     %rax, (APP_NODE_ROOM + NodeRoom_db_roots)(%rbx)
13:
    lea     APP_NODE_ROOM(%rbx), %rdi
    lea     L(%rsp), %rsi
    CALL_GLOBAL lantern_node_size
    test    %rax, %rax
    jnz     94f
    mov     $APP_NODE, %edi
    mov     L(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    lea     APP_NODE_ROOM(%rbx), %rdi
    lea     APP_CONFIG(%rbx), %rsi
    lea     APP_ANCHOR(%rbx), %rdx
    lea     APP_FLAGS(%rbx), %rcx
    mov     APP_NODE(%rbx), %r8
    CALL_GLOBAL lantern_node_init
    test    %rax, %rax
    jnz     94f
    cmpq    $0, S7(%rsp)
    je      14f
    cmpq    $1, S7(%rsp)
    je      141f
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # checkpoint at slot <n>
    ADDRESS %rdi, app_m_checkpoint
    mov     $app_m_checkpoint_len, %esi
    APP_LINE_TEXT
    mov     (APP_ANCHOR + 32)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_INFO, %edi
    call    lantern_app_line_end
    jmp     14f
    /* Anchor restart. Keep the original span fixed across reallocations. */
141: mov    (APP_ANCHOR + NodeAnchor_history_slot)(%rbx), %rax
    add     (APP_NODE_ROOM + NodeRoom_db_slots)(%rbx), %rax
    jc      97f
    mov     APP_NODE(%rbx), %rcx
    mov     Node_db(%rcx), %rdx
    sub     Db_first_slot(%rcx,%rdx), %rax
    jb      97f
    mov     %rax, L+16(%rsp)
142: mov    (APP_NODE_ROOM + NodeRoom_db_roots)(%rbx), %rax
    mov     %rax, L(%rsp)
    mov     (APP_NODE_ROOM + NodeRoom_db_slots)(%rbx), %rax
    mov     %rax, L+8(%rsp)
    lea     L(%rsp), %rdi
    lea     L+24(%rsp), %rsi
    call    lantern_app_db_fit
    test    %rax, %rax
    jnz     97f
    mov     L+24(%rsp), %rax
    test    %rax, %rax
    jz      144f
    cmp     $1, %rax
    mov     $NodeRoom_db_slots, %esi
    mov     $NodeRoom_db_roots, %ecx
    cmovne  %rcx, %rsi
    cmpq    $0, APP_NODE_ROOM(%rbx,%rsi)
    jle     97f
    xor     %edi, %edi
    call    lantern_app_grow
    test    %rax, %rax
    jnz     97f
    jmp     142b
144:
    call    lantern_app_db_scan_all                 # the history's segments to the node
    test    %rax, %rax
    jnz     99f
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # restart at slot <n>
    ADDRESS %rdi, app_m_restart
    mov     $app_m_restart_len, %esi
    APP_LINE_TEXT
    mov     (APP_ANCHOR + 32)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_INFO, %edi
    call    lantern_app_line_end
14:
    lea     APP_SEEN_ROOM(%rbx), %rdi       # the Seen
    ADDRESS %rsi, app_seen_room
    mov     $SeenRoom__mem, %edx
    call    lantern_copy
    lea     APP_SEEN_ROOM(%rbx), %rdi
    lea     L(%rsp), %rsi
    CALL_GLOBAL lantern_seen_size
    mov     $APP_SEEN, %edi
    mov     L(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    lea     APP_SEEN_ROOM(%rbx), %rdi
    mov     APP_SEEN(%rbx), %rsi
    CALL_GLOBAL lantern_seen_init
    test    %rax, %rax
    jnz     94f
    mov     $APP_KZG, %edi                  # the KZG trusted setup
    mov     $CRYPTO_KZG_SETTINGS_SIZE, %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    ADDRESS %rdi, app_kzg_g1_lagrange
    ADDRESS %rsi, app_kzg_g1_monomial
    ADDRESS %rdx, app_kzg_g2_monomial
    mov     APP_KZG(%rbx), %rcx
    CALL_GLOBAL crypto_kzg_trusted_setup_of_bytes
    test    %rax, %rax
    jnz     93f
    mov     $(APP_BUF_ENTRY * APP_BUFS_CAP), %edi  # BufferId 1: the anchor state
    call    lantern_app_map
    test    %rax, %rax
    jz      97f
    mov     %rax, APP_BUFS(%rbx)
    movq    $1, (%rax)
    mov     APP_STATE(%rbx), %rcx
    mov     %rcx, 8(%rax)
    mov     (APP_STATE + 8)(%rbx), %rcx
    mov     %rcx, 16(%rax)
    movq    $1, (APP_BUFS + 8)(%rbx)
    movq    $APP_BUFS_CAP, (APP_BUFS + 16)(%rbx)
    call    lantern_app_lc_start                    # BufferId 2: the light client store
    test    %rax, %rax
    jnz     97f
    mov     $APP_ACTIONS, %edi              # the queues of a step
    mov     $APP_QUEUE_BYTES, %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     $APP_EVENTS, %edi
    mov     $APP_QUEUE_BYTES, %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $24, 8(%rax)
    movq    $0, 16(%rax)
    mov     $APP_WORK_EVENT, %edi
    mov     $APP_QUEUE_BYTES, %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # started at slot <s>, fork <f>, head 0x<root>
    ADDRESS %rdi, app_m_started
    mov     $app_m_started_len, %esi
    APP_LINE_TEXT
    mov     (APP_ANCHOR + 32)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_fork
    mov     $app_m_fork_len, %esi
    APP_LINE_TEXT
    mov     APP_FORK(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_head
    mov     $app_m_head_len, %esi
    APP_LINE_TEXT
    lea     APP_ANCHOR(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rdx
    movq    $0, -32(%rdx)
    movq    $64, -24(%rdx)
    lea     -32(%rdx), %rsi
    call    lantern_app_line_hex
    mov     $APP_LOG_INFO, %edi
    call    lantern_app_line_end
    xor     %eax, %eax
    LEAVE 32
93: mov     %rax, %rdx                      # the KZG trusted setup: status <n>
    ADDRESS %rdi, app_m_kzg
    mov     $app_m_kzg_len, %esi
    call    lantern_app_fail_status
    jmp     99f
94: mov     %rax, %rdx                      # the node: status <n>
    ADDRESS %rdi, app_m_node
    mov     $app_m_node_len, %esi
    call    lantern_app_fail_status
    jmp     99f
97: call    lantern_app_no_memory
    jmp     99f
98: mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
99: mov     $2, %eax
    LEAVE 32
END_FUNCTION lantern_app_start

/* Resolve the BufferId index to a native entry address, or zero if absent. */
.macro APP_FIND_BUF slot
    mov     %rdi, (\slot)(%rsp)
    mov     (APP_BUFS + 8)(%rbx), %rax
    mov     APP_BUFS(%rbx), %rdi
    mov     %rax, (\slot + 8)(%rsp)
    movq    $APP_BUF_ENTRY, (\slot + 16)(%rsp)
    lea     (\slot)(%rsp), %rsi
    lea     (\slot + 24)(%rsp), %rdx
    call    lantern_app_buf_find
    mov     (\slot + 24)(%rsp), %rcx
    xor     %eax, %eax
    cmp     $-1, %rcx
    je      887f
    imul    $APP_BUF_ENTRY, %rcx, %rax
    add     APP_BUFS(%rbx), %rax
887:
.endm

/* Resolve a one-based work reference using a 24-byte query and 8-byte
 * output in caller locals. Preserve both sentinels. */
.macro APP_WORK_LOOKUP slot
    mov     %rdi, (\slot)(%rsp)
    mov     (APP_BUFS + 8)(%rbx), %rax
    mov     APP_BUFS(%rbx), %rdi
    mov     %rax, (\slot + 8)(%rsp)
    movq    $APP_BUF_ENTRY, (\slot + 16)(%rsp)
    lea     (\slot)(%rsp), %rsi
    lea     (\slot + 24)(%rsp), %rdx
    call    lantern_app_work_entry
    mov     (\slot + 24)(%rsp), %rax
    test    %rax, %rax
    jz      887f
    cmp     $-1, %rax
    je      887f
    dec     %rax
    imul    $APP_BUF_ENTRY, %rax, %rax
    add     APP_BUFS(%rbx), %rax
887:
.endm

/* First matching BufferId index, or UINT64_MAX. Table, query and output pointers. */
LOCAL_FUNCTION lantern_app_buf_find
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
1:  cmp     8(%rsi), %rax
    jae     2f
    mov     (%rdi), %rcx
    cmp     (%rsi), %rcx
    je      3f
    add     16(%rsi), %rdi
    add     $(1), %rax
    jmp     1b
2:  mov     $-1, %rax
3:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_buf_find

/* Copy bytes for live entries and mapping bytes for double capacity. */
LOCAL_FUNCTION lantern_app_buf_grow
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    mov     %rcx, %r8
    add     %rcx, %r8
    add     %r8, %rcx
    mov     %rax, %r8
    add     %rax, %r8
    add     %r8, %rax
    shl     $3, %rcx
    shl     $4, %rax
    mov     %rcx, (%rsi)
    mov     %rax, 8(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_buf_grow

/* A table entry of the id rdi for the memory rsi of rdx bytes, the table twice as large when full: rax = 0, or 1 for id 0, an id in use or no memory. */
LOCAL_FUNCTION lantern_app_buf_add
    FRAME 64
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    mov     %rdx, 16(%rsp)
    test    %rdi, %rdi
    jz      9f
    APP_FIND_BUF (0 + 32)
    test    %rax, %rax
    jnz     9f
    mov     (APP_BUFS + 8)(%rbx), %rcx
    cmp     (APP_BUFS + 16)(%rbx), %rcx
    jb      1f
    /* Full table. Reuse the completed lookup's scratch for migration. */
    jne     9f
    test    %rcx, %rcx
    jz      9f
    movabs  $0x0555555555555555, %rax
    cmp     %rax, %rcx
    ja      9f
    mov     %rcx, 32(%rsp)
    mov     %rcx, 40(%rsp)
    lea     32(%rsp), %rdi
    lea     48(%rsp), %rsi
    call    lantern_app_buf_grow
    test    %rax, %rax
    jnz     9f
    mov     56(%rsp), %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      9f
    mov     %rax, 24(%rsp)
    mov     %rax, %rdi
    mov     APP_BUFS(%rbx), %rsi
    mov     %rsi, 40(%rsp)
    mov     48(%rsp), %rdx
    call    lantern_copy
    mov     24(%rsp), %rax
    mov     %rax, APP_BUFS(%rbx)
    shlq    $1, (APP_BUFS + 16)(%rbx)
    lea     40(%rsp), %rdi
    lea     48(%rsp), %rsi
    CALL_GLOBAL lantern_shell_unmap
    mov     (APP_BUFS + 8)(%rbx), %rcx
1:  imul    $APP_BUF_ENTRY, %rcx, %rax
    add     APP_BUFS(%rbx), %rax
    mov     (%rsp), %rdx
    mov     %rdx, (%rax)
    mov     8(%rsp), %rdx
    mov     %rdx, 8(%rax)
    mov     16(%rsp), %rdx
    mov     %rdx, 16(%rax)
    inc     %rcx
    mov     %rcx, (APP_BUFS + 8)(%rbx)
    xor     %eax, %eax
    UNFRAME 64
9:  mov     $1, %eax
    UNFRAME 64
END_FUNCTION lantern_app_buf_add

/*
 * NODE_ACT_BYTES_JOIN rdi (app.md): new memory with the ByteLists of the ids one after another,
 * each at a multiple of 8, kept as the new id's; with no memory or an id with no bytes, a ByteList
 * of no bytes. r12 the action, r13 the count, r14 the bytes, rbp an index, r15 the memory, S7 the
 * place, S8 a ByteList.
 */
LOCAL_FUNCTION lantern_app_bytes_join
    ENTER 32
    mov     %rdi, %r12
    mov     24(%r12), %r13
    xor     %r14d, %r14d
    xor     %ebp, %ebp
1:  cmp     %r13, %rbp
    jae     2f
    mov     32(%r12,%rbp,8), %rdi
    APP_FIND_BUF (L + 0)
    test    %rax, %rax
    jz      5f
    mov     8(%rax), %rcx
    mov     16(%rcx), %rcx
    add     $(24 + 7), %rcx
    and     $-8, %rcx
    add     %rcx, %r14
    inc     %rbp
    jmp     1b
5:  xor     %r14d, %r14d                    # an id with no bytes: none
    xor     %r13d, %r13d
2:  lea     24(%r14), %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      9f
    mov     %rax, %r15
    lea     24(%r14), %rcx
    mov     %rcx, (%r15)
    movq    $24, 8(%r15)
    mov     %r14, 16(%r15)
    lea     24(%r15), %rcx
    mov     %rcx, S7(%rsp)
    xor     %ebp, %ebp
3:  cmp     %r13, %rbp
    jae     4f
    mov     32(%r12,%rbp,8), %rdi
    APP_FIND_BUF (L + 0)
    mov     8(%rax), %rax
    mov     %rax, S8(%rsp)
    mov     16(%rax), %rcx
    mov     S7(%rsp), %rdi
    lea     24(%rcx), %rdx
    mov     %rdx, (%rdi)
    movq    $24, 8(%rdi)
    mov     %rcx, 16(%rdi)
    add     $24, %rdi
    mov     8(%rax), %rsi
    add     %rax, %rsi
    mov     %rcx, %rdx
    call    lantern_copy
    mov     S8(%rsp), %rax
    mov     16(%rax), %rcx
    add     $(24 + 7), %rcx
    and     $-8, %rcx
    add     %rcx, S7(%rsp)
    inc     %rbp
    jmp     3b
4:  mov     16(%r12), %rdi
    mov     %r15, %rsi
    lea     24(%r14), %rdx
    call    lantern_app_buf_add
9:  LEAVE 32
END_FUNCTION lantern_app_bytes_join

/* Decrement the count and replace the selected row with the final one. */
LOCAL_FUNCTION lantern_app_buf_drop
    UNWIND_END_PROLOGUE
    mov     (%rsi), %r9
    lea     -1(%r9), %rax
    imul    $APP_BUF_ENTRY, %rax, %r10
    add     %rdx, %r10
    mov     (%rdi), %r8
    add     %rdx, %r8
    mov     %rax, (%rsi)
    .irp off, 0, 8, 16
    mov     \off(%r10), %rax
    mov     %rax, \off(%r8)
    .endr
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_buf_drop

/*
 * rax = new memory with a copy of the rsi bytes at rdi, or 0. With a source at a multiple of
 * 8, a whole page of the source that is all zero bytes is not written: the new memory is zero
 * already, and the OS keeps no memory for a page nobody writes; the last part of a page is copied. rbp the source, r12 the
 * size, r13 the copy, r14 the page's offset, r15 its bytes.
 */
LOCAL_FUNCTION lantern_app_dup
    ENTER 0
    mov     %rdi, %rbp
    mov     %rsi, %r12
    mov     %rsi, %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      9f
    mov     %rax, %r13
    mov     %rbp, %rcx
    test    $7, %cl
    jz      1f
    mov     %rax, %rdi                      # a source not at a multiple of 8: all of it
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_copy
    jmp     8f
1:  xor     %r14d, %r14d
2:  mov     %r12, %r15                      # the next page: all zero, or a copy
    sub     %r14, %r15
    jbe     8f
    lea     (%rbp,%r14), %rsi
    mov     $4096, %eax
    cmp     %rax, %r15
    jb      4f                              # the last part of a page: a copy
    mov     %rax, %r15
    xor     %ecx, %ecx
3:  cmpq    $0, (%rsi,%rcx)
    jne     4f
    add     $8, %rcx
    cmp     %r15, %rcx
    jb      3b
    jmp     5f
4:  lea     (%r13,%r14), %rdi
    mov     %r15, %rdx
    call    lantern_copy
5:  add     %r15, %r14
    jmp     2b
8:  mov     %r13, %rax
9:  LEAVE 0
END_FUNCTION lantern_app_dup

/*
 * The rsi bytes of the event at rdi join the events of the next step, which grow when full:
 * rax = 0, or 1 with no memory. rbp the event, r12 its size, r13 the events, r14 a new size, r15 new memory.
 */
LOCAL_FUNCTION lantern_app_event_put
    ENTER 0
    mov     %rdi, %rbp
    mov     %rsi, %r12
1:  mov     APP_EVENTS(%rbx), %r13
    mov     (%r13), %rax
    mov     16(%r13), %rcx
    lea     24(%rcx,%r12), %rdx
    cmp     %rax, %rdx
    jbe     2f
    lea     (%rax,%rax), %r14               # twice the room, and the event
    add     %r12, %r14
    mov     %r14, %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      9f
    mov     %rax, %r15
    mov     %rax, %rdi
    mov     %r13, %rsi
    mov     16(%r13), %rdx
    add     $24, %rdx
    call    lantern_copy
    mov     %r14, (%r15)
    mov     $APP_EVENTS, %edi
    call    lantern_app_unmap
    mov     %r15, APP_EVENTS(%rbx)
    mov     %r14, (APP_EVENTS + 8)(%rbx)
    jmp     1b
2:  lea     24(%r13,%rcx), %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_copy
    mov     APP_EVENTS(%rbx), %r13
    add     %r12, 16(%r13)
    xor     %eax, %eax
    LEAVE 0
9:  mov     $1, %eax
    LEAVE 0
END_FUNCTION lantern_app_event_put

/*
 * The node (rdi = 0), the store (1) or the Seen (2) moves to new memory, with the field of its
 * room at byte offset rsi doubled, or each field for rsi = 2^64 - 1: rax = 0, or 1. rbp the kind, r12 the pair, r13 the room, r14 the room's fields,
 * r15 the new memory. Locals: L a size, L+8 an address.
 */
LOCAL_FUNCTION lantern_app_grow
    ENTER 16
    mov     %rdi, %rbp
    mov     $APP_NODE, %eax
    mov     $APP_NODE_ROOM, %ecx
    mov     $NODE_ROOM_FIELDS, %r14d
    cmp     $1, %rbp
    jne     1f
    mov     $APP_STORE, %eax
    mov     $APP_STORE_ROOM, %ecx
    mov     $2, %r14d
1:  cmp     $2, %rbp
    jne     2f
    mov     $APP_SEEN, %eax
    mov     $APP_SEEN_ROOM, %ecx
    mov     $(SeenRoom__mem / 8), %r14d
2:  lea     (%rbx,%rax), %r12
    lea     (%rbx,%rcx), %r13
    cmp     $-1, %rsi                       # one field: its offset, below the fields and a multiple of 8
    je      31f
    lea     (,%r14,8), %rcx
    cmp     %rcx, %rsi
    jae     9f
    test    $7, %esi
    jnz     9f
    shlq    $1, (%r13,%rsi)
    jmp     4f
31: xor     %ecx, %ecx
3:  cmp     %r14, %rcx
    jae     4f
    shlq    $1, (%r13,%rcx,8)
    inc     %rcx
    jmp     3b
4:  mov     %r13, %rdi                      # its size
    lea     L(%rsp), %rsi
    test    %rbp, %rbp
    jnz     41f
    CALL_GLOBAL lantern_node_size
    jmp     43f
41: cmp     $1, %rbp
    jne     42f
    CALL_GLOBAL lantern_store_size
    jmp     43f
42: CALL_GLOBAL lantern_seen_size
43: test    %rax, %rax
    jnz     9f
    mov     L(%rsp), %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      9f
    mov     %rax, %r15
    mov     L(%rsp), %rcx
    mov     %rcx, (%r15)
    mov     (%r12), %rdi                    # the copy
    mov     %r13, %rsi
    mov     %r15, %rdx
    test    %rbp, %rbp
    jnz     51f
    CALL_GLOBAL lantern_node_copy
    jmp     53f
51: cmp     $1, %rbp
    jne     52f
    CALL_GLOBAL lantern_store_copy
    jmp     53f
52: CALL_GLOBAL lantern_seen_copy
53: test    %rax, %rax
    jnz     8f
    mov     %r12, %rdi
    sub     %rbx, %rdi
    call    lantern_app_unmap
    mov     L(%rsp), %rcx
    mov     %r15, (%r12)
    mov     %rcx, 8(%r12)
    xor     %eax, %eax
    LEAVE 16
8:  mov     %r15, (L + 8)(%rsp)             # the copy failed: its memory goes back
    lea     (L + 8)(%rsp), %rdi
    lea     L(%rsp), %rsi
    CALL_GLOBAL lantern_shell_unmap
9:  mov     $1, %eax
    LEAVE 16
END_FUNCTION lantern_app_grow

/*
 * The state of the BufferId table entry rdi moves to new memory with twice the StateRoom of the
 * App: rax = 0, or 1. rbp the entry, r12 the fork, r13 the new memory. Locals: L a size.
 */
LOCAL_FUNCTION lantern_app_regrow
    ENTER 16
    mov     %rdi, %rbp
    xor     %ecx, %ecx
1:  shlq    $1, APP_STATE_ROOM(%rbx,%rcx,8)
    inc     %rcx
    cmp     $10, %rcx
    jb      1b
    mov     8(%rbp), %rax                   # the fork of the state's slot
    lea     NODE_STATE_SLOT(%rax), %rdi
    lea     APP_CONFIG(%rbx), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_app_fork
    mov     (L + 8)(%rsp), %r12
    mov     8(%rbp), %rdi
    lea     APP_STATE_ROOM(%rbx), %rsi
    lea     L(%rsp), %rdx
    mov     %r12, %r10
    FORK_CALL beacon_state_copy_size
    test    %rax, %rax
    jnz     9f
    mov     L(%rsp), %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      9f
    mov     %rax, %r13
    mov     L(%rsp), %rcx
    mov     %rcx, (%r13)
    mov     8(%rbp), %rdi
    lea     APP_STATE_ROOM(%rbx), %rsi
    mov     %r13, %rdx
    mov     %r12, %r10
    FORK_CALL beacon_state_copy
    test    %rax, %rax
    jnz     9f
    lea     8(%rbp), %rdi
    lea     16(%rbp), %rsi
    CALL_GLOBAL lantern_shell_unmap
    mov     L(%rsp), %rcx
    mov     %r13, 8(%rbp)
    mov     %rcx, 16(%rbp)
    xor     %eax, %eax
    LEAVE 16
9:  mov     $1, %eax
    LEAVE 16
END_FUNCTION lantern_app_regrow

/*
 * rax = 0 with the light client store as BufferId 2 (node.md, lantern_node_init: Caller must):
 * lantern_lc_store_init of the anchor state and block with the APP_LC_* capacities; else 1. r12
 * the store, r13 its size. APP_TMP: the LcRoom, then the size.
 */
LOCAL_FUNCTION lantern_app_lc_start
    ENTER 0
    lea     APP_TMP(%rbx), %rdi
    movq    $APP_LC_BLOCKS, (%rdi)
    movq    $APP_LC_FINALIZED, 8(%rdi)
    movq    $APP_LC_PERIODS, 16(%rdi)
    movq    $APP_LC_BOOTSTRAPS, 24(%rdi)
    movq    $APP_LC_HEADERS, 32(%rdi)
    movq    $APP_LC_COMMITTEES, 40(%rdi)
    movq    $APP_LC_UPDATES, 48(%rdi)
    lea     LcRoom__mem(%rdi), %rsi
    CALL_GLOBAL lantern_lc_store_size
    test    %rax, %rax
    jnz     9f
    mov     (APP_TMP + LcRoom__mem)(%rbx), %r13
    mov     %r13, %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      9f
    mov     %rax, %r12
    mov     %r13, (%r12)
    lea     APP_TMP(%rbx), %rdi
    lea     APP_CONFIG(%rbx), %rsi
    mov     APP_STATE(%rbx), %rdx
    mov     APP_BLOCK(%rbx), %rcx
    SCRATCH %r8
    mov     %r12, %r9
    CALL_GLOBAL lantern_lc_store_init
    test    %rax, %rax
    jnz     9f
    mov     $NODE_LC_ID, %edi
    mov     %r12, %rsi
    mov     %r13, %rdx
    call    lantern_app_buf_add
    test    %rax, %rax
    jnz     9f
    LEAVE 0
9:  mov     $1, %eax
    LEAVE 0
END_FUNCTION lantern_app_lc_start

/*
 * rax = 0 when the light client store of the table entry rdi is in a new buffer with twice the
 * capacities of each part (lantern_lc_store_copy); else 1. r12 the entry, r13 the new buffer, r14
 * its size. APP_TMP: the LcRoom, then the size. Locals: L the new buffer and its size.
 */
LOCAL_FUNCTION lantern_app_lc_grow
    ENTER 16
    mov     %rdi, %r12
    mov     8(%r12), %rax
    xor     %ecx, %ecx
1:  mov     LcStore_room(%rax,%rcx,8), %rdx
    shl     $1, %rdx
    mov     %rdx, APP_TMP(%rbx,%rcx,8)
    inc     %rcx
    cmp     $7, %rcx
    jb      1b
    lea     APP_TMP(%rbx), %rdi
    lea     LcRoom__mem(%rdi), %rsi
    CALL_GLOBAL lantern_lc_store_size
    test    %rax, %rax
    jnz     9f
    mov     (APP_TMP + LcRoom__mem)(%rbx), %r14
    mov     %r14, %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      9f
    mov     %rax, %r13
    mov     %r14, (%r13)
    mov     8(%r12), %rdi
    lea     APP_TMP(%rbx), %rsi
    mov     %r13, %rdx
    CALL_GLOBAL lantern_lc_store_copy
    test    %rax, %rax
    jnz     8f
    lea     8(%r12), %rdi                   # the old buffer goes
    lea     16(%r12), %rsi
    CALL_GLOBAL lantern_shell_unmap
    mov     %r13, 8(%r12)
    mov     %r14, 16(%r12)
    xor     %eax, %eax
    LEAVE 16
8:  mov     %r13, L(%rsp)                   # the new one goes
    mov     %r14, (L + 8)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 8)(%rsp), %rsi
    CALL_GLOBAL lantern_shell_unmap
9:  mov     $1, %eax
    LEAVE 16
END_FUNCTION lantern_app_lc_grow

/*
 * The WORK action rdi, by lantern_node_run with its buffers, again with more room while it asks
 * for it; then its WORK_DONE event joins the next step's. rbp the action, r12-r15 the entries of
 * state_a, state_b, state_c and data (or 0), S7 the tries, S8 the kind, S9 a size.
 */
LOCAL_FUNCTION lantern_app_work
    ENTER 32
    mov     %rdi, %rbp
    mov     NodeAction_work_kind(%rbp), %rax
    mov     %rax, S8(%rsp)
    movq    $0, S7(%rsp)
    mov     NodeAction_state_a(%rbp), %rdi
    APP_WORK_LOOKUP L
    mov     %rax, %r12
    mov     NodeAction_state_b(%rbp), %rdi
    mov     $1, %esi                        # ARCHIVE_LOAD: state_b a NODE_DB_REF too
    cmpq    $NODE_WORK_ARCHIVE_LOAD, S8(%rsp)
    jne     101f
    call    lantern_app_work_data
    jmp     102f
101: APP_WORK_LOOKUP L
102: mov    %rax, %r13
    mov     NodeAction_state_c(%rbp), %rdi
    APP_WORK_LOOKUP L
    mov     %rax, %r14
    mov     NodeAction_data(%rbp), %rdi
    xor     %esi, %esi
    call    lantern_app_work_data
    mov     %rax, %r15
    cmp     $-1, %r12                       # an id with no buffer
    je      90f
    cmp     $-1, %r13
    je      90f
    cmp     $-1, %r14
    je      90f
    cmp     $-1, %r15
    je      90f
    xor     %eax, %eax                      # the metrics: state_a's slot, and the start time
    test    %r12, %r12
    jz      100f
    mov     8(%r12), %rax
    mov     NODE_STATE_SLOT(%rax), %rax
100: mov    %rax, APP_MET_S0(%rbx)
    call    lantern_app_met_us
    mov     %rax, APP_MET_T0(%rbx)
    mov     $(NodeEvent_api_bytes + 24 + NODE_API_CHUNK), %eax
    cmpq    $NODE_WORK_API_CHUNK, S8(%rsp)  # API_CHUNK: room for a whole chunk
    je      15f
    cmpq    $NODE_WORK_PUBLISH_DECODE, S8(%rsp)  # PUBLISH_DECODE and PUBLISH_CHECK: room for the bytes of data
    je      16f
    cmpq    $NODE_WORK_PUBLISH_CHECK, S8(%rsp)
    je      16f
    cmpq    $NODE_WORK_PRODUCE_CHECK, S8(%rsp)  # PRODUCE_CHECK with data (produceBlockV4): the same
    je      16f
    cmpq    $NODE_WORK_GOSSIP, S8(%rsp)     # GOSSIP of a local message (node.md, Local messages): the same
    jne     1f
    btq     $63, NodeAction_target(%rbp)
    jnc     1f
16: test    %r15, %r15
    jz      1f
    mov     16(%r15), %rax
    cmpq    $NODE_WORK_PUBLISH_CHECK, S8(%rsp)  # a blinded block's check: room for its JSON and a cursor
    jne     161f
    testq   $256, NodeAction_arg(%rbp)
    jz      161f
    shl     $2, %rax
    add     $(4096 + JSON_CURSOR_SIZE + 24), %rax
161: add    $(NodeEvent_chunk + 7), %rax
    and     $-8, %rax
15: cmp     (APP_WORK_EVENT + 8)(%rbx), %rax
    jbe     1f
    mov     %rax, S9(%rsp)
    mov     $APP_WORK_EVENT, %edi
    call    lantern_app_unmap
    mov     $APP_WORK_EVENT, %edi
    mov     S9(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      91f
1:  mov     APP_WORK_EVENT(%rbx), %rax      # the event's room
    mov     (APP_WORK_EVENT + 8)(%rbx), %rcx
    mov     %rcx, (%rax)
    sub     $48, %rsp                       # the seventh to twelfth arguments: state_c, data, settings, scratch, event, history
    xor     %eax, %eax
    test    %r14, %r14
    jz      11f
    mov     8(%r14), %rax
11: mov     %rax, (%rsp)
    xor     %eax, %eax
    test    %r15, %r15
    jz      12f
    mov     8(%r15), %rax
12: mov     %rax, 8(%rsp)
    mov     APP_KZG(%rbx), %rax
    mov     %rax, 16(%rsp)
    SCRATCH %rax
    mov     %rax, 24(%rsp)
    mov     APP_WORK_EVENT(%rbx), %rax
    mov     %rax, 32(%rsp)
    movq    $0, 40(%rsp)                    # no history of the Seen
    mov     APP_NODE(%rbx), %rdi
    mov     APP_STORE(%rbx), %rsi
    mov     APP_SEEN(%rbx), %rdx
    mov     %rbp, %rcx
    xor     %r8d, %r8d
    test    %r12, %r12
    jz      13f
    mov     8(%r12), %r8
13: xor     %r9d, %r9d
    test    %r13, %r13
    jz      14f
    mov     8(%r13), %r9
14: CALL_GLOBAL lantern_node_run
    add     $48, %rsp
    test    %rax, %rax
    jz      8f
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    jne     91f
    incq    S7(%rsp)                        # more room: as the runner's shell
    cmpq    $APP_WORK_TRIES, S7(%rsp)
    jae     91f
    mov     S8(%rsp), %rcx
    cmp     $NODE_WORK_SERVE, %rcx          # SERVE, NEW_PAYLOAD, FORKCHOICE: a larger event
    je      2f
    cmp     $NODE_WORK_LC_SERVE, %rcx
    je      2f
    cmp     $NODE_WORK_LC_PUBLISH, %rcx
    je      2f
    cmp     $NODE_WORK_NEW_PAYLOAD, %rcx
    je      2f
    cmp     $NODE_WORK_FORKCHOICE, %rcx
    je      2f
    cmp     $NODE_WORK_API_ENCODE, %rcx
    je      2f
    cmp     $NODE_WORK_API_CHUNK, %rcx
    je      2f
    cmp     $NODE_WORK_API_EVENT, %rcx
    je      2f
    cmp     $NODE_WORK_PREPARE_PAYLOAD, %rcx
    je      2f
    cmp     $NODE_WORK_GET_PAYLOAD, %rcx
    je      2f
    cmp     $NODE_WORK_PRODUCE_BLOCK, %rcx
    je      2f
    cmp     $NODE_WORK_PRODUCE_BID, %rcx
    je      2f
    cmp     $NODE_WORK_PUBLISH_DECODE, %rcx
    je      2f
    cmp     $NODE_WORK_PUBLISH_SIDECAR, %rcx
    je      2f
    cmp     $NODE_WORK_PUBLISH_CHECK, %rcx  # PUBLISH_CHECK: the Seen, and the parent's state
    je      31f
    cmp     $NODE_WORK_API_SUBMIT, %rcx     # API_SUBMIT: the Seen, and a larger event
    je      7f
    cmp     $NODE_WORK_GOSSIP, %rcx         # GOSSIP: the Seen, and the proposer state
    je      3f
    cmp     $NODE_WORK_TARGET_STATE, %rcx   # TARGET_STATE, SLOTS, and IMPORT_BLOCK with store room: state_a
    je      4f
    cmp     $NODE_WORK_SLOTS, %rcx
    je      4f
    cmp     $NODE_WORK_REPLAY, %rcx
    je      4f
    cmp     $NODE_WORK_UPGRADE, %rcx        # UPGRADE: state_b, the upgrade's buffer
    je      6f
    cmp     $NODE_WORK_ARCHIVE_LOAD, %rcx   # ARCHIVE_LOAD: state_a, and twice the scratch
    je      18f
    cmp     $NODE_WORK_RECONSTRUCT, %rcx    # RECONSTRUCT: twice the scratch
    je      181f
    cmp     $NODE_WORK_LC_BLOCK, %rcx       # the light client works: state_c, the light client store
    je      17f
    cmp     $NODE_WORK_LC_HEAD, %rcx
    je      17f
    cmp     $NODE_WORK_IMPORT_BLOCK, %rcx
    jne     5f
    mov     APP_STORE(%rbx), %rcx
    mov     (Store_blocks + 8)(%rcx), %rcx
    cmp     (APP_STORE_ROOM + StoreRoom_nodes)(%rbx), %rcx
    jb      4f
5:  mov     $1, %edi                        # else the store
    mov     $-1, %rsi
    call    lantern_app_grow
    test    %rax, %rax
    jnz     91f
    jmp     1b
2:  mov     (APP_WORK_EVENT + 8)(%rbx), %rax
    shl     $2, %rax
    mov     %rax, S9(%rsp)
    mov     $APP_WORK_EVENT, %edi
    call    lantern_app_unmap
    mov     $APP_WORK_EVENT, %edi
    mov     S9(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      91f
    jmp     1b
3:  mov     $2, %edi                        # the Seen
    mov     $-1, %rsi
    call    lantern_app_grow
    test    %rax, %rax
    jnz     91f
    test    %r13, %r13
    jz      1b
    mov     %r13, %rdi
    call    lantern_app_regrow
    test    %rax, %rax
    jnz     91f
    jmp     1b
31: mov     $2, %edi
    mov     $-1, %rsi
    call    lantern_app_grow
    test    %rax, %rax
    jnz     91f
4:  test    %r12, %r12
    jz      91f
    mov     %r12, %rdi
    call    lantern_app_regrow
    test    %rax, %rax
    jnz     91f
    jmp     1b
6:  test    %r13, %r13
    jz      91f
    mov     %r13, %rdi
    call    lantern_app_regrow
    test    %rax, %rax
    jnz     91f
    jmp     1b
17: test    %r14, %r14
    jz      91f
    mov     %r14, %rdi
    call    lantern_app_lc_grow
    test    %rax, %rax
    jnz     91f
    jmp     1b
18: test    %r12, %r12
    jz      91f
    mov     %r12, %rdi
    call    lantern_app_regrow
    test    %rax, %rax
    jnz     91f
181: mov    (APP_SCRATCH + 8)(%rbx), %rax
    shl     $1, %rax
    jc      91f
    mov     %rax, S9(%rsp)
    mov     $APP_SCRATCH, %edi
    call    lantern_app_unmap
    mov     $APP_SCRATCH, %edi
    mov     S9(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      91f
    jmp     1b
7:  mov     $2, %edi
    mov     $-1, %rsi
    call    lantern_app_grow
    test    %rax, %rax
    jnz     91f
    jmp     2b
8:  mov     S8(%rsp), %rdi
    mov     %r15, %rsi
    call    lantern_app_met_work
    mov     S8(%rsp), %rdi
    mov     %r15, %rsi
    call    lantern_app_log_work
    mov     APP_WORK_EVENT(%rbx), %rdi      # the WORK_DONE event
    mov     (%rdi), %rsi
    call    lantern_app_event_put
    LEAVE 32
90: ADDRESS %rdi, app_m_buffer              # an action's BufferId: status 0
    mov     $app_m_buffer_len, %esi
    xor     %edx, %edx
    call    lantern_app_fail_status
    LEAVE 32
91: mov     %rax, %rdx                      # a work: status <n>
    ADDRESS %rdi, app_m_work
    mov     $app_m_work_len, %esi
    call    lantern_app_fail_status
    LEAVE 32
END_FUNCTION lantern_app_work

/*
 * The history's files: no file open, no segment mapped; with a data directory, the node gets
 * NODE_FLAG_DB and room for a segment of slots, and the directory is made (one already there
 * will do; a failure shows at its first file). r15 the AppDb.
 */
LOCAL_FUNCTION lantern_app_db_start
    ENTER 0
    lea     APP_DB(%rbx), %r15
    movq    $-1, AppDb_segment(%r15)
    movq    $-1, (AppDb_segment + 8)(%r15)
    movq    $-1, (AppDb_segment + 16)(%r15)
    xor     %ecx, %ecx
1:  mov     %rcx, %rax
    shl     $5, %rax
    movq    $-1, AppDb_maps(%r15,%rax)
    movq    $0, (AppDb_maps + 8)(%r15,%rax)
    inc     %rcx
    cmp     $APP_DB_MAP_COUNT, %rcx
    jb      1b
    movq    $0, AppDb_next_map(%r15)
    movq    $-1, AppDb_anchor_slot(%r15)
    movq    $0, AppDb_custody(%r15)
    movq    $0, (AppDb_custody + 8)(%r15)
    mov     (APP_ANCHOR + 32)(%rbx), %rax   # the Db from the anchor's slot
    mov     %rax, (APP_ANCHOR + NodeAnchor_history_slot)(%rbx)
    mov     (APP_OPTIONS + AppOptions_data_dir + 8)(%rbx), %r12
    test    %r12, %r12
    jz      9f
    orq     $NODE_FLAG_DB, APP_FLAGS(%rbx)
    movq    $DB_SEGMENT_SLOTS, (APP_NODE_ROOM + NodeRoom_db_slots)(%rbx)
    movq    $APP_DB_ROOTS, (APP_NODE_ROOM + NodeRoom_db_roots)(%rbx)
    xor     %eax, %eax                      # --archive: a state record each DB_ARCHIVE_DIFF slots
    mov     $DB_ARCHIVE_DIFF, %ecx
    cmpq    $0, (APP_OPTIONS + AppOptions_archive)(%rbx)
    cmovne  %rcx, %rax
    mov     %rax, (APP_ANCHOR + NodeAnchor_archive_slots)(%rbx)
    cmp     $APP_PATH_MAX, %r12
    ja      9f
    lea     APP_PATH(%rbx), %r13            # the directory's path
    mov     %r12, 16(%r13)
    mov     APP_ARGS(%rbx), %rsi
    add     (APP_OPTIONS + AppOptions_data_dir)(%rbx), %rsi
    lea     24(%r13), %rdi
    mov     %r12, %rdx
    call    lantern_copy
    mov     %r13, %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_mkdir
    ADDRESS %rdi, app_custody_name          # custody.bin: the anchor's custody_count and custody_slot
    mov     $app_custody_name_len, %esi
    lea     APP_PATH(%rbx), %rdx
    APP_MAKE_DB_FILE
    lea     APP_PATH(%rbx), %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_read_file
    cmpq    $0, AppDb_op(%r15)
    jne     9f
    cmpq    $16, (AppDb_op + 16)(%r15)
    jne     8f
    mov     (AppDb_op + 8)(%r15), %rcx      # the file's bytes, after the ByteList's 24
    mov     24(%rcx), %rax
    mov     %rax, (APP_ANCHOR + NodeAnchor_custody_count)(%rbx)
    mov     %rax, AppDb_custody(%r15)
    mov     32(%rcx), %rax
    mov     %rax, (APP_ANCHOR + NodeAnchor_custody_slot)(%rbx)
    mov     %rax, (AppDb_custody + 8)(%r15)
8:  lea     (AppDb_op + 8)(%r15), %rdi
    lea     (AppDb_op + 24)(%r15), %rsi
    CALL_GLOBAL lantern_shell_unmap_file
9:  LEAVE 0
END_FUNCTION lantern_app_db_start

/*
 * The custody_count and custody_slot of the NODE_ACT_DB_STATE rdi, when they are not those of
 * AppDb_custody: <dir>/custody.bin gets them, 16 bytes, synced, and AppDb_custody takes them; a
 * failure gives a cannot write line. rbp the action, r15 the AppDb. Locals: L a ByteList header,
 * L+24 a u64, L+32 a file.
 */
LOCAL_FUNCTION lantern_app_db_custody
    ENTER 48
    mov     %rdi, %rbp
    lea     APP_DB(%rbx), %r15
    mov     40(%rbp), %rax
    cmp     AppDb_custody(%r15), %rax
    jne     1f
    mov     48(%rbp), %rax
    cmp     (AppDb_custody + 8)(%r15), %rax
    je      99f
1:  ADDRESS %rdi, app_custody_name
    mov     $app_custody_name_len, %esi
    lea     APP_PATH(%rbx), %rdx
    APP_MAKE_DB_FILE
    movq    $1, (L + 24)(%rsp)
    lea     APP_PATH(%rbx), %rdi
    lea     (L + 24)(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_open
    cmpq    $0, AppDb_op(%r15)
    jne     90f
    mov     (AppDb_op + 8)(%r15), %rax
    mov     %rax, (L + 32)(%rsp)
    movq    $0, (L + 24)(%rsp)
    lea     (L + 32)(%rsp), %rdi
    lea     (L + 24)(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_truncate
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    lea     40(%rbp), %rax                  # the 16 bytes, a ByteList in place
    lea     L(%rsp), %rcx
    sub     %rcx, %rax
    movq    $24, L(%rsp)
    mov     %rax, (L + 8)(%rsp)
    movq    $16, (L + 16)(%rsp)
    lea     (L + 32)(%rsp), %rdi
    lea     L(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_append
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    lea     (L + 32)(%rsp), %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_sync
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    lea     (L + 32)(%rsp), %rdi
    CALL_GLOBAL lantern_shell_close
    mov     40(%rbp), %rax
    mov     %rax, AppDb_custody(%r15)
    mov     48(%rbp), %rax
    mov     %rax, (AppDb_custody + 8)(%r15)
99: LEAVE 48
89: mov     AppDb_op(%r15), %rax
    mov     %rax, (L + 24)(%rsp)
    lea     (L + 32)(%rsp), %rdi
    CALL_GLOBAL lantern_shell_close
    mov     (L + 24)(%rsp), %rax
    mov     %rax, AppDb_op(%r15)
90: mov     AppDb_op(%r15), %rax            # cannot write <path>: error <n>
    mov     %rax, (L + 24)(%rsp)
    AM_INC  db_failures
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    ADDRESS %rdi, app_m_write
    mov     $app_m_write_len, %esi
    APP_LINE_TEXT
    lea     APP_PATH(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_path
    ADDRESS %rdi, app_m_error
    mov     $app_m_error_len, %esi
    APP_LINE_TEXT
    mov     (L + 24)(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    LEAVE 48
END_FUNCTION lantern_app_db_custody

/* The path of segment rsi of blocks (rdi 0), sidecars (1) or states (2) in the data directory, <dir>/b<n>.seg, <dir>/s<n>.seg or <dir>/a<n>.seg: a ByteList at APP_PATH. rbp the kind, r12 the segment, r13 the next byte. Locals: L 24 digits. */
LOCAL_FUNCTION lantern_app_db_path
    ENTER 32
    mov     %rdi, %rbp
    mov     %rsi, %r12
    lea     APP_PATH(%rbx), %r13
    mov     (APP_OPTIONS + AppOptions_data_dir + 8)(%rbx), %rdx
    cmp     $(APP_PATH_MAX - 32), %rdx
    ja      8f
    mov     APP_ARGS(%rbx), %rsi
    add     (APP_OPTIONS + AppOptions_data_dir)(%rbx), %rsi
    lea     24(%r13), %rdi
    lea     24(%r13,%rdx), %r13
    call    lantern_copy
    movb    $0x2f, (%r13)                   # /
    movb    $0x62, %al                      # b
    test    %rbp, %rbp
    jz      1f
    movb    $0x73, %al                      # s
    cmp     $2, %rbp
    jne     1f
    movb    $0x61, %al                      # a
1:  movb    %al, 1(%r13)
    add     $2, %r13
    lea     (L + 24)(%rsp), %rcx            # the number's digits, from the last
    mov     %r12, %rax
    mov     $10, %r8d
2:  xor     %edx, %edx
    div     %r8
    add     $0x30, %dl
    dec     %rcx
    mov     %dl, (%rcx)
    test    %rax, %rax
    jnz     2b
    lea     (L + 24)(%rsp), %rdx
3:  cmp     %rdx, %rcx
    jae     4f
    mov     (%rcx), %al
    mov     %al, (%r13)
    inc     %rcx
    inc     %r13
    jmp     3b
4:  movl    $0x6765732e, (%r13)            # .seg
    add     $4, %r13
    lea     APP_PATH(%rbx), %rax
    lea     24(%rax), %rcx
    sub     %rcx, %r13
    mov     %r13, 16(%rax)
    LEAVE 32
8:  lea     APP_PATH(%rbx), %rax            # a count past the room: the shell gives its error
    movq    $(APP_PATH_MAX + 1), 16(%rax)
    LEAVE 32
END_FUNCTION lantern_app_db_path

/* NODE_ACT_DB_APPEND rdi: lantern_app_db_write of it with the table entry of its bytes. Locals: the action. */
LOCAL_FUNCTION lantern_app_db_append
    FRAME 48
    mov     %rdi, (%rsp)
    mov     16(%rdi), %rdi
    APP_FIND_BUF (0 + 16)
    test    %rax, %rax
    jz      9f
    mov     %rax, %rsi
    mov     (%rsp), %rdi
    call    lantern_app_db_write
9:  UNFRAME 48
END_FUNCTION lantern_app_db_append

/*
 * The record of a NODE_ACT_DB_APPEND rdi at the end of its segment file, with the bytes of the
 * table entry rsi: its DbRecord, its bytes and zero bytes to a multiple of 8. A file that is not
 * the open one of its kind opens, and is cut to the record's offset first. A failure gives a line
 * on the standard error, and the file closes, so the next record opens it again: rax = 0 written,
 * else 1. rbp the action, r12 the kind (0 blocks, 1 sidecars, 2 states), r13 the bytes' table
 * entry, r14 the file, r15 the AppDb. Locals: L a ByteList header, L+24 a u64, L+32 zero bytes.
 */
LOCAL_FUNCTION lantern_app_db_write
    ENTER 48
    mov     %rdi, %rbp
    mov     %rsi, %r13
    lea     APP_DB(%rbx), %r15
    mov     32(%rbp), %r12
    cmp     $2, %r12
    ja      88f
    lea     AppDb_file(%r15,%r12,8), %r14
    mov     AppDb_segment(%r15,%r12,8), %rax
    cmp     24(%rbp), %rax
    je      2f
    cmp     $-1, %rax                       # another file of the kind: it closes
    je      1f
    mov     %r14, %rdi
    CALL_GLOBAL lantern_shell_close
    movq    $-1, AppDb_segment(%r15,%r12,8)
1:  mov     %r12, %rdi                      # the segment's file, to append to, cut to the offset
    mov     24(%rbp), %rsi
    call    lantern_app_db_path
    movq    $1, (L + 24)(%rsp)
    lea     APP_PATH(%rbx), %rdi
    lea     (L + 24)(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_open
    cmpq    $0, AppDb_op(%r15)
    jne     90f
    mov     (AppDb_op + 8)(%r15), %rax
    mov     %rax, (%r14)
    mov     %r14, %rdi
    lea     40(%rbp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_truncate
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    mov     24(%rbp), %rax
    mov     %rax, AppDb_segment(%r15,%r12,8)
2:  lea     48(%rbp), %rax                  # the DbRecord: a ByteList of the action's 64 bytes
    lea     L(%rsp), %rcx
    sub     %rcx, %rax
    movq    $24, L(%rsp)
    mov     %rax, (L + 8)(%rsp)
    movq    $DbRecord__mem, (L + 16)(%rsp)
    mov     %r14, %rdi
    lea     L(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_append
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    mov     %r14, %rdi                      # the bytes
    mov     8(%r13), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_append
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    mov     8(%r13), %rax                   # zero bytes to a multiple of 8
    mov     16(%rax), %rax
    neg     %rax
    and     $7, %eax
    jz      99f
    movq    $0, (L + 32)(%rsp)
    movq    $24, L(%rsp)
    movq    $32, (L + 8)(%rsp)
    mov     %rax, (L + 16)(%rsp)
    mov     %r14, %rdi
    lea     L(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_append
    cmpq    $0, AppDb_op(%r15)
    jne     89f
99: xor     %eax, %eax
    LEAVE 48
88: mov     $1, %eax
    LEAVE 48
89: mov     %r14, %rdi                      # the file closes
    CALL_GLOBAL lantern_shell_close
    movq    $-1, AppDb_segment(%r15,%r12,8)
90: mov     AppDb_op(%r15), %rax            # cannot write <path>: error <n>
    mov     %rax, (L + 24)(%rsp)
    AM_INC  db_failures
    mov     %r12, %rdi
    mov     24(%rbp), %rsi
    call    lantern_app_db_path
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    ADDRESS %rdi, app_m_write
    mov     $app_m_write_len, %esi
    APP_LINE_TEXT
    lea     APP_PATH(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_path
    ADDRESS %rdi, app_m_error
    mov     $app_m_error_len, %esi
    APP_LINE_TEXT
    mov     (L + 24)(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    mov     $1, %eax
    LEAVE 48
END_FUNCTION lantern_app_db_write

/*
 * NODE_ACT_DB_ARCHIVE rdi (app.md): the state's SSZ bytes in new memory; above offset 0, the
 * diff of them against the record at offset 0 of the segment's file, in new memory too; the
 * record goes as a DB_APPEND's does, in the state segments' file; the memory is freed; then the
 * NODE_EV_DB_ARCHIVE of the segment, the offset and the record (kind 0 when none was written)
 * joins the next step's events. rbp the action, r12 the state's entry, r13 the full record's
 * ByteList, r14 the state's bytes, r15 the AppDb, S7 their size, S8 the diff, S9 its size, S10 1
 * once written. Locals: L the event (NODE_EV_DB_ARCHIVE_SIZE), L+112 an action of the kind's
 * record (16 to 127), L+240 a table entry, L+264 a ByteList header, L+288 a size, L+296 a fork.
 */
LOCAL_FUNCTION lantern_app_db_archive
    ENTER 336
    mov     %rdi, %rbp
    lea     APP_DB(%rbx), %r15
    xor     %r14d, %r14d
    movq    $0, S8(%rsp)
    movq    $0, S10(%rsp)
    movq    $NODE_EV_DB_ARCHIVE_SIZE, L(%rsp)   # the event, and the action of its record
    movq    $NODE_EV_DB_ARCHIVE, (L + 8)(%rsp)
    mov     24(%rbp), %rax
    mov     %rax, (L + 16)(%rsp)
    mov     %rax, (L + 112 + 24)(%rsp)
    mov     32(%rbp), %rax
    mov     %rax, (L + 24)(%rsp)
    mov     %rax, (L + 112 + 40)(%rsp)
    movq    $2, (L + 112 + 32)(%rsp)
    lea     (L + 112 + 48)(%rsp), %rdi
    lea     40(%rbp), %rsi
    mov     $DbRecord__mem, %edx
    call    lantern_copy
    mov     16(%rbp), %rdi                  # the state's SSZ bytes
    APP_FIND_BUF (L + 304)
    test    %rax, %rax
    jz      60f
    mov     %rax, %r12
    lea     (40 + DbRecord_slot)(%rbp), %rdi
    lea     APP_CONFIG(%rbx), %rsi
    lea     (L + 296)(%rsp), %rdx
    call    lantern_app_fork
    movq    $24, (L + 264)(%rsp)
    movq    $0, (L + 288)(%rsp)
    mov     (L + 296)(%rsp), %r10
    mov     8(%r12), %rdi
    SCRATCH %rsi
    lea     (L + 264)(%rsp), %rdx
    lea     (L + 288)(%rsp), %rcx
    FORK_CALL node_state_bytes
    mov     (L + 288)(%rsp), %rax
    cmp     $24, %rax
    jbe     60f
    mov     %rax, S7(%rsp)
    mov     %rax, %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      60f
    mov     %rax, %r14
    mov     S7(%rsp), %rax
    mov     %rax, (%r14)
    mov     (L + 296)(%rsp), %r10
    mov     8(%r12), %rdi
    SCRATCH %rsi
    mov     %r14, %rdx
    lea     (L + 288)(%rsp), %rcx
    FORK_CALL node_state_bytes
    test    %rax, %rax
    jnz     70f
    mov     %r14, (L + 248)(%rsp)           # the record's bytes: the state's at offset 0
    cmpq    $0, 32(%rbp)
    je      50f
    mov     24(%rbp), %rdi                  # else the diff against the full state at 0
    shl     $NODE_DB_SEGMENT_SHIFT, %rdi
    bts     $63, %rdi
    bts     $61, %rdi
    xor     %esi, %esi
    call    lantern_app_work_data
    cmp     $-1, %rax
    je      70f
    mov     8(%rax), %r13
    movq    $24, (L + 264)(%rsp)
    mov     %r13, %rdi
    mov     %r14, %rsi
    lea     (L + 264)(%rsp), %rdx
    lea     (L + 288)(%rsp), %rcx
    CALL_GLOBAL lantern_db_state_diff
    mov     (L + 288)(%rsp), %rax
    mov     %rax, S9(%rsp)
    mov     %rax, %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      70f
    mov     %rax, S8(%rsp)
    mov     S9(%rsp), %rcx
    mov     %rcx, (%rax)
    mov     %r13, %rdi
    mov     %r14, %rsi
    mov     %rax, %rdx
    lea     (L + 288)(%rsp), %rcx
    CALL_GLOBAL lantern_db_state_diff
    test    %rax, %rax
    jnz     70f
    mov     S8(%rsp), %rax
    mov     %rax, (L + 248)(%rsp)
50: mov     (L + 248)(%rsp), %rax           # the DbRecord: the ByteList header and length of the bytes
    mov     16(%rax), %rcx
    lea     24(%rcx), %rdx
    mov     %rdx, (L + 112 + 48 + DbRecord_bytes)(%rsp)
    movq    $24, (L + 112 + 48 + DbRecord_bytes + 8)(%rsp)
    mov     %rcx, (L + 112 + 48 + DbRecord_length)(%rsp)
    movq    $0, (L + 240)(%rsp)
    mov     (%rax), %rcx
    mov     %rcx, (L + 256)(%rsp)
    lea     (L + 112)(%rsp), %rdi
    lea     (L + 240)(%rsp), %rsi
    call    lantern_app_db_write
    test    %rax, %rax
    jnz     70f
    movq    $1, S10(%rsp)
70: mov     S8(%rsp), %rax                  # the memory goes
    test    %rax, %rax
    jz      71f
    mov     %rax, (L + 264)(%rsp)
    mov     S9(%rsp), %rax
    mov     %rax, (L + 272)(%rsp)
    lea     (L + 264)(%rsp), %rdi
    lea     (L + 272)(%rsp), %rsi
    CALL_GLOBAL lantern_shell_unmap
71: test    %r14, %r14
    jz      60f
    mov     %r14, (L + 264)(%rsp)
    mov     S7(%rsp), %rax
    mov     %rax, (L + 272)(%rsp)
    lea     (L + 264)(%rsp), %rdi
    lea     (L + 272)(%rsp), %rsi
    CALL_GLOBAL lantern_shell_unmap
60: lea     (L + 32)(%rsp), %rdi            # the event: the record, kind 0 when none
    lea     (L + 112 + 48)(%rsp), %rsi
    mov     $DbRecord__mem, %edx
    call    lantern_copy
    cmpq    $0, S10(%rsp)
    jne     61f
    movq    $0, (L + 32 + DbRecord_kind)(%rsp)
61: lea     L(%rsp), %rdi
    mov     $NODE_EV_DB_ARCHIVE_SIZE, %esi
    call    lantern_app_event_put
    LEAVE 336
END_FUNCTION lantern_app_db_archive

/*
 * NODE_ACT_DB_DROP rdi: the segment's file goes: the open file of its kind, when it is that
 * segment, closes; a map of it goes; then the file is deleted. r12 the action, r13 the kind (0
 * blocks, 1 sidecars), r14 the segment, r15 the AppDb, rbp a map, S7 the map key, S8 a map's index.
 */
LOCAL_FUNCTION lantern_app_db_drop
    ENTER 0
    mov     %rdi, %r12
    lea     APP_DB(%rbx), %r15
    mov     24(%r12), %r13
    and     $1, %r13d
    mov     16(%r12), %r14
    cmp     AppDb_segment(%r15,%r13,8), %r14    # the open file of its kind
    jne     1f
    lea     AppDb_file(%r15,%r13,8), %rdi
    CALL_GLOBAL lantern_shell_close
    movq    $-1, AppDb_segment(%r15,%r13,8)
1:  mov     %r13, %rax                      # its map
    shl     $62, %rax
    or      %r14, %rax
    mov     %rax, S7(%rsp)
    movq    $0, S8(%rsp)
2:  mov     S8(%rsp), %rax
    cmp     $APP_DB_MAP_COUNT, %rax
    jae     4f
    shl     $5, %rax
    lea     AppDb_maps(%r15,%rax), %rbp
    mov     (%rbp), %rax
    cmp     S7(%rsp), %rax
    jne     3f
    cmpq    $0, 8(%rbp)
    je      21f
    lea     8(%rbp), %rdi
    lea     24(%rbp), %rsi
    CALL_GLOBAL lantern_shell_unmap_file
21: movq    $-1, (%rbp)
    movq    $0, 8(%rbp)
3:  incq    S8(%rsp)
    jmp     2b
4:  mov     %r13, %rdi                      # the file
    mov     %r14, %rsi
    call    lantern_app_db_path
    lea     APP_PATH(%rbx), %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_remove
    LEAVE 0
END_FUNCTION lantern_app_db_drop

/* Check the record at a 44-bit BufferId offset. Read its ByteList
 * header only if it fits in the mapping. Publish the ByteList offset,
 * or zero so the caller can retry with a fresh mapping. */
LOCAL_FUNCTION lantern_app_db_record
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r8
    mov     8(%rdi), %r9
    xor     %ecx, %ecx
    mov     %r8, %rax
    add     $DbRecord__mem, %rax
    cmp     %rax, %r9
    jb      8f
    sub     %rax, %r9
    mov     %rsi, %rax
    add     %r8, %rax
    mov     DbRecord_length(%rax), %r10
    cmp     %r10, %r9
    jb      8f
    mov     DbRecord_bytes(%rax), %r9
    mov     (DbRecord_bytes + 8)(%rax), %r11
    sub     %r10, %r9
    sub     $24, %r9
    sub     $24, %r11
    or      %r11, %r9
    jne     8f
    mov     %r8, %rcx
    add     $DbRecord_bytes, %rcx
8:  mov     %rcx, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_db_record

/*
 * rax = the table entry of a work's data BufferId rdi as lantern_app_work_entry gives; for a
 * NODE_DB_REF, the AppDb's view entry rsi (0 data, 1 state_b) of its record in the segment, mapped
 * again when the file grew past the map, or 2^64 - 1 when the record is not there. rbp the kind
 * (0 blocks, 1 sidecars, 2 states), r12 the segment, r13 the offset, r14 a map, r15 the AppDb, S7
 * the map's key, S8 the view.
 */
LOCAL_FUNCTION lantern_app_work_data
    ENTER 32
    bt      $63, %rdi
    jc      1f
    APP_WORK_LOOKUP L
    LEAVE 32
1:  lea     APP_DB(%rbx), %r15
    lea     (APP_DB + AppDb_view)(%rbx), %rax
    imul    $48, %rsi, %rsi
    add     %rsi, %rax
    mov     %rax, S8(%rsp)
    mov     %rdi, %rbp
    shr     $62, %rbp
    and     $1, %ebp
    bt      $61, %rdi
    jnc     11f
    test    %rbp, %rbp                      # both kinds: none
    jnz     8f
    mov     $2, %ebp
11: mov     %rdi, %r12
    shr     $NODE_DB_SEGMENT_SHIFT, %r12
    and     $0x1ffff, %r12d
    mov     %rdi, %r13
    shl     $20, %r13
    shr     $20, %r13
    mov     %rbp, %rax
    shl     $62, %rax
    or      %r12, %rax
    mov     %rax, S7(%rsp)
    xor     %ecx, %ecx                      # the map of the segment
2:  cmp     $APP_DB_MAP_COUNT, %rcx
    jae     5f
    mov     %rcx, %rdx
    shl     $5, %rdx
    lea     AppDb_maps(%r15,%rdx), %r14
    cmp     (%r14), %rax
    je      3f
    inc     %rcx
    jmp     2b
3:  mov     8(%r14), %rsi
    test    %rsi, %rsi
    jz      6f
    test    $7, %r13
    jnz     8f
    mov     16(%r14), %rax
    mov     %r13, L(%rsp)
    mov     %rax, (L + 8)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_app_db_record
    mov     (L + 16)(%rsp), %rcx
    test    %rcx, %rcx
    jz      6f
    add     8(%r14), %rcx
    mov     S8(%rsp), %rax
    mov     %rcx, 8(%rax)
    jmp     9f
5:  mov     AppDb_next_map(%r15), %rcx      # else the next entry in turn
    lea     1(%rcx), %rax
    and     $(APP_DB_MAP_COUNT - 1), %eax
    mov     %rax, AppDb_next_map(%r15)
    shl     $5, %rcx
    lea     AppDb_maps(%r15,%rcx), %r14
6:  cmpq    $0, 8(%r14)                     # its old map goes
    je      7f
    lea     8(%r14), %rdi
    lea     24(%r14), %rsi
    CALL_GLOBAL lantern_shell_unmap_file
7:  movq    $-1, (%r14)
    movq    $0, 8(%r14)
    mov     %rbp, %rdi
    mov     %r12, %rsi
    call    lantern_app_db_path
    lea     APP_PATH(%rbx), %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_map_file
    cmpq    $0, AppDb_op(%r15)
    jne     8f
    mov     (AppDb_op + 8)(%r15), %rax
    test    %rax, %rax
    jz      8f
    mov     %rax, 8(%r14)
    mov     S7(%rsp), %rax
    mov     %rax, (%r14)
    mov     (AppDb_op + 16)(%r15), %rax
    mov     %rax, 16(%r14)
    mov     (AppDb_op + 24)(%r15), %rax
    mov     %rax, 24(%r14)
    mov     8(%r14), %rsi
    test    %rsi, %rsi
    jz      8f
    test    $7, %r13
    jnz     8f
    mov     16(%r14), %rax
    mov     %r13, L(%rsp)
    mov     %rax, (L + 8)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_app_db_record
    mov     (L + 16)(%rsp), %rcx
    test    %rcx, %rcx
    jz      8f
    add     8(%r14), %rcx
    mov     S8(%rsp), %rax
    mov     %rcx, 8(%rax)
    jmp     9f
8:  mov     $-1, %rax
9:  LEAVE 32
END_FUNCTION lantern_app_work_data

/* (args, dir, name, suffix, path) -> status. */
LOCAL_FUNCTION lantern_app_db_file
    UNWIND_END_PROLOGUE
    APP_JOIN_PATH
END_FUNCTION lantern_app_db_file

/* rax = 1 when the block segment rdi's file is there (it opens to read), else 0. r15 the AppDb. Locals: L the mode. */
LOCAL_FUNCTION lantern_app_db_exists
    ENTER 16
    lea     APP_DB(%rbx), %r15
    mov     %rdi, %rsi
    xor     %edi, %edi
    call    lantern_app_db_path
    movq    $0, L(%rsp)
    lea     APP_PATH(%rbx), %rdi
    lea     L(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_open
    cmpq    $0, AppDb_op(%r15)
    jne     8f
    lea     (AppDb_op + 8)(%r15), %rdi
    CALL_GLOBAL lantern_shell_close
    mov     $1, %eax
    LEAVE 16
8:  xor     %eax, %eax
    LEAVE 16
END_FUNCTION lantern_app_db_exists

/* Last and first segments in, history_slot and slot capacity out. */
LOCAL_FUNCTION lantern_app_db_history
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    sub     %rcx, %rax
    add     $2, %rax
    shl     $DB_SEGMENT_SHIFT, %rcx
    shl     $DB_SEGMENT_SHIFT, %rax
    mov     %rcx, (%rsi)
    mov     %rax, 8(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_db_history

/* Compare slots with saturating (roots - slots) to avoid doubling overflow. */
LOCAL_FUNCTION lantern_app_db_fit
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    xor     %r8d, %r8d
    mov     $2, %r9d
    mov     8(%rdi), %rdx
    sub     %rdx, %rax
    cmovb   %r8, %rax
    cmp     %rax, %rdx
    cmovb   %r8, %r9
    mov     $1, %r8d
    mov     16(%rdi), %rax
    cmp     %rax, %rdx
    cmovb   %r8, %r9
    mov     %r9, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_db_fit

/*
 * For a start from anchor.ssz: each segment file there, the blocks' then the sidecars', from
 * the segment of history_slot to the end of the Db's room, goes to lantern_node_db_scan; a file
 * with bytes after its last whole record is cut there: rax = 0, or 2 after a line on the standard
 * error. rbp the kind, r12 the segment, r13 the end, r14 a status, r15 the AppDb. Locals: L a
 * ByteList header, L+24 valid, L+32 the segment, L+40 the kind, L+48 the file's size or a mode,
 * L+56 a file.
 */
LOCAL_FUNCTION lantern_app_db_scan_all
    ENTER 64
    lea     APP_DB(%rbx), %r15
    mov     (APP_ANCHOR + NodeAnchor_history_slot)(%rbx), %rax
    shr     $DB_SEGMENT_SHIFT, %rax
    mov     (APP_NODE_ROOM + NodeRoom_db_slots)(%rbx), %r13
    shr     $DB_SEGMENT_SHIFT, %r13
    add     %rax, %r13
    xor     %ebp, %ebp
1:  mov     (APP_ANCHOR + NodeAnchor_history_slot)(%rbx), %r12
    shr     $DB_SEGMENT_SHIFT, %r12
2:  cmp     %r13, %r12
    jae     7f
    mov     %rbp, %rdi
    mov     %r12, %rsi
    call    lantern_app_db_path
    lea     APP_PATH(%rbx), %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_map_file
    cmpq    $0, AppDb_op(%r15)
    jne     6f                              # not there
    mov     (AppDb_op + 8)(%r15), %rax
    test    %rax, %rax
    jz      6f                              # empty
    lea     L(%rsp), %rcx                   # its bytes: a ByteList of the map
    sub     %rcx, %rax
    movq    $24, L(%rsp)
    mov     %rax, (L + 8)(%rsp)
    mov     (AppDb_op + 16)(%r15), %rax
    mov     %rax, (L + 16)(%rsp)
    mov     %rax, (L + 48)(%rsp)
    mov     %r12, (L + 32)(%rsp)
    mov     %rbp, (L + 40)(%rsp)
    mov     APP_NODE(%rbx), %rdi
    lea     (L + 32)(%rsp), %rsi
    lea     (L + 40)(%rsp), %rdx
    lea     L(%rsp), %rcx
    lea     (L + 24)(%rsp), %r8
    CALL_GLOBAL lantern_node_db_scan
    mov     %rax, %r14
    lea     (AppDb_op + 8)(%r15), %rdi
    lea     (AppDb_op + 24)(%r15), %rsi
    CALL_GLOBAL lantern_shell_unmap_file
    test    %r14, %r14
    jnz     8f
    mov     (L + 24)(%rsp), %rax            # bytes after the last whole record: the file is cut there
    cmp     (L + 48)(%rsp), %rax
    jae     6f
    movq    $1, (L + 48)(%rsp)
    lea     APP_PATH(%rbx), %rdi
    lea     (L + 48)(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_open
    cmpq    $0, AppDb_op(%r15)
    jne     6f
    mov     (AppDb_op + 8)(%r15), %rax
    mov     %rax, (L + 56)(%rsp)
    lea     (L + 56)(%rsp), %rdi
    lea     (L + 24)(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_truncate
    lea     (L + 56)(%rsp), %rdi
    CALL_GLOBAL lantern_shell_close
6:  inc     %r12
    jmp     2b
7:  inc     %rbp
    cmp     $3, %rbp
    jb      1b
    xor     %eax, %eax
    LEAVE 64
8:  lea     APP_PATH(%rbx), %rax            # <path>: status <n>
    lea     24(%rax), %rdi
    mov     16(%rax), %rsi
    mov     %r14, %rdx
    call    lantern_app_fail_status
    LEAVE 64
END_FUNCTION lantern_app_db_scan_all

/*
 * NODE_ACT_DB_STATE rdi of a block at the first slot of its epoch (the anchor of
 * get_forkchoice_store), above the slot of the last anchor this run wrote: the open segment files are synced; <dir>/anchor.tmp gets two ByteLists, the second at the
 * first multiple of 8 after the first: the state's SSZ bytes, then those of its block's message;
 * it is synced and renamed over <dir>/anchor.ssz, and the directory is synced. A failure gives a
 * line on the standard error. rbp the action, r12 the state's entry, r13 the block's entry, r14
 * the state's ByteList, r15 the AppDb, S7 its size. Locals: L a ByteList header, L+24 a u64, L+32
 * zero bytes, L+40 a size, L+48 the fork, L+56 the file, L+64 the message's ByteList header, L+88
 * the microseconds at the start. A written anchor joins db_anchors, and its run time anchor_seconds.
 */
LOCAL_FUNCTION lantern_app_db_state
    ENTER 128
    mov     %rdi, %rbp
    lea     APP_DB(%rbx), %r15
    xor     %r14d, %r14d
    testq   $(SLOTS_PER_EPOCH - 1), 32(%rbp)  # a block at the first slot of its epoch only
    jnz     99f
    mov     AppDb_anchor_slot(%r15), %rax   # above the last anchor written: 2^64 - 1 is none
    inc     %rax
    cmp     %rax, 32(%rbp)
    jb      99f
    call    lantern_app_met_us
    mov     %rax, (L + 88)(%rsp)
    mov     16(%rbp), %rdi
    APP_FIND_BUF (L + 96)
    test    %rax, %rax
    jz      99f
    mov     %rax, %r12
    mov     24(%rbp), %rdi
    APP_FIND_BUF (L + 96)
    test    %rax, %rax
    jz      99f
    mov     %rax, %r13
    cmpq    $-1, AppDb_segment(%r15)        # the open segment files are synced
    je      2f
    lea     AppDb_file(%r15), %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_sync
2:  cmpq    $-1, (AppDb_segment + 8)(%r15)
    je      22f
    lea     (AppDb_file + 8)(%r15), %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_sync
22: cmpq    $-1, (AppDb_segment + 16)(%r15)
    je      3f
    lea     (AppDb_file + 16)(%r15), %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_sync
3:  lea     32(%rbp), %rdi
    lea     APP_CONFIG(%rbx), %rsi
    lea     (L + 48)(%rsp), %rdx
    call    lantern_app_fork
    movq    $24, L(%rsp)
    movq    $0, (L + 40)(%rsp)
    mov     (L + 48)(%rsp), %r10
    mov     8(%r12), %rdi
    SCRATCH %rsi
    lea     L(%rsp), %rdx
    lea     (L + 40)(%rsp), %rcx
    FORK_CALL node_state_bytes
    mov     (L + 40)(%rsp), %rax
    cmp     $24, %rax
    jbe     99f
    mov     %rax, S7(%rsp)
    mov     %rax, %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      99f
    mov     %rax, %r14
    mov     S7(%rsp), %rax
    mov     %rax, (%r14)
    mov     (L + 48)(%rsp), %r10
    mov     8(%r12), %rdi
    SCRATCH %rsi
    mov     %r14, %rdx
    lea     (L + 40)(%rsp), %rcx
    FORK_CALL node_state_bytes
    test    %rax, %rax
    jnz     98f
    ADDRESS %rdi, app_anchor_tmp_name       # anchor.tmp, cut to 0
    mov     $app_anchor_tmp_name_len, %esi
    lea     APP_PATH(%rbx), %rdx
    APP_MAKE_DB_FILE
    movq    $1, (L + 24)(%rsp)
    lea     APP_PATH(%rbx), %rdi
    lea     (L + 24)(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_open
    cmpq    $0, AppDb_op(%r15)
    jne     90f
    mov     (AppDb_op + 8)(%r15), %rax
    mov     %rax, (L + 56)(%rsp)
    movq    $0, (L + 24)(%rsp)
    lea     (L + 56)(%rsp), %rdi
    lea     (L + 24)(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_truncate
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    lea     L(%rsp), %rcx                   # the state's ByteList, its header and bytes
    mov     %r14, %rax
    sub     %rcx, %rax
    movq    $24, L(%rsp)
    mov     %rax, (L + 8)(%rsp)
    mov     S7(%rsp), %rax
    mov     %rax, (L + 16)(%rsp)
    lea     (L + 56)(%rsp), %rdi
    lea     L(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_append
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    mov     S7(%rsp), %rax                  # zero bytes to a multiple of 8
    neg     %rax
    and     $7, %eax
    jz      4f
    movq    $0, (L + 32)(%rsp)
    movq    $24, L(%rsp)
    movq    $32, (L + 8)(%rsp)
    mov     %rax, (L + 16)(%rsp)
    lea     (L + 56)(%rsp), %rdi
    lea     L(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_append
    cmpq    $0, AppDb_op(%r15)
    jne     89f
4:  mov     8(%r13), %r8                    # the message's ByteList: its header, then its bytes, from 100 of the SignedBeaconBlock
    mov     16(%r8), %rax
    sub     $100, %rax
    mov     %rax, (L + 80)(%rsp)
    add     $24, %rax
    mov     %rax, (L + 64)(%rsp)
    movq    $24, (L + 72)(%rsp)
    movq    $24, L(%rsp)
    movq    $64, (L + 8)(%rsp)
    movq    $24, (L + 16)(%rsp)
    lea     (L + 56)(%rsp), %rdi
    lea     L(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_append
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    mov     8(%r13), %r8
    mov     8(%r8), %rax
    lea     100(%r8,%rax), %rax
    lea     L(%rsp), %rcx
    sub     %rcx, %rax
    movq    $24, L(%rsp)
    mov     %rax, (L + 8)(%rsp)
    mov     16(%r8), %rax
    sub     $100, %rax
    mov     %rax, (L + 16)(%rsp)
    lea     (L + 56)(%rsp), %rdi
    lea     L(%rsp), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_append
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    lea     (L + 56)(%rsp), %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_sync
    cmpq    $0, AppDb_op(%r15)
    jne     89f
    lea     (L + 56)(%rsp), %rdi
    CALL_GLOBAL lantern_shell_close
    ADDRESS %rdi, app_anchor_name           # over anchor.ssz, and the directory synced
    mov     $app_anchor_name_len, %esi
    lea     APP_PATH2(%rbx), %rdx
    APP_MAKE_DB_FILE
    lea     APP_PATH(%rbx), %rdi
    lea     APP_PATH2(%rbx), %rsi
    lea     AppDb_op(%r15), %rdx
    CALL_GLOBAL lantern_shell_rename
    cmpq    $0, AppDb_op(%r15)
    jne     90f
    ADDRESS %rdi, app_anchor_name
    xor     %esi, %esi
    lea     APP_PATH(%rbx), %rdx
    APP_MAKE_DB_FILE
    lea     APP_PATH(%rbx), %rdi
    lea     AppDb_op(%r15), %rsi
    CALL_GLOBAL lantern_shell_sync_dir
    mov     32(%rbp), %rax
    mov     %rax, AppDb_anchor_slot(%r15)
    AM_INC  db_anchors
    call    lantern_app_met_us                      # its run time
    sub     (L + 88)(%rsp), %rax
    mov     %rax, %rdx
    mov     $AppMetrics_anchor_seconds, %edi
    mov     $METRIC_BOUNDS_DEFAULT, %esi
    APP_OBSERVE 96
    jmp     98f
89: lea     (L + 56)(%rsp), %rdi            # the file closes
    CALL_GLOBAL lantern_shell_close
90: mov     AppDb_op(%r15), %rax            # cannot write <path>: error <n>
    mov     %rax, (L + 24)(%rsp)
    AM_INC  db_failures
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    ADDRESS %rdi, app_m_write
    mov     $app_m_write_len, %esi
    APP_LINE_TEXT
    lea     APP_PATH(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_path
    ADDRESS %rdi, app_m_error
    mov     $app_m_error_len, %esi
    APP_LINE_TEXT
    mov     (L + 24)(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
98: test    %r14, %r14                      # the bytes' memory goes back
    jz      99f
    mov     %r14, (L + 24)(%rsp)
    mov     S7(%rsp), %rax
    mov     %rax, (L + 40)(%rsp)
    lea     (L + 24)(%rsp), %rdi
    lea     (L + 40)(%rsp), %rsi
    CALL_GLOBAL lantern_shell_unmap
99: LEAVE 128
END_FUNCTION lantern_app_db_state

/* Work references distinguish an absent id (zero), a missing id (-1)
 * and a live buffer (one plus its record index). */
LOCAL_FUNCTION lantern_app_work_entry
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
    cmpq    $0, (%rsi)
    je      4f
1:  cmp     8(%rsi), %rax
    jae     2f
    mov     (%rdi), %rcx
    cmp     (%rsi), %rcx
    je      3f
    add     16(%rsi), %rdi
    add     $(1), %rax
    jmp     1b
2:  mov     $-2, %rax
3:  add     $1, %rax
4:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_work_entry

/*
 * Before the actions of a step (app.md): the beacon_attestation messages of its GOSSIP works, their
 * signatures checked at once on the pool into the PubkeyCache's SigTable, which the works' checks
 * then read. Only with a PubkeyCache and workers. rbp the next action, r12 the end, r13 data, r14 the
 * SigTable, r15 the first action. Locals: L the entries, L+8 the head, L+16 a ShellJob.
 */
LOCAL_FUNCTION lantern_app_sigs
    ENTER 48
    mov     (APP_CONFIG + CONFIG_PUBKEY_CACHE)(%rbx), %rax
    test    %rax, %rax
    jz      99f
    cmpq    $0, (APP_THREADS + ShellPool_workers)(%rbx)
    je      99f
    lea     PUBKEY_SIGS(%rax), %r14
    movq    $0, SigTable_used(%r14)
    mov     APP_ACTIONS(%rbx), %rbp
    mov     16(%rbp), %r12
    add     $24, %rbp
    add     %rbp, %r12
    mov     %rbp, %r15
    movq    $0, L(%rsp)
1:  cmp     %r12, %rbp
    jae     5f
    cmpq    $NODE_ACT_WORK, 8(%rbp)
    jne     4f
    cmpq    $NODE_WORK_GOSSIP, NodeAction_work_kind(%rbp)
    jne     4f
    movzbl  NodeAction_arg(%rbp), %eax
    cmp     $GOSSIP_BEACON_ATTESTATION, %eax
    jne     4f
    mov     SigTable_used(%r14), %rax       # room for an entry of one key
    add     $SIG_ENTRY_ONE, %rax
    cmp     SigTable_room(%r14), %rax
    ja      5f
    mov     NodeAction_data(%rbp), %r13     # its bytes: the BYTES_PUT of its id before it
    test    %r13, %r13
    jz      4f
    mov     %r15, %rcx
2:  cmp     %rbp, %rcx
    jae     4f
    cmpq    $NODE_ACT_BYTES_PUT, 8(%rcx)
    jne     3f
    cmp     16(%rcx), %r13
    je      31f
3:  add     (%rcx), %rcx
    jmp     2b
31: lea     24(%rcx), %r13
    mov     NodeAction_state_a(%rbp), %rdi  # the head
    APP_WORK_LOOKUP (L + 16)
    cmp     $-1, %rax
    je      4f
    test    %rax, %rax
    jz      4f
    mov     8(%rax), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     APP_NODE(%rbx), %rdi
    mov     APP_STORE(%rbx), %rsi
    mov     (L + 8)(%rsp), %rdx
    mov     %r13, %rcx
    SCRATCH %r8
    mov     SigTable_used(%r14), %r9
    lea     SigTable_entries(%r14,%r9), %r9
    CALL_GLOBAL lantern_node_sig_input
    test    %rax, %rax
    jnz     4f
    test    %rdx, %rdx
    jz      4f
    addq    $SIG_ENTRY_ONE, SigTable_used(%r14)
    incq    L(%rsp)
4:  add     (%rbp), %rbp
    jmp     1b
5:  mov     L(%rsp), %rcx                   # two or more: the jobs
    cmp     $2, %rcx
    jb      99f
    mov     (APP_THREADS + ShellPool_workers)(%rbx), %rax
    inc     %rax
    cmp     %rcx, %rax
    cmova   %rcx, %rax
    mov     $APP_SIG_JOBS, %ecx
    cmp     %rcx, %rax
    cmova   %rcx, %rax
    lea     APP_SIGS(%rbx), %rcx
    mov     %r14, (%rcx)
    mov     %rax, 8(%rcx)
    lea     lantern_app_sig_job(%rip), %rdx
    mov     %rdx, (L + 16)(%rsp)
    mov     %rcx, (L + 24)(%rsp)
    mov     %rax, (L + 32)(%rsp)
    lea     APP_THREADS(%rbx), %rdi
    lea     (L + 16)(%rsp), %rsi
    CALL_GLOBAL lantern_shell_pool_run
99: LEAVE 48
END_FUNCTION lantern_app_sigs

/*
 * A job of lantern_app_sigs: of the APP_SIGS record rdi (the SigTable, the jobs n, then n scratches of
 * APP_SIG_SCRATCH bytes), each entry k with k mod n = rsi: crypto_bls_verify of its key, message and
 * signature into its valid. rbx the record, rbp the job, r12 the next entry, r13 the end, r14 k, r15 the
 * scratch. Locals: L n.
 */
LOCAL_FUNCTION lantern_app_sig_job
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     (%rbx), %rax
    mov     8(%rbx), %rcx
    mov     %rcx, L(%rsp)
    lea     SigTable_entries(%rax), %r12
    mov     SigTable_used(%rax), %r13
    add     %r12, %r13
    imul    $APP_SIG_SCRATCH, %rbp, %r15
    lea     16(%rbx,%r15), %r15
    xor     %r14d, %r14d
1:  cmp     %r13, %r12
    jae     9f
    mov     %r14, %rax
    xor     %edx, %edx
    divq    L(%rsp)
    cmp     %rbp, %rdx
    jne     2f
    movq    $APP_SIG_SCRATCH, (%r15)
    lea     SigEntry_key(%r12), %rdi
    lea     SigEntry_message(%r12), %rsi
    lea     SigEntry_signature(%r12), %rdx
    mov     %r15, %rcx
    lea     SigEntry_valid(%r12), %r8
    CALL_GLOBAL crypto_bls_verify
2:  mov     SigEntry_keys(%r12), %rax
    imul    $48, %rax, %rax
    lea     SigEntry_key(%r12,%rax), %r12
    inc     %r14
    jmp     1b
9:  xor     %eax, %eax
    LEAVE 16
END_FUNCTION lantern_app_sig_job

/*
 * The actions of the step, in order: BYTES_PUT, STATE_COPY, STATE_FREE and BYTES_FREE on the
 * BufferId table, WORK by lantern_app_work. rbp the next action, r12 the end, r13 its size, r14 an entry.
 */
LOCAL_FUNCTION lantern_app_actions
    ENTER 32
    call    lantern_app_sigs                # the gossip signatures at once, first
    mov     APP_ACTIONS(%rbx), %rbp
    mov     16(%rbp), %r12
    add     $24, %rbp
    add     %rbp, %r12
1:  cmp     %r12, %rbp
    jae     9f
    mov     (%rbp), %r13
    mov     8(%rbp), %rax
    cmp     $NODE_ACT_DB_APPEND, %rax
    jne     11f
    mov     16(%rbp), %rdi                  # the metrics: the record and its bytes, by kind
    APP_FIND_BUF (L + 0)
    mov     32(%rbp), %rdx
    and     $1, %edx
    incq    (APP_METRICS + AppMetrics_db_records)(%rbx,%rdx,8)
    test    %rax, %rax
    jz      190f
    mov     16(%rax), %rcx
    add     %rcx, (APP_METRICS + AppMetrics_db_bytes)(%rbx,%rdx,8)
190: mov    %rbp, %rdi                      # DB_APPEND: the record in its segment file
    call    lantern_app_db_append
    jmp     8f
11: cmp     $NODE_ACT_DB_DROP, %rax
    jne     12f
    AM_INC  db_drops
    mov     %rbp, %rdi                      # DB_DROP: the segment's file goes
    call    lantern_app_db_drop
    jmp     8f
12: cmp     $NODE_ACT_DB_STATE, %rax
    jne     120f
    mov     %rbp, %rdi                      # DB_STATE: custody.bin, anchor.ssz
    call    lantern_app_db_custody
    mov     %rbp, %rdi
    call    lantern_app_db_state
    jmp     8f
120: cmp    $NODE_ACT_DB_ARCHIVE, %rax
    jne     10f
    incq    (APP_METRICS + AppMetrics_db_records + 16)(%rbx)
    mov     %rbp, %rdi                      # DB_ARCHIVE: a state record
    call    lantern_app_db_archive
    jmp     8f
10: cmp     $NODE_ACT_STATE_BYTES, %rax
    jne     13f
    mov     %rbp, %rdi                      # STATE_BYTES: the state's SSZ bytes
    call    lantern_app_state_bytes
    jmp     8f
13: cmp     $NODE_ACT_BYTES_PUT, %rax
    jne     131f
    lea     24(%rbp), %rdi                  # BYTES_PUT: a copy of the ByteList
    mov     24(%rbp), %rsi
    call    lantern_app_dup
    test    %rax, %rax
    jz      8f
    mov     %rax, %rsi
    mov     16(%rbp), %rdi
    mov     24(%rbp), %rdx
    call    lantern_app_buf_add
    jmp     8f
131: cmp    $NODE_ACT_BYTES_NEW, %rax
    jne     132f
    mov     24(%rbp), %rdi                  # BYTES_NEW: a ByteList of the size, its bytes zero
    call    lantern_app_map
    test    %rax, %rax
    jz      8f
    mov     24(%rbp), %rcx
    mov     %rcx, (%rax)
    movq    $24, 8(%rax)
    sub     $24, %rcx
    mov     %rcx, 16(%rax)
    mov     %rax, %rsi
    mov     16(%rbp), %rdi
    mov     24(%rbp), %rdx
    call    lantern_app_buf_add
    jmp     8f
132: cmp    $NODE_ACT_BYTES_JOIN, %rax
    jne     2f
    mov     %rbp, %rdi                      # BYTES_JOIN: the ByteLists of the ids, one after another
    call    lantern_app_bytes_join
    jmp     8f
2:  cmp     $NODE_ACT_STATE_COPY, %rax
    jne     3f
    mov     16(%rbp), %rdi                  # STATE_COPY: a copy of the source buffer
    APP_FIND_BUF (L + 0)
    test    %rax, %rax
    jz      8f
    mov     %rax, %r14
    mov     8(%r14), %rdi
    mov     16(%r14), %rsi
    call    lantern_app_dup
    test    %rax, %rax
    jz      8f
    mov     %rax, %rsi
    mov     24(%rbp), %rdi
    mov     16(%r14), %rdx
    call    lantern_app_buf_add
    jmp     8f
3:  cmp     $NODE_ACT_STATE_FREE, %rax
    je      31f
    cmp     $NODE_ACT_BYTES_FREE, %rax
    jne     4f
31: mov     16(%rbp), %rdi                  # STATE_FREE, BYTES_FREE
    APP_FIND_BUF (L + 0)
    test    %rax, %rax
    jz      8f
    mov     8(%rax), %rcx
    mov     %rcx, L+8(%rsp)
    mov     16(%rax), %rcx
    mov     %rcx, L+16(%rsp)
    mov     APP_BUFS(%rbx), %rdx
    sub     %rdx, %rax
    mov     %rax, L(%rsp)
    lea     L(%rsp), %rdi
    lea     (APP_BUFS + 8)(%rbx), %rsi
    call    lantern_app_buf_drop
    test    %rax, %rax
    jnz     8f
    lea     L+8(%rsp), %rdi
    lea     L+16(%rsp), %rsi
    CALL_GLOBAL lantern_shell_unmap
    jmp     8f
4:  cmp     $NODE_ACT_WORK, %rax
    jne     5f
    mov     %rbp, %rdi
    call    lantern_app_work
    jmp     8f
5:  cmp     $NODE_ACT_ENGINE, %rax
    jne     51f
    mov     %rbp, %rdi
    call    lantern_app_engine_request
    jmp     8f
51: cmp     $NODE_ACT_BUILDER, %rax
    jne     6f
    mov     %rbp, %rdi
    call    lantern_app_builder_request
    jmp     8f
6:  cmp     $NODE_ACT_DISCV5, %rax
    jne     7f
    AM_INC  lookups
    mov     (24 + 8)(%rbp), %rax            # DISCV5: its events join discv5's
    lea     24(%rbp,%rax), %rdi
    mov     (24 + 16)(%rbp), %rsi
    APP_DV_PUT
    jmp     8f
7:  cmp     $NODE_ACT_P2P_LIST, %rax
    jne     71f
    mov     APP_SHELL(%rbx), %rdi           # P2P_LIST: the shell requests of libp2p
    lea     16(%rbp), %rsi
    mov     APP_SHELL_EVENTS(%rbx), %rdx
    CALL_GLOBAL libp2p_shell_perform
    jmp     8f
71: cmp     $NODE_ACT_API_SEND, %rax
    je      72f
    cmp     $NODE_ACT_API_CLOSE, %rax
    jne     8f
72: mov     %rbp, %rdi                      # API_SEND, API_CLOSE: to the Beacon API's connection
    call    lantern_app_api_action
8:  add     %r13, %rbp
    jmp     1b
9:  call    lantern_app_api_flush                   # the answers go out now
    LEAVE 32
END_FUNCTION lantern_app_actions

/*
 * lantern_node_step with the events of the App and the libp2p state rdi and Tick rsi (both 0 with
 * no network), again with a larger node and actions while it asks for them; then the accepted
 * events leave the queue and the actions run. rbp p2p, r12 tick, r13 the tries, r14 a size.
 */
LOCAL_FUNCTION lantern_app_step
    ENTER 16
    mov     %rdi, %rbp
    mov     %rsi, %r12
    xor     %r13d, %r13d
1:  call    lantern_app_met_us                      # the step's run time (app.md, the metrics)
    mov     %rax, APP_MET_T1(%rbx)
    mov     APP_ACTIONS(%rbx), %rax
    movq    $24, 8(%rax)
    movq    $0, 16(%rax)
    sub     $16, %rsp                       # the seventh and eighth arguments: actions, result
    mov     %rax, (%rsp)
    lea     APP_RESULT(%rbx), %rax
    mov     %rax, 8(%rsp)
    mov     APP_NODE(%rbx), %rdi
    mov     APP_STORE(%rbx), %rsi
    mov     %rbp, %rdx
    mov     %r12, %rcx
    mov     APP_EVENTS(%rbx), %r8
    SCRATCH %r9
    CALL_GLOBAL lantern_node_step
    add     $16, %rsp
    mov     %rax, APP_MET_ST(%rbx)
    call    lantern_app_met_us
    sub     APP_MET_T1(%rbx), %rax
    mov     %rax, %rdx
    mov     $AppMetrics_step_seconds, %edi
    mov     $METRIC_BOUNDS_WORK, %esi
    APP_OBSERVE 0
    mov     APP_MET_ST(%rbx), %rax
    test    %rax, %rax
    jz      3f
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    jne     2f
    inc     %r13
    cmp     $APP_STEP_TRIES, %r13
    jae     21f
    mov     (APP_RESULT + NodeStepResult_short)(%rbx), %rax  # the buffer short of room grows
    cmp     $NODE_SHORT_NODE, %rax
    jne     11f
    xor     %edi, %edi                      # the node: the field that is short
    mov     (APP_RESULT + NodeStepResult_room)(%rbx), %rsi
    call    lantern_app_grow
    test    %rax, %rax
    jnz     21f
    jmp     1b
11: mov     $APP_ACTIONS, %r14d             # actions, or scratch: twice the room
    cmp     $NODE_SHORT_SCRATCH, %rax
    jne     12f
    mov     $APP_SCRATCH, %r14d
12: mov     8(%rbx,%r14), %r15
    shl     $1, %r15
    jc      21f
    mov     %r14, %rdi
    call    lantern_app_unmap
    mov     %r14, %rdi
    mov     %r15, %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      21f
    jmp     1b
21: lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # a node step: no room in buffer <short>
    ADDRESS %rdi, app_m_step
    mov     $app_m_step_len, %esi
    APP_LINE_TEXT
    ADDRESS %rdi, app_m_room
    mov     $app_m_room_len, %esi
    APP_LINE_TEXT
    mov     (APP_RESULT + NodeStepResult_short)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    LEAVE 16
2:  mov     %rax, %rdx                      # a node step: status <n>
    ADDRESS %rdi, app_m_step
    mov     $app_m_step_len, %esi
    call    lantern_app_fail_status
    LEAVE 16
3:  mov     APP_EVENTS(%rbx), %rax          # the accepted events leave the queue
    mov     16(%rax), %rcx
    lea     24(%rax), %rsi
    xor     %edx, %edx
    mov     APP_RESULT(%rbx), %r8
4:  test    %r8, %r8
    jz      5f
    cmp     %rcx, %rdx
    jae     5f
    add     (%rsi,%rdx), %rdx
    dec     %r8
    jmp     4b
5:  sub     %rdx, %rcx
    mov     %rcx, 16(%rax)
    mov     %rsi, %rdi
    add     %rdx, %rsi
    mov     %rcx, %rdx
    call    lantern_copy
    call    lantern_app_actions
    LEAVE 16
END_FUNCTION lantern_app_step


/* Classify four public boot-record characters through the ETHLIB sextet
 * table. Bits 42, 36, 30 and 24 flag non-alphabet characters. */
LOCAL_FUNCTION lantern_app_base64url
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r8
    mov     %r8, %rax
    shr     $24, %rax
    and     $255, %rax
    shl     $3, %rax
    add     %rsi, %rax
    mov     (%rax), %rcx
    mov     %r8, %rax
    shr     $16, %rax
    and     $255, %rax
    shl     $3, %rax
    add     %rsi, %rax
    mov     (%rax), %rax
    shl     $6, %rax
    or      %rax, %rcx
    mov     %r8, %rax
    shr     $8, %rax
    and     $255, %rax
    shl     $3, %rax
    add     %rsi, %rax
    mov     (%rax), %rax
    shl     $12, %rax
    or      %rax, %rcx
    mov     %r8, %rax
    and     $255, %rax
    shl     $3, %rax
    add     %rsi, %rax
    mov     (%rax), %rax
    shl     $18, %rax
    or      %rax, %rcx
    mov     %rcx, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_base64url

/*
 * A NODE_EV_ENR event of each record of --boot-nodes, with commas between them; a line on
 * the standard error for one that is not "enr:" and lantern_base64url. rbp the next byte, r12 the end, r13
 * the record's start, r14 the record's number, r15 the event at APP_RECORD. Locals at L: length, then cursor, remaining, written, group, result and count (length reused).
 */
LOCAL_FUNCTION lantern_app_boot_nodes
    ENTER 48
    lea     APP_RECORD(%rbx), %r15
    mov     (APP_OPTIONS + AppOptions_boot_nodes)(%rbx), %rbp
    add     APP_ARGS(%rbx), %rbp
    mov     (APP_OPTIONS + AppOptions_boot_nodes + 8)(%rbx), %r12
    add     %rbp, %r12
    xor     %r14d, %r14d
1:  cmp     %r12, %rbp
    jae     9f
    mov     %rbp, %r13                      # a record: to a comma or the end
2:  cmp     %r12, %rbp
    jae     3f
    cmpb    $0x2c, (%rbp)
    je      3f
    inc     %rbp
    jmp     2b
3:  mov     %rbp, %rsi
    sub     %r13, %rsi
    inc     %rbp                            # past the comma
    inc     %r14
    cmp     $4, %rsi
    jb      7f
    mov     %rsi, L(%rsp)
    mov     %r13, %rdi
    mov     $4, %esi
    ADDRESS %rdx, app_enr_prefix
    mov     %rsi, (L + 16)(%rsp)
    movq    $4, (L + 24)(%rsp)
    lea     (L + 16)(%rsp), %rsi
    lea     (L + 32)(%rsp), %rcx
    call    lantern_app_name_is
    mov     (L + 32)(%rsp), %rax
    test    %rax, %rax
    jz      7f
    lea     4(%r13), %rdi
    mov     L(%rsp), %rsi
    sub     $4, %rsi
    mov     %rdi, L(%rsp)
    mov     %rsi, (L + 8)(%rsp)
    movq    $0, (L + 16)(%rsp)
961: mov     L(%rsp), %rdi
    mov     (L + 8)(%rsp), %rsi
    movq    $0x41414141, (L + 24)(%rsp)
    xor     %r8d, %r8d
962: test    %rsi, %rsi
    jz      963f
    movzbl  (%rdi), %eax
    inc     %rdi
    dec     %rsi
    cmp     $0x3d, %al
    je      963f
    mov     %al, (L + 24)(%rsp,%r8)
    inc     %r8
    cmp     $4, %r8
    jb      962b
963: test    %r8, %r8
    jz      965f
    mov     %rdi, L(%rsp)
    mov     %rsi, (L + 8)(%rsp)
    mov     %r8, (L + 40)(%rsp)
    lea     (L + 24)(%rsp), %rdi
    ADDRESS %rsi, app_base64url_decode
    lea     (L + 32)(%rsp), %rdx
    call    lantern_app_base64url
    test    %rax, %rax
    jnz     7f
    mov     (L + 32)(%rsp), %rax
    cmp     $0x1000000, %rax
    jae     7f
    mov     (L + 40)(%rsp), %rcx
    dec     %rcx
    mov     (L + 16)(%rsp), %rdx
    lea     (%rdx,%rcx), %r8
    cmp     $APP_RECORD_MAX, %r8
    ja      7f
    mov     %r8, (L + 16)(%rsp)
    test    %rcx, %rcx
    jz      965f
    mov     %eax, %r9d
    shr     $16, %r9d
    mov     %r9b, 48(%r15,%rdx)
    cmp     $1, %rcx
    je      965f
    mov     %ah, %cl
    mov     %cl, 49(%r15,%rdx)
    cmpq    $4, (L + 40)(%rsp)
    jne     965f
    mov     %al, 50(%r15,%rdx)
    jmp     961b
965: mov     (L + 16)(%rsp), %rax
    lea     (48 + 7)(%rax), %rcx            # the event: size, NODE_EV_ENR, 0, then the ByteList
    and     $-8, %rcx
    mov     %rcx, (%r15)
    movq    $NODE_EV_ENR, 8(%r15)
    movq    $0, 16(%r15)
    lea     -24(%rcx), %rdx
    mov     %rdx, 24(%r15)
    movq    $24, 32(%r15)
    mov     %rax, 40(%r15)
    mov     %r15, %rdi
    mov     %rcx, %rsi
    call    lantern_app_event_put
    mov     40(%r15), %rax                  # and an ADD_NODE of discv5: size, kind, len, the record
    lea     (DISCV5_EV_ADD_DATA + 7)(%rax), %rcx
    and     $-8, %rcx
    mov     %rcx, 24(%r15)
    movq    $DISCV5_EVENT_ADD_NODE, 32(%r15)
    mov     %rax, (24 + DISCV5_EV_ADD_LEN)(%r15)
    lea     24(%r15), %rdi
    mov     %rcx, %rsi
    APP_DV_PUT
    jmp     1b
7:  lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # boot node <n>: not an enr: record
    ADDRESS %rdi, app_m_boot
    mov     $app_m_boot_len, %esi
    APP_LINE_TEXT
    mov     %r14, %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_not_enr
    mov     $app_m_not_enr_len, %esi
    APP_LINE_TEXT
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    jmp     1b
9:  LEAVE 48
END_FUNCTION lantern_app_boot_nodes

/*
 * The network: a secp256k1 key, the libp2p state, the shell context with a TCP listener on
 * --port, and the boot nodes: rax = 0, or 2 after a line on the standard error. rbp the config,
 * r12 the tries. Locals: L a size or a status, L+8 ShellParams, L+32 an Address, L+64 a ListenResult.
 */
/*
 * A new secp256k1 key at APP_KEY from fresh random bytes, below 2^255 and so below the order of
 * the curve (a zero key tries again, up to 4 times), and the anchor's node_id: keccak256 of its
 * point, x then y, in reverse byte order: rax = 0, or a status. r12 the tries. Locals: L the
 * public key (40), L+48 the point (64), L+112 a ByteList of the point (88), L+200 the digest (32).
 */
LOCAL_FUNCTION lantern_app_key
    ENTER 240
    xor     %r12d, %r12d
1:  lea     APP_TICK(%rbx), %rdi
    CALL_GLOBAL libp2p_shell_clock
    lea     APP_KEY(%rbx), %rdi
    lea     (APP_TICK + LIBP2P_TICK_ENTROPY)(%rbx), %rsi
    mov     $32, %edx
    call    lantern_copy
    andb    $0x7f, APP_KEY(%rbx)
    lea     APP_KEY(%rbx), %rdi
    lea     L(%rsp), %rsi
    CALL_GLOBAL crypto_secp256k1_public_key
    test    %rax, %rax
    jz      2f
    inc     %r12
    cmp     $4, %r12
    jb      1b
    LEAVE 240
2:  lea     L(%rsp), %rdi
    lea     (L + 48)(%rsp), %rsi
    CALL_GLOBAL crypto_secp256k1_decompress
    test    %rax, %rax
    jnz     9f
    movq    $(24 + 64), (L + 112)(%rsp)     # keccak256(x || y)
    movq    $24, (L + 120)(%rsp)
    movq    $64, (L + 128)(%rsp)
    lea     (L + 136)(%rsp), %rdi
    lea     (L + 48)(%rsp), %rsi
    mov     $64, %edx
    call    lantern_copy
    lea     (L + 112)(%rsp), %rdi
    lea     (L + 200)(%rsp), %rsi
    CALL_GLOBAL crypto_keccak256
    test    %rax, %rax
    jnz     9f
    mov     (L + 200)(%rsp), %rax           # the NodeID: the digest's bytes in reverse order
    mov     (L + 208)(%rsp), %rcx
    mov     (L + 216)(%rsp), %rdx
    mov     (L + 224)(%rsp), %rsi
    bswap   %rax
    bswap   %rcx
    bswap   %rdx
    bswap   %rsi
    mov     %rsi, (APP_ANCHOR + NodeAnchor_node_id)(%rbx)
    mov     %rdx, (APP_ANCHOR + NodeAnchor_node_id + 8)(%rbx)
    mov     %rcx, (APP_ANCHOR + NodeAnchor_node_id + 16)(%rbx)
    mov     %rax, (APP_ANCHOR + NodeAnchor_node_id + 24)(%rbx)
    xor     %eax, %eax
9:  LEAVE 240
END_FUNCTION lantern_app_key

LOCAL_FUNCTION lantern_app_net
    ENTER 112
    mov     $APP_P2P_CONFIG, %edi           # the config: the template, then the protocols
    mov     $(LIBP2P_CFG_FIXED + 24 + APP_PROTOCOLS_MAX * LIBP2P_PROTO_SIZE), %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     %rax, %rbp
    mov     %rax, %rdi
    ADDRESS %rsi, app_p2p_config
    mov     $LIBP2P_CFG_FIXED, %edx
    call    lantern_copy
    lea     LIBP2P_CFG_FIXED(%rbp), %rdi
    movq    $(24 + APP_PROTOCOLS_MAX * LIBP2P_PROTO_SIZE), (%rdi)
    movq    $24, 8(%rdi)
    movq    $0, 16(%rdi)
    lea     L(%rsp), %rsi
    CALL_GLOBAL lantern_node_protocols
    test    %rax, %rax
    jnz     96f
    mov     L(%rsp), %rax
    mov     $(LIBP2P_CFG_FIXED + 24), %ecx
    mov     %rcx, 208(%rbp)                 # protocols, protocols_count
    mov     %rax, 216(%rbp)
    imul    $LIBP2P_PROTO_SIZE, %rax, %rax
    add     %rcx, %rax
    mov     %rax, (%rbp)
    lea     16(%rbp), %rdi                  # the key of lantern_app_key
    lea     APP_KEY(%rbx), %rsi
    mov     $32, %edx
    call    lantern_copy
    lea     APP_TICK(%rbx), %rdi            # the DRBG's entropy, and the time
    CALL_GLOBAL libp2p_shell_clock
    lea     48(%rbp), %rdi
    lea     (APP_TICK + LIBP2P_TICK_ENTROPY)(%rbx), %rsi
    mov     $32, %edx
    call    lantern_copy
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax
    mov     %rax, 80(%rbp)
    mov     %rbp, %rdi                      # the libp2p state
    lea     L(%rsp), %rsi
    CALL_GLOBAL libp2p_state_size
    test    %rax, %rax
    jnz     96f
    mov     $APP_P2P, %edi
    mov     L(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     %rax, %rsi
    mov     %rbp, %rdi
    CALL_GLOBAL libp2p_init
    test    %rax, %rax
    jnz     96f
    mov     88(%rbp), %rax                  # the shell: a slot for each connection, one for the execution engine, and the builder's
    add     $(1 + APP_BUILDER_SLOTS), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     160(%rbp), %rax
    mov     %rax, (L + 16)(%rsp)
    lea     (L + 8)(%rsp), %rdi
    lea     L(%rsp), %rsi
    CALL_GLOBAL libp2p_shell_size
    test    %rax, %rax
    jnz     96f
    mov     $APP_SHELL, %edi
    mov     L(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     %rax, %rsi
    lea     (L + 8)(%rsp), %rdi
    CALL_GLOBAL libp2p_shell_init
    test    %rax, %rax
    jnz     96f
    mov     $APP_SHELL_EVENTS, %edi
    mov     $APP_SHELL_EVENT_BYTES, %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $24, 8(%rax)
    movq    $0, 16(%rax)
    mov     160(%rbp), %rsi                 # the engine's action: a SEND of up to send_window bytes
    add     $(24 + LIBP2P_ACT_SEND_DATA + 8), %rsi
    mov     $APP_ENGINE_ACT, %edi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $24, 8(%rax)
    movq    $0, 16(%rax)
    movq    $4, (L + 32)(%rsp)              # listen: TCP --port on every IPv4 address
    mov     (APP_OPTIONS + AppOptions_port)(%rbx), %rax
    mov     %rax, (L + 40)(%rsp)
    movq    $0, (L + 48)(%rsp)
    movq    $0, (L + 56)(%rsp)
    mov     APP_SHELL(%rbx), %rdi
    lea     (L + 32)(%rsp), %rsi
    lea     (L + 64)(%rsp), %rdx
    CALL_GLOBAL libp2p_shell_listen
    cmpq    $0, (L + 64)(%rsp)
    je      3f
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # listen on TCP port <p>: error <n>
    ADDRESS %rdi, app_m_listen
    mov     $app_m_listen_len, %esi
    APP_LINE_TEXT
    mov     (APP_OPTIONS + AppOptions_port)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_error
    mov     $app_m_error_len, %esi
    APP_LINE_TEXT
    mov     (L + 64)(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    mov     $2, %eax
    LEAVE 112
3:  call    lantern_app_api_start
    test    %rax, %rax
    jnz     99f
    call    lantern_app_met_start
    test    %rax, %rax
    jnz     99f
    call    lantern_app_dv_start
    test    %rax, %rax
    jnz     99f
    call    lantern_app_boot_nodes
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # listening on TCP port <p>
    ADDRESS %rdi, app_m_listening
    mov     $app_m_listening_len, %esi
    APP_LINE_TEXT
    mov     (APP_OPTIONS + AppOptions_port)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_INFO, %edi
    call    lantern_app_line_end
    xor     %eax, %eax
99: LEAVE 112
96: mov     %rax, %rdx                      # libp2p: status <n>
    ADDRESS %rdi, app_m_p2p
    mov     $app_m_p2p_len, %esi
    call    lantern_app_fail_status
    LEAVE 112
97: call    lantern_app_no_memory
    LEAVE 112
END_FUNCTION lantern_app_net

/* Parse nonempty ASCII decimal digits. Pointers: text, byte count, u64 output. */
LOCAL_FUNCTION lantern_app_number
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
END_FUNCTION lantern_app_number

/* Parse four decimal octets from an aligned text buffer and its length word.
 * Write the packed address only on success. Locals in each caller use L for
 * up to 15 bytes, L+16 for the result and L+24 for the length. */
LOCAL_FUNCTION lantern_app_dotted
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
END_FUNCTION lantern_app_dotted

/*
 * With --execution-endpoint, the engine: its Address, the anchor's engine_host and the
 * jwt_secret of --jwt-secret, and NODE_FLAG_ENGINE: rax = 0, or 2 after a line on the standard
 * error. rbp the endpoint's bytes, r12 their count, r13 the colon, r14 the secret's next byte, r15
 * its end.
 */
LOCAL_FUNCTION lantern_app_engine_conf
    ENTER 64
    mov     (APP_OPTIONS + AppOptions_execution + 8)(%rbx), %r12
    test    %r12, %r12
    jz      8f
    mov     (APP_OPTIONS + AppOptions_execution)(%rbx), %rbp
    add     APP_ARGS(%rbx), %rbp
    cmp     $NODE_ENGINE_HOST_MAX, %r12     # the Host of each request
    ja      90f
    mov     %r12, (APP_ANCHOR + NodeAnchor_engine_host_len)(%rbx)
    lea     (APP_ANCHOR + NodeAnchor_engine_host)(%rbx), %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_copy
    mov     %r12, %r13                      # the last colon
1:  test    %r13, %r13
    jz      90f
    dec     %r13
    cmpb    $0x3a, (%rbp,%r13)
    jne     1b
    lea     1(%rbp,%r13), %rdi              # the port
    lea     (%rbp,%r12), %rsi
    sub     %rdi, %rsi
    mov     %rsi, L(%rsp)
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_app_number
    test    %rax, %rax
    jnz     90f
    mov     (L + 8)(%rsp), %rdx
    test    %rdx, %rdx
    jz      90f
    cmp     $65535, %rdx
    ja      90f
    movq    $4, APP_ENGINE_ADDR(%rbx)
    mov     %rdx, (APP_ENGINE_ADDR + 8)(%rbx)
    movq    $0, (APP_ENGINE_ADDR + 16)(%rbx)
    movq    $0, (APP_ENGINE_ADDR + 24)(%rbx)
    mov     %rbp, %rdi                      # the host: localhost, or an IPv4 address
    mov     %r13, %rsi
    ADDRESS %rdx, app_localhost
    mov     %rsi, (L + 32)(%rsp)
    movq    $9, (L + 40)(%rsp)
    lea     (L + 32)(%rsp), %rsi
    lea     (L + 48)(%rsp), %rcx
    call    lantern_app_name_is
    mov     (L + 48)(%rsp), %rax
    mov     $0x0100007f, %edx               # 127.0.0.1
    test    %rax, %rax
    jnz     2f
    mov     %rbp, %rdi
    lea     (%rbp,%r13), %rsi
    sub     %rdi, %rsi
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
    call    lantern_app_dotted
    test    %rax, %rax
    jnz     90f
    mov     (L + 16)(%rsp), %rdx
2:  mov     %edx, (APP_ENGINE_ADDR + 16)(%rbx)
    mov     (APP_OPTIONS + AppOptions_jwt_secret + 8)(%rbx), %rdx  # the secret's path
    test    %rdx, %rdx
    jz      91f
    cmp     $APP_PATH_MAX, %rdx
    ja      91f
    mov     %rdx, (APP_PATH + 16)(%rbx)
    lea     (APP_PATH + 24)(%rbx), %rdi
    mov     (APP_OPTIONS + AppOptions_jwt_secret)(%rbx), %rsi
    add     APP_ARGS(%rbx), %rsi
    call    lantern_copy
    call    lantern_app_read
    test    %rax, %rax
    jnz     99f
    mov     (APP_FILE + 8)(%rbx), %rax      # 64 hex digits, after 0x or not, with white space around them
    mov     16(%rax), %rcx
    lea     24(%rax), %r14
    lea     (%r14,%rcx), %r15
    mov     (APP_FILE + 8)(%rbx), %rdi
    add     $24, %rdi
    mov     %r14, %rax
    sub     %rdi, %rax
    mov     %rax, L(%rsp)
    mov     %r15, %rax
    sub     %rdi, %rax
    mov     %rax, (L + 8)(%rsp)
    lea     L(%rsp), %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_app_space
    mov     (APP_FILE + 8)(%rbx), %r14
    add     $24, %r14
    add     (L + 16)(%rsp), %r14
    mov     %r15, %rax
    sub     %r14, %rax
    cmp     $2, %rax
    jb      3f
    cmpb    $0x30, (%r14)
    jne     3f
    cmpb    $0x78, 1(%r14)
    jne     3f
    add     $2, %r14
3:  xor     %r13d, %r13d
4:  cmp     $32, %r13
    jae     5f
    mov     %r15, %rax
    sub     %r14, %rax
    cmp     $2, %rax
    jb      92f
    movzbl  (%r14), %eax
    mov     %rax, L(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_app_hex_digit
    movzbl  1(%r14), %eax
    mov     %rax, L(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 16)(%rsp), %rsi
    call    lantern_app_hex_digit
    mov     (L + 8)(%rsp), %rsi
    mov     (L + 16)(%rsp), %rax
    movq    $0, L(%rsp)
    movq    $0, (L + 8)(%rsp)
    movq    $0, (L + 16)(%rsp)
    mov     %rax, %rcx
    or      %rsi, %rcx
    cmp     $15, %rcx
    ja      92f
    shl     $4, %rsi
    or      %rax, %rsi
    mov     %sil, (APP_ANCHOR + NodeAnchor_jwt_secret)(%rbx,%r13)
    add     $2, %r14
    inc     %r13
    jmp     4b
5:
    mov     (APP_FILE + 8)(%rbx), %rdi
    add     $24, %rdi
    mov     %r14, %rax
    sub     %rdi, %rax
    mov     %rax, L(%rsp)
    mov     %r15, %rax
    sub     %rdi, %rax
    mov     %rax, (L + 8)(%rsp)
    lea     L(%rsp), %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_app_space
    mov     (APP_FILE + 8)(%rbx), %r14
    add     $24, %r14
    add     (L + 16)(%rsp), %r14
    cmp     %r15, %r14
    jne     92f
    call    lantern_app_file_free
    orq     $(NODE_FLAG_ENGINE | NODE_FLAG_ETH1), APP_FLAGS(%rbx)   # and the eth1 follower on its connection
8:  xor     %eax, %eax
    LEAVE 64
90: lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # the endpoint's form
    ADDRESS %rdi, app_m_endpoint
    mov     $app_m_endpoint_len, %esi
    APP_LINE_TEXT
    jmp     98f
91: lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # no secret
    ADDRESS %rdi, app_m_jwt
    mov     $app_m_jwt_len, %esi
    APP_LINE_TEXT
    jmp     98f
92: call    lantern_app_file_free                   # <path>: not 32 bytes in hex
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start
    lea     APP_PATH(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_path
    ADDRESS %rdi, app_m_hex
    mov     $app_m_hex_len, %esi
    APP_LINE_TEXT
98: mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
99: mov     $2, %eax
    LEAVE 64
END_FUNCTION lantern_app_engine_conf

/* text, [start,end), output index. Match only space, HT, LF and CR. */
LOCAL_FUNCTION lantern_app_space
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rcx
    mov     8(%rsi), %rsi
    add     %rcx, %rdi
1:  cmp     %rsi, %rcx
    je      2f
    movzbl  (%rdi), %eax
    cmp     $32, %rax
    je      3f
    cmp     $9, %rax
    je      3f
    cmp     $10, %rax
    je      3f
    cmp     $13, %rax
    jne     2f
3:  add     $1, %rdi
    add     $1, %rcx
    jmp     1b
2:  mov     %rcx, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_space

/* Decode a zero-extended secret byte without data-dependent control flow. */
LOCAL_FUNCTION lantern_app_hex_digit
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     %rax, %rcx
    sub     $48, %rcx
    or      $32, %rax
    sub     $97, %rax
    mov     %rax, %rdx
    add     $10, %rdx
    cmp     $6, %rax
    mov     $16, %eax
    cmovb   %rdx, %rax
    cmp     $10, %rcx
    cmovb   %rcx, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_hex_digit

/* Pack the engine connection from max_connections, slot offset and generation. */
LOCAL_FUNCTION lantern_app_engine_handle
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    add     %rcx, %rax
    mov     16(%rdi), %rcx
    shl     $32, %rcx
    or      %rcx, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_engine_handle

/*
 * One shell action, the rsi bytes in the ByteList at APP_ENGINE_ACT, through
 * libp2p_shell_perform; its results join the shell's events.
 */
LOCAL_FUNCTION lantern_app_engine_perform
    FRAME 0
    mov     APP_ENGINE_ACT(%rbx), %rax
    mov     %rsi, 16(%rax)
    mov     APP_SHELL(%rbx), %rdi
    mov     %rax, %rsi
    mov     APP_SHELL_EVENTS(%rbx), %rdx
    CALL_GLOBAL libp2p_shell_perform
    UNFRAME 0
END_FUNCTION lantern_app_engine_perform

/*
 * The next bytes of the request on the open connection, as far as the shell's send buffer has
 * room. rbp the action, r12 the bytes.
 */
LOCAL_FUNCTION lantern_app_engine_send
    ENTER 32
    cmpq    $2, APP_ENGINE(%rbx)
    jne     9f
    mov     APP_ENGINE_LEN(%rbx), %r12
    sub     APP_ENGINE_SENT(%rbx), %r12
    jz      9f
    mov     APP_P2P_CONFIG(%rbx), %rax
    mov     160(%rax), %rax                 # send_window
    sub     APP_ENGINE_FLIGHT(%rbx), %rax
    jbe     9f
    cmp     %rax, %r12
    jbe     1f
    mov     %rax, %r12
1:  mov     APP_ENGINE_ACT(%rbx), %rbp      # SEND: connection, count, the bytes
    add     $24, %rbp
    lea     (LIBP2P_ACT_SEND_DATA + 7)(%r12), %rax
    and     $-8, %rax
    mov     %rax, (%rbp)
    movq    $LIBP2P_ACTION_SEND, 8(%rbp)
    mov     APP_P2P_CONFIG(%rbx), %rax
    mov     88(%rax), %rax
    mov     %rax, L(%rsp)
    movq    $0, (L + 8)(%rsp)
    mov     APP_ENGINE_GEN(%rbx), %rax
    mov     %rax, (L + 16)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 24)(%rsp), %rsi
    call    lantern_app_engine_handle
    mov     (L + 24)(%rsp), %rax
    mov     %rax, LIBP2P_ACT_CONN(%rbp)
    mov     %r12, (LIBP2P_ACT_CONN + 8)(%rbp)
    lea     LIBP2P_ACT_SEND_DATA(%rbp), %rdi
    mov     APP_ENGINE_OUT(%rbx), %rsi
    add     APP_ENGINE_SENT(%rbx), %rsi
    mov     %r12, %rdx
    call    lantern_copy
    add     %r12, APP_ENGINE_SENT(%rbx)
    add     %r12, APP_ENGINE_FLIGHT(%rbx)
    mov     %rbp, %rdi
    mov     (%rbp), %rsi
    call    lantern_app_engine_perform
9:  LEAVE 32
END_FUNCTION lantern_app_engine_send

/*
 * The NODE_ACT_ENGINE rdi: its request bytes wait in APP_ENGINE_OUT; they go on the open
 * connection, or after a DIAL of the engine's Address. rbp the ByteList, r12 the count.
 */
LOCAL_FUNCTION lantern_app_engine_request
    ENTER 32
    lea     24(%rdi), %rbp
    mov     16(%rbp), %r12
    cmp     (APP_ENGINE_OUT + 8)(%rbx), %r12    # room for the request
    jbe     1f
    mov     $APP_ENGINE_OUT, %edi
    call    lantern_app_unmap
    mov     $APP_ENGINE_OUT, %edi
    mov     %r12, %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      9f
1:  mov     APP_ENGINE_OUT(%rbx), %rdi
    mov     8(%rbp), %rsi
    add     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_copy
    mov     %r12, APP_ENGINE_LEN(%rbx)
    movq    $0, APP_ENGINE_SENT(%rbx)
    mov     APP_ENGINE(%rbx), %rax
    cmp     $2, %rax
    jne     2f
    call    lantern_app_engine_send
    LEAVE 32
2:  test    %rax, %rax                      # no connection: a DIAL
    jnz     9f
    incq    APP_ENGINE_GEN(%rbx)
    movq    $1, APP_ENGINE(%rbx)
    movq    $0, APP_ENGINE_FLIGHT(%rbx)
    mov     APP_ENGINE_ACT(%rbx), %rbp
    add     $24, %rbp
    movq    $LIBP2P_ACT_DIAL_SIZE, (%rbp)
    movq    $LIBP2P_ACTION_DIAL, 8(%rbp)
    mov     APP_P2P_CONFIG(%rbx), %rax
    mov     88(%rax), %rax
    mov     %rax, L(%rsp)
    movq    $0, (L + 8)(%rsp)
    mov     APP_ENGINE_GEN(%rbx), %rax
    mov     %rax, (L + 16)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 24)(%rsp), %rsi
    call    lantern_app_engine_handle
    mov     (L + 24)(%rsp), %rax
    mov     %rax, LIBP2P_ACT_CONN(%rbp)
    lea     LIBP2P_ACT_DIAL_ADDR(%rbp), %rdi
    lea     APP_ENGINE_ADDR(%rbx), %rsi
    mov     $32, %edx
    call    lantern_copy
    mov     %rbp, %rdi
    mov     $LIBP2P_ACT_DIAL_SIZE, %esi
    call    lantern_app_engine_perform
9:  LEAVE 32
END_FUNCTION lantern_app_engine_request

/*
 * rax = 1 when the shell event rdi is of the engine's connection, which it then takes: CONNECTED
 * opens it, SENT frees its buffer, RECEIVED gives a NODE_EV_ENGINE of the bytes, DIAL_FAILED and
 * CLOSED end it with a NODE_EV_ENGINE of failure while the node waits for an answer; else 0.
 * rbp the event, r12 its kind. Locals: L the header of an event.
 */
LOCAL_FUNCTION lantern_app_engine_event
    ENTER 48
    mov     %rdi, %rbp
    mov     8(%rbp), %r12
    cmp     $LIBP2P_EVENT_CONNECTED, %r12
    jb      8f
    cmp     $LIBP2P_EVENT_CLOSED, %r12
    ja      8f
    cmpq    $0, APP_ENGINE(%rbx)
    je      8f
    mov     APP_P2P_CONFIG(%rbx), %rax
    mov     88(%rax), %rax
    mov     %rax, L(%rsp)
    movq    $0, (L + 8)(%rsp)
    mov     APP_ENGINE_GEN(%rbx), %rax
    mov     %rax, (L + 16)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 24)(%rsp), %rsi
    call    lantern_app_engine_handle
    mov     (L + 24)(%rsp), %rax
    cmp     LIBP2P_EV_CONN(%rbp), %rax
    jne     8f
    cmp     $LIBP2P_EVENT_CONNECTED, %r12
    jne     1f
    movq    $2, APP_ENGINE(%rbx)
    movq    $0, APP_ENGINE_FLIGHT(%rbx)
    movq    $1, APP_ENGINE_DUE(%rbx)
    jmp     9f
1:  cmp     $LIBP2P_EVENT_SENT, %r12
    jne     2f
    mov     APP_ENGINE_FLIGHT(%rbx), %rax
    sub     LIBP2P_EV_COUNT(%rbp), %rax
    jae     11f
    xor     %eax, %eax
11: mov     %rax, APP_ENGINE_FLIGHT(%rbx)
    movq    $1, APP_ENGINE_DUE(%rbx)
    jmp     9f
2:  cmp     $LIBP2P_EVENT_RECEIVED, %r12
    jne     3f
    mov     LIBP2P_EV_COUNT(%rbp), %rax     # NODE_EV_ENGINE 0: size, kind, 0, a ByteList, the bytes
    lea     (48 + 7)(%rax), %rcx
    and     $-8, %rcx
    mov     %rcx, L(%rsp)
    movq    $NODE_EV_ENGINE, (L + 8)(%rsp)
    movq    $0, (L + 16)(%rsp)
    sub     $24, %rcx
    mov     %rcx, (L + 24)(%rsp)
    movq    $24, (L + 32)(%rsp)
    mov     %rax, (L + 40)(%rsp)
    lea     L(%rsp), %rdi
    mov     $48, %esi
    call    lantern_app_event_put
    lea     LIBP2P_EV_DATA(%rbp), %rdi
    mov     LIBP2P_EV_COUNT(%rbp), %rsi
    add     $7, %rsi
    and     $-8, %rsi
    call    lantern_app_event_put
    jmp     9f
3:  movq    $0, APP_ENGINE(%rbx)            # DIAL_FAILED, CLOSED
    movq    $0, APP_ENGINE_LEN(%rbx)
    movq    $0, APP_ENGINE_SENT(%rbx)
    mov     APP_NODE(%rbx), %rax
    cmpq    $0, Node_engine_method(%rax)
    je      9f
    movq    $24, L(%rsp)                    # NODE_EV_ENGINE 1
    movq    $NODE_EV_ENGINE, (L + 8)(%rsp)
    movq    $1, (L + 16)(%rsp)
    lea     L(%rsp), %rdi
    mov     $24, %esi
    call    lantern_app_event_put
9:  mov     $1, %eax
    LEAVE 48
8:  xor     %eax, %eax
    LEAVE 48
END_FUNCTION lantern_app_engine_event

# With --builder, the builder: its Address, the anchor's builder_host, and NODE_FLAG_BUILDER
# (app.md): rax = 0, or 2 after a line on the standard error. rbp the endpoint's bytes, r12 their
# count, r13 the colon.
LOCAL_FUNCTION lantern_app_builder_conf
    ENTER 32
    mov     (APP_OPTIONS + AppOptions_builder + 8)(%rbx), %r12
    test    %r12, %r12
    jz      8f
    mov     (APP_OPTIONS + AppOptions_builder)(%rbx), %rbp
    add     APP_ARGS(%rbx), %rbp
    cmp     $NODE_ENGINE_HOST_MAX, %r12     # the Host of each request
    ja      90f
    mov     %r12, (APP_ANCHOR + NodeAnchor_builder_host_len)(%rbx)
    lea     (APP_ANCHOR + NodeAnchor_builder_host)(%rbx), %rdi
    mov     %rbp, %rsi
    mov     %r12, %rdx
    call    lantern_copy
    mov     %r12, %r13                      # the last colon
1:  test    %r13, %r13
    jz      90f
    dec     %r13
    cmpb    $0x3a, (%rbp,%r13)
    jne     1b
    lea     1(%rbp,%r13), %rdi              # the port
    lea     (%rbp,%r12), %rsi
    sub     %rdi, %rsi
    mov     %rsi, L(%rsp)
    lea     L(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_app_number
    test    %rax, %rax
    jnz     90f
    mov     (L + 8)(%rsp), %rdx
    test    %rdx, %rdx
    jz      90f
    cmp     $65535, %rdx
    ja      90f
    lea     APP_BUILDER(%rbx), %r14
    movq    $4, (%r14)
    mov     %rdx, 8(%r14)
    movq    $0, 16(%r14)
    movq    $0, 24(%r14)
    mov     %rbp, %rdi                      # the host: localhost, or an IPv4 address
    mov     %r13, %rsi
    ADDRESS %rdx, app_localhost
    mov     %rsi, (L + 0)(%rsp)
    movq    $9, (L + 8)(%rsp)
    lea     (L + 0)(%rsp), %rsi
    lea     (L + 16)(%rsp), %rcx
    call    lantern_app_name_is
    mov     (L + 16)(%rsp), %rax
    mov     $0x0100007f, %edx               # 127.0.0.1
    test    %rax, %rax
    jnz     2f
    mov     %rbp, %rdi
    lea     (%rbp,%r13), %rsi
    sub     %rdi, %rsi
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
    call    lantern_app_dotted
    test    %rax, %rax
    jnz     90f
    mov     (L + 16)(%rsp), %rdx
2:  mov     %edx, (APP_BUILDER + 16)(%rbx)
    orq     $NODE_FLAG_BUILDER, APP_FLAGS(%rbx)
8:  xor     %eax, %eax
    LEAVE 32
90: lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # the endpoint's form
    ADDRESS %rdi, app_m_builder
    mov     $app_m_builder_len, %esi
    APP_LINE_TEXT
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    mov     $2, %eax
    LEAVE 32
END_FUNCTION lantern_app_builder_conf

/* Pack the builder connection from max_connections, slot offset and generation. */
LOCAL_FUNCTION lantern_app_builder_handle
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    add     %rcx, %rax
    mov     16(%rdi), %rcx
    shl     $32, %rcx
    or      %rcx, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_builder_handle

/* Encode one failed builder call in a disjoint fixed-size event.
 * The caller owns the queue and submits this event only after success. */
LOCAL_FUNCTION lantern_app_builder_fail
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     $256, %ecx
    or      %rcx, %rax
    movq    $24, (%rsi)
    movq    $NODE_EV_BUILDER, 8(%rsi)
    mov     %rax, 16(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_builder_fail

# The NODE_EV_BUILDER of the slot fields rsi joins the next step's events: the call, with the
# bytes the builder sent, or with the failure bit when it sent none; the slot is free. Locals: the
# event's head, the fields.
LOCAL_FUNCTION lantern_app_builder_answer
    FRAME 64
    mov     %rsi, 48(%rsp)
    mov     AppBuilder_got(%rsi), %rax
    mov     AppBuilder_call(%rsi), %rdi
    test    %rax, %rax
    jnz     1f
    lea     AppBuilder_call(%rsi), %rdi
    mov     %rsp, %rsi
    call    lantern_app_builder_fail
    test    %rax, %rax
    jnz     9f
    mov     %rsp, %rdi
    mov     $24, %esi
    call    lantern_app_event_put
    jmp     9f
1:  lea     (48 + 7)(%rax), %rcx            # size, kind, the call, a ByteList, the bytes
    and     $-8, %rcx
    mov     %rcx, (%rsp)
    movq    $NODE_EV_BUILDER, 8(%rsp)
    mov     %rdi, 16(%rsp)
    sub     $24, %rcx
    mov     %rcx, 24(%rsp)
    movq    $24, 32(%rsp)
    mov     %rax, 40(%rsp)
    mov     %rsp, %rdi
    mov     $48, %esi
    call    lantern_app_event_put
    mov     48(%rsp), %rsi
    mov     AppBuilder_buf(%rsi), %rdi
    add     AppBuilder_len(%rsi), %rdi
    mov     AppBuilder_got(%rsi), %rsi
    add     $7, %rsi
    and     $-8, %rsi
    call    lantern_app_event_put
9:  mov     48(%rsp), %rsi
    movq    $0, AppBuilder_state(%rsi)
    UNFRAME 64
END_FUNCTION lantern_app_builder_answer

# The NODE_ACT_BUILDER rdi (app.md): a free slot takes its request and dials the builder; with
# none, or no memory, its NODE_EV_BUILDER of failure. rbp the action, r12 the slot, r13 its fields,
# r14 the request's bytes, r15 their count.
LOCAL_FUNCTION lantern_app_builder_request
    ENTER 32
    mov     %rdi, %rbp
    mov     (24 + 8)(%rbp), %rax
    lea     24(%rbp,%rax), %r14
    mov     (24 + 16)(%rbp), %r15
    xor     %r12d, %r12d
    lea     APP_BUILDER_SLOT0(%rbx), %r13
1:  cmp     $APP_BUILDER_SLOTS, %r12
    jae     7f
    cmpq    $0, AppBuilder_state(%r13)
    je      2f
    add     $APP_BUILDER_SLOT, %r13
    inc     %r12
    jmp     1b
2:  mov     16(%rbp), %rax                  # the call
    mov     %rax, AppBuilder_call(%r13)
    movq    $0, AppBuilder_sent(%r13)
    movq    $0, AppBuilder_flight(%r13)
    movq    $0, AppBuilder_got(%r13)
    lea     (APP_BUILDER_BUFFER + 8)(%r15), %rax   # room for the request and the answer
    cmp     %rax, (AppBuilder_buf + 8)(%r13)
    jae     3f
    lea     AppBuilder_buf(%r13), %rdi
    sub     %rbx, %rdi
    call    lantern_app_unmap
    lea     AppBuilder_buf(%r13), %rdi
    sub     %rbx, %rdi
    lea     (APP_BUILDER_BUFFER + 8)(%r15), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      8f
3:  mov     AppBuilder_buf(%r13), %rdi
    mov     %r14, %rsi
    mov     %r15, %rdx
    call    lantern_copy
    mov     %r15, AppBuilder_len(%r13)
    incq    AppBuilder_gen(%r13)
    movq    $1, AppBuilder_state(%r13)
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax
    mov     %rax, AppBuilder_start(%r13)
    mov     APP_ENGINE_ACT(%rbx), %rbp      # the DIAL
    add     $24, %rbp
    movq    $LIBP2P_ACT_DIAL_SIZE, (%rbp)
    movq    $LIBP2P_ACTION_DIAL, 8(%rbp)
    mov     APP_P2P_CONFIG(%rbx), %rax
    mov     88(%rax), %rax
    mov     %rax, L(%rsp)
    lea     1(%r12), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     AppBuilder_gen(%r13), %rax
    mov     %rax, (L + 16)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 24)(%rsp), %rsi
    call    lantern_app_builder_handle
    mov     (L + 24)(%rsp), %rax
    mov     %rax, LIBP2P_ACT_CONN(%rbp)
    lea     LIBP2P_ACT_DIAL_ADDR(%rbp), %rdi
    lea     APP_BUILDER(%rbx), %rsi
    mov     $32, %edx
    call    lantern_copy
    mov     %rbp, %rdi
    mov     $LIBP2P_ACT_DIAL_SIZE, %esi
    call    lantern_app_engine_perform
    LEAVE 32
7:  lea     16(%rbp), %rdi
    lea     L(%rsp), %rsi
    call    lantern_app_builder_fail
    test    %rax, %rax
    jnz     6f
    lea     L(%rsp), %rdi
    mov     $24, %esi
    call    lantern_app_event_put
6:  LEAVE 32
8:  movq    $0, AppBuilder_got(%r13)        # no memory: a failure
    mov     %r13, %rsi
    call    lantern_app_builder_answer
    LEAVE 32
END_FUNCTION lantern_app_builder_request

# rax = 1 when the shell event rdi is of a builder slot's connection, which it then takes:
# CONNECTED opens it, SENT frees its buffer, RECEIVED keeps the bytes (a full buffer closes it),
# DIAL_FAILED and CLOSED give the call's NODE_EV_BUILDER; else 0. An event of an older connection
# of a slot is dropped. rbp the event, r12 its kind, r13 the slot, r14 its fields.
LOCAL_FUNCTION lantern_app_builder_event
    ENTER 0
    mov     %rdi, %rbp
    mov     8(%rbp), %r12
    cmp     $LIBP2P_EVENT_CONNECTED, %r12
    jb      8f
    cmp     $LIBP2P_EVENT_CLOSED, %r12
    ja      8f
    mov     LIBP2P_EV_CONN(%rbp), %rax
    mov     %eax, %r13d                     # its index, past libp2p's and the engine's
    mov     APP_P2P_CONFIG(%rbx), %rcx
    mov     88(%rcx), %rcx
    inc     %rcx
    sub     %rcx, %r13
    jb      8f
    cmp     $APP_BUILDER_SLOTS, %r13
    jae     8f
    imul    $APP_BUILDER_SLOT, %r13, %r14
    lea     APP_BUILDER_SLOT0(%rbx,%r14), %r14
    cmpq    $0, AppBuilder_state(%r14)
    je      9f
    shr     $32, %rax
    cmp     AppBuilder_gen(%r14), %rax
    jne     9f
    cmp     $LIBP2P_EVENT_CONNECTED, %r12
    jne     1f
    movq    $2, AppBuilder_state(%r14)
    jmp     9f
1:  cmp     $LIBP2P_EVENT_SENT, %r12
    jne     2f
    mov     AppBuilder_flight(%r14), %rax
    sub     LIBP2P_EV_COUNT(%rbp), %rax
    jae     11f
    xor     %eax, %eax
11: mov     %rax, AppBuilder_flight(%r14)
    jmp     9f
2:  cmp     $LIBP2P_EVENT_RECEIVED, %r12
    jne     3f
    mov     (AppBuilder_buf + 8)(%r14), %rax    # the room after the request and the bytes so far
    sub     AppBuilder_len(%r14), %rax
    sub     AppBuilder_got(%r14), %rax
    sub     $8, %rax
    mov     LIBP2P_EV_COUNT(%rbp), %rdx
    cmp     %rax, %rdx
    jbe     21f
    mov     %rax, %rdx                      # full: the rest goes, and the connection closes
    movq    $3, AppBuilder_state(%r14)
21: mov     AppBuilder_buf(%r14), %rdi
    add     AppBuilder_len(%r14), %rdi
    add     AppBuilder_got(%r14), %rdi
    add     %rdx, AppBuilder_got(%r14)
    lea     LIBP2P_EV_DATA(%rbp), %rsi
    call    lantern_copy
    jmp     9f
3:  mov     %r14, %rsi                      # DIAL_FAILED, CLOSED: the answer
    call    lantern_app_builder_answer
9:  mov     $1, %eax
    LEAVE 0
8:  xor     %eax, %eax
    LEAVE 0
END_FUNCTION lantern_app_builder_event

# After the shell's events (app.md): for each slot, a call past APP_BUILDER_MS closes; an open
# one sends its request's next bytes as the shell's send buffer has room; one to close (state 3)
# gets its CLOSE, then waits for CLOSED (state 4). rbp the action, r12 the slot, r13 its fields,
# r14 the bytes.
LOCAL_FUNCTION lantern_app_builder_due
    ENTER 32
    xor     %r12d, %r12d
    lea     APP_BUILDER_SLOT0(%rbx), %r13
1:  cmp     $APP_BUILDER_SLOTS, %r12
    jae     9f
    mov     AppBuilder_state(%r13), %rax
    test    %rax, %rax
    jz      7f
    cmp     $2, %rax
    ja      3f
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rcx    # the time limit
    sub     AppBuilder_start(%r13), %rcx
    cmp     $APP_BUILDER_MS, %rcx
    jb      2f
    movq    $3, AppBuilder_state(%r13)
    jmp     3f
2:  cmp     $2, %rax
    jne     7f
    mov     AppBuilder_len(%r13), %r14      # open: the next bytes, as the send buffer has room
    sub     AppBuilder_sent(%r13), %r14
    jz      7f
    mov     APP_P2P_CONFIG(%rbx), %rax
    mov     160(%rax), %rax                 # send_window
    sub     AppBuilder_flight(%r13), %rax
    jbe     7f
    cmp     %rax, %r14
    jbe     21f
    mov     %rax, %r14
21: mov     APP_ENGINE_ACT(%rbx), %rbp      # SEND: connection, count, the bytes
    add     $24, %rbp
    lea     (LIBP2P_ACT_SEND_DATA + 7)(%r14), %rax
    and     $-8, %rax
    mov     %rax, (%rbp)
    movq    $LIBP2P_ACTION_SEND, 8(%rbp)
    mov     APP_P2P_CONFIG(%rbx), %rax
    mov     88(%rax), %rax
    mov     %rax, L(%rsp)
    lea     1(%r12), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     AppBuilder_gen(%r13), %rax
    mov     %rax, (L + 16)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 24)(%rsp), %rsi
    call    lantern_app_builder_handle
    mov     (L + 24)(%rsp), %rax
    mov     %rax, LIBP2P_ACT_CONN(%rbp)
    mov     %r14, (LIBP2P_ACT_CONN + 8)(%rbp)
    lea     LIBP2P_ACT_SEND_DATA(%rbp), %rdi
    mov     AppBuilder_buf(%r13), %rsi
    add     AppBuilder_sent(%r13), %rsi
    mov     %r14, %rdx
    call    lantern_copy
    add     %r14, AppBuilder_sent(%r13)
    add     %r14, AppBuilder_flight(%r13)
    mov     %rbp, %rdi
    mov     (%rbp), %rsi
    call    lantern_app_engine_perform
    jmp     7f
3:  cmpq    $3, AppBuilder_state(%r13)      # to close: the CLOSE
    jne     7f
    movq    $4, AppBuilder_state(%r13)
    mov     APP_ENGINE_ACT(%rbx), %rbp
    add     $24, %rbp
    movq    $LIBP2P_ACT_CLOSE_SIZE, (%rbp)
    movq    $LIBP2P_ACTION_CLOSE, 8(%rbp)
    mov     APP_P2P_CONFIG(%rbx), %rax
    mov     88(%rax), %rax
    mov     %rax, L(%rsp)
    lea     1(%r12), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     AppBuilder_gen(%r13), %rax
    mov     %rax, (L + 16)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 24)(%rsp), %rsi
    call    lantern_app_builder_handle
    mov     (L + 24)(%rsp), %rax
    mov     %rax, LIBP2P_ACT_CONN(%rbp)
    mov     %rbp, %rdi
    mov     $LIBP2P_ACT_CLOSE_SIZE, %esi
    call    lantern_app_engine_perform
7:  add     $APP_BUILDER_SLOT, %r13
    inc     %r12
    jmp     1b
9:  LEAVE 32
END_FUNCTION lantern_app_builder_due

/* Append the unpadded record. L holds the cursor, length, group, byte count and encoded word. */
.macro APP_RECORD_GROUPS
    mov     %rdi, L+0(%rsp)
    mov     %rsi, L+8(%rsp)
961:  mov     L+0(%rsp), %rdi
    mov     L+8(%rsp), %rsi
    test    %rsi, %rsi
    jz      969f
    xor     %r8d, %r8d                      # up to 3 bytes: 24 bits, from the top
    xor     %r9d, %r9d
962:  cmp     $(3), %r9
    jae     963f
    test    %rsi, %rsi
    jz      963f
    movzbl  (%rdi), %eax
    inc     %rdi
    dec     %rsi
    lea     (,%r9,8), %rcx
    neg     %rcx
    add     $(16), %rcx
    shl     %cl, %rax
    or      %rax, %r8
    inc     %r9
    jmp     962b
963:  mov     %rdi, L+0(%rsp)
    mov     %rsi, L+8(%rsp)
    mov     %r8, L+16(%rsp)
    mov     %r9, L+24(%rsp)
    lea     L+16(%rsp), %rdi
    ADDRESS %rsi, app_base64url_words
    lea     L+32(%rsp), %rdx
    call    lantern_app_line_base64url
    test    %rax, %rax
    jnz     969f
    mov     L+24(%rsp), %rsi
    inc     %rsi
    lea     L+32(%rsp), %rdi
    APP_LINE_TEXT
    jmp     961b
969:
.endm

/* Encode the four sextets of a zero-extended group into a little-endian word. */
LOCAL_FUNCTION lantern_app_line_base64url
    UNWIND_END_PROLOGUE
    mov     (%rdi), %r8
    mov     %r8, %rax
    shr     $18, %rax
    and     $63, %rax
    shl     $3, %rax
    add     %rsi, %rax
    mov     (%rax), %rcx
    mov     %r8, %rax
    shr     $12, %rax
    and     $63, %rax
    shl     $3, %rax
    add     %rsi, %rax
    mov     (%rax), %rax
    shl     $8, %rax
    or      %rax, %rcx
    mov     %r8, %rax
    shr     $6, %rax
    and     $63, %rax
    shl     $3, %rax
    add     %rsi, %rax
    mov     (%rax), %rax
    shl     $16, %rax
    or      %rax, %rcx
    mov     %r8, %rax
    and     $63, %rax
    shl     $3, %rax
    add     %rsi, %rax
    mov     (%rax), %rax
    shl     $24, %rax
    or      %rax, %rcx
    mov     %rcx, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_line_base64url

/* (bytes, slice, events) -> status. Reject overflow before any write. */
LOCAL_FUNCTION lantern_app_dv_put
    UNWIND_END_PROLOGUE
    mov     8(%rsi), %rax
    mov     (%rdx), %r8
    mov     16(%rsi), %rcx
    sub     %r8, %rcx
    cmp     %rcx, %rax
    ja      8f
    test    %rax, %rax
    jz      9f
    mov     (%rsi), %rcx
    add     %rcx, %rdi
    mov     %rax, %rcx
    add     %r8, %rcx
    mov     %rcx, (%rdx)
    add     %r8, %rdx
1:  movzbl  (%rdi), %ecx
    mov     %cl, 8(%rdx)
    add     $1, %rdi
    add     $1, %rdx
    sub     $1, %rax
    jnz     1b
9:  xor     %eax, %eax
    ret
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION lantern_app_dv_put

/*
 * discv5 with the key of libp2p: its state, with --enr-address and --port in the record, its UDP
 * socket on --port, and the record entry tcp: rax = 0, or 2 after a line on the standard error.
 * Locals: L the Config (152), then an Address and a BindResult, and the tcp event.
 */
LOCAL_FUNCTION lantern_app_dv_start
    ENTER 256
    mov     $APP_DV, %edi
    MOVQ    %rsi, DISCV5_STATE_SIZE
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     $APP_DV_SCRATCH, %edi
    MOVQ    %rsi, DISCV5_SCRATCH_SIZE
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     $APP_DV_EVENTS, %edi
    MOVQ    %rsi, APP_DV_EVENT_BYTES
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $24, 8(%rax)
    movq    $0, 16(%rax)
    mov     $APP_DV_ACTIONS, %edi
    MOVQ    %rsi, DISCV5_BL_FIXED + DISCV5_ACTIONS_BASE + 64 * DISCV5_ACTIONS_PER_EVENT
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     $APP_DV_OUT, %edi
    MOVQ    %rsi, APP_DV_OUT_BYTES
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $24, 8(%rax)
    movq    $0, 16(%rax)
    lea     L(%rsp), %rdi                   # the config: key, seq, entropy, now, endpoint, limits
    mov     $DISCV5_CFG_SIZE, %esi
    ZERO_ALIGNED %rdi, %rsi, (L + 256)
    lea     (L + DISCV5_CFG_KEY)(%rsp), %rdi
    lea     APP_KEY(%rbx), %rsi
    mov     $32, %edx
    call    lantern_copy
    lea     (L + DISCV5_CFG_SEQ)(%rsp), %rdi  # seq: the Unix time in ms, so a restart gives a later record
    CALL_GLOBAL lantern_shell_time_ms
    lea     APP_TICK(%rbx), %rdi
    CALL_GLOBAL libp2p_shell_clock
    lea     (L + DISCV5_CFG_ENTROPY)(%rsp), %rdi
    lea     (APP_TICK + LIBP2P_TICK_ENTROPY)(%rbx), %rsi
    mov     $32, %edx
    call    lantern_copy
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax
    mov     %rax, (L + DISCV5_CFG_NOW)(%rsp)
    mov     (APP_OPTIONS + AppOptions_port)(%rbx), %rax
    mov     %rax, (L + DISCV5_CFG_PORT)(%rsp)
    mov     (APP_OPTIONS + AppOptions_enr_address)(%rbx), %rax
    test    %rax, %rax
    jz      1f
    movq    $4, (L + DISCV5_CFG_FAMILY)(%rsp)
    mov     %eax, (L + DISCV5_CFG_ADDRESS)(%rsp)
1:  movq    $2, (L + DISCV5_CFG_BUCKET_IP_LIMIT)(%rsp)
    movq    $10, (L + DISCV5_CFG_TABLE_IP_LIMIT)(%rsp)
    movq    $24, (L + DISCV5_CFG_SUBNET4)(%rsp)
    movq    $64, (L + DISCV5_CFG_SUBNET6)(%rsp)
    lea     L(%rsp), %rdi
    mov     APP_DV(%rbx), %rsi
    CALL_GLOBAL discv5_init
    test    %rax, %rax
    jnz     96f
    movq    $4, (L + 152)(%rsp)             # its UDP socket
    mov     (APP_OPTIONS + AppOptions_port)(%rbx), %rax
    mov     %rax, (L + 160)(%rsp)
    movq    $0, (L + 168)(%rsp)
    movq    $0, (L + 176)(%rsp)
    mov     APP_SHELL(%rbx), %rdi
    lea     (L + 152)(%rsp), %rsi
    lea     (L + 184)(%rsp), %rdx
    CALL_GLOBAL libp2p_shell_bind
    cmpq    $0, (L + 184 + LIBP2P_BR_ERROR)(%rsp)
    jne     95f
    mov     (L + 184 + LIBP2P_BR_SOCKET)(%rsp), %rax
    mov     %rax, APP_DV_SOCKET(%rbx)
    movq    $0, APP_DV_WAKE(%rbx)
    lea     L(%rsp), %rdi                   # the entry tcp: --port, big endian
    mov     $56, %esi
    ZERO_ALIGNED %rdi, %rsi, (L + 256)
    movq    $56, L(%rsp)
    movq    $DISCV5_EVENT_SET_ENTRY, (L + 8)(%rsp)
    movq    $3, (L + 16)(%rsp)
    movq    $0x706374, (L + 24)(%rsp)       # tcp
    movq    $2, (L + 40)(%rsp)
    mov     (APP_OPTIONS + AppOptions_port)(%rbx), %eax
    rol     $8, %ax
    mov     %ax, (L + 48)(%rsp)
    lea     L(%rsp), %rdi
    mov     $56, %esi
    APP_DV_PUT
    xor     %eax, %eax
    LEAVE 256
95: lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # bind UDP port <p>: error <n>
    ADDRESS %rdi, app_m_bind
    mov     $app_m_bind_len, %esi
    APP_LINE_TEXT
    mov     (APP_OPTIONS + AppOptions_port)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_error
    mov     $app_m_error_len, %esi
    APP_LINE_TEXT
    mov     (L + 184 + LIBP2P_BR_ERROR)(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    mov     $2, %eax
    LEAVE 256
96: mov     %rax, %rdx                      # discv5: status <n>
    AM_INC  dv_failures
    ADDRESS %rdi, app_m_discv5
    mov     $app_m_discv5_len, %esi
    call    lantern_app_fail_status
    LEAVE 256
97: call    lantern_app_no_memory
    LEAVE 256
END_FUNCTION lantern_app_dv_start

/* (event, socket, events, taken) -> status. A shell datagram has a
 * 64-byte header and a padded payload. The discv5 header is 8 bytes shorter.
 * Reorder port and family, then copy IP, length and payload together. */
LOCAL_FUNCTION lantern_app_dv_datagram
    UNWIND_END_PROLOGUE
    cmpq    $LIBP2P_EVENT_DATAGRAM, 8(%rdi)
    jne     8f
    mov     LIBP2P_EV_DG_SOCKET(%rdi), %rax
    cmp     (%rsi), %rax
    jne     8f
    cmpq    $APP_DV_DATAGRAM_MAX, LIBP2P_EV_DG_COUNT(%rdi)
    ja      7f
    mov     (%rdi), %r11
    sub     $8, %r11
    mov     16(%rdx), %r9
    mov     (%rdx), %rax
    sub     $24, %rax
    sub     %r9, %rax
    cmp     %r11, %rax
    jb      9f
    lea     24(%rdx,%r9), %r10
    mov     %r11, (%r10)
    movq    $DISCV5_EVENT_DATAGRAM, 8(%r10)
    mov     (LIBP2P_EV_DG_ADDR + LIBP2P_ADDR_PORT)(%rdi), %rax
    mov     %rax, 16(%r10)
    mov     (LIBP2P_EV_DG_ADDR + LIBP2P_ADDR_FAMILY)(%rdi), %rax
    mov     %rax, 24(%r10)
    mov     $32, %r8d
1:  mov     8(%rdi,%r8), %rax
    mov     %rax, (%r10,%r8)
    add     $8, %r8
    cmp     %r11, %r8
    jne     1b
    add     %r11, %r9
    mov     %r9, 16(%rdx)
7:  movq    $1, (%rcx)
    xor     %eax, %eax
    ret
8:  movq    $0, (%rcx)
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
END_FUNCTION lantern_app_dv_datagram

/*
 * A discv5 step when it has events or its WAKEUP is due; then its actions: SEND as the shell's
 * SEND_DATAGRAM, NODE_FOUND as a NODE_EV_ENR of the next node step, RECORD as a log line, WAKEUP
 * as the next time. rbp the next action, r12 the end, r13 the datagrams, r14 an event count.
 * Locals: L the header of an event.
 */
LOCAL_FUNCTION lantern_app_discv5
    ENTER 64
    mov     APP_DV_EVENTS(%rbx), %rax
    mov     16(%rax), %rcx
    test    %rcx, %rcx
    jnz     1f
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rdx
    cmp     APP_DV_WAKE(%rbx), %rdx
    jb      99f
1:  xor     %r14d, %r14d                    # the action room for the events
    lea     24(%rax), %rdx
    lea     (%rdx,%rcx), %rsi
2:  cmp     %rsi, %rdx
    jae     3f
    add     (%rdx), %rdx
    inc     %r14
    jmp     2b
3:  MOVQ    %rax, DISCV5_ACTIONS_PER_EVENT
    imul    %rax, %r14
    MOVQ    %rax, DISCV5_BL_FIXED + DISCV5_ACTIONS_BASE  # the room is past the ActionList's header
    add     %rax, %r14
    cmp     (APP_DV_ACTIONS + 8)(%rbx), %r14
    jbe     4f
    mov     $APP_DV_ACTIONS, %edi
    call    lantern_app_unmap
    mov     $APP_DV_ACTIONS, %edi
    mov     %r14, %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      98f
4:  mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax    # the Tick: now and fresh bytes
    mov     %rax, APP_DV_TICK(%rbx)
    lea     (APP_DV_TICK + 8)(%rbx), %rdi
    lea     (APP_TICK + LIBP2P_TICK_ENTROPY)(%rbx), %rsi
    mov     $32, %edx
    call    lantern_copy
    mov     APP_DV_ACTIONS(%rbx), %rax
    mov     (APP_DV_ACTIONS + 8)(%rbx), %rcx
    mov     %rcx, (%rax)
    mov     APP_DV_SCRATCH(%rbx), %rax
    mov     (APP_DV_SCRATCH + 8)(%rbx), %rcx
    mov     %rcx, (%rax)
    mov     APP_DV(%rbx), %rdi
    lea     APP_DV_TICK(%rbx), %rsi
    mov     APP_DV_EVENTS(%rbx), %rdx
    mov     APP_DV_SCRATCH(%rbx), %rcx
    mov     APP_DV_ACTIONS(%rbx), %r8
    CALL_GLOBAL discv5_step
    mov     APP_DV_EVENTS(%rbx), %rcx
    movq    $0, 16(%rcx)
    test    %rax, %rax
    jz      5f
    mov     %rax, %rdx                      # discv5: status <n>; its events are dropped
    AM_INC  dv_failures
    ADDRESS %rdi, app_m_discv5
    mov     $app_m_discv5_len, %esi
    call    lantern_app_fail_status
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax
    add     $1000, %rax
    mov     %rax, APP_DV_WAKE(%rbx)
    jmp     99f
5:  mov     APP_DV_ACTIONS(%rbx), %rax
    mov     8(%rax), %rbp
    add     %rax, %rbp
    mov     16(%rax), %r12
    add     %rbp, %r12
    mov     APP_DV_OUT(%rbx), %r13
6:  cmp     %r12, %rbp
    jae     90f
    mov     8(%rbp), %rax
    cmp     $DISCV5_ACTION_SEND, %rax
    jne     7f
    mov     DISCV5_ACT_SEND_LEN(%rbp), %r8  # SEND: a SEND_DATAGRAM of the socket
    lea     (LIBP2P_ACT_DG_DATA + 7)(%r8), %r9
    and     $-8, %r9
    mov     16(%r13), %rcx
    lea     24(%rcx,%r9), %rdx
    cmp     (%r13), %rdx
    ja      80f
    lea     24(%r13,%rcx), %rdi
    sub     $24, %rdx
    mov     %rdx, 16(%r13)
    mov     %r9, (%rdi)
    movq    $LIBP2P_ACTION_SEND_DATAGRAM, 8(%rdi)
    mov     APP_DV_SOCKET(%rbx), %rax
    mov     %rax, LIBP2P_ACT_DG_SOCKET(%rdi)
    mov     DISCV5_ACT_SEND_TO(%rbp), %rax  # port, family
    mov     (DISCV5_ACT_SEND_TO + 8)(%rbp), %rcx
    mov     %rcx, LIBP2P_ACT_DG_ADDR(%rdi)
    mov     %rax, (LIBP2P_ACT_DG_ADDR + 8)(%rdi)
    mov     (DISCV5_ACT_SEND_TO + 16)(%rbp), %rax
    mov     %rax, (LIBP2P_ACT_DG_ADDR + 16)(%rdi)
    mov     (DISCV5_ACT_SEND_TO + 24)(%rbp), %rax
    mov     %rax, (LIBP2P_ACT_DG_ADDR + 24)(%rdi)
    mov     %r8, LIBP2P_ACT_DG_COUNT(%rdi)
    add     $LIBP2P_ACT_DG_DATA, %rdi
    lea     DISCV5_ACT_SEND_DATA(%rbp), %rsi
    mov     %r8, %rdx
    call    lantern_copy
    AM_INC  dv_out
    jmp     80f
7:  cmp     $DISCV5_ACTION_NODE_FOUND, %rax
    jne     71f
    AM_INC  records
    mov     DISCV5_ACT_FOUND_LEN(%rbp), %rax    # NODE_FOUND: NODE_EV_ENR with the record
    lea     (48 + 7)(%rax), %rcx
    and     $-8, %rcx
    mov     %rcx, L(%rsp)
    movq    $NODE_EV_ENR, (L + 8)(%rsp)
    movq    $0, (L + 16)(%rsp)
    lea     -24(%rcx), %rdx
    mov     %rdx, (L + 24)(%rsp)
    movq    $24, (L + 32)(%rsp)
    mov     %rax, (L + 40)(%rsp)
    lea     L(%rsp), %rdi
    mov     $48, %esi
    call    lantern_app_event_put
    lea     DISCV5_ACT_FOUND_DATA(%rbp), %rdi
    mov     L(%rsp), %rsi
    sub     $48, %rsi
    call    lantern_app_event_put
    jmp     80f
71: cmp     $DISCV5_ACTION_RECORD, %rax
    jne     72f
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_clear                  # the view's enr: enr:<lantern_base64url>
    ADDRESS %rdi, app_t_enr
    mov     $4, %esi
    APP_LINE_TEXT
    lea     DISCV5_ACT_RECORD_DATA(%rbp), %rdi
    mov     DISCV5_ACT_RECORD_LEN(%rbp), %rsi
    APP_RECORD_GROUPS
    mov     APP_IDENTITY(%rbx), %rdi
    add     $(48 + ApiIdentity_enr), %rdi
    mov     %rdi, %rdx
    lea     (APP_LINE + 16)(%rbx), %rdi
    lea     -32(%rdi), %rsi
    movq    $512, (%rsi)
    call    lantern_app_line_to
    mov     APP_IDENTITY(%rbx), %rdi
    call    lantern_app_identity_put
    test    %rax, %rax
    jnz     981f
    mov     APP_IDENTITY(%rbx), %rdi
    mov     $(48 + API_IDENTITY_SIZE), %esi
    call    lantern_app_event_put
981:
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # record enr:<lantern_base64url>
    ADDRESS %rdi, app_m_record
    mov     $app_m_record_len, %esi
    APP_LINE_TEXT
    lea     DISCV5_ACT_RECORD_DATA(%rbp), %rdi
    mov     DISCV5_ACT_RECORD_LEN(%rbp), %rsi
    APP_RECORD_GROUPS
    mov     $APP_LOG_INFO, %edi
    call    lantern_app_line_end
    jmp     80f
72: cmp     $DISCV5_ACTION_WAKEUP, %rax
    jne     80f
    mov     DISCV5_ACT_WAKEUP_AT(%rbp), %rax
    mov     %rax, APP_DV_WAKE(%rbx)
80: add     (%rbp), %rbp
    jmp     6b
90: mov     APP_DV_OUT(%rbx), %r13          # the datagrams go out
    cmpq    $0, 16(%r13)
    je      99f
    mov     APP_SHELL(%rbx), %rdi
    mov     %r13, %rsi
    mov     APP_SHELL_EVENTS(%rbx), %rdx
    CALL_GLOBAL libp2p_shell_perform
    mov     APP_DV_OUT(%rbx), %r13
    movq    $0, 16(%r13)
    jmp     99f
98: mov     APP_DV_EVENTS(%rbx), %rax
    movq    $0, 16(%rax)
99: LEAVE 64
END_FUNCTION lantern_app_discv5

/*
 * rax = the base58btc text of the rsi bytes at rdi (at most 48), written at rdx: a 1 for each
 * leading zero byte, then the digits. rcx: a work area of 72 bytes. r12 the bytes, r13 their count,
 * r14 the text, r15 the work area, rbp the leading zero bytes.
 */
LOCAL_FUNCTION lantern_app_base58
    ENTER 0
    mov     %rdi, %r12
    mov     %rsi, %r13
    mov     %rdx, %r14
    mov     %rcx, %r15
    mov     $58, %r11d
    xor     %ebp, %ebp                      # the leading zero bytes
1:  cmp     %r13, %rbp
    jae     2f
    cmpb    $0, (%r12,%rbp)
    jne     2f
    inc     %rbp
    jmp     1b
2:  xor     %r8d, %r8d                      # the digits so far, least significant at r15 + 71
    mov     %rbp, %r9
3:  cmp     %r13, %r9                       # each byte: digits * 256 + byte
    jae     6f
    movzbl  (%r12,%r9), %eax
    xor     %r10d, %r10d
4:  cmp     %r8, %r10
    jae     5f
    mov     $71, %ecx
    sub     %r10, %rcx
    movzbl  (%r15,%rcx), %esi
    shl     $8, %esi
    add     %rsi, %rax
    xor     %edx, %edx
    div     %r11
    mov     %dl, (%r15,%rcx)
    inc     %r10
    jmp     4b
5:  test    %rax, %rax
    jz      51f
    xor     %edx, %edx
    div     %r11
    mov     $71, %ecx
    sub     %r8, %rcx
    mov     %dl, (%r15,%rcx)
    inc     %r8
    jmp     5b
51: inc     %r9
    jmp     3b
6:  xor     %eax, %eax                      # the text: the ones, then the digits
    ADDRESS %rsi, app_base58_digits
7:  test    %rbp, %rbp
    jz      8f
    movzbl  (%rsi), %ecx
    mov     %cl, (%r14,%rax)
    inc     %rax
    dec     %rbp
    jmp     7b
8:  test    %r8, %r8
    jz      9f
    mov     $72, %ecx
    sub     %r8, %rcx
    movzbl  (%r15,%rcx), %ecx
    movzbl  (%rsi,%rcx), %ecx
    mov     %cl, (%r14,%rax)
    inc     %rax
    dec     %r8
    jmp     8b
9:  LEAVE 0
END_FUNCTION lantern_app_base58

/* Clear the line length through its u64 output pointer. Return LANTERN_OK. */
LOCAL_FUNCTION lantern_app_line_clear
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
    mov     %rax, (%rdi)
    ret
END_FUNCTION lantern_app_line_clear

/* Copy the log line into a bounded identity field. The caller provides
 * the capacity word in APP_TMP[48:56], outside both buffers. */
LOCAL_FUNCTION lantern_app_line_to
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     (%rsi), %rcx
    cmp     %rcx, %rax
    cmova   %rcx, %rax
    mov     %rax, (%rdx)
    test    %rax, %rax
    jz      9f
    add     $8, %rdi
1:  movzbl  (%rdi), %ecx
    mov     %cl, 8(%rdx)
    add     $1, %rdi
    add     $1, %rdx
    sub     $1, %rax
    jnz     1b
9:  xor     %eax, %eax
    ret
END_FUNCTION lantern_app_line_to

/* Append four low-order address bytes to the line, in memory order. Pack
 * each octet's decimal digits and optional dot in a register, low byte first.
 * Stop at the line limit even in the middle of a group. */
LOCAL_FUNCTION lantern_app_line_ip4
    UNWIND_END_PROLOGUE
    mov     (%rsi), %r8
    mov     $10, %ecx
    mov     $0, %r9d
1:  movzbl  (%rdi,%r9), %eax
    add     $1, %r9
    mov     $0, %r10d
    cmp     $4, %r9
    je      2f
    mov     $46, %r10d
2:  xor     %edx, %edx
    div     %rcx
    add     $48, %rdx
    shl     $8, %r10
    add     %rdx, %r10
    test    %rax, %rax
    jnz     2b
3:  cmp     $512, %r8
    jae     4f
    mov     %r10b, 8(%rsi,%r8)
    add     $1, %r8
    shr     $8, %r10
    test    %r10, %r10
    jnz     3b
    cmp     $4, %r9
    jb      1b
4:  mov     %r8, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_line_ip4

/* A multiaddr /ip4/<--enr-address>/<rdi: tcp or udp text>/<--port>/p2p/<peer id> to the view's field at rsi, or length 0 with no --enr-address. Locals: rdi, rsi. */
LOCAL_FUNCTION lantern_app_multiaddr
    FRAME 16
    mov     %rdi, (%rsp)
    mov     %rsi, 8(%rsp)
    cmpq    $0, (APP_OPTIONS + AppOptions_enr_address)(%rbx)
    jne     1f
    movq    $0, (%rsi)
    jmp     9f
1:  lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_clear
    ADDRESS %rdi, app_t_ip4
    mov     $5, %esi
    APP_LINE_TEXT
    lea     (APP_OPTIONS + AppOptions_enr_address)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_ip4
    mov     (%rsp), %rdi
    mov     $5, %esi
    APP_LINE_TEXT
    mov     (APP_OPTIONS + AppOptions_port)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_t_p2p
    mov     $5, %esi
    APP_LINE_TEXT
    mov     APP_IDENTITY(%rbx), %rax
    lea     (48 + ApiIdentity_peer_id + 8)(%rax), %rdi
    mov     (48 + ApiIdentity_peer_id)(%rax), %rsi
    APP_LINE_TEXT
    mov     8(%rsp), %rdi
    mov     %rdi, %rdx
    lea     (APP_LINE + 16)(%rbx), %rdi
    lea     -32(%rdi), %rsi
    movq    $128, (%rsi)
    call    lantern_app_line_to
9:  UNFRAME 16
END_FUNCTION lantern_app_multiaddr

/*
 * The Beacon API: a shell context with --http-max-connections slots that listens on
 * --http-address and --http-port, the slots' buffers, and the identity's texts: the peer id, the
 * addresses and the version, in a NODE_EV_API_IDENTITY: rax = 0, or 2 after a line on the
 * standard error. Locals: L ShellParams or an Address, L+32 a ListenResult or the public key,
 * L+80 the peer id's multihash, L+128 base58's work area.
 */
LOCAL_FUNCTION lantern_app_api_start
    ENTER 208
    mov     (APP_OPTIONS + AppOptions_http_max_connections)(%rbx), %rax
    mov     %rax, L(%rsp)
    movq    $APP_API_SEND_WINDOW, (L + 8)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 32)(%rsp), %rsi
    CALL_GLOBAL libp2p_shell_size
    test    %rax, %rax
    jnz     97f
    mov     $APP_API_SHELL, %edi
    mov     (L + 32)(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     %rax, %rsi
    lea     L(%rsp), %rdi
    CALL_GLOBAL libp2p_shell_init
    test    %rax, %rax
    jnz     97f
    mov     $APP_API_EVENTS, %edi
    mov     $APP_API_EVENT_BYTES, %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $24, 8(%rax)
    movq    $0, 16(%rax)
    mov     $APP_API_ACT, %edi
    mov     $APP_API_ACT_BYTES, %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $24, 8(%rax)
    movq    $0, 16(%rax)
    mov     $APP_API_EVENT, %edi
    MOVQ    %rsi, 48 + HTTP_REQUEST_FIXED + APP_API_BUFFER + 64
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     (APP_OPTIONS + AppOptions_http_max_connections)(%rbx), %rsi
    imul    $APP_API_SLOT_BYTES, %rsi, %rsi
    mov     $APP_API_BUF, %edi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     (APP_OPTIONS + AppOptions_http_max_connections)(%rbx), %rsi
    imul    $APP_API_SLOT, %rsi, %rsi       # APP_API_SLOT bytes each
    mov     $APP_API_SLOTS, %edi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $0, (%rax)
    mov     $APP_IDENTITY, %edi
    mov     $(48 + API_IDENTITY_SIZE), %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $4, L(%rsp)                     # listen: TCP --http-address, --http-port
    mov     (APP_OPTIONS + AppOptions_http_port)(%rbx), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     (APP_OPTIONS + AppOptions_http_address)(%rbx), %rax
    mov     %rax, (L + 16)(%rsp)
    movq    $0, (L + 24)(%rsp)
    mov     APP_API_SHELL(%rbx), %rdi
    lea     L(%rsp), %rsi
    lea     (L + 32)(%rsp), %rdx
    CALL_GLOBAL libp2p_shell_listen
    cmpq    $0, (L + 32)(%rsp)
    jne     96f
    lea     APP_KEY(%rbx), %rdi             # the peer id: base58btc of the identity multihash of the key
    lea     (L + 32)(%rsp), %rsi
    CALL_GLOBAL crypto_secp256k1_public_key
    test    %rax, %rax
    jnz     97f
    MOVQ    %rax, 0x0000211202082500
    mov     %rax, (L + 80)(%rsp)
    lea     (L + 86)(%rsp), %rdi
    lea     (L + 32)(%rsp), %rsi
    mov     $33, %edx
    call    lantern_copy
    lea     (L + 80)(%rsp), %rdi
    mov     $39, %esi
    mov     APP_IDENTITY(%rbx), %rdx
    add     $(48 + ApiIdentity_peer_id + 8), %rdx
    lea     (L + 128)(%rsp), %rcx
    call    lantern_app_base58
    mov     APP_IDENTITY(%rbx), %rcx
    mov     %rax, (48 + ApiIdentity_peer_id)(%rcx)
    mov     APP_IDENTITY(%rbx), %rdi        # the version
    add     $(48 + ApiIdentity_version), %rdi
    movq    $app_version_text_len, (%rdi)
    add     $8, %rdi
    ADDRESS %rsi, app_version_text
    mov     $app_version_text_len, %edx
    call    lantern_copy
    mov     APP_IDENTITY(%rbx), %rcx        # the build's commit
    movl    $APP_COMMIT, %eax
    mov     %rax, (48 + ApiIdentity_commit)(%rcx)
    ADDRESS %rdi, app_t_tcp                 # the addresses
    mov     APP_IDENTITY(%rbx), %rsi
    add     $(48 + ApiIdentity_p2p_address), %rsi
    call    lantern_app_multiaddr
    ADDRESS %rdi, app_t_udp
    mov     APP_IDENTITY(%rbx), %rsi
    add     $(48 + ApiIdentity_discovery_address), %rsi
    call    lantern_app_multiaddr
    mov     APP_IDENTITY(%rbx), %rdi
    call    lantern_app_identity_put
    test    %rax, %rax
    jnz     981f
    mov     APP_IDENTITY(%rbx), %rdi
    mov     $(48 + API_IDENTITY_SIZE), %esi
    call    lantern_app_event_put
981:
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # Beacon API on TCP <address>:<port>, peer id <id>
    ADDRESS %rdi, app_m_api
    mov     $app_m_api_len, %esi
    APP_LINE_TEXT
    lea     (APP_OPTIONS + AppOptions_http_address)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_ip4
    ADDRESS %rdi, app_t_colon
    mov     $1, %esi
    APP_LINE_TEXT
    mov     (APP_OPTIONS + AppOptions_http_port)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_peer_id
    mov     $app_m_peer_id_len, %esi
    APP_LINE_TEXT
    mov     APP_IDENTITY(%rbx), %rax
    lea     (48 + ApiIdentity_peer_id + 8)(%rax), %rdi
    mov     (48 + ApiIdentity_peer_id)(%rax), %rsi
    APP_LINE_TEXT
    mov     $APP_LOG_INFO, %edi
    call    lantern_app_line_end
    xor     %eax, %eax
    LEAVE 208
96: lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # listen on TCP port <p>: error <n>
    ADDRESS %rdi, app_m_listen
    mov     $app_m_listen_len, %esi
    APP_LINE_TEXT
    mov     (APP_OPTIONS + AppOptions_http_port)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_error
    mov     $app_m_error_len, %esi
    APP_LINE_TEXT
    mov     (L + 32)(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    mov     $2, %eax
    LEAVE 208
97: call    lantern_app_no_memory
    LEAVE 208
END_FUNCTION lantern_app_api_start

/* Finish a fixed NODE_EV_API_IDENTITY in place. The caller owns publication. */
LOCAL_FUNCTION lantern_app_identity_put
    UNWIND_END_PROLOGUE
    movq    $(48 + API_IDENTITY_SIZE), 0(%rdi)
    movq    $NODE_EV_API_IDENTITY, 8(%rdi)
    movq    $0, 16(%rdi)
    movq    $(24 + API_IDENTITY_SIZE), 24(%rdi)
    movq    $24, 32(%rdi)
    movq    $API_IDENTITY_SIZE, 40(%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_identity_put

/* The caller resolves a relative offset only after a successful lookup. */
.macro APP_LOOKUP_SLOT lookup, api, slot, miss
    mov     %rdi, (\slot)(%rsp)
    .if \api
    mov     (APP_OPTIONS + AppOptions_http_max_connections)(%rbx), %rax
    mov     APP_API_SLOTS(%rbx), %rdi
    .else
    mov     $APP_MET_CONNS, %rax
    lea     APP_MET_SLOT0(%rbx), %rdi
    .endif
    mov     %rax, (\slot + 8)(%rsp)
    .if \api
    movq    $APP_API_SLOT, (\slot + 16)(%rsp)
    .else
    movq    $APP_MET_SLOT, (\slot + 16)(%rsp)
    .endif
    lea     (\slot)(%rsp), %rsi
    lea     (\slot + 24)(%rsp), %rdx
    call    \lookup
    mov     (\slot + 24)(%rsp), %rax
    cmp     $-1, %rax
    je      \miss
    .if \api
    add     APP_API_SLOTS(%rbx), %rax
    .else
    lea     APP_MET_SLOT0(%rbx,%rax), %rax
    .endif
.endm

/* A byte offset for an open slot of this generation, or UINT64_MAX.
 * Pointers in ABI order: slot table, connection/count/stride, output word. */
LOCAL_FUNCTION lantern_app_api_slot
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    shl     $32, %rax
    shr     $32, %rax
    cmp     8(%rsi), %rax
    jae     9f
    imul    16(%rsi), %rax
    add     %rax, %rdi
    mov     (%rsi), %rcx
    shr     $32, %rcx
    cmp     (%rdi), %rcx
    jne     9f
    cmpq    $0, 8(%rdi)
    jne     8f
9:  mov     $-1, %rax
8:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_api_slot

/* The Beacon API's shell actions go out; their results come at the next poll. */
LOCAL_FUNCTION lantern_app_api_flush
    FRAME 0
    mov     APP_API_ACT(%rbx), %rsi
    test    %rsi, %rsi
    jz      9f
    cmpq    $0, 16(%rsi)
    je      9f
    mov     APP_API_SHELL(%rbx), %rdi
    mov     APP_API_EVENTS(%rbx), %rdx
    CALL_GLOBAL libp2p_shell_perform
    mov     APP_API_ACT(%rbx), %rax
    movq    $0, 16(%rax)
9:  UNFRAME 0
END_FUNCTION lantern_app_api_flush

/* (capacity, used, request) -> payload offset. Status 1 if too large. */
LOCAL_FUNCTION lantern_app_api_room
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    mov     16(%rdi), %rdx
    xor     %r8d, %r8d
    mov     $1, %r9d
    sub     %rdx, %rax
    cmovb   %r9, %r8
    xor     %r9d, %r9d
    cmp     %rcx, %rax
    cmovb   %r9, %rcx
    mov     %rcx, (%rsi)
    mov     %r8, %rax
    ret
END_FUNCTION lantern_app_api_room

/* Scratch holds the three inputs and one output. Flush only for a
 * successful reservation that restarts a nonempty action list. */
.macro APP_API_RESERVE loc, miss
    mov     APP_API_ACT(%rbx), %rax
    mov     (%rax), %rcx
    sub     $24, %rcx
    mov     16(%rax), %rdx
    mov     %rcx, \loc(%rsp)
    mov     %rdx, (\loc + 8)(%rsp)
    mov     %rdi, (\loc + 16)(%rsp)
    lea     \loc(%rsp), %rdi
    lea     (\loc + 24)(%rsp), %rsi
    call    lantern_app_api_room
    test    %rax, %rax
    jnz     \miss
    mov     (\loc + 8)(%rsp), %rcx
    cmp     (\loc + 24)(%rsp), %rcx
    je      771f
    call    lantern_app_api_flush
771:
    mov     APP_API_ACT(%rbx), %rax
    mov     (\loc + 24)(%rsp), %rcx
    mov     (\loc + 16)(%rsp), %rdx
    add     %rcx, %rdx
    mov     %rdx, 16(%rax)
    lea     24(%rax,%rcx), %rax
.endm

/* Encode an already reserved CLOSE and retain the slot until CLOSED.
 * Inputs in ABI order: connection, slot mode, action output. */
LOCAL_FUNCTION lantern_app_api_close
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    movq    $LIBP2P_ACT_CLOSE_SIZE, (%rdx)
    movq    $LIBP2P_ACTION_CLOSE, 8(%rdx)
    mov     %rax, LIBP2P_ACT_CONN(%rdx)
    movq    $APP_API_CLOSING, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_api_close

/* Keep the connection and mode address across the reservation. The lookup
 * and reservation use the same last 32 bytes of the caller's scratch. */
.macro APP_API_REQUEST_CLOSE
    mov     %rdi, L(%rsp)
    APP_LOOKUP_SLOT lantern_app_api_slot, 1, (L + 16), 772f
    lea     8(%rax), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     $LIBP2P_ACT_CLOSE_SIZE, %edi
    APP_API_RESERVE (L + 16), 772f
    mov     %rax, %rdx
    mov     (L + 8)(%rsp), %rsi
    lea     L(%rsp), %rdi
    call    lantern_app_api_close
772:
.endm

/*
 * The slot rdi, when it waits for no answer: lantern_http_request of its bytes, then a
 * NODE_EV_API of the request, or of a fault's status (413 for a full buffer with no whole
 * request); the request's bytes leave the buffer, and the slot waits for the answer. r12 the slot,
 * r13 its ByteList, r14 its bytes, r15 its index, S7 the event, S8 the HttpRequest's room.
 * Locals: L HttpLimits.
 */
LOCAL_FUNCTION lantern_app_api_read
    ENTER 16
    mov     %rdi, %r15
    imul    $APP_API_SLOT, %rdi, %r12
    add     APP_API_SLOTS(%rbx), %r12
    cmpq    $APP_API_READING, 8(%r12)
    jne     99f
    imul    $APP_API_SLOT_BYTES, %r15, %r13
    add     APP_API_BUF(%rbx), %r13
    mov     16(%r12), %r14
    test    %r14, %r14
    jz      99f
    movq    $APP_API_SLOT_BYTES, (%r13)
    movq    $24, 8(%r13)
    mov     %r14, 16(%r13)
    movq    $APP_API_HEAD_MAX, L(%rsp)
    movq    $APP_API_BODY_MAX, (L + 8)(%rsp)
    mov     APP_API_EVENT(%rbx), %rax
    mov     %rax, S7(%rsp)
    lea     (HTTP_REQUEST_FIXED + 56 + 7)(%r14), %rcx
    and     $-8, %rcx
    mov     %rcx, S8(%rsp)
    mov     %rcx, 48(%rax)
    mov     %r13, %rdi
    lea     L(%rsp), %rsi
    lea     48(%rax), %rdx
    CALL_GLOBAL lantern_http_request
    test    %rax, %rax
    jz      4f
    cmp     $LANTERN_INVALID_HTTP, %rax
    je      3f
    mov     $400, %ecx                      # no room: a request too large to read
    cmp     $LANTERN_HTTP_MORE, %rax
    jne     2f
    cmp     $APP_API_BUFFER, %r14           # more to come, unless the buffer is full
    jb      99f
    mov     $413, %ecx
2:  mov     S7(%rsp), %rax
    mov     %rcx, (48 + HttpRequest_status)(%rax)
3:  movq    $HTTP_REQUEST_FIXED, S8(%rsp)   # a fault: the fixed part, with its status; the bytes go
    mov     S7(%rsp), %rax
    movq    $HTTP_REQUEST_FIXED, 48(%rax)
    movq    $0, 16(%r12)
    jmp     5f
4:  mov     S7(%rsp), %rax                  # the request's bytes leave the buffer
    mov     (48 + HttpRequest_used)(%rax), %rcx
    mov     %r14, %rdx
    sub     %rcx, %rdx
    mov     %rdx, 16(%r12)
    lea     24(%r13), %rdi
    lea     24(%r13,%rcx), %rsi
    call    lantern_copy
5:  mov     S7(%rsp), %rdi                  # the event: size, kind, connection, a ByteList of the HttpRequest
    mov     S8(%rsp), %rcx
    lea     48(%rcx), %rax
    mov     %rax, (%rdi)
    movq    $NODE_EV_API, 8(%rdi)
    mov     (%r12), %rax
    shl     $32, %rax
    or      %r15, %rax
    mov     %rax, 16(%rdi)
    lea     24(%rcx), %rax
    mov     %rax, 24(%rdi)
    movq    $24, 32(%rdi)
    mov     %rcx, 40(%rdi)
    lea     48(%rcx), %rsi
    call    lantern_app_event_put
    movq    $APP_API_ANSWERING, 8(%r12)
    AM_INC  api_requests                    # the metrics: a request, its answer's first bytes owed
    movq    $1, 48(%r12)
99: LEAVE 16
END_FUNCTION lantern_app_api_read

/*
 * The NODE_ACT_API_SEND or NODE_ACT_API_CLOSE rdi of the node: a SEND of its bytes, or the
 * close, on its connection; after the bytes with last 1, the slot's next request. An action of a
 * connection no longer open goes. rbp the action, r12 the slot, r13 the shell action.
 */
LOCAL_FUNCTION lantern_app_api_action
    ENTER 48
    mov     %rdi, %rbp
    mov     16(%rbp), %rdi
    APP_LOOKUP_SLOT lantern_app_api_slot, 1, (L + 0), 99f
    mov     %rax, %r12
    cmpq    $APP_API_CLOSING, 8(%r12)       # closing or draining: no more actions
    jae     99f
    cmpq    $NODE_ACT_API_CLOSE, 8(%rbp)
    jne     1f
    cmpq    $0, 32(%r12)                    # CLOSE: at once with no bytes in flight, else after them
    jne     2f
    mov     16(%rbp), %rdi
    APP_API_REQUEST_CLOSE
    jmp     99f
2:  movq    $APP_API_DRAINING, 8(%r12)
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax
    mov     %rax, 24(%r12)
    jmp     99f
1:  mov     48(%rbp), %rdi                  # SEND: size, kind, connection, count, the bytes
    add     $(LIBP2P_ACT_SEND_DATA + 7), %rdi
    and     $-8, %rdi
    APP_API_RESERVE L, 98f
    mov     %rax, %r13
    mov     48(%rbp), %rcx
    lea     (LIBP2P_ACT_SEND_DATA + 7)(%rcx), %rax
    and     $-8, %rax
    mov     %rax, (%r13)
    movq    $LIBP2P_ACTION_SEND, 8(%r13)
    mov     16(%rbp), %rax
    mov     %rax, LIBP2P_ACT_CONN(%r13)
    mov     %rcx, (LIBP2P_ACT_CONN + 8)(%r13)
    lea     LIBP2P_ACT_SEND_DATA(%r13), %rdi
    lea     56(%rbp), %rsi
    mov     %rcx, %rdx
    call    lantern_copy
    cmpq    $0, 48(%r12)                    # the metrics: an answer's first bytes give its status class
    je      96f
    movq    $0, 48(%r12)
    cmpq    $12, 48(%rbp)
    jb      96f
    movzbl  (56 + 9)(%rbp), %eax
    sub     $0x32, %eax
    cmp     $3, %eax
    ja      96f
    incq    (APP_METRICS + AppMetrics_api_classes)(%rbx,%rax,8)
    test    %eax, %eax
    jnz     96f
    AM_INC  api_successes
96: mov     48(%rbp), %rax                  # its bytes are in flight
    add     %rax, 32(%r12)
    cmpq    $0, 24(%rbp)                    # last: the slot reads its next request
    jne     97f
    movq    $1, 40(%r12)                    # else an API_SENT is owed
    lea     32(%r12), %rdi
    lea     L(%rsp), %rsi
    call    lantern_app_api_due
    test    %rax, %rax
    jnz     99f
    cmpq    $0, L(%rsp)
    je      99f
    mov     $NODE_EV_API_SENT, %edi
    mov     16(%rbp), %rsi
    mov     %rdi, L(%rsp)
    mov     %rsi, (L + 8)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 16)(%rsp), %rsi
    call    lantern_app_api_note
    test    %rax, %rax
    jnz     99f
    lea     (L + 16)(%rsp), %rdi
    mov     $24, %esi
    call    lantern_app_event_put
    jmp     99f
97:
    movq    $APP_API_READING, 8(%r12)
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax
    mov     %rax, 24(%r12)
    mov     16(%rbp), %edi
    call    lantern_app_api_read
    jmp     99f
98: mov     16(%rbp), %rdi                  # bytes that never fit: the connection closes
    APP_API_REQUEST_CLOSE
99: LEAVE 48
END_FUNCTION lantern_app_api_action

/* Encode (kind, connection) as a 24-byte node event in caller storage. */
LOCAL_FUNCTION lantern_app_api_note
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    movq    $24, (%rsi)
    mov     %rax, 8(%rsi)
    mov     %rcx, 16(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_api_note

/* The public in-flight count and pending word are adjacent at slot + 32.
 * Transfer the pending word to the caller if another whole chunk fits. */
LOCAL_FUNCTION lantern_app_api_due
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    xor     %r8d, %r8d
    cmp     $(APP_API_SEND_WINDOW - NODE_API_CHUNK), %rax
    mov     %rcx, %rax
    cmovbe  %r8, %rax
    cmova   %r8, %rcx
    mov     %rcx, (%rsi)
    mov     %rax, 8(%rdi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_api_due

/*
 * The NODE_ACT_STATE_BYTES rdi: lantern_node_state_bytes of the fork of the state's slot in new
 * memory, kept as the bytes of the new id; with no memory, a ByteList of no bytes. rbp the action,
 * r12 the state's entry, r13 the bytes' size, r14 the memory. Locals: L a ByteList, L+24 the size,
 * L+32 the fork.
 */
LOCAL_FUNCTION lantern_app_state_bytes
    ENTER 80
    mov     %rdi, %rbp
    mov     16(%rbp), %rdi
    APP_FIND_BUF (L + 48)
    test    %rax, %rax
    jz      9f
    mov     %rax, %r12
    mov     8(%r12), %rax
    lea     NODE_STATE_SLOT(%rax), %rdi
    lea     APP_CONFIG(%rbx), %rsi
    lea     (L + 32)(%rsp), %rdx
    call    lantern_app_fork
    movq    $24, L(%rsp)                    # the size first
    movq    $0, (L + 24)(%rsp)
    mov     (L + 32)(%rsp), %r10
    mov     8(%r12), %rdi
    SCRATCH %rsi
    lea     L(%rsp), %rdx
    lea     (L + 24)(%rsp), %rcx
    FORK_CALL node_state_bytes
    mov     (L + 24)(%rsp), %r13
    cmp     $24, %r13
    jbe     8f
    mov     %r13, %rdi
    call    lantern_app_map
    test    %rax, %rax
    jz      8f
    mov     %rax, %r14
    mov     %r13, (%r14)
    mov     (L + 32)(%rsp), %r10
    mov     8(%r12), %rdi
    SCRATCH %rsi
    mov     %r14, %rdx
    lea     (L + 24)(%rsp), %rcx
    FORK_CALL node_state_bytes
    test    %rax, %rax
    jz      7f
    movq    $24, 8(%r14)                    # no bytes
    movq    $0, 16(%r14)
7:  mov     24(%rbp), %rdi
    mov     %r14, %rsi
    mov     %r13, %rdx
    call    lantern_app_buf_add
    LEAVE 80
8:  movq    $24, L(%rsp)                    # no memory: a ByteList of no bytes
    movq    $24, (L + 8)(%rsp)
    movq    $0, (L + 16)(%rsp)
    lea     L(%rsp), %rdi
    mov     $24, %esi
    call    lantern_app_dup
    test    %rax, %rax
    jz      9f
    mov     %rax, %rsi
    mov     24(%rbp), %rdi
    mov     $24, %edx
    call    lantern_app_buf_add
9:  LEAVE 80
END_FUNCTION lantern_app_state_bytes

/*
 * The Beacon API's sockets, without waiting: ACCEPTED takes a free slot (ADOPT) or a REFUSE,
 * RECEIVED joins its slot's buffer and the slot reads it, SENT ends a slot's draining once its bytes
 * are out, CLOSED frees the slot; a slot that waits for no answer with no bytes for
 * APP_API_IDLE_MS closes, as does a draining one; then the shell actions go out. rbp the
 * next event, r12 the end, r13 a slot, r14 an index, r15 the connection. Locals: L the wait.
 */
LOCAL_FUNCTION lantern_app_api_poll
    ENTER 48
    movq    $0, L(%rsp)
    mov     APP_API_SHELL(%rbx), %rdi
    lea     L(%rsp), %rsi
    mov     APP_API_EVENTS(%rbx), %rdx
    CALL_GLOBAL libp2p_shell_wait
    mov     APP_API_EVENTS(%rbx), %rax
    mov     8(%rax), %rbp
    add     %rax, %rbp
    mov     16(%rax), %r12
    add     %rbp, %r12
1:  cmp     %r12, %rbp
    jae     80f
    mov     8(%rbp), %rax
    cmp     $LIBP2P_EVENT_ACCEPTED, %rax
    jne     3f
    mov     APP_API_SLOTS(%rbx), %r13       # ACCEPTED: a free slot, or REFUSE
    xor     %r14d, %r14d
2:  cmp     (APP_OPTIONS + AppOptions_http_max_connections)(%rbx), %r14
    jae     21f
    cmpq    $0, 8(%r13)
    je      22f
    add     $APP_API_SLOT, %r13
    inc     %r14
    jmp     2b
21: mov     $LIBP2P_ACT_REFUSE_SIZE, %edi
    APP_API_RESERVE L, 79f
    movq    $LIBP2P_ACT_REFUSE_SIZE, (%rax)
    movq    $LIBP2P_ACTION_REFUSE, 8(%rax)
    mov     LIBP2P_EV_TOKEN(%rbp), %rcx
    mov     %rcx, LIBP2P_ACT_TOKEN(%rax)
    jmp     79f
22: mov     (%r13), %rax                    # a new generation, reading, no bytes, the time now
    inc     %rax
    mov     %rax, (%r13)
    movq    $APP_API_READING, 8(%r13)
    movq    $0, 16(%r13)
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rcx
    mov     %rcx, 24(%r13)
    movq    $0, 32(%r13)                    # no bytes in flight, no API_SENT owed, no first bytes owed
    movq    $0, 40(%r13)
    movq    $0, 48(%r13)
    mov     %rax, %r15
    shl     $32, %r15
    or      %r14, %r15
    mov     $LIBP2P_ACT_ADOPT_SIZE, %edi
    APP_API_RESERVE L, 79f
    movq    $LIBP2P_ACT_ADOPT_SIZE, (%rax)
    movq    $LIBP2P_ACTION_ADOPT, 8(%rax)
    mov     LIBP2P_EV_TOKEN(%rbp), %rcx
    mov     %rcx, LIBP2P_ACT_TOKEN(%rax)
    mov     %r15, (LIBP2P_ACT_TOKEN + 8)(%rax)
    jmp     79f
3:  cmp     $LIBP2P_EVENT_SENT, %rax        # SENT: fewer bytes in flight, and an API_SENT once owed
    jne     30f
    mov     LIBP2P_EV_CONN(%rbp), %r15
    mov     %r15, %rdi
    APP_LOOKUP_SLOT lantern_app_api_slot, 1, (L + 16), 79f
    mov     32(%rax), %rcx
    sub     LIBP2P_EV_COUNT(%rbp), %rcx
    jae     301f
    xor     %ecx, %ecx
301: mov    %rcx, 32(%rax)
    cmpq    $APP_API_DRAINING, 8(%rax)
    jne     302f
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rdx    # draining: bytes went out; with none left, the close
    mov     %rdx, 24(%rax)
    test    %rcx, %rcx
    jnz     79f
    mov     %r15, %rdi
    APP_API_REQUEST_CLOSE
    jmp     79f
302: lea    32(%rax), %rdi
    lea     L(%rsp), %rsi
    call    lantern_app_api_due
    test    %rax, %rax
    jnz     79f
    cmpq    $0, L(%rsp)
    je      79f
    mov     $NODE_EV_API_SENT, %edi
    mov     %r15, %rsi
    mov     %rdi, L(%rsp)
    mov     %rsi, (L + 8)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 16)(%rsp), %rsi
    call    lantern_app_api_note
    test    %rax, %rax
    jnz     79f
    lea     (L + 16)(%rsp), %rdi
    mov     $24, %esi
    call    lantern_app_event_put
    jmp     79f
30: cmp     $LIBP2P_EVENT_RECEIVED, %rax
    je      31f
    cmp     $LIBP2P_EVENT_CLOSED, %rax
    jne     79f
31: mov     LIBP2P_EV_CONN(%rbp), %r15      # the slot of the connection, at its generation
    mov     %r15, %rdi
    APP_LOOKUP_SLOT lantern_app_api_slot, 1, (L + 16), 79f
    mov     %rax, %r13
    cmpq    $LIBP2P_EVENT_CLOSED, 8(%rbp)
    jne     4f
    mov     $NODE_EV_API_CLOSED, %edi       # CLOSED: the node's stream ends, and the slot is free
    mov     %r15, %rsi
    mov     %rdi, L(%rsp)
    mov     %rsi, (L + 8)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 16)(%rsp), %rsi
    call    lantern_app_api_note
    test    %rax, %rax
    jnz     79f
    lea     (L + 16)(%rsp), %rdi
    mov     $24, %esi
    call    lantern_app_event_put
    movq    $0, 8(%r13)
    movq    $0, 16(%r13)
    jmp     79f
4:  cmpq    $APP_API_CLOSING, 8(%r13)       # RECEIVED, unless closing or draining: the bytes join the buffer
    jae     79f
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax
    mov     %rax, 24(%r13)
    mov     %r15d, %r14d
    mov     16(%r13), %rcx
    mov     LIBP2P_EV_COUNT(%rbp), %rdx
    lea     (%rcx,%rdx), %rax
    cmp     $APP_API_BUFFER, %rax
    jbe     5f
    cmpq    $APP_API_READING, 8(%r13)       # no room: while reading, what fits (then 413); else the connection closes
    jne     6f
    mov     $APP_API_BUFFER, %edx
    sub     %rcx, %rdx
    mov     $APP_API_BUFFER, %eax
5:  mov     %rax, 16(%r13)
    imul    $APP_API_SLOT_BYTES, %r14, %rdi
    add     APP_API_BUF(%rbx), %rdi
    lea     24(%rdi,%rcx), %rdi
    lea     LIBP2P_EV_DATA(%rbp), %rsi
    call    lantern_copy
    mov     %r14, %rdi
    call    lantern_app_api_read
    jmp     79f
6:  mov     %r15, %rdi
    APP_API_REQUEST_CLOSE
79: add     (%rbp), %rbp
    jmp     1b
80: mov     APP_API_EVENTS(%rbx), %rax      # the idle connections close
    movq    $0, 16(%rax)
    mov     APP_API_SLOTS(%rbx), %r13
    xor     %r14d, %r14d
81: cmp     (APP_OPTIONS + AppOptions_http_max_connections)(%rbx), %r14
    jae     85f
    cmpq    $APP_API_READING, 8(%r13)       # reading, or draining, with no bytes for APP_API_IDLE_MS
    je      82f
    cmpq    $APP_API_DRAINING, 8(%r13)
    jne     84f
82: mov     24(%r13), %rax
    add     $APP_API_IDLE_MS, %rax
    cmp     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax
    ja      84f
    mov     (%r13), %rdi
    shl     $32, %rdi
    or      %r14, %rdi
    APP_API_REQUEST_CLOSE
84: add     $APP_API_SLOT, %r13
    inc     %r14
    jmp     81b
85: call    lantern_app_api_flush
    LEAVE 48
END_FUNCTION lantern_app_api_poll

/* rax = the monotonic microseconds of libp2p_shell_clock. */
LOCAL_FUNCTION lantern_app_met_us
    FRAME 0
    lea     APP_MET_TICK(%rbx), %rdi
    CALL_GLOBAL libp2p_shell_clock
    mov     (APP_MET_TICK + LIBP2P_TICK_US)(%rbx), %rax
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
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    mul     %rcx
    mov     $-1, %r9
    xor     %r8d, %r8d
    test    %rdx, %rdx
    cmovne  %r9, %rax
    mov     16(%rdi), %rcx
    mov     24(%rdi), %rdx
    sub     %rdx, %rcx
    cmovb   %r8, %rcx
    sub     %rax, %rcx
    cmovb   %r8, %rcx
    mov     $1000, %eax
    mul     %rcx
    test    %rdx, %rdx
    cmovne  %r9, %rax
    mov     %rax, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_met_delay

/*
 * The metrics of a work that ran (app.md, the metrics): its run time since APP_MET_T0 and a
 * result other than LANTERN_OK, by kind; then by kind: gossip by topic and result, the requests
 * served by method, the column times and counts, a published block, an epoch crossed by a block
 * import or slot processing. rdi its
 * kind, rsi its data's table entry or 0. rbp the WORK_DONE event, r12 the kind, r13 the data
 * entry, r14 the microseconds, r15 the kind's slot. Locals: L the topic, L+8 the result's index.
 */
LOCAL_FUNCTION lantern_app_met_work
    ENTER 48
    mov     %rdi, %r12
    mov     %rsi, %r13
    call    lantern_app_met_us
    sub     APP_MET_T0(%rbx), %rax
    mov     %rax, %r14
    mov     APP_WORK_EVENT(%rbx), %rbp
    cmp     $NODE_WORK_RECONSTRUCT, %r12
    ja      99f
    ADDRESS %rax, app_work_slots
    movzbl  (%rax,%r12), %r15d
    imul    $Histogram__mem, %r15, %rdi     # its run time and failures, by kind
    add     $AppMetrics_work_seconds, %rdi
    mov     $METRIC_BOUNDS_WORK, %esi
    mov     %r14, %rdx
    APP_OBSERVE 16
    cmpq    $0, NodeEvent_result(%rbp)
    je      1f
    incq    (APP_METRICS + AppMetrics_work_failures)(%rbx,%r15,8)
1:  cmp     $NODE_WORK_GOSSIP, %r12
    jne     20f
    movzbl  NodeAction_arg(%rbp), %ecx      # GOSSIP: by topic and result (accept, ignore, reject)
    cmp     $GOSSIP_NAMES, %ecx
    jbe     2f
    xor     %ecx, %ecx
2:  mov     NodeEvent_result(%rbp), %rax
    xor     %edx, %edx
    test    %rax, %rax
    jz      3f
    mov     $2, %edx
    cmp     $LANTERN_GOSSIP_REJECT, %rax
    je      3f
    mov     $1, %edx
3:  mov     %rcx, L(%rsp)
    mov     %rdx, (L + 8)(%rsp)
    lea     (%rcx,%rcx,2), %rax
    add     %rdx, %rax
    incq    (APP_METRICS + AppMetrics_gossip_results)(%rbx,%rax,8)
    cmp     $2, %rdx
    jne     4f
    AM_INC  validation_failures
4:  imul    $Histogram__mem, %rcx, %rdi
    add     $AppMetrics_gossip_seconds, %rdi
    mov     $METRIC_BOUNDS_WORK, %esi
    mov     %r14, %rdx
    APP_OBSERVE 16
    mov     L(%rsp), %rcx
    mov     (L + 8)(%rsp), %rdx
    cmp     $GOSSIP_DATA_COLUMN_SIDECAR, %rcx
    jne     5f
    AM_INC  column_requests
    test    %rdx, %rdx
    jnz     41f
    AM_INC  column_successes
41: mov     $AppMetrics_gossip_verification, %edi
    mov     $METRIC_BOUNDS_DEFAULT, %esi
    mov     %r14, %rdx
    APP_OBSERVE 16
    jmp     99f
5:  cmp     $GOSSIP_BEACON_AGGREGATE_AND_PROOF, %rcx
    jne     6f
    AM_INC  aggregates_received
    jmp     99f
6:  cmp     $GOSSIP_BEACON_ATTESTATION, %rcx
    jne     7f
    AM_INC  attestations_received
    test    %rdx, %rdx
    jnz     99f
    mov     NodeEvent_root(%rbp), %rsi
    mov     %rsi, L(%rsp)
    mov     (APP_CONFIG + CONFIG_SLOT_DURATION_MS)(%rbx), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     APP_STORE(%rbx), %rcx
    mov     Store_time_ms(%rcx), %rax
    mov     %rax, (L + 16)(%rsp)
    mov     Store_genesis_time_ms(%rcx), %rax
    mov     %rax, (L + 24)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 32)(%rsp), %rsi
    call    lantern_app_met_delay
    test    %rax, %rax
    jnz     99f
    mov     $AppMetrics_attestation_delay, %edi
    mov     $METRIC_BOUNDS_DELAY, %esi
    mov     (L + 32)(%rsp), %rdx
    APP_OBSERVE 16
    jmp     99f
7:  cmp     $GOSSIP_ATTESTER_SLASHING, %rcx
    jne     8f
    AM_INC  attester_slashings_received
    jmp     99f
8:  cmp     $GOSSIP_BEACON_BLOCK, %rcx
    jne     99f
    test    %rdx, %rdx
    jnz     99f
    AM_INC  gossip_blocks_imported
    test    %r13, %r13
    jz      99f
    mov     8(%r13), %rax                   # its delay: its slot at bytes 100 to 108 of the SignedBeaconBlock
    cmpq    $108, 16(%rax)
    jb      99f
    mov     8(%rax), %rcx
    mov     100(%rax,%rcx), %rsi
    mov     %rsi, L(%rsp)
    mov     (APP_CONFIG + CONFIG_SLOT_DURATION_MS)(%rbx), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     APP_STORE(%rbx), %rcx
    mov     Store_time_ms(%rcx), %rax
    mov     %rax, (L + 16)(%rsp)
    mov     Store_genesis_time_ms(%rcx), %rax
    mov     %rax, (L + 24)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 32)(%rsp), %rsi
    call    lantern_app_met_delay
    test    %rax, %rax
    jnz     99f
    mov     $AppMetrics_block_delay, %edi
    mov     $METRIC_BOUNDS_DELAY, %esi
    mov     (L + 32)(%rsp), %rdx
    APP_OBSERVE 16
    jmp     99f
20: cmp     $NODE_WORK_SERVE, %r12
    jne     30f
    movzbl  (NodeAction_arg + 1)(%rbp), %eax  # SERVE: by method
    cmp     $REQRESP_METHODS, %eax
    jbe     21f
    xor     %eax, %eax
21: incq    (APP_METRICS + AppMetrics_served)(%rbx,%rax,8)
    jmp     99f
30: cmp     $NODE_WORK_RECONSTRUCT, %r12
    jne     40f
    mov     $AppMetrics_reconstruction, %edi
    mov     $METRIC_BOUNDS_DEFAULT, %esi
    mov     %r14, %rdx
    APP_OBSERVE 16
    cmpq    $0, NodeEvent_result(%rbp)
    jne     99f
    test    %r13, %r13                      # the columns it rebuilt: NUMBER_OF_COLUMNS less the ByteLists of data
    jz      99f
    mov     8(%r13), %rax
    mov     16(%r13), %rcx
    add     %rax, %rcx
    mov     $NUMBER_OF_COLUMNS, %edx
31: lea     24(%rax), %rsi
    cmp     %rcx, %rsi
    ja      32f
    mov     (%rax), %rsi
    cmp     $24, %rsi
    jb      32f
    add     $7, %rsi
    and     $-8, %rsi
    add     %rsi, %rax
    dec     %rdx
    jnz     31b
32: add     %rdx, (APP_METRICS + AppMetrics_reconstructed_columns)(%rbx)
    jmp     99f
40: cmp     $NODE_WORK_PUBLISH_SIDECARS, %r12
    jne     50f
    mov     $AppMetrics_computation, %edi
    mov     $METRIC_BOUNDS_DEFAULT, %esi
    mov     %r14, %rdx
    APP_OBSERVE 16
    jmp     99f
50: cmp     $NODE_WORK_BLOB, %r12           # BLOB of a column sidecar from a response: its check
    jne     60f
    cmpq    $1, NodeAction_arg(%rbp)
    jne     99f
    mov     $AppMetrics_kzg_batch, %edi
    mov     $METRIC_BOUNDS_KZG, %esi
    mov     %r14, %rdx
    APP_OBSERVE 16
    jmp     99f
60: cmp     $NODE_WORK_PUBLISH_CHECK, %r12
    jne     70f
    cmpq    $0, NodeEvent_result(%rbp)
    jne     99f
    AM_INC  blocks_proposed
    jmp     99f
70: cmp     $NODE_WORK_SLOTS, %r12          # SLOTS to its arg, IMPORT_BLOCK to its block's slot:
    jne     71f                             # across an epoch boundary from its state's slot
    mov     NodeAction_arg(%rbp), %rax
    jmp     72f
71: cmp     $NODE_WORK_IMPORT_BLOCK, %r12
    jne     99f
    test    %r13, %r13
    jz      99f
    mov     8(%r13), %rcx
    cmpq    $108, 16(%rcx)
    jb      99f
    mov     8(%rcx), %rax
    mov     100(%rcx,%rax), %rax
72: xor     %edx, %edx
    mov     $SLOTS_PER_EPOCH, %ecx
    div     %rcx
    mov     %rax, %rsi
    mov     APP_MET_S0(%rbx), %rax
    xor     %edx, %edx
    div     %rcx
    cmp     %rax, %rsi
    jbe     99f
    AM_INC  epoch_transitions
    mov     $AppMetrics_epoch_seconds, %edi
    mov     $METRIC_BOUNDS_WORK, %esi
    mov     %r14, %rdx
    APP_OBSERVE 16
99: LEAVE 48
END_FUNCTION lantern_app_met_work

/*
 * The metrics server (app.md): with --metrics categories, a shell context of APP_MET_CONNS
 * connections that listens on --metrics-address and --metrics-port, and its buffers: rax = 0, or 2
 * after a line on the standard error. Locals: L ShellParams or an Address, L+32 a size or a
 * ListenResult (LIBP2P_LR_SIZE, 40 bytes).
 */
.if 32 + LIBP2P_LR_SIZE > 80
.error "app_met_start: its locals hold no ListenResult"
.endif
LOCAL_FUNCTION lantern_app_met_start
    ENTER 80
    call    lantern_app_met_us                      # the start, for the uptime
    mov     %rax, APP_MET_START_US(%rbx)
    mov     (APP_MET_TICK + LIBP2P_TICK_UNIX)(%rbx), %rax
    mov     %rax, APP_MET_START_S(%rbx)
    cmpq    $0, (APP_OPTIONS + AppOptions_metrics)(%rbx)
    je      8f
    movq    $APP_MET_CONNS, L(%rsp)
    movq    $APP_MET_WINDOW, (L + 8)(%rsp)
    lea     L(%rsp), %rdi
    lea     (L + 32)(%rsp), %rsi
    CALL_GLOBAL libp2p_shell_size
    test    %rax, %rax
    jnz     97f
    mov     $APP_MET_SHELL, %edi
    mov     (L + 32)(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    mov     %rax, %rsi
    lea     L(%rsp), %rdi
    CALL_GLOBAL libp2p_shell_init
    test    %rax, %rax
    jnz     97f
    mov     $APP_MET_EVENTS, %edi
    mov     $APP_MET_EVENT_BYTES, %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $24, 8(%rax)
    movq    $0, 16(%rax)
    mov     $APP_MET_ACT, %edi
    mov     $APP_MET_ACT_BYTES, %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      97f
    movq    $24, 8(%rax)
    movq    $0, 16(%rax)
    movq    $24, APP_MET_EMPTY(%rbx)        # the empty ByteList, and each slot's request ByteList
    movq    $24, (APP_MET_EMPTY + 8)(%rbx)
    movq    $0, (APP_MET_EMPTY + 16)(%rbx)
    lea     APP_MET_SLOT0(%rbx), %rax
    mov     $APP_MET_CONNS, %ecx
1:  movq    $(24 + METRICS_HEAD_MAX), APP_MET_REQUEST(%rax)
    movq    $24, (APP_MET_REQUEST + 8)(%rax)
    movq    $0, (APP_MET_REQUEST + 16)(%rax)
    add     $APP_MET_SLOT, %rax
    dec     %ecx
    jnz     1b
    movq    $4, L(%rsp)                     # listen: TCP --metrics-address, --metrics-port
    mov     (APP_OPTIONS + AppOptions_metrics_port)(%rbx), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     (APP_OPTIONS + AppOptions_metrics_address)(%rbx), %rax
    mov     %rax, (L + 16)(%rsp)
    movq    $0, (L + 24)(%rsp)
    mov     APP_MET_SHELL(%rbx), %rdi
    lea     L(%rsp), %rsi
    lea     (L + 32)(%rsp), %rdx
    CALL_GLOBAL libp2p_shell_listen
    cmpq    $0, (L + 32)(%rsp)
    jne     96f
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # metrics on TCP <address>:<port>
    ADDRESS %rdi, app_m_metrics
    mov     $app_m_metrics_len, %esi
    APP_LINE_TEXT
    lea     (APP_OPTIONS + AppOptions_metrics_address)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    call    lantern_app_line_ip4
    ADDRESS %rdi, app_t_colon
    mov     $1, %esi
    APP_LINE_TEXT
    mov     (APP_OPTIONS + AppOptions_metrics_port)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_INFO, %edi
    call    lantern_app_line_end
8:  xor     %eax, %eax
    LEAVE 80
96: lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # listen on TCP port <p>: error <n>
    ADDRESS %rdi, app_m_listen
    mov     $app_m_listen_len, %esi
    APP_LINE_TEXT
    mov     (APP_OPTIONS + AppOptions_metrics_port)(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_error
    mov     $app_m_error_len, %esi
    APP_LINE_TEXT
    mov     (L + 32)(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    mov     $2, %eax
    LEAVE 80
97: call    lantern_app_no_memory
    LEAVE 80
END_FUNCTION lantern_app_met_start

/* A byte offset for an open slot of this generation, or UINT64_MAX.
 * Pointers in ABI order: slot table, connection/count/stride, output word. */
LOCAL_FUNCTION lantern_app_met_slot
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    shl     $32, %rax
    shr     $32, %rax
    cmp     8(%rsi), %rax
    jae     9f
    imul    16(%rsi), %rax
    add     %rax, %rdi
    mov     (%rsi), %rcx
    shr     $32, %rcx
    cmp     (%rdi), %rcx
    jne     9f
    cmpq    $0, 8(%rdi)
    jne     8f
9:  mov     $-1, %rax
8:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_met_slot

/* The metrics server's shell actions go out; their results come at the next poll. */
LOCAL_FUNCTION lantern_app_met_flush
    FRAME 0
    mov     APP_MET_ACT(%rbx), %rsi
    cmpq    $0, 16(%rsi)
    je      9f
    mov     APP_MET_SHELL(%rbx), %rdi
    mov     APP_MET_EVENTS(%rbx), %rdx
    CALL_GLOBAL libp2p_shell_perform
    mov     APP_MET_ACT(%rbx), %rax
    movq    $0, 16(%rax)
9:  UNFRAME 0
END_FUNCTION lantern_app_met_flush

/* (capacity, used, request) -> payload offset. Status 1 if too large. */
LOCAL_FUNCTION lantern_app_met_room
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    mov     8(%rdi), %rcx
    mov     16(%rdi), %rdx
    xor     %r8d, %r8d
    mov     $1, %r9d
    sub     %rdx, %rax
    cmovb   %r9, %r8
    xor     %r9d, %r9d
    cmp     %rcx, %rax
    cmovb   %r9, %rcx
    mov     %rcx, (%rsi)
    mov     %r8, %rax
    ret
END_FUNCTION lantern_app_met_room

/* Scratch holds the three inputs and one output. Flush only for a
 * successful reservation that restarts a nonempty action list. */
.macro APP_MET_RESERVE loc, miss
    mov     APP_MET_ACT(%rbx), %rax
    mov     (%rax), %rcx
    sub     $24, %rcx
    mov     16(%rax), %rdx
    mov     %rcx, \loc(%rsp)
    mov     %rdx, (\loc + 8)(%rsp)
    mov     %rdi, (\loc + 16)(%rsp)
    lea     \loc(%rsp), %rdi
    lea     (\loc + 24)(%rsp), %rsi
    call    lantern_app_met_room
    test    %rax, %rax
    jnz     \miss
    mov     (\loc + 8)(%rsp), %rcx
    cmp     (\loc + 24)(%rsp), %rcx
    je      771f
    call    lantern_app_met_flush
771:
    mov     APP_MET_ACT(%rbx), %rax
    mov     (\loc + 24)(%rsp), %rcx
    mov     (\loc + 16)(%rsp), %rdx
    add     %rcx, %rdx
    mov     %rdx, 16(%rax)
    lea     24(%rax,%rcx), %rax
.endm

/* Encode an already reserved CLOSE and retain the slot until CLOSED.
 * Inputs in ABI order: connection, slot mode, action output. */
LOCAL_FUNCTION lantern_app_met_close
    UNWIND_END_PROLOGUE
    mov     (%rdi), %rax
    movq    $LIBP2P_ACT_CLOSE_SIZE, (%rdx)
    movq    $LIBP2P_ACTION_CLOSE, 8(%rdx)
    mov     %rax, LIBP2P_ACT_CONN(%rdx)
    movq    $APP_MET_CLOSING, (%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_app_met_close

/* Keep the connection and mode address across the reservation. The lookup
 * and reservation use the same last 32 bytes of the caller's scratch. */
.macro APP_MET_REQUEST_CLOSE
    mov     %rdi, L(%rsp)
    APP_LOOKUP_SLOT lantern_app_met_slot, 0, (L + 16), 772f
    lea     8(%rax), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     $LIBP2P_ACT_CLOSE_SIZE, %edi
    APP_MET_RESERVE (L + 16), 772f
    mov     %rax, %rdx
    mov     (L + 8)(%rsp), %rsi
    lea     L(%rsp), %rdi
    call    lantern_app_met_close
772:
.endm

/*
 * The sources of the metrics (app.md): lantern_metrics_node of the node and the store; the head
 * state's values by lantern_<fork>_metrics_state, again only for a new head state; the node's
 * counters; the app's run times. Locals: L the state, L+8 the block.
 */
LOCAL_FUNCTION lantern_app_met_sources
    ENTER 64
    mov     APP_NODE(%rbx), %rdi
    mov     APP_STORE(%rbx), %rsi
    lea     APP_MET_NODE(%rbx), %rdx
    CALL_GLOBAL lantern_metrics_node
    mov     (APP_MET_NODE + MetricsNode_head_state_id)(%rbx), %rdi
    cmp     APP_MET_STATE_ID(%rbx), %rdi
    je      5f
    movq    $0, APP_MET_STATE_ID(%rbx)
    movq    $0, (APP_MET_STATE + MetricsState_present)(%rbx)
    APP_FIND_BUF (L + 32)
    test    %rax, %rax
    jz      5f
    mov     8(%rax), %rax
    mov     %rax, L(%rsp)
    lea     APP_MET_EMPTY(%rbx), %rax       # the head block's bytes, or none
    mov     %rax, (L + 8)(%rsp)
    mov     (APP_MET_NODE + MetricsNode_head_block_id)(%rbx), %rdi
    APP_FIND_BUF (L + 32)
    test    %rax, %rax
    jz      3f
    mov     8(%rax), %rax
    mov     %rax, (L + 8)(%rsp)
3:  mov     L(%rsp), %rax
    lea     NODE_STATE_SLOT(%rax), %rdi
    lea     APP_CONFIG(%rbx), %rsi
    lea     (L + 16)(%rsp), %rdx
    call    lantern_app_fork
    mov     (L + 16)(%rsp), %r10
    mov     L(%rsp), %rdi
    mov     (L + 8)(%rsp), %rsi
    lea     APP_MET_STATE(%rbx), %rdx
    FORK_CALL metrics_state
    mov     (APP_MET_NODE + MetricsNode_head_state_id)(%rbx), %rax
    mov     %rax, APP_MET_STATE_ID(%rbx)
5:  lea     APP_MET_STATE(%rbx), %rax       # MetricsSources
    mov     %rax, (APP_MET_SOURCES + MetricsSources_state)(%rbx)
    lea     APP_MET_NODE(%rbx), %rax
    mov     %rax, (APP_MET_SOURCES + MetricsSources_node)(%rbx)
    mov     APP_NODE(%rbx), %rax
    add     $Node_metrics, %rax
    mov     %rax, (APP_MET_SOURCES + MetricsSources_counters)(%rbx)
    lea     APP_METRICS(%rbx), %rax
    mov     %rax, (APP_MET_SOURCES + MetricsSources_app)(%rbx)
    lea     APP_MET_SHELLP(%rbx), %rdi      # MetricsProcess: the shell's values, the buffers, the times
    CALL_GLOBAL lantern_shell_process
    mov     APP_MET_SHELLP(%rbx), %rax
    mov     %rax, (APP_MET_PROCESS + MetricsProcess_cpu_us)(%rbx)
    mov     (APP_MET_SHELLP + 8)(%rbx), %rax
    mov     %rax, (APP_MET_PROCESS + MetricsProcess_max_rss_bytes)(%rbx)
    mov     (APP_MET_SHELLP + 16)(%rbx), %rax
    mov     %rax, (APP_MET_PROCESS + MetricsProcess_max_fds)(%rbx)
    mov     APP_BUFS(%rbx), %rcx
    mov     (APP_BUFS + 8)(%rbx), %rdx
    mov     %rdx, (APP_MET_PROCESS + MetricsProcess_buffers)(%rbx)
    xor     %eax, %eax
6:  test    %rdx, %rdx
    jz      7f
    add     16(%rcx), %rax
    add     $APP_BUF_ENTRY, %rcx
    dec     %rdx
    jmp     6b
7:  mov     %rax, (APP_MET_PROCESS + MetricsProcess_buffer_bytes)(%rbx)
    mov     APP_MET_START_S(%rbx), %rax
    mov     %rax, (APP_MET_PROCESS + MetricsProcess_start_s)(%rbx)
    call    lantern_app_met_us
    sub     APP_MET_START_US(%rbx), %rax
    mov     %rax, (APP_MET_PROCESS + MetricsProcess_uptime_us)(%rbx)
    mov     APP_ENGINE(%rbx), %rax
    mov     %rax, (APP_MET_PROCESS + MetricsProcess_engine)(%rbx)
    xor     %eax, %eax                      # the Beacon API's connections open
    mov     APP_API_SLOTS(%rbx), %rcx
    mov     (APP_OPTIONS + AppOptions_http_max_connections)(%rbx), %rdx
    test    %rcx, %rcx
    jz      9f
8:  test    %rdx, %rdx
    jz      9f
    cmpq    $0, 8(%rcx)
    je      81f
    inc     %rax
81: add     $APP_API_SLOT, %rcx
    dec     %rdx
    jmp     8b
9:  mov     %rax, (APP_MET_PROCESS + MetricsProcess_api_open)(%rbx)
    lea     APP_MET_PROCESS(%rbx), %rax
    mov     %rax, (APP_MET_SOURCES + MetricsSources_process)(%rbx)
    movq    $0, (APP_MET_SOURCES + MetricsSources_gossip)(%rbx)
    movq    $0, (APP_MET_SOURCES + MetricsSources_profile)(%rbx)
    LEAVE 64
END_FUNCTION lantern_app_met_sources

/*
 * The slot index rdi sends more of its answer, while the shell's send buffer has room, in
 * SENDs of at most APP_MET_PIECE bytes; with the last bytes out and none in flight, the connection
 * closes. r12 the slot, r13 the connection, r14 the bytes of a SEND, r15 its action.
 */
LOCAL_FUNCTION lantern_app_met_send
    ENTER 48
    imul    $APP_MET_SLOT, %rdi, %r12
    lea     APP_MET_SLOT0(%rbx,%r12), %r12
    mov     (%r12), %r13
    shl     $32, %r13
    or      %rdi, %r13
    cmpq    $APP_MET_SENDING, 8(%r12)
    jne     9f
1:  mov     40(%r12), %r14                  # the bytes left, the room of the window, a piece
    sub     48(%r12), %r14
    jz      5f
    mov     $APP_MET_WINDOW, %eax
    sub     56(%r12), %rax
    jbe     9f
    cmp     %rax, %r14
    jbe     2f
    mov     %rax, %r14
2:  cmp     $APP_MET_PIECE, %r14
    jbe     3f
    mov     $APP_MET_PIECE, %r14d
3:  lea     (LIBP2P_ACT_SEND_DATA + 7)(%r14), %rdi
    and     $-8, %rdi
    APP_MET_RESERVE L, 8f
    mov     %rax, %r15
    lea     (LIBP2P_ACT_SEND_DATA + 7)(%r14), %rax
    and     $-8, %rax
    mov     %rax, (%r15)
    movq    $LIBP2P_ACTION_SEND, 8(%r15)
    mov     %r13, LIBP2P_ACT_CONN(%r15)
    mov     %r14, (LIBP2P_ACT_CONN + 8)(%r15)
    lea     LIBP2P_ACT_SEND_DATA(%r15), %rdi
    mov     24(%r12), %rsi
    add     48(%r12), %rsi
    add     $24, %rsi
    mov     %r14, %rdx
    call    lantern_copy
    add     %r14, 48(%r12)
    add     %r14, 56(%r12)
    jmp     1b
5:  cmpq    $0, 56(%r12)                    # all out: the close once none is in flight
    jne     9f
8:  mov     %r13, %rdi
    APP_MET_REQUEST_CLOSE
9:  LEAVE 48
END_FUNCTION lantern_app_met_send

/*
 * The slot index rdi, while it reads: lantern_metrics_answer of its request bytes, in its
 * answer's memory, which doubles while short (APP_MET_TRIES times); then the answer goes. r12 the
 * slot, r13 the index, r14 the tries. Locals: L a size.
 */
LOCAL_FUNCTION lantern_app_met_answer
    ENTER 48
    mov     %rdi, %r13
    imul    $APP_MET_SLOT, %rdi, %r12
    lea     APP_MET_SLOT0(%rbx,%r12), %r12
    cmpq    $APP_MET_READING, 8(%r12)
    jne     9f
    call    lantern_app_met_sources
    xor     %r14d, %r14d
1:  cmpq    $0, 24(%r12)                    # the answer's memory: APP_MET_OUT at first
    jne     2f
    imul    $APP_MET_SLOT, %r13, %rdi
    add     $(APP_MET_SLOT0 + 24), %rdi
    mov     $APP_MET_OUT, %esi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      8f
2:  mov     24(%r12), %rcx
    mov     32(%r12), %rax
    mov     %rax, (%rcx)
    sub     $32, %rsp                       # the seventh to tenth arguments: process, gossip, profile, out
    mov     (APP_MET_SOURCES + MetricsSources_process)(%rbx), %rax
    mov     %rax, (%rsp)
    mov     (APP_MET_SOURCES + MetricsSources_gossip)(%rbx), %rax
    mov     %rax, 8(%rsp)
    mov     (APP_MET_SOURCES + MetricsSources_profile)(%rbx), %rax
    mov     %rax, 16(%rsp)
    mov     %rcx, 24(%rsp)
    lea     APP_MET_REQUEST(%r12), %rdi
    lea     (APP_OPTIONS + AppOptions_metrics)(%rbx), %rsi
    mov     (APP_MET_SOURCES + MetricsSources_state)(%rbx), %rdx
    mov     (APP_MET_SOURCES + MetricsSources_node)(%rbx), %rcx
    mov     (APP_MET_SOURCES + MetricsSources_counters)(%rbx), %r8
    mov     (APP_MET_SOURCES + MetricsSources_app)(%rbx), %r9
    CALL_GLOBAL lantern_metrics_answer
    add     $32, %rsp
    cmp     $LANTERN_HTTP_MORE, %rax
    je      9f
    test    %rax, %rax
    jz      4f
    inc     %r14                            # short: twice the memory
    cmp     $APP_MET_TRIES, %r14
    jae     8f
    mov     32(%r12), %rsi
    add     %rsi, %rsi
    mov     %rsi, L(%rsp)
    imul    $APP_MET_SLOT, %r13, %rdi
    add     $(APP_MET_SLOT0 + 24), %rdi
    call    lantern_app_unmap
    imul    $APP_MET_SLOT, %r13, %rdi
    add     $(APP_MET_SLOT0 + 24), %rdi
    mov     L(%rsp), %rsi
    call    lantern_app_alloc
    test    %rax, %rax
    jz      8f
    jmp     2b
4:  mov     24(%r12), %rax                  # the answer goes
    mov     16(%rax), %rax
    mov     %rax, 40(%r12)
    movq    $0, 48(%r12)
    movq    $APP_MET_SENDING, 8(%r12)
    mov     %r13, %rdi
    call    lantern_app_met_send
    jmp     9f
8:  mov     (%r12), %rdi                    # no memory: the connection closes
    shl     $32, %rdi
    or      %r13, %rdi
    APP_MET_REQUEST_CLOSE
9:  LEAVE 48
END_FUNCTION lantern_app_met_answer

/*
 * The metrics server's sockets, without waiting (app.md): ACCEPTED takes a free slot (ADOPT) or
 * a REFUSE; RECEIVED joins a reading slot's request bytes, and the slot answers; SENT sends more of
 * the answer; CLOSED frees the slot; a slot with no bytes for APP_API_IDLE_MS closes; then the
 * shell actions go out. rbp the next event, r12 the end, r13 a slot, r14 an index, r15 the
 * connection. Locals: L the wait.
 */
LOCAL_FUNCTION lantern_app_met_poll
    ENTER 48
    cmpq    $0, APP_MET_SHELL(%rbx)
    je      99f
    movq    $0, L(%rsp)
    mov     APP_MET_SHELL(%rbx), %rdi
    lea     L(%rsp), %rsi
    mov     APP_MET_EVENTS(%rbx), %rdx
    CALL_GLOBAL libp2p_shell_wait
    mov     APP_MET_EVENTS(%rbx), %rax
    mov     8(%rax), %rbp
    add     %rax, %rbp
    mov     16(%rax), %r12
    add     %rbp, %r12
1:  cmp     %r12, %rbp
    jae     80f
    mov     8(%rbp), %rax
    cmp     $LIBP2P_EVENT_ACCEPTED, %rax
    jne     3f
    lea     APP_MET_SLOT0(%rbx), %r13       # ACCEPTED: a free slot, or REFUSE
    xor     %r14d, %r14d
2:  cmp     $APP_MET_CONNS, %r14
    jae     21f
    cmpq    $APP_MET_FREE, 8(%r13)
    je      22f
    add     $APP_MET_SLOT, %r13
    inc     %r14
    jmp     2b
21: mov     $LIBP2P_ACT_REFUSE_SIZE, %edi
    APP_MET_RESERVE L, 79f
    movq    $LIBP2P_ACT_REFUSE_SIZE, (%rax)
    movq    $LIBP2P_ACTION_REFUSE, 8(%rax)
    mov     LIBP2P_EV_TOKEN(%rbp), %rcx
    mov     %rcx, LIBP2P_ACT_TOKEN(%rax)
    jmp     79f
22: mov     (%r13), %rax                    # a new generation, reading, no bytes, the time now
    inc     %rax
    mov     %rax, (%r13)
    movq    $APP_MET_READING, 8(%r13)
    mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rcx
    mov     %rcx, 16(%r13)
    movq    $0, 56(%r13)
    movq    $0, (APP_MET_REQUEST + 16)(%r13)
    mov     %rax, %r15
    shl     $32, %r15
    or      %r14, %r15
    mov     $LIBP2P_ACT_ADOPT_SIZE, %edi
    APP_MET_RESERVE L, 79f
    movq    $LIBP2P_ACT_ADOPT_SIZE, (%rax)
    movq    $LIBP2P_ACTION_ADOPT, 8(%rax)
    mov     LIBP2P_EV_TOKEN(%rbp), %rcx
    mov     %rcx, LIBP2P_ACT_TOKEN(%rax)
    mov     %r15, (LIBP2P_ACT_TOKEN + 8)(%rax)
    jmp     79f
3:  mov     LIBP2P_EV_CONN(%rbp), %r15      # the others: the slot of the connection, at its generation
    mov     %r15, %rdi
    APP_LOOKUP_SLOT lantern_app_met_slot, 0, (L + 16), 79f
    mov     %rax, %r13
    mov     %r15d, %r14d
    mov     8(%rbp), %rax
    cmp     $LIBP2P_EVENT_CLOSED, %rax      # CLOSED: the slot is free
    jne     4f
    movq    $APP_MET_FREE, 8(%r13)
    jmp     79f
4:  mov     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rcx
    cmp     $LIBP2P_EVENT_SENT, %rax        # SENT: fewer bytes in flight, then more
    jne     5f
    mov     %rcx, 16(%r13)
    mov     56(%r13), %rcx
    sub     LIBP2P_EV_COUNT(%rbp), %rcx
    jae     41f
    xor     %ecx, %ecx
41: mov     %rcx, 56(%r13)
    mov     %r14, %rdi
    call    lantern_app_met_send
    jmp     79f
5:  cmp     $LIBP2P_EVENT_RECEIVED, %rax    # RECEIVED while reading: what fits joins the request bytes
    jne     79f
    cmpq    $APP_MET_READING, 8(%r13)
    jne     79f
    mov     %rcx, 16(%r13)
    mov     (APP_MET_REQUEST + 16)(%r13), %rcx
    mov     $METRICS_HEAD_MAX, %edx
    sub     %rcx, %rdx
    cmp     LIBP2P_EV_COUNT(%rbp), %rdx
    jbe     51f
    mov     LIBP2P_EV_COUNT(%rbp), %rdx
51: add     %rdx, (APP_MET_REQUEST + 16)(%r13)
    lea     (APP_MET_REQUEST + 24)(%r13,%rcx), %rdi
    lea     LIBP2P_EV_DATA(%rbp), %rsi
    call    lantern_copy
    mov     %r14, %rdi
    call    lantern_app_met_answer
79: add     (%rbp), %rbp
    jmp     1b
80: mov     APP_MET_EVENTS(%rbx), %rax      # the idle connections close
    movq    $0, 16(%rax)
    lea     APP_MET_SLOT0(%rbx), %r13
    xor     %r14d, %r14d
81: cmp     $APP_MET_CONNS, %r14
    jae     85f
    cmpq    $APP_MET_READING, 8(%r13)
    je      82f
    cmpq    $APP_MET_SENDING, 8(%r13)
    jne     84f
82: mov     16(%r13), %rax
    add     $APP_API_IDLE_MS, %rax
    cmp     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax
    ja      84f
    mov     (%r13), %rdi
    shl     $32, %rdi
    or      %r14, %rdi
    APP_MET_REQUEST_CLOSE
84: add     $APP_MET_SLOT, %r13
    inc     %r14
    jmp     81b
85: call    lantern_app_met_flush
99: LEAVE 48
END_FUNCTION lantern_app_met_poll

/* Each event of the shell becomes a NODE_EV_P2P event of the next step, but those of the engine's connection. rbp the next event, r12 the end. Locals: L the header. */
LOCAL_FUNCTION lantern_app_p2p_events
    ENTER 16
    mov     APP_SHELL_EVENTS(%rbx), %rax
    mov     8(%rax), %rbp
    add     %rax, %rbp
    mov     16(%rax), %r12
    add     %rbp, %r12
1:  cmp     %r12, %rbp
    jae     9f
    mov     %rbp, %rdi                      # a datagram of discv5
    lea     APP_DV_SOCKET(%rbx), %rsi
    mov     APP_DV_EVENTS(%rbx), %rdx
    lea     L(%rsp), %rcx
    call    lantern_app_dv_datagram
    test    %rax, %rax
    jnz     10f
    cmpq    $0, L(%rsp)
    je      11f
10:
    AM_INC  dv_in
    jmp     2f
11:
    mov     %rbp, %rdi                      # the engine's connection
    call    lantern_app_engine_event
    test    %rax, %rax
    jnz     2f
    mov     %rbp, %rdi                      # a builder call's connection
    call    lantern_app_builder_event
    test    %rax, %rax
    jnz     2f
    mov     8(%rbp), %rax                   # the metrics of the transport (app.md)
    mov     LIBP2P_EV_COUNT(%rbp), %rcx
    cmp     $LIBP2P_EVENT_RECEIVED, %rax
    jne     31f
    add     %rcx, (APP_METRICS + AppMetrics_rx_bytes)(%rbx)
    jmp     39f
31: cmp     $LIBP2P_EVENT_SENT, %rax
    jne     32f
    add     %rcx, (APP_METRICS + AppMetrics_tx_bytes)(%rbx)
    jmp     39f
32: cmp     $LIBP2P_EVENT_ACCEPTED, %rax
    jne     33f
    incq    (APP_METRICS + AppMetrics_connections)(%rbx)
    jmp     39f
33: cmp     $LIBP2P_EVENT_CONNECTED, %rax
    jne     34f
    incq    (APP_METRICS + AppMetrics_connections + 8)(%rbx)
    jmp     39f
34: cmp     $LIBP2P_EVENT_DIAL_FAILED, %rax
    jne     35f
    AM_INC  dial_failures
    jmp     39f
35: cmp     $LIBP2P_EVENT_CLOSED, %rax
    jne     39f
    AM_INC  closed
39:
    mov     (%rbp), %rax
    add     $16, %rax
    mov     %rax, L(%rsp)
    movq    $NODE_EV_P2P, (L + 8)(%rsp)
    lea     L(%rsp), %rdi
    mov     $16, %esi
    call    lantern_app_event_put
    mov     %rbp, %rdi
    mov     (%rbp), %rsi
    call    lantern_app_event_put
2:  add     (%rbp), %rbp
    jmp     1b
9:  mov     APP_SHELL_EVENTS(%rbx), %rax
    movq    $0, 16(%rax)
    call    lantern_app_builder_due                 # the builder calls: their bytes, ends and time limits
    cmpq    $0, APP_ENGINE_DUE(%rbx)        # then more bytes of the request
    je      10f
    movq    $0, APP_ENGINE_DUE(%rbx)
    call    lantern_app_engine_send
10: LEAVE 16
END_FUNCTION lantern_app_p2p_events

/*
 * The loop: the clock, a NODE_EV_TICK of the time and the shell's events, lantern_node_step
 * with libp2p, a line at each new slot, then a wait for the sockets until the node's wakeup, at
 * most APP_WAIT_MS. Locals: L the time, L+8 the slot or wait, L+16 the NODE_EV_TICK.
 */
LOCAL_FUNCTION lantern_app_loop
    ENTER 48
1:  lea     APP_TICK(%rbx), %rdi            # the clocks
    CALL_GLOBAL libp2p_shell_clock
    lea     L(%rsp), %rdi
    CALL_GLOBAL lantern_shell_time_ms
    movq    $24, (L + 16)(%rsp)             # NODE_EV_TICK of the Unix time
    movq    $NODE_EV_TICK, (L + 24)(%rsp)
    mov     L(%rsp), %rax
    mov     %rax, (L + 32)(%rsp)
    lea     (L + 16)(%rsp), %rdi
    mov     $24, %esi
    call    lantern_app_event_put
    call    lantern_app_p2p_events
    mov     APP_P2P(%rbx), %rdi
    lea     APP_TICK(%rbx), %rsi
    call    lantern_app_step
    call    lantern_app_discv5
    mov     APP_STORE(%rbx), %rdi           # a line at each new slot
    add     $Store_time_ms, %rdi
    lea     (L + 8)(%rsp), %rsi
    call    lantern_app_store_slot
    mov     (L + 8)(%rsp), %rax
    cmp     APP_LAST_SLOT(%rbx), %rax
    je      3f
    mov     %rax, APP_LAST_SLOT(%rbx)
    mov     APP_SEEN(%rbx), %rdi            # the Seen: the entries of past epochs and slots go
    mov     APP_STORE(%rbx), %rsi
    CALL_GLOBAL lantern_seen_prune
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # slot <s>, head 0x<root>, finalized epoch <e>
    ADDRESS %rdi, app_m_slot
    mov     $app_m_slot_len, %esi
    APP_LINE_TEXT
    mov     (L + 8)(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_head
    mov     $app_m_head_len, %esi
    APP_LINE_TEXT
    mov     APP_NODE(%rbx), %rdi
    add     $Node_head_root, %rdi
    lea     (APP_LINE + 16)(%rbx), %rdx
    movq    $0, -32(%rdx)
    movq    $16, -24(%rdx)
    lea     -32(%rdx), %rsi
    call    lantern_app_line_hex
    ADDRESS %rdi, app_m_finalized
    mov     $app_m_finalized_len, %esi
    APP_LINE_TEXT
    mov     APP_STORE(%rbx), %rax
    mov     Store_finalized_checkpoint(%rax), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    ADDRESS %rdi, app_m_earliest            # the first slot the node serves blocks and sidecars from: the backfill's
    mov     $app_m_earliest_len, %esi
    APP_LINE_TEXT
    mov     APP_NODE(%rbx), %rax
    mov     Node_earliest_slot(%rax), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_INFO, %edi
    call    lantern_app_line_end
3:  mov     APP_NODE(%rbx), %rax            # a line when the count of connected peers changes
    mov     (Node_peers + 8)(%rax), %rax
    cmp     APP_PEERS(%rbx), %rax
    je      4f
    mov     %rax, APP_PEERS(%rbx)
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # peers <n>
    ADDRESS %rdi, app_m_peers
    mov     $app_m_peers_len, %esi
    APP_LINE_TEXT
    mov     APP_PEERS(%rbx), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_INFO, %edi
    call    lantern_app_line_end
4:  mov     (APP_RESULT + 8)(%rbx), %rax    # the wait: to the node's or discv5's wakeup, at most APP_WAIT_MS
    mov     APP_DV_WAKE(%rbx), %rcx
    cmp     %rax, %rcx
    jae     31f
    mov     %rcx, %rax
31: sub     (APP_TICK + LIBP2P_TICK_NOW)(%rbx), %rax
    ja      32f
    xor     %eax, %eax
32: cmp     $APP_WAIT_MS, %rax
    jb      33f
    mov     $APP_WAIT_MS, %eax
33: mov     APP_API_SLOTS(%rbx), %rcx       # an open Beacon API connection: at most APP_API_WAIT_MS
    mov     (APP_OPTIONS + AppOptions_http_max_connections)(%rbx), %rdx
    test    %rcx, %rcx
    jz      37f
35: test    %rdx, %rdx
    jz      37f
    cmpq    $0, 8(%rcx)
    jne     36f
    add     $APP_API_SLOT, %rcx
    dec     %rdx
    jmp     35b
36: cmp     $APP_API_WAIT_MS, %rax
    jb      37f
    mov     $APP_API_WAIT_MS, %eax
37: lea     APP_MET_SLOT0(%rbx), %rcx       # an open metrics connection: at most APP_API_WAIT_MS too
    mov     $APP_MET_CONNS, %edx
38: cmpq    $APP_MET_FREE, 8(%rcx)
    je      39f
    cmp     $APP_API_WAIT_MS, %rax
    jb      39f
    mov     $APP_API_WAIT_MS, %eax
39: add     $APP_MET_SLOT, %rcx
    dec     %edx
    jnz     38b
    mov     APP_EVENTS(%rbx), %rcx          # no wait while events wait for the next step
    cmpq    $0, 16(%rcx)
    je      34f
    xor     %eax, %eax
34: mov     %rax, (L + 8)(%rsp)
    mov     APP_SHELL(%rbx), %rdi
    lea     (L + 8)(%rsp), %rsi
    mov     APP_SHELL_EVENTS(%rbx), %rdx
    CALL_GLOBAL libp2p_shell_wait
    call    lantern_app_api_poll
    call    lantern_app_met_poll
    jmp     1b
END_FUNCTION lantern_app_loop

/* (args): docs/reference/app.md. rbx the App, rbp args. Locals: L the fault. */
FUNCTION lantern_app_main
    ENTER 16
    mov     %rdi, %rbp
    mov     $APP_SIZE, %edi
    call    lantern_app_map
    test    %rax, %rax
    jz      9f
    mov     %rax, %rbx
    mov     %rbp, APP_ARGS(%rbx)
    movq    $(24 + APP_LINE_MAX), APP_LINE(%rbx)
    movq    $24, (APP_LINE + 8)(%rbx)
    movq    $(24 + APP_PATH_MAX), APP_PATH(%rbx)
    movq    $24, (APP_PATH + 8)(%rbx)
    mov     %rbp, %rdi
    lea     APP_OPTIONS(%rbx), %rsi
    lea     L(%rsp), %rdx
    CALL_GLOBAL lantern_app_options
    test    %rax, %rax
    jz      1f
    lea     (APP_LINE + 16)(%rbx), %rdi
    call    lantern_app_line_start                  # faulty option at argument <n>
    ADDRESS %rdi, app_m_option
    mov     $app_m_option_len, %esi
    APP_LINE_TEXT
    mov     L(%rsp), %rdi
    lea     (APP_LINE + 16)(%rbx), %rsi
    mov     %rdi, -24(%rsi)
    lea     -24(%rsi), %rdi
    call    lantern_app_line_u64
    mov     $APP_LOG_ERROR, %edi
    call    lantern_app_line_end
    mov     $1, %eax
    LEAVE 16
1:  call    lantern_app_start
    test    %rax, %rax
    jnz     8f
    call    lantern_app_net
    test    %rax, %rax
    jnz     8f
    call    lantern_app_loop
8:  LEAVE 16
9:  mov     $2, %eax
    LEAVE 16
END_FUNCTION lantern_app_main
