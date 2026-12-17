/*
 * The index of the stored history, x86-64: in the common object. Requirements: docs/reference/db.md.
 */

# (room, size): DB_FIXED + the room of each part; roots a power of two. A leaf; uses rax, rcx, rdx, r8.
FUNCTION lantern_db_size
    UNWIND_END_PROLOGUE
    mov     DbRoom_roots(%rdi), %rax
    test    %rax, %rax
    jz      9f
    lea     -1(%rax), %rcx
    test    %rcx, %rax
    jnz     9f
    mov     %rax, %rcx
    shr     $61, %rcx
    jnz     9f
    lea     (,%rax,8), %r8
    mov     DbRoom_slots(%rdi), %rax
    mov     $DbSlot__mem, %ecx
    mul     %rcx
    jc      9f
    add     %rax, %r8
    jc      9f
    add     $DB_FIXED, %r8
    jc      9f
    mov     %r8, (%rsi)
    xor     %eax, %eax
    ret
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_db_size

# (room, layout): two PartRefs at Db_slots, with offsets from the Db base. See docs/reference/db.md.
LOCAL_FUNCTION lantern_db_layout
    UNWIND_END_PROLOGUE
    mov     DbRoom_slots(%rdi), %rax
    movq    $DB_FIXED, 0(%rsi)
    mov     %rax, 8(%rsi)
    imul    $DbSlot__mem, %rax, %rax
    add     $DB_FIXED, %rax
    mov     %rax, (Db_roots - Db_slots)(%rsi)
    mov     DbRoom_roots(%rdi), %rax
    mov     %rax, (Db_roots - Db_slots + 8)(%rsi)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_db_layout

# The root at rsi goes in the root table of the Db rdi with the value at rdx, at the first free entry from its first 8 bytes. Uses rax, r8, r9.
LOCAL_FUNCTION lantern_db_insert
    UNWIND_END_PROLOGUE
    mov     Db_roots(%rdi), %r8
    add     %rdi, %r8
    mov     (Db_roots + 8)(%rdi), %r9
    dec     %r9
    mov     (%rsi), %rax
    and     %r9, %rax
1:  cmpq    $0, (%r8,%rax,8)
    je      2f
    inc     %rax
    and     %r9, %rax
    jmp     1b
2:  mov     (%rdx), %r9
    mov     %r9, (%r8,%rax,8)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_db_insert

# Write the zero-based slot index or UINT64_MAX and return LANTERN_OK.
LOCAL_FUNCTION lantern_db_find
    UNWIND_END_PROLOGUE
    mov     Db_roots(%rdi), %r11
    add     %rdi, %r11
    mov     (Db_roots + 8)(%rdi), %rcx
    mov     %rcx, %r8
    sub     $1, %r8
    add     Db_slots(%rdi), %rdi
    mov     (%rsi), %rax
    and     %r8, %rax
1:  mov     (%r11,%rax,8), %r9
    test    %r9, %r9
    je      3f
    sub     $1, %r9
    imul    $DbSlot__mem, %r9, %r9
    add     %rdi, %r9
    mov     0(%r9), %r10
    cmp     0(%rsi), %r10
    jne     2f
    mov     8(%r9), %r10
    cmp     8(%rsi), %r10
    jne     2f
    mov     16(%r9), %r10
    cmp     16(%rsi), %r10
    jne     2f
    mov     24(%r9), %r10
    cmp     24(%rsi), %r10
    jne     2f
    mov     (%r11,%rax,8), %rax
    sub     $1, %rax
    jmp     4f
2:  sub     $1, %rcx
    je      3f
    add     $1, %rax
    and     %r8, %rax
    jmp     1b
3:  mov     $-1, %rax
4:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_db_find

# The root table of the Db rdi again from its entries: zeroed, then the root of each block; blocks
# their count. rbx db, r12 an entry, r13 its index, r14 the entries in use.
LOCAL_FUNCTION lantern_db_rehash
    ENTER 48
    mov     %rdi, %rbx
    mov     Db_roots(%rbx), %rdi
    add     %rbx, %rdi
    mov     (Db_roots + 8)(%rbx), %rsi
    shl     $3, %rsi
    ZERO_SPAN %rdi, %rsi, (L)
    movq    $0, Db_blocks(%rbx)
    mov     Db_end_slot(%rbx), %r14
    sub     Db_first_slot(%rbx), %r14
    mov     Db_slots(%rbx), %r12
    add     %rbx, %r12
    xor     %r13d, %r13d
1:  cmp     %r14, %r13
    jae     9f
    cmpq    $0, DbSlot_block(%r12)
    je      2f
    mov     %rbx, %rdi
    movdqu  (%r12), %xmm0
    movdqu  16(%r12), %xmm1
    movdqu  %xmm0, (L + 8)(%rsp)
    movdqu  %xmm1, (L + 24)(%rsp)
    lea     (L + 8)(%rsp), %rsi
    lea     1(%r13), %rdx
    mov     %rdx, L(%rsp)
    lea     L(%rsp), %rdx
    call    lantern_db_insert
    incq    Db_blocks(%rbx)
2:  add     $DbSlot__mem, %r12
    inc     %r13
    jmp     1b
9:  LEAVE 48
END_FUNCTION lantern_db_rehash

/* Validate the exact Db size before writing. Initialise the six header words
 * and clear the block count and both empty tables, preserving any extra room. */
FUNCTION lantern_db_init
    UNWIND_END_PROLOGUE
    mov     %rdx, %r9
    mov     DbRoom_roots(%rdi), %rax
    test    %rax, %rax
    jz      9f
    lea     -1(%rax), %rcx
    test    %rcx, %rax
    jnz     9f
    mov     %rax, %rcx
    shr     $61, %rcx
    jnz     9f
    lea     (,%rax,8), %r8
    mov     DbRoom_slots(%rdi), %rax
    mov     $DbSlot__mem, %ecx
    mul     %rcx
    jc      9f
    add     %rax, %r8
    jc      9f
    add     $DB_FIXED, %r8
    jc      9f
    cmp     %r8, (%r9)
    jb      8f
    mov     (%rsi), %rcx
    mov     %rcx, Db_first_slot(%r9)
    mov     %rcx, Db_end_slot(%r9)
    movq    $DB_FIXED, Db_slots(%r9)
    mov     DbRoom_slots(%rdi), %rcx
    mov     %rcx, (Db_slots + 8)(%r9)
    add     $DB_FIXED, %rax
    mov     %rax, Db_roots(%r9)
    mov     DbRoom_roots(%rdi), %rcx
    mov     %rcx, (Db_roots + 8)(%r9)
    lea     Db_blocks(%r9), %rdi
    lea     -Db_blocks(%r8), %rcx
    xor     %eax, %eax
    rep stosb
    ret
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    ret
9:  mov     $LANTERN_INVALID_OVERFLOW, %eax
    ret
END_FUNCTION lantern_db_init

# (db, room, out): the index in out with the capacities of room. rbx db, rbp room, r12 out, r13 the
# entries in use. Locals: L the size.
FUNCTION lantern_db_copy
    ENTER (16 + 16)
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     %rdx, %r12
    mov     %rbp, %rdi
    lea     L(%rsp), %rsi
    call    lantern_db_size
    test    %rax, %rax
    jnz     9f
    mov     L(%rsp), %rax
    cmp     %rax, (%r12)
    jb      8f
    mov     Db_end_slot(%rbx), %r13
    sub     Db_first_slot(%rbx), %r13
    cmp     %r13, DbRoom_slots(%rbp)        # room for the entries in use, and the table at most half full
    jb      8f
    mov     Db_blocks(%rbx), %rax
    shl     $1, %rax
    cmp     %rax, DbRoom_roots(%rbp)
    jb      8f
    lea     8(%r12), %rdi
    mov     L(%rsp), %rsi
    sub     $8, %rsi
    ZERO_SPAN %rdi, %rsi, (L + 16)
    mov     Db_first_slot(%rbx), %rax
    mov     %rax, Db_first_slot(%r12)
    mov     Db_end_slot(%rbx), %rax
    mov     %rax, Db_end_slot(%r12)
    mov     %rbp, %rdi
    lea     Db_slots(%r12), %rsi
    call    lantern_db_layout
    mov     Db_slots(%r12), %rdi            # the entries in use, then each root again
    add     %r12, %rdi
    mov     Db_slots(%rbx), %rsi
    add     %rbx, %rsi
    imul    $DbSlot__mem, %r13, %rdx
    call    lantern_copy
    mov     %r12, %rdi
    call    lantern_db_rehash
    xor     %eax, %eax
9:  LEAVE (16 + 16)
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE (16 + 16)
END_FUNCTION lantern_db_copy

# (db, record, offset): one record at an offset of its segment into the index; nothing changes on a
# status. rbx db, rbp the record, r12 the offset, r13 the entry index, r14 the entry.
FUNCTION lantern_db_add
    ENTER 16
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    mov     (%rdx), %r12
    test    $7, %r12b                       # an offset of a multiple of 8, below DB_OFFSET_MAX
    jnz     7f
    mov     %r12, %rax
    shr     $44, %rax
    jnz     7f
    mov     $1, %eax                        # length at most DB_RECORD_MAX
    shl     $32, %rax
    cmp     %rax, DbRecord_length(%rbp)
    ja      7f
    mov     DbRecord_length(%rbp), %rax     # its ByteList header: size 24 + length, offset 24
    add     $24, %rax
    cmp     %rax, DbRecord_bytes(%rbp)
    jne     7f
    cmpq    $24, (DbRecord_bytes + 8)(%rbp)
    jne     7f
    mov     DbRecord_slot(%rbp), %r13       # a slot from first_slot, in the room
    sub     Db_first_slot(%rbx), %r13
    jb      7f
    cmp     (Db_slots + 8)(%rbx), %r13
    jae     8f
    imul    $DbSlot__mem, %r13, %r14
    add     Db_slots(%rbx), %r14
    add     %rbx, %r14
    mov     DbRecord_kind(%rbp), %rax
    cmp     $DB_BLOCK, %rax
    je      1f
    cmp     $DB_STATE, %rax
    je      5f
    cmp     $DB_STATE_DIFF, %rax
    je      5f
    cmp     $DB_ENVELOPE, %rax
    je      6f
    cmp     $DB_BLOB_SIDECAR, %rax
    je      4f
    cmp     $DB_COLUMN_SIDECAR, %rax
    jne     7f
4:  cmpq    $0, DbSlot_block(%r14)          # a sidecar: of a slot with a block, an index below DB_SIDECAR_INDICES
    je      7f
    mov     DbRecord_index(%rbp), %r15
    cmp     $DB_SIDECAR_INDICES, %r15
    jae     7f
    mov     DbRecord_length(%rbp), %rcx     # its size: 64 + length rounded up to 8
    add     $(DbRecord__mem + 7), %rcx
    and     $-8, %rcx
    mov     DbSlot_sidecars(%r14), %rax
    test    %rax, %rax
    jz      2f
    cmp     %r12, DbSlot_sidecar_end(%r14)  # after the slot's sidecars, of their size, with a higher index
    jne     7f
    mov     DbSlot_sidecar_end(%r14), %rdx
    sub     %rax, %rdx
    inc     %rdx                            # the bytes of the slot's sidecars
    mov     DbSlot_sidecar_count(%r14), %rax
    imul    %rcx, %rax
    cmp     %rdx, %rax
    jne     7f
    cmp     DbSlot_sidecar_last(%r14), %r15
    jbe     7f
    jmp     3f
2:  lea     1(%r12), %rax
    mov     %rax, DbSlot_sidecars(%r14)
3:  incq    DbSlot_sidecar_count(%r14)
    lea     (%rcx,%r12), %rax
    mov     %rax, DbSlot_sidecar_end(%r14)
    mov     %r15, DbSlot_sidecar_last(%r14)
    bts     %r15, DbSlot_indices(%r14)      # its bit in indices
    jmp     9f
1:  cmpq    $0, DbSlot_block(%r14)          # a block: none in its slot, its root in no other
    jne     7f
    mov     %rbx, %rdi
    lea     DbRecord_root(%rbp), %rsi
    lea     L(%rsp), %rdx
    call    lantern_db_find
    mov     L(%rsp), %rax
    cmp     $-1, %rax
    jne     7f
    mov     Db_blocks(%rbx), %rax           # the table at most half full
    inc     %rax
    shl     $1, %rax
    cmp     (Db_roots + 8)(%rbx), %rax
    ja      8f
    lea     DbRecord_root(%rbp), %rsi
    COPY32  %r14, %rsi
    lea     1(%r12), %rax
    mov     %rax, DbSlot_block(%r14)
    mov     %rbx, %rdi
    lea     DbRecord_root(%rbp), %rsi
    lea     1(%r13), %rdx
    mov     %rdx, L(%rsp)
    lea     L(%rsp), %rdx
    call    lantern_db_insert
    incq    Db_blocks(%rbx)
    mov     DbRecord_slot(%rbp), %rax       # end_slot past it
    inc     %rax
    cmp     Db_end_slot(%rbx), %rax
    jbe     9f
    mov     %rax, Db_end_slot(%rbx)
    jmp     9f
5:  cmpq    $0, DbRecord_index(%rbp)        # a state: index 0, its slot's block of its root, no state yet
    jne     7f
    cmpq    $0, DbSlot_block(%r14)
    je      7f
    cmpq    $0, DbSlot_state(%r14)
    jne     7f
    xor     %ecx, %ecx                      # DB_STATE at offset 0, DB_STATE_DIFF above it
    test    %r12, %r12
    sete    %cl
    xor     %edx, %edx
    cmp     $DB_STATE, %rax
    sete    %dl
    cmp     %rdx, %rcx
    jne     7f
    .irp off, 0, 8, 16, 24
    mov     (DbSlot_root + \off)(%r14), %rcx
    cmp     (DbRecord_root + \off)(%rbp), %rcx
    jne     7f
    .endr
    lea     1(%r12), %rcx
    mov     %rcx, DbSlot_state(%r14)
    jmp     9f
6:  cmpq    $0, DbRecord_index(%rbp)        # an envelope: index 0, after its slot's block of its root, none yet
    jne     7f
    mov     DbSlot_block(%r14), %rcx
    test    %rcx, %rcx
    jz      7f
    cmp     %rcx, %r12
    jb      7f
    cmpq    $0, DbSlot_envelope(%r14)
    jne     7f
    .irp off, 0, 8, 16, 24
    mov     (DbSlot_root + \off)(%r14), %rcx
    cmp     (DbRecord_root + \off)(%rbp), %rcx
    jne     7f
    .endr
    lea     1(%r12), %rcx
    mov     %rcx, DbSlot_envelope(%r14)
9:  xor     %eax, %eax
    LEAVE 16
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
7:  mov     $LANTERN_INVALID_RECORD, %eax
    LEAVE 16
END_FUNCTION lantern_db_add

# (db, segment, segment_kind, bytes, valid): each whole record of a segment's bytes into the index,
# until one does not fit or is rejected. rbx db, rbp the segment, r12 the segment's kind, r13 the
# bytes, r14 their count, r15 valid, S7 the position, S8 the segment's first slot, S9 a record.
# Locals: L the record's size, L+8 its offset.
FUNCTION lantern_db_scan
    ENTER 16
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     (%rdx), %r12
    mov     8(%rcx), %r13
    add     %rcx, %r13
    mov     16(%rcx), %r14
    mov     %r8, %r15
    movq    $0, S7(%rsp)
    mov     $DB_SEGMENT_SLOTS, %eax
    mul     %rbp
    jc      9f
    mov     %rax, S8(%rsp)
1:  mov     %r14, %rax                      # its header and its size inside the bytes
    sub     S7(%rsp), %rax
    cmp     $DbRecord__mem, %rax
    jb      9f
    mov     S7(%rsp), %rdx
    lea     (%r13,%rdx), %rdi
    mov     %rdi, S9(%rsp)
    mov     DbRecord_length(%rdi), %rcx
    mov     $1, %edx
    shl     $32, %rdx
    cmp     %rdx, %rcx
    ja      9f
    add     $(DbRecord__mem + 7), %rcx
    and     $-8, %rcx
    cmp     %rax, %rcx
    ja      9f
    mov     %rcx, L(%rsp)
    mov     DbRecord_slot(%rdi), %rax       # a slot of the segment
    sub     S8(%rsp), %rax
    jb      9f
    cmp     $DB_SEGMENT_SLOTS, %rax
    jae     9f
    mov     DbRecord_kind(%rdi), %rax       # the kind of its segment: kind / 2, 0 blocks, 1 sidecars, 2 states; an envelope 0
    xor     %ecx, %ecx
    cmp     $DB_ENVELOPE, %rax
    cmove   %rcx, %rax
    shr     $1, %rax
    cmp     %r12, %rax
    jne     9f
    mov     S7(%rsp), %rax
    mov     %rax, (L + 8)(%rsp)
    mov     %rbx, %rdi
    mov     S9(%rsp), %rsi
    lea     (L + 8)(%rsp), %rdx
    call    lantern_db_add
    cmp     $LANTERN_BUFFER_TOO_SMALL, %rax
    je      8f
    test    %rax, %rax
    jnz     9f
    mov     L(%rsp), %rax
    add     %rax, S7(%rsp)
    jmp     1b
8:  mov     S7(%rsp), %rax
    mov     %rax, (%r15)
    mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 16
9:  mov     S7(%rsp), %rax
    mov     %rax, (%r15)
    xor     %eax, %eax
    LEAVE 16
END_FUNCTION lantern_db_scan

# (db, root, slot): the slot of the root's block, or 2^64 - 1. Locals: 0 db, 8 slot.
FUNCTION lantern_db_find_root
    FRAME 16
    mov     %rdi, (%rsp)
    mov     %rdx, 8(%rsp)
    call    lantern_db_find
    mov     8(%rsp), %rcx
    mov     (%rcx), %rax
    cmp     $-1, %rax
    je      1f
    mov     (%rsp), %rcx
    add     Db_first_slot(%rcx), %rax
1:  mov     8(%rsp), %rcx
    mov     %rax, (%rcx)
    xor     %eax, %eax
    UNFRAME 16
END_FUNCTION lantern_db_find_root

# (db, slot): first_slot the slot, at most end_slot; the kept entries to the front, the root table
# again. A slot not after first_slot changes nothing. rbx db, rbp the new first slot, r12 first_slot,
# r13 end_slot, r14 the entries dropped, r15 those kept, S7 the entries.
FUNCTION lantern_db_prune
    ENTER 16
    mov     %rdi, %rbx
    mov     (%rsi), %rbp
    mov     Db_first_slot(%rbx), %r12
    mov     Db_end_slot(%rbx), %r13
    cmp     %r12, %rbp
    jbe     9f
    cmp     %r13, %rbp
    cmova   %r13, %rbp
    mov     %rbp, %r14
    sub     %r12, %r14
    mov     %r13, %r15
    sub     %rbp, %r15
    mov     Db_slots(%rbx), %rax
    add     %rbx, %rax
    mov     %rax, S7(%rsp)
    mov     %rax, %rdi
    imul    $DbSlot__mem, %r14, %rsi
    add     %rax, %rsi
    imul    $DbSlot__mem, %r15, %rdx
    call    lantern_copy
    imul    $DbSlot__mem, %r15, %rdi
    add     S7(%rsp), %rdi
    imul    $DbSlot__mem, %r14, %rsi
    ZERO_SPAN %rdi, %rsi, (L)
    mov     %rbp, Db_first_slot(%rbx)
    mov     %rbx, %rdi
    call    lantern_db_rehash
9:  xor     %eax, %eax
    LEAVE 16
END_FUNCTION lantern_db_prune

/* Clear only the six sidecar words in each expired DbSlot.
 * The end of the prefix is min(slot, Db_end_slot), exclusive. */
FUNCTION lantern_db_drop_sidecars
    UNWIND_END_PROLOGUE
    mov     (%rsi), %rax
    mov     Db_end_slot(%rdi), %rcx
    cmp     %rcx, %rax
    cmova   %rcx, %rax
    mov     Db_first_slot(%rdi), %rcx
    cmp     %rcx, %rax
    jbe     9f
    sub     %rcx, %rax
    mov     Db_slots(%rdi), %r8
    add     %rdi, %r8
    mov     %rax, %rcx
    xor     %eax, %eax
1:  mov     %rax, DbSlot_sidecars(%r8)
    mov     %rax, DbSlot_sidecar_count(%r8)
    mov     %rax, DbSlot_sidecar_end(%r8)
    mov     %rax, DbSlot_sidecar_last(%r8)
    mov     %rax, DbSlot_indices(%r8)
    mov     %rax, (DbSlot_indices + 8)(%r8)
    add     $DbSlot__mem, %r8
    sub     $1, %rcx
    jnz     1b
9:  xor     %eax, %eax
    ret
END_FUNCTION lantern_db_drop_sidecars

/* bytes, signed count, out. Decode at most eight bytes without reading padding. */
LOCAL_FUNCTION lantern_db_word
    UNWIND_END_PROLOGUE
    xor     %eax, %eax
    mov     (%rsi), %rcx
    cmp     $8, %rcx
    jb      1f
    shr     $63, %rcx
    jnz     2f
    mov     $8, %ecx
1:  cmp     $0, %rcx
    je      2f
    sub     $1, %rcx
    movzbl  (%rdi,%rcx), %r8d
    shl     $8, %rax
    add     %r8, %rax
    jmp     1b
2:  mov     %rax, (%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_db_word

/* Compare the selected little-endian word of the state with the zero-extended
 * base. The range contains the shared byte count, state length and word index.
 * Both the fast path and the partial loop branch only on public lengths. */
LOCAL_FUNCTION lantern_db_differ
    UNWIND_END_PROLOGUE
    mov     (%rdx), %r8
    mov     8(%rdx), %r9
    mov     16(%rdx), %rdx
    shl     $3, %rdx
    lea     8(%rdx), %r10
    cmp     %r10, %r8
    jb      1f
    mov     (%rsi,%rdx), %rax
    xor     (%rdi,%rdx), %rax
    jmp     4f
1:  xor     %eax, %eax
2:  movzbl  (%rsi,%rdx), %r11d
    cmp     %r8, %rdx
    jae     3f
    xor     (%rdi,%rdx), %r11b
3:  or      %r11, %rax
    add     $1, %rdx
    cmp     %r9, %rdx
    jae     4f
    cmp     %r10, %rdx
    jb      2b
4:  test    %rax, %rax
    setne   %al
    movzbl  %al, %eax
    mov     %rax, (%rcx)
    xor     %eax, %eax
    ret
END_FUNCTION lantern_db_differ

# (base, state, out, size): the diff of the state's bytes against the base's (db.md, the state
# diffs): a pass that counts, then one that writes. rbx the base's bytes, rbp min(their count, the
# state's), r12 the state's bytes, r13 their count, r14 its words, r15 the diff's bytes (0 while
# counting), S7 the diff's length so far, S8 the word, S9 a run's first word, S10 its last.
# Locals: L out, L+8 size, L+16 the first equal word after a group, then a word, L+24 a place.
FUNCTION lantern_db_state_diff
    ENTER 80
    mov     %rdx, L(%rsp)
    mov     %rcx, (L + 8)(%rsp)
    mov     8(%rdi), %rax
    lea     (%rdi,%rax), %rbx
    mov     16(%rdi), %rbp
    mov     8(%rsi), %rax
    lea     (%rsi,%rax), %r12
    mov     16(%rsi), %r13
    cmp     %r13, %rbp
    cmova   %r13, %rbp
    mov     %rbp, (L + 48)(%rsp)
    mov     %r13, (L + 56)(%rsp)
    lea     7(%r13), %r14
    shr     $3, %r14
    xor     %r15d, %r15d
10: movq    $8, S7(%rsp)                    # the length, then the runs
    test    %r15, %r15
    jz      11f
    mov     %r13, (%r15)
11: movq    $0, S8(%rsp)
12: mov     S8(%rsp), %rdi
    cmp     %r14, %rdi
    jae     30f
    mov     %rdi, (L + 64)(%rsp)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    lea     (L + 48)(%rsp), %rdx
    lea     24(%rdx), %rcx
    call    lantern_db_differ
    cmpq    $0, (L + 72)(%rsp)
    jnz     13f
    incq    S8(%rsp)
    jmp     12b
13: mov     S8(%rsp), %rax                  # a group from this word
    mov     %rax, S9(%rsp)
    mov     %rax, S10(%rsp)
    inc     %rax
    mov     %rax, S8(%rsp)
14: mov     S8(%rsp), %rdi
    cmp     %r14, %rdi
    jae     20f
    mov     %rdi, (L + 64)(%rsp)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    lea     (L + 48)(%rsp), %rdx
    lea     24(%rdx), %rcx
    call    lantern_db_differ
    cmpq    $0, (L + 72)(%rsp)
    jz      15f
    mov     S8(%rsp), %rax
    mov     %rax, S10(%rsp)
    incq    S8(%rsp)
    jmp     14b
15: mov     S8(%rsp), %rax                  # equal words: past them
    mov     %rax, (L + 16)(%rsp)
16: incq    S8(%rsp)
    mov     S8(%rsp), %rdi
    cmp     %r14, %rdi
    jae     20f
    mov     %rdi, (L + 64)(%rsp)
    mov     %rbx, %rdi
    mov     %r12, %rsi
    lea     (L + 48)(%rsp), %rdx
    lea     24(%rdx), %rcx
    call    lantern_db_differ
    cmpq    $0, (L + 72)(%rsp)
    jz      16b
    mov     S8(%rsp), %rax                  # at most 2 equal words between: the group goes on
    sub     (L + 16)(%rsp), %rax
    cmp     $2, %rax
    ja      20f
    mov     S8(%rsp), %rax
    mov     %rax, S10(%rsp)
    incq    S8(%rsp)
    jmp     14b
20: mov     S9(%rsp), %rcx                  # the run: offset, count, the words; then on from S8
    shl     $3, %rcx
    mov     S10(%rsp), %rdx
    inc     %rdx
    shl     $3, %rdx
    cmp     %r13, %rdx
    cmova   %r13, %rdx
    sub     %rcx, %rdx
    lea     7(%rdx), %rax
    and     $-8, %rax
    mov     S7(%rsp), %r9
    add     $16, %r9
    add     %r9, %rax
    mov     %rax, S7(%rsp)
    test    %r15, %r15
    jz      12b
    lea     (%r15,%r9), %r10
    mov     %rcx, -16(%r10)
    mov     %rdx, -8(%r10)
    mov     %r10, (L + 24)(%rsp)
    mov     S9(%rsp), %rax
    mov     %rax, (L + 16)(%rsp)
21: mov     (L + 16)(%rsp), %rax
    cmp     S10(%rsp), %rax
    ja      12b
    shl     $3, %rax
    lea     (%r12,%rax), %rdi
    mov     %r13, %rsi
    sub     %rax, %rsi
    mov     %rsi, (L + 32)(%rsp)
    lea     (L + 32)(%rsp), %rsi
    lea     8(%rsi), %rdx
    call    lantern_db_word
    mov     ((L + 32) + 8)(%rsp), %rax
    mov     (L + 24)(%rsp), %r10
    mov     %rax, (%r10)
    addq    $8, (L + 24)(%rsp)
    incq    (L + 16)(%rsp)
    jmp     21b
30: test    %r15, %r15
    jnz     9f
    mov     L(%rsp), %rdx                   # counted: the size, then the room
    mov     (L + 8)(%rsp), %rcx
    mov     S7(%rsp), %rax
    add     $24, %rax
    mov     %rax, (%rcx)
    cmp     %rax, (%rdx)
    jb      8f
    movq    $24, 8(%rdx)
    mov     S7(%rsp), %rax
    mov     %rax, 16(%rdx)
    lea     24(%rdx), %r15
    jmp     10b
9:  xor     %eax, %eax
    LEAVE 80
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 80
END_FUNCTION lantern_db_state_diff

# (base, diff, out, size): the state's bytes from the base's and the diff (db.md, the state
# diffs). rbx the base's bytes, rbp min(their count, length), r12 the diff's bytes, r13 their
# count, r14 length, r15 the out bytes; r8 the position in the diff, r9 the end of the run before.
FUNCTION lantern_db_state_patch
    ENTER 0
    mov     8(%rsi), %rax
    lea     (%rsi,%rax), %r12
    mov     16(%rsi), %r13
    cmp     $8, %r13
    jb      7f
    mov     (%r12), %r14
    mov     %r14, %rax
    add     $24, %rax
    jc      7f
    mov     %rax, (%rcx)
    cmp     %rax, (%rdx)
    jb      8f
    movq    $24, 8(%rdx)
    mov     %r14, 16(%rdx)
    lea     24(%rdx), %r15
    mov     8(%rdi), %rax
    lea     (%rdi,%rax), %rbx
    mov     16(%rdi), %rbp
    cmp     %r14, %rbp
    cmova   %r14, %rbp
    xor     %ecx, %ecx                      # the base's bytes to min(their count, length)
1:  lea     8(%rcx), %rax
    cmp     %rbp, %rax
    ja      2f
    mov     (%rbx,%rcx), %rdx
    mov     %rdx, (%r15,%rcx)
    mov     %rax, %rcx
    jmp     1b
2:  cmp     %rbp, %rcx
    jae     3f
    movzbl  (%rbx,%rcx), %edx
    mov     %dl, (%r15,%rcx)
    inc     %rcx
    jmp     2b
3:  cmp     %r14, %rcx                      # zero bytes to length: to a multiple of 8, words, the rest
    jae     4f
    test    $7, %cl
    jz      31f
    movb    $0, (%r15,%rcx)
    inc     %rcx
    jmp     3b
31: lea     8(%rcx), %rax
    cmp     %r14, %rax
    ja      32f
    movq    $0, (%r15,%rcx)
    mov     %rax, %rcx
    jmp     31b
32: cmp     %r14, %rcx
    jae     4f
    movb    $0, (%r15,%rcx)
    inc     %rcx
    jmp     32b
4:  mov     $8, %r8d
    xor     %r9d, %r9d
5:  cmp     %r13, %r8                       # the runs end the diff's bytes
    jae     9f
    mov     %r13, %rax
    sub     %r8, %rax
    cmp     $16, %rax
    jb      7f
    lea     (%r12,%r8), %rsi
    mov     (%rsi), %r10                    # offset, count
    mov     8(%rsi), %r11
    test    %r11, %r11
    jz      7f
    test    $7, %r10b
    jnz     7f
    cmp     %r9, %r10
    jb      7f
    cmp     %r14, %r11
    ja      7f
    mov     %r14, %rcx
    sub     %r11, %rcx
    cmp     %rcx, %r10
    ja      7f
    lea     7(%r11), %rdi
    and     $-8, %rdi
    sub     $16, %rax
    cmp     %rax, %rdi
    ja      7f
    add     $16, %rsi
    mov     %r11, %rcx                      # zero padding
6:  cmp     %rdi, %rcx
    jae     61f
    cmpb    $0, (%rsi,%rcx)
    jne     7f
    inc     %rcx
    jmp     6b
61: lea     (%r15,%r10), %rdx               # its bytes at its offset
    xor     %ecx, %ecx
62: lea     8(%rcx), %rax
    cmp     %r11, %rax
    ja      63f
    mov     (%rsi,%rcx), %rbp
    mov     %rbp, (%rdx,%rcx)
    mov     %rax, %rcx
    jmp     62b
63: cmp     %r11, %rcx
    jae     64f
    movzbl  (%rsi,%rcx), %eax
    mov     %al, (%rdx,%rcx)
    inc     %rcx
    jmp     63b
64: lea     (%r10,%r11), %r9
    lea     16(%r8,%rdi), %r8
    jmp     5b
9:  xor     %eax, %eax
    LEAVE 0
8:  mov     $LANTERN_BUFFER_TOO_SMALL, %eax
    LEAVE 0
7:  mov     $LANTERN_INVALID_ENCODING, %eax
    LEAVE 0
END_FUNCTION lantern_db_state_patch
