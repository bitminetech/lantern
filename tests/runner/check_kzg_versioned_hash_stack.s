.text
.globl run_kzg_on_stack
.type run_kzg_on_stack, @function
run_kzg_on_stack:
    addi sp, sp, -16
    sd s0, 0(sp)
    sd ra, 8(sp)
    mv s0, sp
    mv t0, a0
    mv a0, a1
    mv a1, a2
    mv sp, a3
    jalr t0
    mv sp, s0
    ld ra, 8(sp)
    ld s0, 0(sp)
    addi sp, sp, 16
    ret
.size run_kzg_on_stack, .-run_kzg_on_stack
.section .note.GNU-stack,"",@progbits
