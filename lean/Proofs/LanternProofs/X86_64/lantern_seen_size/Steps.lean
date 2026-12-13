import LanternProofs.X86_64.lantern_seen_size.Traversal

namespace Lantern.Proofs.X86_64.lantern_seen_size

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem movMemStep (s : Cpu) (dst : GPR) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (.mem { base := some .rdi, disp := off }), len⟩ s =
      next (put s dst (s.mem.readSize .q (s.regs.get .rdi + off))) (addr len) := by
  rw [step_mov_reg_mem .q dst _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem movRegStep (s : Cpu) (dst src : GPR) (h : Live s) :
    step (gmov dst src) s = next (put s dst (s.regs.get src)) 3 := by
  rw [step_mov_reg_reg .q dst src h]
  simp [Value.writeView, getReg_q]

theorem shiftRootsStep (s : Cpu) (h : Live s) :
    step shRoots s =
      next { put s .rcx (s.regs.get .rcx >>> 57) with
        flags := Flags.shiftFlags .shr .q (s.regs.get .rcx) (s.regs.get .rcx >>> 57) 57
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4 := by
  rw [step_shift_reg_nonzero .shr .q .rcx 57 h (by decide)]
  simp only [show Flags.shiftCount .q 57 = 57 from rfl, getReg_q, trunc_q]
  rfl

theorem movImmStep (s : Cpu) (r : GPR) (v : Val) (h : Live s) :
    step ⟨.mov .d (.reg r) (.imm v), 5⟩ s = next (put s r (Value.trunc .d v)) 5 := by
  rw [step_mov_reg_imm .d r v h]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

theorem mulSlotsStep (s : Cpu) (h : Live s) :
    step mulStride s =
      next { put (put s .rax (Value.mulPair .q (s.regs.get .rax) (s.regs.get .rcx)).1)
                 .rdx (Value.mulPair .q (s.regs.get .rax) (s.regs.get .rcx)).2 with
        flags := Flags.mulFlags (Value.mulOverflow .q (s.regs.get .rax) (s.regs.get .rcx))
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 3 := by
  simp [step, Cpu.stopped, h, Cpu.readOperand, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip,
    Cpu.undefBit, Oracle.draw, getReg_q, Value.writeView]

theorem addRegStep (s : Cpu) (dst src : GPR) (h : Live s) :
    step (add dst src) s =
      next { put s dst (s.regs.get dst + s.regs.get src) with
        flags := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags } 3 := by
  rw [step_add_reg_reg .q dst src h]
  simp [getReg_q, Value.writeView, Flags.addResult]

theorem storeStep (s : Cpu) (h : Live s) :
    step storeSize s = next
      { s with mem := s.mem.writeSize .q (s.regs.get .r9) (s.regs.get .r8) } 3 := by
  rw [step_mov_mem_reg .q _ .r8 h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem successStep (s : Cpu) (h : Live s) :
    step success s =
      next { put s .rax 0 with
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 2 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

theorem returnStep (s : Cpu) (h : Live s)
    (hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step returnInst s = { put s .rsp (s.regs.get .rsp + 8) with
      rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  rw [step_ret_taken h (by simpa [Cpu.readMem] using hc)]
  rfl

theorem movQImmStep (s : Cpu) (dst : GPR) (v : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (.imm v), len⟩ s = next (put s dst v) (addr len) := by
  rw [step_mov_reg_imm .q dst v h]
  simp [Value.writeView, trunc_q]

theorem cmpRegStep (s : Cpu) (dst src : GPR) (h : Live s) :
    step (cmp dst src) s =
      next { s with flags := Flags.sub .q (s.regs.get dst) (s.regs.get src) s.flags } (3#64) := by
  rw [step_cmp_reg_reg .q dst src h]
  simp only [next, getReg_q]

theorem roundStep (s : Cpu) (h : Live s) :
    step roundPre s = next (put s .rax (s.regs.get .rax * 4 + 7)) 8 := by
  rw [step_lea .q .rax _ h rfl]
  simp [Ea.offset, Value.writeView, Scale.toVal]

theorem maskStep (s : Cpu) (h : Live s) :
    step indexMask s =
      next { put s .rax (s.regs.get .rax &&& -8#64) with
        flags := Flags.logic .q (s.regs.get .rax &&& -8#64)
          (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw,
    Value.writeView, getReg_q]

theorem shiftLeftStep (s : Cpu) (dst : GPR) (bits : BitVec 8) (k : Nat) (len : Nat)
    (h : Live s) (hk : Flags.shiftCount .q bits = k) (hn : k ≠ 0) :
    step (shl dst bits len) s =
      next { put s dst (s.regs.get dst <<< k) with
        flags := Flags.shiftFlags .shl .q (s.regs.get dst) (s.regs.get dst <<< k) k
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } (addr len) := by
  rw [step_shift_reg_nonzero .shl .q dst bits h (hk.symm ▸ hn)]
  simp only [hk, getReg_q, trunc_q]
  rfl

theorem headerStep (s : Cpu) (h : Live s) :
    let header := s.mem.readSize .q (s.regs.get .rdi + 24)
    step addHeader s =
      next { put s .r8 (s.regs.get .r8 + header) with
        flags := Flags.add .q (s.regs.get .r8) header s.flags } 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readMem, getReg_q,
    Ea.addr, Ea.offset, Value.writeView, Flags.addResult]

end Lantern.Proofs.X86_64.lantern_seen_size
