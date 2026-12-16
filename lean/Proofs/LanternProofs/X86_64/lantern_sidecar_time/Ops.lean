import LanternProofs.X86_64.lantern_sidecar_time.Execution
import LanternProofs.SidecarTime.Arithmetic

namespace Lantern.Proofs.X86_64.lantern_sidecar_time

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_sidecar_time
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false


open Lantern.Proofs.SidecarTime
theorem movMemStep (s : Cpu) (dst : GPR) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (.mem { base := some .rdi, disp := off }), len⟩ s =
      next (put s dst (s.mem.readSize .q (s.regs.get .rdi + off))) (addr len) := by
  rw [step_mov_reg_mem .q dst _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem movImmStep (s : Cpu) (r : GPR) (v : Val) (h : Live s) :
    step ⟨.mov .d (.reg r) (.imm v), 6⟩ s = next (put s r (Value.trunc .d v)) 6 := by
  rw [step_mov_reg_imm .d r v h]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

theorem mulStep (s : Cpu) (off : Val) (h : Live s) :
    step ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := off }), 4⟩ s =
      next { put (put s .rax (Value.mulPair .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + off))).1)
                 .rdx (Value.mulPair .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + off))).2 with
        flags := Flags.mulFlags (Value.mulOverflow .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi + off)))
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 4 := by
  simp [step, Cpu.stopped, h, Cpu.readMem, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip,
    Cpu.undefBit, Oracle.draw, getReg_q, Value.writeView]

theorem addStep (s : Cpu) (r : GPR) (off : Val) (h : Live s) :
    step ⟨.bin .add .q (.reg r) (.mem { base := some .rdi, disp := off }), 4⟩ s =
      next { put s r (s.regs.get r + s.mem.readSize .q (s.regs.get .rdi + off)) with
        flags := Flags.add .q (s.regs.get r) (s.mem.readSize .q (s.regs.get .rdi + off)) s.flags } 4 := by
  simp [step, Cpu.stopped, h, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.setFlags, Cpu.setReg, Cpu.setRip, getReg_q, Value.writeView, Flags.addResult]

theorem storeStep (s : Cpu) (h : Live s) :
    step i80 s = next
      { s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .r9) } 3 := by
  rw [step_mov_mem_reg .q _ .r9 h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem successStep (s : Cpu) (h : Live s) :
    step i83 s =
      next { put s .rax 0 with
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 2 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

theorem clearStep (s : Cpu) (h : Live s) :
    step i38 s =
      next { put s .r9 0 with
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 3 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

theorem returnStep (s : Cpu) (h : Live s)
    (hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step i85 s = { put s .rsp (s.regs.get .rsp + 8) with
      rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  rw [step_ret_taken h (by simpa [Cpu.readMem] using hc)]
  rfl


theorem maxStep (s : Cpu) (h : Live s) : step i0 s = next (put s .r8 (addr top)) 7 := by
  rw [step_mov_reg_imm .q .r8 _ h]
  rfl

theorem selectStep (s : Cpu) (c : Cc) (dst src : GPR) (h : Live s) :
    step ⟨.cmov c .q dst (.reg src), 4⟩ s =
      next (put s dst (if c.eval s.flags then s.regs.get src else s.regs.get dst)) 4 := by
  simp [step, Cpu.stopped, h, Cpu.readOperand, getReg_q, Cpu.setReg, Cpu.setRip, Value.writeView]

theorem cmpStep (s : Cpu) (x y : GPR) (h : Live s) :
    step ⟨.bin .cmp .q (.reg x) (.reg y), 3⟩ s =
      next { s with flags := Flags.sub .q (s.regs.get x) (s.regs.get y) s.flags } 3 := by
  rw [step_cmp_reg_reg _ _ _ h,getReg_q,getReg_q]
  rfl

theorem cmpSlotStep (s : Cpu) (h : Live s) :
    step i66 s = next { s with flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rdi)) s.flags } 3 := by
  simp [step, Cpu.stopped, h, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Ea.addr,
    Ea.offset, Cpu.setFlags, Cpu.setRip, getReg_q]
theorem addr_zero_iff {n : Nat} (hn : n < 2 ^ 64) : addr n = 0#64 ↔ n = 0 := by
  rw [BitVec.toNat_eq, exactWord hn]
  rfl

theorem mulLow {n v : Nat} (hn : n < 2 ^ 64) (hv : v < 2 ^ 64) :
    (Value.mulPair .q (addr n) (addr v)).1 = addr (n * v) := by
  rw [BitVec.toNat_eq]
  simp [Value.mulPair, uval_q, Size.bits, exactWord hn, exactWord hv, BitVec.toNat_ofNat]

theorem mulCarry {n v : Nat} (hn : n < 2 ^ 64) (hv : v < 2 ^ 64) :
    Value.mulOverflow .q (addr n) (addr v) = decide (2 ^ 64 ≤ n * v) := by
  change ((addr ((Value.uval .q (addr n) * Value.uval .q (addr v)) / 2 ^ 64) : Val) != 0) = _
  simp only [uval_q, exactWord hn, exactWord hv, bne_iff_ne]
  have bound : n * v < 2 ^ 128 := by
    have hh := Nat.mul_lt_mul_of_lt_of_lt hn hv
    exact hh
  by_cases h : 2 ^ 64 ≤ n * v
  · have hz : addr (n * v / 2 ^ 64) ≠ 0#64 :=
      fun hh => by have := (addr_zero_iff (by omega)).mp hh; omega
    simp [h, hz]
  · have hz : addr (n * v / 2 ^ 64) = 0#64 :=
      (addr_zero_iff (by omega)).mpr (by omega)
    simp [h, hz]

theorem addCarryFlag {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (f : Flags) :
    (Flags.add .q (addr x) (addr y) f).cf = decide (2 ^ 64 ≤ x + y) := by
  simp [Flags.add, Flags.addCF, Size.bits, uval_q, exactWord hx, exactWord hy]

end Lantern.Proofs.X86_64.lantern_sidecar_time
