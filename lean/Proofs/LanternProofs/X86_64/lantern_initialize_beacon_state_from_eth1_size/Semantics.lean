import LanternProofs.X86_64.lantern_initialize_beacon_state_from_eth1_size.Execution

namespace Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size

open X86 Lantern.Reference Lantern.Models.X86_64
open Lantern.Reference.GenesisSize Lantern.Proofs.GenesisSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (n : Nat) : Cpu := { s with rip := s.rip + addr n }
abbrev deref (r : GPR) (disp : Val := 0) : Operand := .mem { base := some r, disp := disp }

abbrev add64 (d : GPR) (o : Operand) (n : Nat) : Instr := ⟨.bin .add .q (.reg d) o, n⟩
abbrev sub64 (d : GPR) (o : Operand) (n : Nat) : Instr := ⟨.bin .sub .q (.reg d) o, n⟩
abbrev move64 (d : GPR) (o : Operand) (n : Nat) : Instr := ⟨.mov .q (.reg d) o, n⟩
abbrev move32Imm (d : GPR) (v : Val) : Instr := ⟨.mov .d (.reg d) (.imm v), 5⟩
abbrev multiply : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
abbrev writeSize : Instr := ⟨.mov .q (deref .r12) (.reg .r15), 4⟩
abbrev clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev sizeReturn : Instr := ⟨.ret, 1⟩

theorem nextStepMove (s : Cpu) (d a : GPR) (h : Live s) :
    step (move64 d (.reg a) 3) s = next (put s d (s.regs.get a)) 3 := by
  rw [step_mov_reg_reg .q d a h]
  simp [Value.writeView, getReg_q]

theorem nextStepImm (s : Cpu) (d : GPR) (v : Val) (h : Live s) :
    step (move64 d (.imm v) 7) s = next (put s d v) 7 := by
  rw [step_mov_reg_imm .q d v h]
  simp [Value.writeView]

theorem nextStepRead (s : Cpu) (d b : GPR) (off : Val) (n : Nat) (h : Live s) :
    step (move64 d (deref b off) n) s =
      next (put s d (s.mem.readSize .q (s.regs.get b + off))) n := by
  rw [step_mov_reg_mem .q d _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem nextStepMove32 (s : Cpu) (r : GPR) (v : Val) (h : Live s) :
    step (move32Imm r v) s = next (put s r (Value.trunc .d v)) 5 := by
  rw [step_mov_reg_imm .d r v h]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

def afterSum (s : Cpu) (r : GPR) (b : Val) (n : Nat) : Cpu :=
  let a := s.regs.get r
  next { put s r (a + b) with flags := Flags.add .q a b s.flags } n

theorem nextStepAddReg (s : Cpu) (d b : GPR) (h : Live s) :
    step (add64 d (.reg b) 3) s = afterSum s d (s.regs.get b) 3 := by
  rw [step_add_reg_reg .q d b h]
  simp [afterSum, getReg_q, Value.writeView, Flags.addResult]

theorem nextStepAddMem (s : Cpu) (h : Live s) :
    step (add64 .rax (deref .rbp) 4) s =
      afterSum s .rax (s.mem.readSize .q (s.regs.get .rbp)) 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q,
    Value.writeView, Flags.addResult, Cpu.readMem, Ea.addr, Ea.offset, afterSum]

theorem nextStepRelease (s : Cpu) (h : Live s) :
    step (add64 .rsp (.imm 56) 4) s = afterSum s .rsp 56 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q,
    Value.writeView, Flags.addResult, afterSum]

theorem nextStepReserve (s : Cpu) (h : Live s) :
    step (sub64 .rsp (.imm 56) 4) s =
      next { put s .rsp (s.regs.get .rsp - 56) with
        flags := Flags.sub .q (s.regs.get .rsp) 56 s.flags } 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q,
    Value.writeView, Flags.subResult]

theorem nextStepPush (s : Cpu) (r : GPR) (n : Nat) (h : Live s) :
    step ⟨.push .q (.reg r), n⟩ s =
      next { put s .rsp (s.regs.get .rsp - 8) with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (s.regs.get r) } n := by
  simp [step, Cpu.stopped, h, Cpu.push, Size.bytes, Cpu.readOperand, getReg_q, Cpu.setReg,
    Cpu.writeMem, Cpu.setRip, Value.writeView]

theorem nextStepPop (s : Cpu) (r : GPR) (n : Nat) (h : Live s) :
    step ⟨.pop .q (.reg r), n⟩ s =
      next (put (put s .rsp (s.regs.get .rsp + 8)) r
        (s.mem.readSize .q (s.regs.get .rsp))) n := by
  simp [step, Cpu.stopped, h, Cpu.popValue, Size.bytes, Cpu.writeOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Value.writeView]

theorem nextStepMul (s : Cpu) (h : Live s) :
    step multiply s =
      next { put (put s .rax (Value.mulPair .q (s.regs.get .rax) (s.regs.get .rcx)).1)
                 .rdx (Value.mulPair .q (s.regs.get .rax) (s.regs.get .rcx)).2 with
        flags := Flags.mulFlags (Value.mulOverflow .q (s.regs.get .rax) (s.regs.get .rcx))
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 3 := by
  simp [step, Cpu.stopped, h, Cpu.readOperand, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip,
    Cpu.undefBit, Oracle.draw, getReg_q, Value.writeView]

theorem nextStepStore (s : Cpu) (h : Live s) :
    step writeSize s = next
      { s with mem := s.mem.writeSize .q (s.regs.get .r12) (s.regs.get .r15) } 4 := by
  rw [step_mov_mem_reg .q _ .r15 h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem nextStepZero (s : Cpu) (h : Live s) :
    step clearStatus s =
      next { put s .rax 0 with
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 2 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw,
    Value.writeView, Value.trunc]

theorem nextStepReturn (s : Cpu) (h : Live s)
    (hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step sizeReturn s = { put s .rsp (s.regs.get .rsp + 8) with
      rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  rw [step_ret_taken h (by simpa [Cpu.readMem] using hc)]
  rfl

end Lantern.Proofs.X86_64.lantern_initialize_beacon_state_from_eth1_size
