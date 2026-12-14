import LanternProofs.X86_64.lantern_app_fork.Program

namespace Lantern.Proofs.X86_64.lantern_app_fork

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppFork Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

abbrev i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
abbrev i3 (k : Nat) : Instr := ⟨.mov .d (.reg .rcx) (.imm (BitVec.ofNat 64 (16 * k))), 5⟩
abbrev i8  : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
abbrev i11 : Instr := ⟨.jcc .e 0x0c#64, 2⟩
abbrev i13 : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, index := some .rcx }), 4⟩
abbrev i17 : Instr := ⟨.jcc .ae 0x06#64, 2⟩
abbrev i19 : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 0x10#64), 4⟩
abbrev i23 : Instr := ⟨.jmp (.rel 0xffffffffffffffef#64), 2⟩

abbrev iShift (p : Preset) : Instr := shift .rax (epochShift p)
abbrev i29 : Instr := shift .rcx 4
abbrev i32 : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩
abbrev i34 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev i36 : Instr := ⟨.ret, 1⟩

theorem observe_cons (s : Cpu) (i : Instr) (rest : List Instr) :
    observe s (i :: rest) = (s, i) :: observe (X86.step i s) rest := rfl

theorem observe_nil (s : Cpu) : observe s [] = [] := rfl

theorem trunc_d_of_lt (v : Val) (hlt : v.toNat < 2 ^ 32) : Value.trunc .d v = v := by
  apply BitVec.eq_of_toNat_eq
  unfold Value.trunc Size.mask
  rw [BitVec.toNat_and]
  change v.toNat &&& (2 ^ 32 - 1) = v.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_i3 (k : Nat) (hk : k ≤ 7) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i3 k) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = BitVec.ofNat 64 (16 * k) ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hlt : 16 * k < 2 ^ 32 := by omega
  have htr : Value.trunc .d (BitVec.ofNat 64 (16 * k)) = BitVec.ofNat 64 (16 * k) :=
    trunc_d_of_lt _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt)
  have heq : X86.step (i3 k) s =
      (s.setReg .d .rcx (BitVec.ofNat 64 (16 * k))).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, htr, Regs.get_set_same]
  · intro g hg
    simp [Cpu.setRip_regs, Cpu.setReg, Regs.get_set_ne _ .rcx g _ hg.symm]

theorem step_i8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i8 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.zf = (s.regs.get .rcx == 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i8 s =
      let res := Value.trunc .q (s.getReg .q .rcx &&& s.getReg .q .rcx)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i8, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.logic, Flags.fromResult,
    Value.isZero, getReg_q, trunc_q, BitVec.and_self]
  rfl

theorem step_i11_taken (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = true)
    (hcan : canonical (s.rip + 2#64 + 0x0c#64) = true) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0x0c#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.e.eval s.flags = true := by simp [Cc.eval, hzf]
  have h := step_jcc .e 0x0c#64 (len := 2) hlive (fun _ => hcan)
  change X86.step i11 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

theorem step_i11_fall (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = false) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.e.eval s.flags = false := by simp [Cc.eval, hzf]
  have h := step_jcc .e 0x0c#64 (len := 2) hlive (fun h => by simp [hev] at h)
  change X86.step i11 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

theorem step_i13 (s : Cpu) (hlive : s.ms = none) :
    let rhs := s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rcx)
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rax).toNat < rhs.toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hs1 : Scale.s1.toVal = 1#64 := rfl
  have heq : X86.step i13 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rax)
        (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rcx)) s.flags)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i13, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, hs1, BitVec.mul_one]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp [Flags.sub, Flags.subCF, uval_q, getReg_q]

theorem step_i17_taken (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = false)
    (hcan : canonical (s.rip + 2#64 + 0x06#64) = true) :
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0x06#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.ae.eval s.flags = true := by simp [Cc.eval, hcf]
  have h := step_jcc .ae 0x06#64 (len := 2) hlive (fun _ => hcan)
  change X86.step i17 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

theorem step_i17_fall (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = true) :
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.ae.eval s.flags = false := by simp [Cc.eval, hcf]
  have h := step_jcc .ae 0x06#64 (len := 2) hlive (fun h => by simp [hev] at h)
  change X86.step i17 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

theorem step_i19 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i19 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.regs.get .rcx - 0x10#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rcx) 0x10#64 s.flags)).setReg .q .rcx
        (Flags.subResult .q (s.getReg .q .rcx) 0x10#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.subResult, getReg_q]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

theorem step_i23 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + 2#64 + 0xffffffffffffffef#64) = true) :
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0xffffffffffffffef#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jmp_rel 0xffffffffffffffef#64 (len := 2) hlive hcan
  change X86.step i23 s = _ at h
  rw [h]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

theorem step_i32 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i32 s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .rcx) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i32 s =
      (s.writeMem .q (s.regs.get .rdx) (s.getReg .q .rcx)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i32, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, ?_, rfl, rfl, fun _ => rfl⟩
  simp [Cpu.writeMem, getReg_q]

theorem step_i34 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i34 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i34 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i34, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

theorem step_i36 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i36 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i36 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i36, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · exact setReg_q_same s .rsp _
  · intro g hg; exact setReg_q_ne s .rsp g _ hg


theorem step_shift (s : Cpu) (hlive : s.ms = none) (r : GPR) (n : Nat)
    (hn : n = 3 ∨ n = 4 ∨ n = 5) :
    let t := X86.step (shift r n) s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧
      t.flags.df = s.flags.df ∧ t.regs.get r = s.regs.get r >>> n ∧
      (∀ g, g ≠ r → t.regs.get g = s.regs.get g) := by
  have hLive : X86.Live s := by simp [X86.Live, Cpu.stopped, hlive]
  have hc : Flags.shiftCount .q (BitVec.ofNat 8 n) = n := by
    rcases hn with rfl | rfl | rfl <;> rfl
  have hs := X86.step_shift_reg_nonzero .shr .q r (BitVec.ofNat 8 n)
    (len := 4) hLive (by rw [hc]; omega)
  change X86.step (shift r n) s = _ at hs
  rw [hs]
  simp only [hc, trunc_q, getReg_q]
  refine ⟨hlive, trivial, trivial, ?_, ?_, ?_⟩
  · rcases hn with rfl | rfl | rfl <;> rfl
  · simp [Value.writeView, trunc_q, Regs.get_set_same]
  · intro g hg
    exact regs_set_ne s.regs r g hg.symm _


end Lantern.Proofs.X86_64.lantern_app_fork
