import LanternReference.ComputeMaxDataColumnSidecarSize
import LanternModels.X86_64.lantern_compute_max_data_column_sidecar_sizeImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_compute_max_data_column_sidecar_size` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0) across both presets (`mainnet`, `minimal`)
and `gloas` fork, covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_compute_max_data_column_sidecar_size

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_max_data_column_sidecar_size
open Lantern.Reference
open Lantern.Reference.ComputeMaxDataColumnSidecarSize
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeMaxDataColumnSidecarSize.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.ComputeMaxDataColumnSidecarSize.argsList a

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 272

private theorem bytes0_size : bytes0.size = 85 := by decide

private def i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 208#64 }), 7⟩
private def i7  : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := 400#64 }), 7⟩
private def i14 : Instr := ⟨.mov .d (.reg .rdx) (.imm 32#64), 5⟩
private def i19 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
private def i22 : Instr := ⟨.cmov .a .q .rcx (.reg .rdx), 4⟩
private def i26 : Instr := ⟨.lea .q .r8 { base := some .rdi, disp := 416#64 }, 7⟩
private def i33 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i36 : Instr := ⟨.jcc .e 19#64, 2⟩
private def i38 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r8 }), 3⟩
private def i41 : Instr := ⟨.bin .add .q (.reg .r8) (.imm 16#64), 4⟩
private def i45 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def i48 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩
private def i51 : Instr := ⟨.cmov .a .q .rax (.reg .rdx), 4⟩
private def i55 : Instr := ⟨.jmp (.rel 0xffffffffffffffe8#64), 2⟩
private def i57 : Instr := ⟨.mov .d (.reg .rcx) (.imm 2096#64), 5⟩
private def i62 : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
private def i65 : Instr := ⟨.jcc .b 12#64, 2⟩
private def i67 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 56#64), 4⟩
private def i71 : Instr := ⟨.jcc .b 6#64, 2⟩
private def i73 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i76 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i78 : Instr := ⟨.ret, 1⟩
private def i79 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i84 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 7  => some i7
  | 14 => some i14
  | 19 => some i19
  | 22 => some i22
  | 26 => some i26
  | 33 => some i33
  | 36 => some i36
  | 38 => some i38
  | 41 => some i41
  | 45 => some i45
  | 48 => some i48
  | 51 => some i51
  | 55 => some i55
  | 57 => some i57
  | 62 => some i62
  | 65 => some i65
  | 67 => some i67
  | 71 => some i71
  | 73 => some i73
  | 76 => some i76
  | 78 => some i78
  | 79 => some i79
  | 84 => some i84
  | _  => none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem observe_cons (s : Cpu) (i : Instr) (rest : List Instr) :
    observe s (i :: rest) = (s, i) :: observe (X86.step i s) rest := rfl

private theorem observe_nil (s : Cpu) : observe s [] = [] := rfl

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

/-! ### Instruction Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi + 208#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 208#64))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i7 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = s.mem.readSize .q (s.regs.get .rdi + 400#64) ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i7 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rdi + 400#64))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i7, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i14 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i14 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = 32#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i14 s = (s.setReg .d .rdx (Value.trunc .d 32#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i14, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_i19 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i19 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rcx).toNat < (s.regs.get .rdx).toNat) ∧
    s'.flags.zf = decide (s.regs.get .rcx == s.regs.get .rdx) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rcx) (s.getReg .q .rdx) s.flags)).setRip
        (s.rip + 3#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · simp [Flags.sub, Flags.subCF, uval_q, getReg_q]
  · simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.fromResult,
      Flags.subResult, Value.isZero, getReg_q, trunc_q]
    by_cases he : s.regs.get .rcx = s.regs.get .rdx
    · simp [he]
    · have hsub : (s.regs.get .rcx - s.regs.get .rdx == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        have ht : (s.regs.get .rcx - s.regs.get .rdx).toNat = 0 := congrArg BitVec.toNat h
        rw [BitVec.toNat_sub] at ht
        have h1 := (s.regs.get .rcx).isLt
        have h2 := (s.regs.get .rdx).isLt
        exact he (BitVec.eq_of_toNat_eq (by omega))
      simp [he, hsub]

private theorem step_i22 (s : Cpu) (hlive : s.ms = none)
    (hle : (s.regs.get .rcx).toNat ≤ (s.regs.get .rdx).toNat)
    (hcf : s.flags.cf = decide ((s.regs.get .rcx).toNat < (s.regs.get .rdx).toNat))
    (hzf : s.flags.zf = decide (s.regs.get .rcx == s.regs.get .rdx)) :
    let s' := X86.step i22 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hev : Cc.a.eval s.flags = false := by
    simp only [Cc.eval, hcf, hzf]
    by_cases hlt : (s.regs.get .rcx).toNat < (s.regs.get .rdx).toNat
    · simp [hlt]
    · have heq : s.regs.get .rcx = s.regs.get .rdx := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]
  have heq : X86.step i22 s =
      (s.setReg .q .rcx (s.getReg .q .rcx)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i22, Op.lockIllegal, hev]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, fun g => ?_⟩
  by_cases hg : g = .rcx
  · subst hg; rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i26 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i26 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .r8 = s.regs.get .rdi + 416#64 ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i26 s =
      (s.setReg .q .r8 (s.regs.get .rdi + 416#64)).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i26, Op.lockIllegal, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i33 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i33 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.zf = (s.regs.get .rcx == 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i33 s =
      let res := Value.trunc .q (s.getReg .q .rcx &&& s.getReg .q .rcx)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i33, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.logic, Flags.fromResult,
    Value.isZero, getReg_q, trunc_q, BitVec.and_self]
  rfl

private theorem step_i36_taken (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = true)
    (hcan : canonical (s.rip + 2#64 + 19#64) = true) :
    let s' := X86.step i36 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 19#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i36 s = { s with rip := s.rip + 2#64 + 19#64 } := by
    simp [X86.step, hstop, i36, Op.lockIllegal, Cc.eval, hzf, Cpu.setRipChecked, hcan]
  rw [heq]; exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i36_fall (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = false) :
    let s' := X86.step i36 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i36 s = { s with rip := s.rip + 2#64 } := by
    simp [X86.step, hstop, i36, Op.lockIllegal, Cc.eval, hzf, Cpu.setRip]
  rw [heq]; exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i38 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i38 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.mem.readSize .q (s.regs.get .r8) ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i38 s =
      (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .r8))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i38, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i41 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i41 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .r8 = s.regs.get .r8 + 16#64 ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i41 s =
      let a := s.getReg .q .r8
      ((s.setFlags (Flags.add .q a 16#64 s.flags)).setReg .q .r8 (Flags.addResult .q a 16#64)).setRip
        (s.rip + 4#64) := by
    simp [X86.step, hstop, i41, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Cpu.setRip_regs, setReg_q_same]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i45 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i45 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = s.regs.get .rcx - 1#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i45 s =
      ((s.setFlags (Flags.dec .q (s.getReg .q .rcx) s.flags)).setReg .q .rcx
        (Flags.subResult .q (s.getReg .q .rcx) 1)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i45, Op.lockIllegal, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.subResult, getReg_q]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i48 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i48 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rdx).toNat < (s.regs.get .rax).toNat) ∧
    s'.flags.zf = decide (s.regs.get .rdx == s.regs.get .rax) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i48 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rdx) (s.getReg .q .rax) s.flags)).setRip
        (s.rip + 3#64) := by
    simp [X86.step, hstop, i48, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · simp [Flags.sub, Flags.subCF, uval_q, getReg_q]
  · simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.fromResult,
      Flags.subResult, Value.isZero, getReg_q, trunc_q]
    by_cases he : s.regs.get .rdx = s.regs.get .rax
    · simp [he]
    · have hsub : (s.regs.get .rdx - s.regs.get .rax == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h
        have ht : (s.regs.get .rdx - s.regs.get .rax).toNat = 0 := congrArg BitVec.toNat h
        rw [BitVec.toNat_sub] at ht
        have h1 := (s.regs.get .rdx).isLt
        have h2 := (s.regs.get .rax).isLt
        exact he (BitVec.eq_of_toNat_eq (by omega))
      simp [he, hsub]

private theorem step_i51 (s : Cpu) (hlive : s.ms = none)
    (hcf : s.flags.cf = decide ((s.regs.get .rdx).toNat < (s.regs.get .rax).toNat))
    (hzf : s.flags.zf = decide (s.regs.get .rdx == s.regs.get .rax)) :
    let s' := X86.step i51 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax =
      (if (s.regs.get .rax).toNat < (s.regs.get .rdx).toNat then s.regs.get .rdx else s.regs.get .rax) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hev : Cc.a.eval s.flags = decide ((s.regs.get .rax).toNat < (s.regs.get .rdx).toNat) := by
    simp only [Cc.eval, hcf, hzf]
    by_cases hgt : (s.regs.get .rax).toNat < (s.regs.get .rdx).toNat
    · have hne : (s.regs.get .rdx == s.regs.get .rax) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have := congrArg BitVec.toNat h; omega
      have hnl : ¬((s.regs.get .rdx).toNat < (s.regs.get .rax).toNat) := by omega
      simp [hgt, hne, hnl]
    · by_cases heq : s.regs.get .rdx = s.regs.get .rax
      · simp [heq]
      · have hne_nat : (s.regs.get .rdx).toNat ≠ (s.regs.get .rax).toNat :=
          fun h => heq (BitVec.eq_of_toNat_eq h)
        have hlt : (s.regs.get .rdx).toNat < (s.regs.get .rax).toNat := by omega
        simp [hgt, hlt]
  have heq : X86.step i51 s =
      (s.setReg .q .rax (if Cc.a.eval s.flags then s.getReg .q .rdx else s.getReg .q .rax)).setRip
        (s.rip + 4#64) := by
    simp [X86.step, hstop, i51, Op.lockIllegal, Cpu.readOperand]
  rw [heq, hev]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, getReg_q]
    by_cases hgt : (s.regs.get .rax).toNat < (s.regs.get .rdx).toNat <;> simp [hgt]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i55 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + 2#64 + 0xffffffffffffffe8#64) = true) :
    let s' := X86.step i55 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0xffffffffffffffe8#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i55 s = { s with rip := s.rip + 2#64 + 0xffffffffffffffe8#64 } := by
    simp [X86.step, hstop, i55, Op.lockIllegal, Cpu.setRipChecked, hcan]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i57 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i57 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = 2096#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i57 s = (s.setReg .d .rcx (Value.trunc .d 2096#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i57, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_i62 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i62 s
    let p := (s.regs.get .rax).toNat * (s.regs.get .rcx).toNat
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.cf = (BitVec.ofNat 64 (p / 2 ^ 64) != 0) ∧
    s'.regs.get .rax = BitVec.ofNat 64 (p % 2 ^ 64) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i62 s =
      let a := s.getReg .q .rcx
      let lo := s.getReg .q .rax
      let (l, h) := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s4 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s4.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
        s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags)).setMdPair .q l h).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i62, Op.lockIllegal, Cpu.readOperand]
  rw [heq]
  simp only [getReg_q, uval_q, Size.bits, Cpu.setMdPair, Value.mulPair, Value.mulOverflow,
    Flags.mulFlags, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  refine ⟨hlive, rfl, trivial, rfl, rfl, ?_, ?_⟩
  · rw [setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · intro g hrax hrdx
    rw [setReg_q_ne _ .rdx g _ hrdx, setReg_q_ne _ .rax g _ hrax]

private theorem step_i65 (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 12#64) = true) :
    let s' := X86.step i65 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 12#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have hc : canonical (s.rip + 2#64 + 12#64) = true := hcan hcf
    have heq : X86.step i65 s = { s with rip := s.rip + 2#64 + 12#64 } := by
      simp [X86.step, hstop, i65, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hc]
    rw [heq]; simp [hcf, hlive]
  · have hcf' : s.flags.cf = false := Bool.eq_false_iff.mpr hcf
    have heq : X86.step i65 s = { s with rip := s.rip + 2#64 } := by
      simp [X86.step, hstop, i65, Op.lockIllegal, Cc.eval, hcf', Cpu.setRip]
    rw [heq]; simp [hcf', hlive]

private theorem step_i67 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i67 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .rax).toNat + 56) ∧
    s'.regs.get .rax = s.regs.get .rax + 56#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i67 s =
      let a := s.getReg .q .rax
      ((s.setFlags (Flags.add .q a 56#64 s.flags)).setReg .q .rax (Flags.addResult .q a 56#64)).setRip
        (s.rip + 4#64) := by
    simp [X86.step, hstop, i67, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [Flags.addResult, Flags.add, Flags.addCF, uval_q, getReg_q, trunc_q]
  have h56 : (56#64 : Val).toNat = 56 := by decide
  rw [h56]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i71 (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 6#64) = true) :
    let s' := X86.step i71 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 6#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have hc : canonical (s.rip + 2#64 + 6#64) = true := hcan hcf
    have heq : X86.step i71 s = { s with rip := s.rip + 2#64 + 6#64 } := by
      simp [X86.step, hstop, i71, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hc]
    rw [heq]; simp [hcf, hlive]
  · have hcf' : s.flags.cf = false := Bool.eq_false_iff.mpr hcf
    have heq : X86.step i71 s = { s with rip := s.rip + 2#64 } := by
      simp [X86.step, hstop, i71, Op.lockIllegal, Cc.eval, hcf', Cpu.setRip]
    rw [heq]; simp [hcf', hlive]

private theorem step_i73 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i73 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i73 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i73, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i76 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i76 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i76 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i76, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; rfl
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_i79 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i79 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i79 s = (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i79, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_ret (s : Cpu) (i : Instr) (hi : i = i78 ∨ i = i84)
    (hlive : s.ms = none) (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    rcases hi with rfl | rfl <;> simp [X86.step, hstop, i78, i84, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, setReg_q_same s .rsp _, fun g hg => setReg_q_ne _ _ _ _ hg⟩

/-! ### Trace, Epilogue & Loop Verification -/

private theorem rstep {fetch : Cpu → Option Instr} {s : Cpu} {pc : Val} {i : Instr}
    (hlive : s.ms = none) (hf : fetch s = some i) (hpc : s.rip = pc)
    {tr : List (Val × Instr)} {f : Cpu}
    (hrest : Run fetch (X86.step i s) tr f) :
    Run fetch s ((pc, i) :: tr) f := by
  subst hpc; exact Run.step hlive hf hrest

private def filtAddr (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (stack e p)) && !(decide (code e p))

private theorem dataBytes_nil_of_empty (e : Env) (b : Bool) (s : Cpu) (i : Instr)
    (h : ∀ acc ∈ accessOf i s, acc.addresses = []) :
    dataBytes e b [(s, i)] = [] := by
  apply dataBytes_eq_nil_of_no_access
  intro acc hacc
  simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hacc
  exact h acc hacc

private theorem dataAccesses_no_access_other (s : Cpu) (i : Instr)
    (h : i = i14 ∨ i = i19 ∨ i = i22 ∨ i = i26 ∨ i = i33 ∨ i = i36 ∨ i = i41 ∨
         i = i45 ∨ i = i48 ∨ i = i51 ∨ i = i55 ∨ i = i57 ∨ i = i62 ∨ i = i65 ∨
         i = i67 ∨ i = i71 ∨ i = i76 ∨ i = i79) :
    ∀ acc ∈ accessOf i s, acc.addresses = [] := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [accessOf, dataAccesses, operandAccess, i14, i19, i22, i26, i33, i36, i41, i45, i48,
          i51, i55, i57, i62, i65, i67, i71, i76, i79]

private theorem dataBytes_read_mem (e : Env) (s : Cpu) (i : Instr) (ea : Val)
    (h : (i = i0 ∧ ea = s.regs.get .rdi + 208#64) ∨
         (i = i7 ∧ ea = s.regs.get .rdi + 400#64) ∨
         (i = i38 ∧ ea = s.regs.get .r8)) :
    dataBytes e false [(s, i)] =
      ((List.range 8).map fun k => ea + BitVec.ofNat 64 k).filter (filtAddr e) ∧
    dataBytes e true [(s, i)] = [] := by
  have hacc : accessOf i s = [⟨false, ea, 8⟩] := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [accessOf, dataAccesses, operandAccess, Ea.offset, i0, i7, i38]
  constructor
  · unfold dataBytes accessList
    simp only [hacc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons,
      beq_self_eq_true, ↓reduceIte, List.filter_nil, DataAccess.addresses]
    rfl
  · unfold dataBytes accessList
    simp [hacc]

private theorem dataBytes_write_i73 (e : Env) (s : Cpu) :
    dataBytes e false [(s, i73)] = [] ∧
    dataBytes e true [(s, i73)] =
      ((List.range 8).map fun k => s.regs.get .rsi + BitVec.ofNat 64 k).filter (filtAddr e) := by
  have hacc : accessOf i73 s = [⟨true, s.regs.get .rsi, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.offset, i73]
  constructor
  · unfold dataBytes accessList
    simp [hacc]
  · unfold dataBytes accessList
    simp only [hacc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons,
      beq_self_eq_true, ↓reduceIte, List.filter_nil, DataAccess.addresses]
    rfl

private theorem mul_overflow_iff (x : Nat) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 ((x * 2096) / 2 ^ 64) != 0) = decide (2 ^ 64 ≤ x * 2096) := by
  by_cases hlt : x * 2096 < 2 ^ 64
  · have hdiv : (x * 2096) / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlt
    rw [hdiv]
    simp [show ¬(2 ^ 64 ≤ x * 2096) by omega]
  · have hge : 2 ^ 64 ≤ x * 2096 := by omega
    have hq_pos : 1 ≤ (x * 2096) / 2 ^ 64 := Nat.div_pos hge (by decide)
    have hq_lt : (x * 2096) / 2 ^ 64 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      calc x * 2096 < 2 ^ 64 * 2096 := Nat.mul_lt_mul_of_pos_right hx (by decide)
        _ < 2 ^ 64 * 2 ^ 64 := by omega
    have hne : (BitVec.ofNat 64 ((x * 2096) / 2 ^ 64) != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt] at this
      omega
    rw [hne]; simp [hge]

private theorem within_of_ea_offset {base sz off : Nat} (hfit : Fits base sz)
    (hoff : off + 8 ≤ sz) (k : Nat) (hk : k < 8) :
    Within base sz (addr base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) := by
  unfold Fits at hfit
  have h1 : addr base + BitVec.ofNat 64 off + BitVec.ofNat 64 k = addr (base + off + k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : base < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base + off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base + off + k < 2 ^ 64)]
  rw [h1]
  unfold Within
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + off + k < 2 ^ 64)]
  omega

private theorem within_of_out_offset {aout : Nat} (hfit : Fits aout 8) (k : Nat) (hk : k < 8) :
    Within aout 8 (addr aout + BitVec.ofNat 64 k) := by
  have h := within_of_ea_offset (base := aout) (sz := 8) (off := 0) hfit (by omega) k hk
  simpa using h

private theorem readN_congr (m1 m2 : Mem) (a : Val) (n : Nat)
    (h : ∀ k, k < n → m1.read (a + BitVec.ofNat 64 k) = m2.read (a + BitVec.ofNat 64 k)) :
    m1.readN a n = m2.readN a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.readN
    have h0 : m1.read a = m2.read a := by simpa using h 0 (by omega)
    have hrest : m1.readN (a + 1) n = m2.readN (a + 1) n := by
      apply ih
      intro k hk
      have hk1 := h (k + 1) (by omega)
      have heq : a + BitVec.ofNat 64 (k + 1) = (a + 1) + BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rwa [← heq]
    rw [h0, hrest]

private theorem readSize_writeSize_q_stack (e : Env) (mem : Mem) (aout : Nat)
    (hfit_o : Fits aout 8) (hbound : e.bound = 8)
    (hstk_apart : ∀ p, stack e p → ¬Within aout 8 p) (v : Val) :
    (mem.writeSize .q (addr aout) v).readSize .q (e.cpu.regs.get .rsp) =
      mem.readSize .q (e.cpu.regs.get .rsp) := by
  unfold Mem.readSize Size.bytes
  apply readN_congr
  intro k hk
  have hk8 : k < 8 := by change k < 8 at hk; exact hk
  have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
    unfold stack stackLow
    rw [hbound]
    have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
      rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_sub_cancel]
    rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact hk8
  have hnot := hstk_apart _ hstk
  have hne : ∀ j, j < 8 → e.cpu.regs.get .rsp + BitVec.ofNat 64 k ≠ addr aout + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hnot; rw [heq]; exact within_of_out_offset hfit_o j hj
  rw [Mem.writeSize, Size.bytes, writeN_read_outside _ _ _ _ _ hne]

private theorem epilogue_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (htext : e.textSize = bytes0.size)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hfit_o : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬code e p)
    (hstackApart : ∀ p, stack e p → ¬code e p ∧ ¬spec.readable m a p ∧ ¬spec.writable m a p)
    (hbound : e.bound = 8)
    (hbound_lt : e.bound < 2 ^ 64)
    (hm_eq : ∀ p, e.cpu.mem.read p = m p)
    (hret_can : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (val : Nat) (hval : val < 2 ^ 64)
    (s : Cpu)
    (hlive : s.ms = none)
    (hmem : s.mem = e.cpu.mem)
    (hrip : s.rip = e.base + 57#64)
    (hrax_val : s.regs.get .rax = BitVec.ofNat 64 val)
    (hrsi : s.regs.get .rsi = addr a.out)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcal : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hdf : s.flags.df = false) :
    ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧
      (let obs := observe s (tr.map Prod.snd)
       (if sidecarFixedBytes + val * sidecarBlobBytes < 2 ^ 64 then
          (f.regs.get .rax).toNat = Status.OK ∧
          HoldsU64 f.mem.read a.out (sidecarFixedBytes + val * sidecarBlobBytes) ∧
          f.mem.read = (e.cpu.mem.writeSize .q (addr a.out)
            (BitVec.ofNat 64 (sidecarFixedBytes + val * sidecarBlobBytes))).read
        else
          (f.regs.get .rax).toNat = Status.INVALID_OVERFLOW ∧
          f.mem.read = m) ∧
       dataBytes e false obs = [] ∧
       dataBytes e true obs =
         (if sidecarFixedBytes + val * sidecarBlobBytes < 2 ^ 64 then
           ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter (filtAddr e)
          else []) ∧
       (∀ x ∈ obs, isCall x.2 = false) ∧
       (∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
       f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
       f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
       (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
       f.flags.df = false ∧
       tr.length = (if val * 2096 < 2 ^ 64 then
         (if sidecarFixedBytes + val * sidecarBlobBytes < 2 ^ 64 then 8 else 7)
         else 5)) := by
  have hrax_nat : (s.regs.get .rax).toNat = val := by
    rw [hrax_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval]
  have hf57 : e.fetch s = some i57 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s 57 i57 (by rw [hmem]; exact hload) hrip rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i57 s := ⟨_, rfl⟩
  have h57 := step_i57 s hlive; rw [← hs1] at h57
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrcx1, hreg1⟩ := h57
  have hrip1' : s1.rip = e.base + 62#64 := by
    rw [hrip1, hrip]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hf62 : e.fetch s1 = some i62 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 62 i62
      (by rw [hmem1, hmem]; exact hload) hrip1' rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i62 s1 := ⟨_, rfl⟩
  have h62 := step_i62 s1 hlive1; rw [← hs2] at h62
  have hprod : (s1.regs.get .rax).toNat * (s1.regs.get .rcx).toNat = val * 2096 := by
    rw [hreg1 .rax (by decide), hrax_nat, hrcx1]; rfl
  rw [hprod] at h62
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hcf2, hrax2, hreg2⟩ := h62
  have hrip2' : s2.rip = e.base + 65#64 := by
    rw [hrip2, hrip1']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hf65 : e.fetch s2 = some i65 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 65 i65
      (by rw [hmem2, hmem1, hmem]; exact hload) hrip2' rfl (by decide)
  have hcf2' : s2.flags.cf = decide (2 ^ 64 ≤ val * 2096) := by
    rw [hcf2]; exact mul_overflow_iff val hval
  have hcan79 : canonical (s2.rip + 2#64 + 12#64) = true := by
    have heq79 : s2.rip + 2#64 + 12#64 = e.base + BitVec.ofNat 64 79 := by
      rw [hrip2']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [heq79]
    exact bytesLoaded_canonical_at hload 79 (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i65 s2 := ⟨_, rfl⟩
  have h65 := step_i65 s2 hlive2 (fun _ => hcan79); rw [← hs3] at h65
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hreg3⟩ := h65
  have overflow_at_79 :
      ∀ (sx : Cpu), sx.ms = none → sx.mem = e.cpu.mem → sx.rip = e.base + 79#64 →
      sx.flags.df = false → sx.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, sx.regs.get g = e.cpu.regs.get g) →
      ∃ f tr, Run e.fetch sx tr f ∧ closes 0 tr = true ∧
        (f.regs.get .rax).toNat = Status.INVALID_OVERFLOW ∧
        f.mem.read = m ∧
        dataBytes e false (observe sx (tr.map Prod.snd)) = [] ∧
        dataBytes e true (observe sx (tr.map Prod.snd)) = [] ∧
        (∀ x ∈ observe sx (tr.map Prod.snd), isCall x.2 = false) ∧
        (∀ x ∈ observe sx (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
        f.flags.df = false ∧
        tr.length = 2 := by
    intro sx hx_live hx_mem hx_rip hx_df hx_rsp hx_cal
    have hfx79 : e.fetch sx = some i79 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base sx 79 i79
        (by rw [hx_mem]; exact hload) hx_rip rfl (by decide)
    obtain ⟨sy, hsy⟩ : ∃ sy, sy = X86.step i79 sx := ⟨_, rfl⟩
    have hx79 := step_i79 sx hx_live; rw [← hsy] at hx79
    obtain ⟨hy_live, hy_mem, hy_rip, hy_df, hy_rax, hy_reg⟩ := hx79
    have hy_rip' : sy.rip = e.base + 84#64 := by
      rw [hy_rip, hx_rip]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hfx84 : e.fetch sy = some i84 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base sy 84 i84
        (by rw [hy_mem, hx_mem]; exact hload) hy_rip' rfl (by decide)
    have hret_can_y : canonical (sy.mem.readSize .q (sy.regs.get .rsp)) = true := by
      rw [hy_mem, hx_mem, hy_reg .rsp (by decide), hx_rsp]; exact hret_can
    obtain ⟨sz, hsz⟩ : ∃ sz, sz = X86.step i84 sy := ⟨_, rfl⟩
    have hx84 := step_ret sy i84 (Or.inr rfl) hy_live hret_can_y; rw [← hsz] at hx84
    obtain ⟨_, hz_mem, hz_rip, hz_df, hz_rsp, hz_reg⟩ := hx84
    have hrun : Run e.fetch sx [(sx.rip, i79), (sy.rip, i84)] sz :=
      rstep hx_live hfx79 rfl (by rw [← hsy]; exact rstep hy_live hfx84 rfl (by rw [← hsz]; exact Run.nil _))
    have hret_filt := ret_accesses_filtered e sy i84 rfl (by rw [hbound]; decide) hbound_lt (by rw [hy_reg .rsp (by decide), hx_rsp])
    have hcl_y : closes 0 [(sx.rip, i79), (sy.rip, i84)] = true := by
      simp [closes, isReturn, isCall, i79, i84]
    refine ⟨sz, [(sx.rip, i79), (sy.rip, i84)], hrun, hcl_y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [hz_reg .rax (by decide), hy_rax]; decide
    · funext p; rw [hz_mem, hy_mem, hx_mem, hm_eq]
    · simp only [List.map_cons, List.map_nil, observe_cons, observe_nil, ← hsy]
      rw [show [(sx, i79), (sy, i84)] = [(sx, i79)] ++ [(sy, i84)] from rfl, dataBytes_append]
      rw [dataBytes_nil_of_empty e false sx i79 (dataAccesses_no_access_other sx i79 (by simp)),
          List.nil_append]
      exact hret_filt.1
    · simp only [List.map_cons, List.map_nil, observe_cons, observe_nil, ← hsy]
      rw [show [(sx, i79), (sy, i84)] = [(sx, i79)] ++ [(sy, i84)] from rfl, dataBytes_append]
      rw [dataBytes_nil_of_empty e true sx i79 (dataAccesses_no_access_other sx i79 (by simp)),
          List.nil_append]
      exact hret_filt.2
    · intro x hx
      simp only [List.map_cons, List.map_nil, observe_cons, observe_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    · intro x hx
      simp only [List.map_cons, List.map_nil, observe_cons, observe_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hx_rsp
      · rw [← hsy, hy_reg .rsp (by decide), hx_rsp]
    · rw [hz_rip, hy_mem, hx_mem, hy_reg .rsp (by decide), hx_rsp]
    · rw [hz_rsp, hy_reg .rsp (by decide), hx_rsp]; rfl
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      have hne1 : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne2 : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hz_reg g hne1, hy_reg g hne2, hx_cal g (by simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false]; exact hg)]
    · rw [hz_df, hy_df, hx_df]
  by_cases hmul : val * 2096 < 2 ^ 64
  · have hcf2_f : s2.flags.cf = false := by
      rw [hcf2']; simp [show ¬(2 ^ 64 ≤ val * 2096) by omega]
    rw [hcf2_f] at hrip3
    have hrip3' : s3.rip = e.base + 67#64 := by
      rw [hrip3, hrip2']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hf67 : e.fetch s3 = some i67 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 67 i67
        (by rw [hmem3, hmem2, hmem1, hmem]; exact hload) hrip3' rfl (by decide)
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i67 s3 := ⟨_, rfl⟩
    have h67 := step_i67 s3 hlive3; rw [← hs4] at h67
    obtain ⟨hlive4, hmem4, hrip4, hdf4, hcf4, hrax4, hreg4⟩ := h67
    have hrip4' : s4.rip = e.base + 71#64 := by
      rw [hrip4, hrip3']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hrax3_val : s3.regs.get .rax = BitVec.ofNat 64 (val * 2096) := by
      rw [hreg3 .rax, hrax2, Nat.mod_eq_of_lt hmul]
    have hrax3_nat : (s3.regs.get .rax).toNat = val * 2096 := by
      rw [hrax3_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul]
    rw [hrax3_nat] at hcf4
    have hcf4' : s4.flags.cf = decide (2 ^ 64 ≤ sidecarFixedBytes + val * sidecarBlobBytes) := by
      rw [hcf4]; unfold sidecarFixedBytes sidecarBlobBytes; rw [Nat.add_comm]
    have hf71 : e.fetch s4 = some i71 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 71 i71
        (by rw [hmem4, hmem3, hmem2, hmem1, hmem]; exact hload) hrip4' rfl (by decide)
    have hcan79_4 : canonical (s4.rip + 2#64 + 6#64) = true := by
      have heq79 : s4.rip + 2#64 + 6#64 = e.base + BitVec.ofNat 64 79 := by
        rw [hrip4']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      rw [heq79]
      exact bytesLoaded_canonical_at hload 79 (by decide)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i71 s4 := ⟨_, rfl⟩
    have h71 := step_i71 s4 hlive4 (fun _ => hcan79_4); rw [← hs5] at h71
    obtain ⟨hlive5, hmem5, hrip5, hdf5, hreg5⟩ := h71
    by_cases hsum : sidecarFixedBytes + val * sidecarBlobBytes < 2 ^ 64
    · have hcf4_f : s4.flags.cf = false := by
        rw [hcf4']; simp [show ¬(2 ^ 64 ≤ sidecarFixedBytes + val * sidecarBlobBytes) by omega]
      rw [hcf4_f] at hrip5
      have hrip5' : s5.rip = e.base + 73#64 := by
        rw [hrip5, hrip4']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      have hf73 : e.fetch s5 = some i73 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 73 i73
          (by rw [hmem5, hmem4, hmem3, hmem2, hmem1, hmem]; exact hload) hrip5' rfl (by decide)
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step i73 s5 := ⟨_, rfl⟩
      have h73 := step_i73 s5 hlive5; rw [← hs6] at h73
      obtain ⟨hlive6, hmem6, hrip6, hdf6, hreg6⟩ := h73
      have hrip6' : s6.rip = e.base + 76#64 := by
        rw [hrip6, hrip5']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      have hrsi5 : s5.regs.get .rsi = addr a.out := by
        rw [hreg5 .rsi, hreg4 .rsi (by decide), hreg3 .rsi, hreg2 .rsi (by decide) (by decide),
            hreg1 .rsi (by decide), hrsi]
      have hrax5 : s5.regs.get .rax = BitVec.ofNat 64 (sidecarFixedBytes + val * sidecarBlobBytes) := by
        rw [hreg5 .rax, hrax4, hrax3_val]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hmul, Nat.mod_eq_of_lt (by decide : 56 < 2 ^ 64),
          Nat.mod_eq_of_lt hsum]
        unfold sidecarFixedBytes sidecarBlobBytes; omega
      have hmem5' : s5.mem = e.cpu.mem := by rw [hmem5, hmem4, hmem3, hmem2, hmem1, hmem]
      have hmem6' : s6.mem = e.cpu.mem.writeSize .q (addr a.out)
          (BitVec.ofNat 64 (sidecarFixedBytes + val * sidecarBlobBytes)) := by
        rw [hmem6, hmem5', hrsi5, hrax5]
      have hload6 : bytesLoaded bytes0 e.base s6.mem := by
        rw [hmem6']
        refine ⟨hload.1, fun idx => ?_⟩
        refine ⟨(hload.2 idx).1, ?_⟩
        have hne : ∀ k, k < 8 → e.base + BitVec.ofNat 64 idx.val ≠ addr a.out + BitVec.ofNat 64 k := by
          intro k hk heq
          have hwin : spec.writable m a (e.base + BitVec.ofNat 64 idx.val) := by
            rw [heq]; exact within_of_out_offset hfit_o k hk
          have hidx_64 : idx.val < 2 ^ 64 := Nat.lt_trans idx.isLt (by rw [bytes0_size]; decide)
          have hidx_txt : idx.val < e.textSize := by rw [htext]; exact idx.isLt
          have hcd : code e (e.base + BitVec.ofNat 64 idx.val) := by
            change (e.base + BitVec.ofNat 64 idx.val - e.base).toNat < e.textSize
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hidx_64]
            exact hidx_txt
          exact hdataApart _ hwin hcd
        rw [Mem.writeSize, Size.bytes, writeN_read_outside _ _ _ _ _ hne, (hload.2 idx).2]
      have hf76 : e.fetch s6 = some i76 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s6 76 i76 hload6 hrip6' rfl (by decide)
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step i76 s6 := ⟨_, rfl⟩
      have h76 := step_i76 s6 hlive6; rw [← hs7] at h76
      obtain ⟨hlive7, hmem7, hrip7, hdf7, hrax7, hreg7⟩ := h76
      have hrip7' : s7.rip = e.base + 78#64 := by
        rw [hrip7, hrip6']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      have hload7 : bytesLoaded bytes0 e.base s7.mem := by rw [hmem7]; exact hload6
      have hf78 : e.fetch s7 = some i78 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s7 78 i78 hload7 hrip7' rfl (by decide)
      have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hreg5 .rsp, hreg4 .rsp (by decide), hreg3 .rsp, hreg2 .rsp (by decide) (by decide),
            hreg1 .rsp (by decide), hrsp]
      have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg6 .rsp, hrsp5]
      have hrsp7 : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg7 .rsp (by decide), hrsp6]
      have hmem7_rsp : s7.mem.readSize .q (s7.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hmem7, hmem6', hrsp7]
        exact readSize_writeSize_q_stack e e.cpu.mem a.out hfit_o hbound
          (fun p hp => (hstackApart p hp).2.2) _
      have hret_can_7 : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
        rw [hmem7_rsp]; exact hret_can
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = X86.step i78 s7 := ⟨_, rfl⟩
      have h78 := step_ret s7 i78 (Or.inl rfl) hlive7 hret_can_7; rw [← hs8] at h78
      obtain ⟨_, hmem8, hrip8, hdf8, hrsp8, hreg8⟩ := h78
      let tr0 : List (Val × Instr) :=
        [(s.rip, i57), (s1.rip, i62), (s2.rip, i65), (s3.rip, i67),
         (s4.rip, i71), (s5.rip, i73), (s6.rip, i76), (s7.rip, i78)]
      have hrun0 : Run e.fetch s tr0 s8 :=
        rstep hlive hf57 rfl (hs1 ▸
        rstep hlive1 hf62 rfl (hs2 ▸
        rstep hlive2 hf65 rfl (hs3 ▸
        rstep hlive3 hf67 rfl (hs4 ▸
        rstep hlive4 hf71 rfl (hs5 ▸
        rstep hlive5 hf73 rfl (hs6 ▸
        rstep hlive6 hf76 rfl (hs7 ▸
        rstep hlive7 hf78 rfl (hs8 ▸ Run.nil _))))))))
      have hret_filt := ret_accesses_filtered e s7 i78 rfl (by rw [hbound]; decide) hbound_lt hrsp7
      have hw73 := dataBytes_write_i73 e s5
      rw [hrsi5] at hw73
      have hobs_eq : observe s (tr0.map Prod.snd) =
          [(s, i57), (s1, i62), (s2, i65), (s3, i67), (s4, i71)] ++ [(s5, i73)] ++ [(s6, i76)] ++ [(s7, i78)] := by
        simp [tr0, observe_cons, observe_nil, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7]
      have hcl0 : closes 0 tr0 = true := by
        simp [tr0, closes, isReturn, isCall, i57, i62, i65, i67, i71, i73, i76, i78]
      refine ⟨s8, tr0, hrun0, hcl0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hsum, ↓reduceIte]
        have hmem8' : s8.mem.read = (e.cpu.mem.writeSize .q (addr a.out)
            (BitVec.ofNat 64 (sidecarFixedBytes + val * sidecarBlobBytes))).read := by
          rw [hmem8, hmem7, hmem6']
        refine ⟨?_, ⟨hsum, ?_⟩, hmem8'⟩
        · rw [hreg8 .rax (by decide), hrax7]; decide
        · rw [hmem8']; unfold u64At Mem.writeSize Size.bytes
          rw [readLE_write8 _ _ _ hfit_o, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
      · rw [hobs_eq, dataBytes_append, dataBytes_append, dataBytes_append]
        have hnil_pre : dataBytes e false [(s, i57), (s1, i62), (s2, i65), (s3, i67), (s4, i71)] = [] := by
          apply dataBytes_eq_nil_of_no_access
          intro acc hacc
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hacc
          rcases List.mem_append.mp hacc with h1 | hrest
          · exact dataAccesses_no_access_other s i57 (by simp) acc h1
          · rcases List.mem_append.mp hrest with h2 | hrest
            · exact dataAccesses_no_access_other s1 i62 (by simp) acc h2
            · rcases List.mem_append.mp hrest with h3 | hrest
              · exact dataAccesses_no_access_other s2 i65 (by simp) acc h3
              · rcases List.mem_append.mp hrest with h4 | h5
                · exact dataAccesses_no_access_other s3 i67 (by simp) acc h4
                · exact dataAccesses_no_access_other s4 i71 (by simp) acc h5
        have hret_f : dataBytes e false [(s7, i78)] = [] := by
          unfold dataBytes accessList
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact hret_filt.1
        rw [hnil_pre, hw73.1, dataBytes_nil_of_empty e false s6 i76 (dataAccesses_no_access_other s6 i76 (by simp)), hret_f]
        rfl
      · simp only [hsum, ↓reduceIte]
        rw [hobs_eq, dataBytes_append, dataBytes_append, dataBytes_append]
        have hnil_pre : dataBytes e true [(s, i57), (s1, i62), (s2, i65), (s3, i67), (s4, i71)] = [] := by
          apply dataBytes_eq_nil_of_no_access
          intro acc hacc
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hacc
          rcases List.mem_append.mp hacc with h1 | hrest
          · exact dataAccesses_no_access_other s i57 (by simp) acc h1
          · rcases List.mem_append.mp hrest with h2 | hrest
            · exact dataAccesses_no_access_other s1 i62 (by simp) acc h2
            · rcases List.mem_append.mp hrest with h3 | hrest
              · exact dataAccesses_no_access_other s2 i65 (by simp) acc h3
              · rcases List.mem_append.mp hrest with h4 | h5
                · exact dataAccesses_no_access_other s3 i67 (by simp) acc h4
                · exact dataAccesses_no_access_other s4 i71 (by simp) acc h5
        have hret_t : dataBytes e true [(s7, i78)] = [] := by
          unfold dataBytes accessList
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact hret_filt.2
        rw [hnil_pre, hw73.2, dataBytes_nil_of_empty e true s6 i76 (dataAccesses_no_access_other s6 i76 (by simp)), hret_t]
        simp
      · intro x hx
        rw [hobs_eq] at hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ((h1 | h1) | h1) | h1
        · rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rfl
        · rcases h1 with rfl; rfl
        · rcases h1 with rfl; rfl
        · rcases h1 with rfl; rfl
      · intro x hx
        rw [hobs_eq] at hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ((h1 | h1) | h1) | h1
        · rcases h1 with rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hreg1 .rsp (by decide), hrsp]
          · rw [hreg2 .rsp (by decide) (by decide), hreg1 .rsp (by decide), hrsp]
          · rw [hreg3 .rsp, hreg2 .rsp (by decide) (by decide), hreg1 .rsp (by decide), hrsp]
          · rw [hreg4 .rsp (by decide), hreg3 .rsp, hreg2 .rsp (by decide) (by decide), hreg1 .rsp (by decide), hrsp]
        · rcases h1 with rfl; exact hrsp5
        · rcases h1 with rfl; exact hrsp6
        · rcases h1 with rfl; exact hrsp7
      · rw [hrip8, hmem7_rsp]
      · rw [hrsp8, hrsp7]; rfl
      · intro g hg
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        have h1 : g ≠ .rcx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h2 : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h3 : g ≠ .rdx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h4 : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hreg8 g h4, hreg7 g h2, hreg6 g, hreg5 g, hreg4 g h2, hreg3 g, hreg2 g h2 h3, hreg1 g h1,
            hcal g (by simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false]; exact hg)]
      · rw [hdf8, hdf7, hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hdf]
      · simp [tr0, hmul, hsum]
    · -- sum overflow
      have hcf4_t : s4.flags.cf = true := by
        rw [hcf4']; simp [show 2 ^ 64 ≤ sidecarFixedBytes + val * sidecarBlobBytes by omega]
      rw [hcf4_t] at hrip5
      have hrip5' : s5.rip = e.base + 79#64 := by
        rw [hrip5, hrip4']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      have hmem5' : s5.mem = e.cpu.mem := by rw [hmem5, hmem4, hmem3, hmem2, hmem1, hmem]
      have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hreg5 .rsp, hreg4 .rsp (by decide), hreg3 .rsp, hreg2 .rsp (by decide) (by decide),
            hreg1 .rsp (by decide), hrsp]
      have hcal5 : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        have h1 : g ≠ .rcx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h2 : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h3 : g ≠ .rdx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hreg5 g, hreg4 g h2, hreg3 g, hreg2 g h2 h3, hreg1 g h1,
            hcal g (by simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false]; exact hg)]
      have hdf5' : s5.flags.df = false := by rw [hdf5, hdf4, hdf3, hdf2, hdf1, hdf]
      obtain ⟨f, tr, hrun, hcl, hrax_f, hmem_f, hdr_f, hdw_f, hca_f, hsp_f, hrip_f, hrsp_f, hcal_f, hdf_f, hlen_f⟩ :=
        overflow_at_79 s5 hlive5 hmem5' hrip5' hdf5' hrsp5 hcal5
      let tr0 := [(s.rip, i57), (s1.rip, i62), (s2.rip, i65), (s3.rip, i67), (s4.rip, i71)] ++ tr
      have hrun0 : Run e.fetch s tr0 f :=
        rstep hlive hf57 rfl (hs1 ▸
        rstep hlive1 hf62 rfl (hs2 ▸
        rstep hlive2 hf65 rfl (hs3 ▸
        rstep hlive3 hf67 rfl (hs4 ▸
        rstep hlive4 hf71 rfl (hs5 ▸ hrun)))))
      have hcl0 : closes 0 tr0 = true := by
        simpa [tr0, closes, isReturn, isCall, i57, i62, i65, i67, i71] using hcl
      have hnot : ¬(sidecarFixedBytes + val * sidecarBlobBytes < 2 ^ 64) := hsum
      have hfold : List.foldl (fun st i => X86.step i st) s [i57, i62, i65, i67, i71] = s5 := by
        simp [List.foldl, hs1, hs2, hs3, hs4, hs5]
      refine ⟨f, tr0, hrun0, hcl0, ?_, ?_, ?_, ?_, ?_, hrip_f, hrsp_f, hcal_f, hdf_f, ?_⟩
      · simp only [hnot, ↓reduceIte]; exact ⟨hrax_f, hmem_f⟩
      · simp only [tr0, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, dataBytes_append]
        rw [hdr_f, List.append_nil]
        apply dataBytes_eq_nil_of_no_access
        intro acc hacc
        simp only [observe_cons, observe_nil, accessList,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs1, ← hs2, ← hs3, ← hs4] at hacc
        rcases List.mem_append.mp hacc with h1 | hrest
        · exact dataAccesses_no_access_other s i57 (by simp) acc h1
        · rcases List.mem_append.mp hrest with h2 | hrest
          · exact dataAccesses_no_access_other s1 i62 (by simp) acc h2
          · rcases List.mem_append.mp hrest with h3 | hrest
            · exact dataAccesses_no_access_other s2 i65 (by simp) acc h3
            · rcases List.mem_append.mp hrest with h4 | h5
              · exact dataAccesses_no_access_other s3 i67 (by simp) acc h4
              · exact dataAccesses_no_access_other s4 i71 (by simp) acc h5
      · simp only [hnot, ↓reduceIte, tr0, List.map_append, List.map_cons, List.map_nil,
          observe_append, hfold, dataBytes_append]
        rw [hdw_f, List.append_nil]
        apply dataBytes_eq_nil_of_no_access
        intro acc hacc
        simp only [observe_cons, observe_nil, accessList,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs1, ← hs2, ← hs3, ← hs4] at hacc
        rcases List.mem_append.mp hacc with h1 | hrest
        · exact dataAccesses_no_access_other s i57 (by simp) acc h1
        · rcases List.mem_append.mp hrest with h2 | hrest
          · exact dataAccesses_no_access_other s1 i62 (by simp) acc h2
          · rcases List.mem_append.mp hrest with h3 | hrest
            · exact dataAccesses_no_access_other s2 i65 (by simp) acc h3
            · rcases List.mem_append.mp hrest with h4 | h5
              · exact dataAccesses_no_access_other s3 i67 (by simp) acc h4
              · exact dataAccesses_no_access_other s4 i71 (by simp) acc h5
      · intro x hx
        simp only [tr0, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, List.mem_append] at hx
        rcases hx with hpref | hsuf
        · simp only [observe_cons, observe_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hpref
          rcases hpref with rfl | rfl | rfl | rfl | rfl <;> rfl
        · exact hca_f x hsuf
      · intro x hx
        simp only [tr0, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, List.mem_append] at hx
        rcases hx with hpref | hsuf
        · simp only [observe_cons, observe_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hpref
          rcases hpref with rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [← hs1, hreg1 .rsp (by decide), hrsp]
          · rw [← hs1, ← hs2, hreg2 .rsp (by decide) (by decide), hreg1 .rsp (by decide), hrsp]
          · rw [← hs1, ← hs2, ← hs3, hreg3 .rsp, hreg2 .rsp (by decide) (by decide), hreg1 .rsp (by decide), hrsp]
          · rw [← hs1, ← hs2, ← hs3, ← hs4, hreg4 .rsp (by decide), hreg3 .rsp, hreg2 .rsp (by decide) (by decide), hreg1 .rsp (by decide), hrsp]
        · exact hsp_f x hsuf
      · simp [tr0, hlen_f, hmul, hnot]
  · -- mul overflow
    have hcf2_t : s2.flags.cf = true := by
      rw [hcf2']; simp [show 2 ^ 64 ≤ val * 2096 by omega]
    rw [hcf2_t] at hrip3
    have hrip3' : s3.rip = e.base + 79#64 := by
      rw [hrip3, hrip2']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hmem3' : s3.mem = e.cpu.mem := by rw [hmem3, hmem2, hmem1, hmem]
    have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hreg3 .rsp, hreg2 .rsp (by decide) (by decide), hreg1 .rsp (by decide), hrsp]
    have hcal3 : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      have h1 : g ≠ .rcx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h2 : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h3 : g ≠ .rdx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hreg3 g, hreg2 g h2 h3, hreg1 g h1,
          hcal g (by simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false]; exact hg)]
    have hdf3' : s3.flags.df = false := by rw [hdf3, hdf2, hdf1, hdf]
    obtain ⟨f, tr, hrun, hcl, hrax_f, hmem_f, hdr_f, hdw_f, hca_f, hsp_f, hrip_f, hrsp_f, hcal_f, hdf_f, hlen_f⟩ :=
      overflow_at_79 s3 hlive3 hmem3' hrip3' hdf3' hrsp3 hcal3
    let tr0 := [(s.rip, i57), (s1.rip, i62), (s2.rip, i65)] ++ tr
    have hrun0 : Run e.fetch s tr0 f :=
      rstep hlive hf57 rfl (hs1 ▸
      rstep hlive1 hf62 rfl (hs2 ▸
      rstep hlive2 hf65 rfl (hs3 ▸ hrun)))
    have hcl0 : closes 0 tr0 = true := by
      simpa [tr0, closes, isReturn, isCall, i57, i62, i65] using hcl
    have hnot : ¬(sidecarFixedBytes + val * sidecarBlobBytes < 2 ^ 64) := by
      unfold sidecarFixedBytes sidecarBlobBytes; omega
    have hfold : List.foldl (fun st i => X86.step i st) s [i57, i62, i65] = s3 := by
      simp [List.foldl, hs1, hs2, hs3]
    refine ⟨f, tr0, hrun0, hcl0, ?_, ?_, ?_, ?_, ?_, hrip_f, hrsp_f, hcal_f, hdf_f, ?_⟩
    · simp only [hnot, ↓reduceIte]; exact ⟨hrax_f, hmem_f⟩
    · simp only [tr0, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, dataBytes_append]
      rw [hdr_f, List.append_nil]
      apply dataBytes_eq_nil_of_no_access
      intro acc hacc
      simp only [observe_cons, observe_nil, accessList,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs1, ← hs2] at hacc
      rcases List.mem_append.mp hacc with h1 | hrest
      · exact dataAccesses_no_access_other s i57 (by simp) acc h1
      · rcases List.mem_append.mp hrest with h2 | h3
        · exact dataAccesses_no_access_other s1 i62 (by simp) acc h2
        · exact dataAccesses_no_access_other s2 i65 (by simp) acc h3
    · simp only [hnot, ↓reduceIte, tr0, List.map_append, List.map_cons, List.map_nil,
        observe_append, hfold, dataBytes_append]
      rw [hdw_f, List.append_nil]
      apply dataBytes_eq_nil_of_no_access
      intro acc hacc
      simp only [observe_cons, observe_nil, accessList,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs1, ← hs2] at hacc
      rcases List.mem_append.mp hacc with h1 | hrest
      · exact dataAccesses_no_access_other s i57 (by simp) acc h1
      · rcases List.mem_append.mp hrest with h2 | h3
        · exact dataAccesses_no_access_other s1 i62 (by simp) acc h2
        · exact dataAccesses_no_access_other s2 i65 (by simp) acc h3
    · intro x hx
      simp only [tr0, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, List.mem_append] at hx
      rcases hx with hpref | hsuf
      · simp only [observe_cons, observe_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hpref
        rcases hpref with rfl | rfl | rfl <;> rfl
      · exact hca_f x hsuf
    · intro x hx
      simp only [tr0, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, List.mem_append] at hx
      rcases hx with hpref | hsuf
      · simp only [observe_cons, observe_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hpref
        rcases hpref with rfl | rfl | rfl
        · exact hrsp
        · rw [← hs1, hreg1 .rsp (by decide), hrsp]
        · rw [← hs1, ← hs2, hreg2 .rsp (by decide) (by decide), hreg1 .rsp (by decide), hrsp]
      · exact hsp_f x hsuf
    · simp [tr0, hlen_f, hmul]

private def loopReadAddrs (cfg idx : Nat) : Nat → List Lantern.Reference.Address
  | 0 => []
  | rem + 1 =>
    (List.range 8).map (fun k => addr cfg + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8) + BitVec.ofNat 64 k) ++
    loopReadAddrs cfg (idx + 1) rem

private theorem loopReadAddrs_within {cfg idx rem : Nat}
    (hfit : Fits cfg configSize) (hbound : idx + rem ≤ blobScheduleMax)
    {p : Lantern.Reference.Address} (hp : p ∈ loopReadAddrs cfg idx rem) :
    Within cfg configSize p := by
  induction rem generalizing idx with
  | zero => simp [loopReadAddrs] at hp
  | succ rem ih =>
    simp only [loopReadAddrs, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩ | hrest
    · exact within_of_ea_offset hfit
        (by unfold blobScheduleOffset blobScheduleMax configSize at *; omega) k hk
    · exact ih (by omega) hrest

private theorem loop_step_a (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hfit_c : Fits a.config configSize)
    (hm_eq : ∀ p, e.cpu.mem.read p = m p)
    (rem idx curMax : Nat) (s : Cpu)
    (hrem_lt : rem + 1 ≤ blobScheduleMax)
    (hidx : idx + (rem + 1) ≤ blobScheduleMax)
    (hlive : s.ms = none)
    (hmem : s.mem = e.cpu.mem)
    (hrip : s.rip = e.base + 33#64)
    (hrax : s.regs.get .rax = BitVec.ofNat 64 curMax)
    (hrcx : s.regs.get .rcx = BitVec.ofNat 64 (rem + 1))
    (hr8 : s.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8))
    (hrsi : s.regs.get .rsi = addr a.out)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcal : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hdf : s.flags.df = false) :
    ∃ (s4 : Cpu) (pref : List (Val × Instr)),
      pref.length = 4 ∧
      pref.map Prod.snd = [i33, i36, i38, i41] ∧
      List.foldl (fun st i => X86.step i st) s [i33, i36, i38, i41] = s4 ∧
      (∀ f tr, Run e.fetch s4 tr f → Run e.fetch s (pref ++ tr) f) ∧
      (∀ tr, closes 0 tr = true → closes 0 (pref ++ tr) = true) ∧
      dataBytes e false (observe s [i33, i36, i38, i41]) =
        ((List.range 8).map fun k =>
          addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8) + BitVec.ofNat 64 k).filter (filtAddr e) ∧
      dataBytes e true (observe s [i33, i36, i38, i41]) = [] ∧
      (∀ x ∈ observe s [i33, i36, i38, i41], isCall x.snd = false) ∧
      (∀ x ∈ observe s [i33, i36, i38, i41], x.fst.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      s4.ms = none ∧
      s4.mem = e.cpu.mem ∧
      s4.rip = e.base + 45#64 ∧
      s4.regs.get .rax = BitVec.ofNat 64 curMax ∧
      s4.regs.get .rcx = BitVec.ofNat 64 (rem + 1) ∧
      s4.regs.get .rdx = BitVec.ofNat 64 (blobEntryLimit m a.config idx) ∧
      s4.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8) + 16#64 ∧
      s4.regs.get .rsi = addr a.out ∧
      s4.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g) ∧
      s4.flags.df = false := by
  have hf33 : e.fetch s = some i33 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s 33 i33 (by rw [hmem]; exact hload) hrip rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i33 s := ⟨_, rfl⟩
  have h33 := step_i33 s hlive; rw [← hs1] at h33
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hzf1, hreg1⟩ := h33
  have hrip1' : s1.rip = e.base + 36#64 := by
    rw [hrip1, hrip]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hzf1_f : s1.flags.zf = false := by
    rw [hzf1, hrcx]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have h1 := congrArg BitVec.toNat h
    have hlt64 : rem + 1 < 2 ^ 64 := by unfold blobScheduleMax at hrem_lt; omega
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at h1
  have hf36 : e.fetch s1 = some i36 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 36 i36
      (by rw [hmem1, hmem]; exact hload) hrip1' rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i36 s1 := ⟨_, rfl⟩
  have h36 := step_i36_fall s1 hlive1 hzf1_f; rw [← hs2] at h36
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hreg2⟩ := h36
  have hrip2' : s2.rip = e.base + 38#64 := by
    rw [hrip2, hrip1']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hf38 : e.fetch s2 = some i38 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 38 i38
      (by rw [hmem2, hmem1, hmem]; exact hload) hrip2' rfl (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i38 s2 := ⟨_, rfl⟩
  have h38 := step_i38 s2 hlive2; rw [← hs3] at h38
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hrdx3, hreg3⟩ := h38
  have hrip3' : s3.rip = e.base + 41#64 := by
    rw [hrip3, hrip2']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hr8_2 : s2.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8) := by
    rw [hreg2 .r8, hreg1 .r8, hr8]
  have hmem2' : s2.mem = e.cpu.mem := by rw [hmem2, hmem1, hmem]
  have hf41 : e.fetch s3 = some i41 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 41 i41
      (by rw [hmem3, hmem2']; exact hload) hrip3' rfl (by decide)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i41 s3 := ⟨_, rfl⟩
  have h41 := step_i41 s3 hlive3; rw [← hs4] at h41
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hr8_4, hreg4⟩ := h41
  have hrip4' : s4.rip = e.base + 45#64 := by
    rw [hrip4, hrip3']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hmem4' : s4.mem = e.cpu.mem := by rw [hmem4, hmem3, hmem2']
  have hfit_entry : Fits (a.config + blobScheduleOffset + 16 * idx + 8) 8 := by
    unfold Fits at hfit_c ⊢; unfold blobScheduleOffset blobScheduleMax configSize at *; omega
  have hr8_2_addr : s2.regs.get .r8 = addr (a.config + blobScheduleOffset + 16 * idx + 8) := by
    rw [hr8_2]
    apply BitVec.eq_of_toNat_eq
    unfold Fits at hfit_c; unfold blobScheduleOffset blobScheduleMax configSize at *
    have hidx_32 : idx < 32 := by omega
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 408 + 16 * idx + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * idx + 8 < 2 ^ 64)]
    omega
  have hrdx4 : s4.regs.get .rdx = BitVec.ofNat 64 (blobEntryLimit m a.config idx) := by
    rw [hreg4 .rdx (by decide), hrdx3, hmem2', hr8_2_addr]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.config + blobScheduleOffset + 16 * idx + 8)
      hm_eq hfit_entry
  have hrax4 : s4.regs.get .rax = BitVec.ofNat 64 curMax := by
    rw [hreg4 .rax (by decide), hreg3 .rax (by decide), hreg2 .rax, hreg1 .rax, hrax]
  have hrcx4 : s4.regs.get .rcx = BitVec.ofNat 64 (rem + 1) := by
    rw [hreg4 .rcx (by decide), hreg3 .rcx (by decide), hreg2 .rcx, hreg1 .rcx, hrcx]
  have hr8_4' : s4.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8) + 16#64 := by
    rw [hr8_4, hreg3 .r8 (by decide), hr8_2]
  have hrsi4 : s4.regs.get .rsi = addr a.out := by
    rw [hreg4 .rsi (by decide), hreg3 .rsi (by decide), hreg2 .rsi, hreg1 .rsi, hrsi]
  have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg1 .rsp, hrsp]
  have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg2 .rsp, hrsp1]
  have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg3 .rsp (by decide), hrsp2]
  have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg4 .rsp (by decide), hrsp3]
  have hcal4 : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hne_rdx : g ≠ .rdx := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hne_r8 : g ≠ .r8 := fun h => by subst h; simp [sysvCalleeSaved] at hg
    rw [hreg4 g hne_r8, hreg3 g hne_rdx, hreg2 g, hreg1 g, hcal g hg]
  have hdf4' : s4.flags.df = false := by rw [hdf4, hdf3, hdf2, hdf1, hdf]
  let pref : List (Val × Instr) := [(s.rip, i33), (s1.rip, i36), (s2.rip, i38), (s3.rip, i41)]
  have hfold : List.foldl (fun st i => X86.step i st) s [i33, i36, i38, i41] = s4 := by
    simp [List.foldl, hs1, hs2, hs3, hs4]
  have hobs : observe s [i33, i36, i38, i41] = [(s, i33), (s1, i36)] ++ [(s2, i38)] ++ [(s3, i41)] := by
    simp [observe_cons, observe_nil, ← hs1, ← hs2, ← hs3]
  have hr38 := dataBytes_read_mem e s2 i38 (s2.regs.get .r8) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  rw [hr8_2] at hr38
  have hnil1 : ∀ b, dataBytes e b [(s, i33), (s1, i36)] = [] := fun b => by
    apply dataBytes_eq_nil_of_no_access; intro acc hacc
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hacc
    rcases List.mem_append.mp hacc with h1 | h2
    · exact dataAccesses_no_access_other s i33 (by simp) acc h1
    · exact dataAccesses_no_access_other s1 i36 (by simp) acc h2
  have hnil2 : ∀ b, dataBytes e b [(s3, i41)] = [] := fun b => by
    apply dataBytes_eq_nil_of_no_access; intro acc hacc
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hacc
    exact dataAccesses_no_access_other s3 i41 (by simp) acc hacc
  refine ⟨s4, pref, rfl, rfl, hfold, ?_, ?_, ?_, ?_, ?_, ?_,
    hlive4, hmem4', hrip4', hrax4, hrcx4, hrdx4, hr8_4', hrsi4, hrsp4, hcal4, hdf4'⟩
  · intro f tr hrun
    exact rstep hlive hf33 rfl (hs1 ▸ rstep hlive1 hf36 rfl (hs2 ▸ rstep hlive2 hf38 rfl (hs3 ▸ rstep hlive3 hf41 rfl (hs4 ▸ hrun))))
  · intro tr hcl
    simpa [pref, closes, isReturn, isCall, i33, i36, i38, i41] using hcl
  · rw [hobs, dataBytes_append, dataBytes_append, hnil1 false, hr38.1, hnil2 false, List.nil_append, List.append_nil]
  · rw [hobs, dataBytes_append, dataBytes_append, hnil1 true, hr38.2, hnil2 true, List.nil_append, List.append_nil]
  · intro x hx; rw [hobs] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h1 | h1) | h1
    · rcases h1 with rfl | rfl <;> rfl
    · rcases h1 with rfl; rfl
    · rcases h1 with rfl; rfl
  · intro x hx; rw [hobs] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h1 | h1) | h1
    · rcases h1 with rfl | rfl; exact hrsp; exact hrsp1
    · rcases h1 with rfl; exact hrsp2
    · rcases h1 with rfl; exact hrsp3

private theorem bitvec_rem_sub {rem : Nat} (hrem : rem + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
    omega)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
  omega

private theorem bitvec_r8_step {cfg idx : Nat} (hfit : Fits cfg configSize) (hidx : idx < 32) :
    addr cfg + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8) + 16#64 =
      addr cfg + BitVec.ofNat 64 (blobScheduleOffset + 16 * (idx + 1) + 8) := by
  apply BitVec.eq_of_toNat_eq
  unfold Fits at hfit; unfold blobScheduleOffset configSize at *
  have h1 : cfg < 2 ^ 64 := by omega
  have h2 : 408 + 16 * idx + 8 < 2 ^ 64 := by omega
  have h3 : 408 + 16 * (idx + 1) + 8 < 2 ^ 64 := by omega
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt h3]
  omega

private theorem bitvec_jmp_back (base : Val) :
    base + 55#64 + 2#64 + 0xffffffffffffffe8#64 = base + 33#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc]
  exact congrArg (base + ·) (by decide)

private theorem loop_step_b (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hfit_c : Fits a.config configSize)
    (rem idx curMax : Nat) (s4 : Cpu)
    (hrem_lt : rem + 1 ≤ blobScheduleMax)
    (hidx : idx + (rem + 1) ≤ blobScheduleMax)
    (hcur : curMax < 2 ^ 64)
    (hlive4 : s4.ms = none)
    (hmem4' : s4.mem = e.cpu.mem)
    (hrip4' : s4.rip = e.base + 45#64)
    (hrax4 : s4.regs.get .rax = BitVec.ofNat 64 curMax)
    (hrcx4 : s4.regs.get .rcx = BitVec.ofNat 64 (rem + 1))
    (hrdx4 : s4.regs.get .rdx = BitVec.ofNat 64 (blobEntryLimit m a.config idx))
    (hr8_4 : s4.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8) + 16#64)
    (hrsi4 : s4.regs.get .rsi = addr a.out)
    (hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcal4 : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g)
    (hdf4' : s4.flags.df = false) :
    let nxtMax := if curMax < blobEntryLimit m a.config idx then blobEntryLimit m a.config idx else curMax
    ∃ (s8 : Cpu) (pref : List (Val × Instr)),
      pref.length = 4 ∧
      pref.map Prod.snd = [i45, i48, i51, i55] ∧
      List.foldl (fun st i => X86.step i st) s4 [i45, i48, i51, i55] = s8 ∧
      (∀ f tr, Run e.fetch s8 tr f → Run e.fetch s4 (pref ++ tr) f) ∧
      (∀ tr, closes 0 tr = true → closes 0 (pref ++ tr) = true) ∧
      (∀ b, dataBytes e b (observe s4 [i45, i48, i51, i55]) = []) ∧
      (∀ x ∈ observe s4 [i45, i48, i51, i55], isCall x.snd = false) ∧
      (∀ x ∈ observe s4 [i45, i48, i51, i55], x.fst.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      nxtMax < 2 ^ 64 ∧
      s8.ms = none ∧
      s8.mem = e.cpu.mem ∧
      s8.rip = e.base + 33#64 ∧
      s8.regs.get .rax = BitVec.ofNat 64 nxtMax ∧
      s8.regs.get .rcx = BitVec.ofNat 64 rem ∧
      s8.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * (idx + 1) + 8) ∧
      s8.regs.get .rsi = addr a.out ∧
      s8.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g) ∧
      s8.flags.df = false := by
  intro nxtMax
  have hf45 : e.fetch s4 = some i45 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 45 i45
      (by rw [hmem4']; exact hload) hrip4' rfl (by decide)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i45 s4 := ⟨_, rfl⟩
  have h45 := step_i45 s4 hlive4; rw [← hs5] at h45
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hrcx5, hreg5⟩ := h45
  have hrip5' : s5.rip = e.base + 48#64 := by
    rw [hrip5, hrip4']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hf48 : e.fetch s5 = some i48 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 48 i48
      (by rw [hmem5, hmem4']; exact hload) hrip5' rfl (by decide)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step i48 s5 := ⟨_, rfl⟩
  have h48 := step_i48 s5 hlive5; rw [← hs6] at h48
  obtain ⟨hlive6, hmem6, hrip6, hdf6, hcf6, hzf6, hreg6⟩ := h48
  have hrip6' : s6.rip = e.base + 51#64 := by
    rw [hrip6, hrip5']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hf51 : e.fetch s6 = some i51 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s6 51 i51
      (by rw [hmem6, hmem5, hmem4']; exact hload) hrip6' rfl (by decide)
  have hcf6' : s6.flags.cf = decide ((s6.regs.get .rdx).toNat < (s6.regs.get .rax).toNat) := by
    rw [hreg6 .rdx, hreg6 .rax]; exact hcf6
  have hzf6' : s6.flags.zf = decide (s6.regs.get .rdx == s6.regs.get .rax) := by
    rw [hreg6 .rdx, hreg6 .rax]; exact hzf6
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step i51 s6 := ⟨_, rfl⟩
  have h51 := step_i51 s6 hlive6 hcf6' hzf6'; rw [← hs7] at h51
  obtain ⟨hlive7, hmem7, hrip7, hdf7, hrax7, hreg7⟩ := h51
  have hrip7' : s7.rip = e.base + 55#64 := by
    rw [hrip7, hrip6']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hf55 : e.fetch s7 = some i55 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s7 55 i55
      (by rw [hmem7, hmem6, hmem5, hmem4']; exact hload) hrip7' rfl (by decide)
  have hcan33 : canonical (s7.rip + 2#64 + 0xffffffffffffffe8#64) = true := by
    rw [hrip7', bitvec_jmp_back]; exact bytesLoaded_canonical_at hload 33 (by decide)
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = X86.step i55 s7 := ⟨_, rfl⟩
  have h55 := step_i55 s7 hlive7 hcan33; rw [← hs8] at h55
  obtain ⟨hlive8, hmem8, hrip8, hdf8, hreg8⟩ := h55
  have hrip8' : s8.rip = e.base + 33#64 := by
    rw [hrip8, hrip7', bitvec_jmp_back]
  have hmem8' : s8.mem = e.cpu.mem := by rw [hmem8, hmem7, hmem6, hmem5, hmem4']
  have hlim_lt : blobEntryLimit m a.config idx < 2 ^ 64 := ComputeMaxDataColumnSidecarSize.u64At_lt m _
  have hrax6 : s6.regs.get .rax = BitVec.ofNat 64 curMax := by
    rw [hreg6 .rax, hreg5 .rax (by decide), hrax4]
  have hrdx6 : s6.regs.get .rdx = BitVec.ofNat 64 (blobEntryLimit m a.config idx) := by
    rw [hreg6 .rdx, hreg5 .rdx (by decide), hrdx4]
  have hrax7' : s7.regs.get .rax = BitVec.ofNat 64 nxtMax := by
    rw [hrax7, hrax6, hrdx6]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur, Nat.mod_eq_of_lt hlim_lt]
    dsimp only [nxtMax]; split <;> rfl
  have hrax8 : s8.regs.get .rax = BitVec.ofNat 64 nxtMax := by rw [hreg8 .rax, hrax7']
  have hrcx8 : s8.regs.get .rcx = BitVec.ofNat 64 rem := by
    rw [hreg8 .rcx, hreg7 .rcx (by decide), hreg6 .rcx, hrcx5, hrcx4]
    exact bitvec_rem_sub (by unfold blobScheduleMax at hrem_lt; omega)
  have hr8_8 : s8.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * (idx + 1) + 8) := by
    rw [hreg8 .r8, hreg7 .r8 (by decide), hreg6 .r8, hreg5 .r8 (by decide), hr8_4]
    exact bitvec_r8_step hfit_c (by unfold blobScheduleMax at hidx; omega)
  have hrsi8 : s8.regs.get .rsi = addr a.out := by
    rw [hreg8 .rsi, hreg7 .rsi (by decide), hreg6 .rsi, hreg5 .rsi (by decide), hrsi4]
  have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg5 .rsp (by decide), hrsp4]
  have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg6 .rsp, hrsp5]
  have hrsp7 : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg7 .rsp (by decide), hrsp6]
  have hrsp8 : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg8 .rsp, hrsp7]
  have hcal8 : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hne_rax : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hne_rcx : g ≠ .rcx := fun h => by subst h; simp [sysvCalleeSaved] at hg
    rw [hreg8 g, hreg7 g hne_rax, hreg6 g, hreg5 g hne_rcx, hcal4 g hg]
  have hdf8' : s8.flags.df = false := by rw [hdf8, hdf7, hdf6, hdf5, hdf4']
  have hnxt_lt : nxtMax < 2 ^ 64 := by dsimp [nxtMax]; split; exact hlim_lt; exact hcur
  let pref : List (Val × Instr) := [(s4.rip, i45), (s5.rip, i48), (s6.rip, i51), (s7.rip, i55)]
  have hfold : List.foldl (fun st i => X86.step i st) s4 [i45, i48, i51, i55] = s8 := by
    simp [List.foldl, hs5, hs6, hs7, hs8]
  have hobs : observe s4 [i45, i48, i51, i55] = [(s4, i45), (s5, i48), (s6, i51), (s7, i55)] := by
    simp [observe_cons, observe_nil, ← hs5, ← hs6, ← hs7]
  refine ⟨s8, pref, rfl, rfl, hfold, ?_, ?_, ?_, ?_, ?_, hnxt_lt,
    hlive8, hmem8', hrip8', hrax8, hrcx8, hr8_8, hrsi8, hrsp8, hcal8, hdf8'⟩
  · intro f tr hrun
    exact rstep hlive4 hf45 rfl (hs5 ▸ rstep hlive5 hf48 rfl (hs6 ▸ rstep hlive6 hf51 rfl (hs7 ▸ rstep hlive7 hf55 rfl (hs8 ▸ hrun))))
  · intro tr hcl
    simpa [pref, closes, isReturn, isCall, i45, i48, i51, i55] using hcl
  · intro b; rw [hobs]; apply dataBytes_eq_nil_of_no_access; intro acc hacc
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hacc
    rcases List.mem_append.mp hacc with h1 | hrest
    · exact dataAccesses_no_access_other s4 i45 (by simp) acc h1
    · rcases List.mem_append.mp hrest with h2 | hrest
      · exact dataAccesses_no_access_other s5 i48 (by simp) acc h2
      · rcases List.mem_append.mp hrest with h3 | h4
        · exact dataAccesses_no_access_other s6 i51 (by simp) acc h3
        · exact dataAccesses_no_access_other s7 i55 (by simp) acc h4
  · intro x hx; rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  · intro x hx; rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl; exact hrsp4; exact hrsp5; exact hrsp6; exact hrsp7

private theorem loop_step (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hfit_c : Fits a.config configSize)
    (hm_eq : ∀ p, e.cpu.mem.read p = m p)
    (rem idx curMax : Nat) (s : Cpu)
    (hrem_lt : rem + 1 ≤ blobScheduleMax)
    (hidx : idx + (rem + 1) ≤ blobScheduleMax)
    (hcur : curMax < 2 ^ 64)
    (hlive : s.ms = none)
    (hmem : s.mem = e.cpu.mem)
    (hrip : s.rip = e.base + 33#64)
    (hrax : s.regs.get .rax = BitVec.ofNat 64 curMax)
    (hrcx : s.regs.get .rcx = BitVec.ofNat 64 (rem + 1))
    (hr8 : s.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8))
    (hrsi : s.regs.get .rsi = addr a.out)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcal : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hdf : s.flags.df = false) :
    let nxtMax := if curMax < blobEntryLimit m a.config idx then blobEntryLimit m a.config idx else curMax
    ∃ (s8 : Cpu) (pref : List (Val × Instr)),
      pref.length = 8 ∧
      pref.map Prod.snd = [i33, i36, i38, i41, i45, i48, i51, i55] ∧
      List.foldl (fun st i => X86.step i st) s [i33, i36, i38, i41, i45, i48, i51, i55] = s8 ∧
      (∀ f tr, Run e.fetch s8 tr f → Run e.fetch s (pref ++ tr) f) ∧
      (∀ tr, closes 0 tr = true → closes 0 (pref ++ tr) = true) ∧
      dataBytes e false (observe s [i33, i36, i38, i41, i45, i48, i51, i55]) =
        ((List.range 8).map fun k =>
          addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8) + BitVec.ofNat 64 k).filter (filtAddr e) ∧
      dataBytes e true (observe s [i33, i36, i38, i41, i45, i48, i51, i55]) = [] ∧
      (∀ x ∈ observe s [i33, i36, i38, i41, i45, i48, i51, i55], isCall x.snd = false) ∧
      (∀ x ∈ observe s [i33, i36, i38, i41, i45, i48, i51, i55], x.fst.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      nxtMax < 2 ^ 64 ∧
      s8.ms = none ∧
      s8.mem = e.cpu.mem ∧
      s8.rip = e.base + 33#64 ∧
      s8.regs.get .rax = BitVec.ofNat 64 nxtMax ∧
      s8.regs.get .rcx = BitVec.ofNat 64 rem ∧
      s8.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * (idx + 1) + 8) ∧
      s8.regs.get .rsi = addr a.out ∧
      s8.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g) ∧
      s8.flags.df = false := by
  intro nxtMax
  obtain ⟨s4, p1, hp1_len, hp1_map, hfold1, hrun1, hcl1, hr1, hw1, hca1, hsp1,
      hlive4, hmem4', hrip4', hrax4, hrcx4, hrdx4, hr8_4, hrsi4, hrsp4, hcal4, hdf4'⟩ :=
    loop_step_a e m a hload hfetch hfit_c hm_eq rem idx curMax s hrem_lt hidx hlive hmem hrip hrax hrcx hr8 hrsi hrsp hcal hdf
  obtain ⟨s8, p2, hp2_len, hp2_map, hfold2, hrun2, hcl2, hnil2, hca2, hsp2, hnxt_lt,
      hlive8, hmem8', hrip8', hrax8, hrcx8, hr8_8, hrsi8, hrsp8, hcal8, hdf8'⟩ :=
    loop_step_b e m a hload hfetch hfit_c rem idx curMax s4 hrem_lt hidx hcur hlive4 hmem4' hrip4' hrax4 hrcx4 hrdx4 hr8_4 hrsi4 hrsp4 hcal4 hdf4'
  refine ⟨s8, p1 ++ p2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnxt_lt,
    hlive8, hmem8', hrip8', hrax8, hrcx8, hr8_8, hrsi8, hrsp8, hcal8, hdf8'⟩
  · rw [List.length_append, hp1_len, hp2_len]
  · rw [List.map_append, hp1_map, hp2_map]; rfl
  · change List.foldl (fun st i => X86.step i st) s ([i33, i36, i38, i41] ++ [i45, i48, i51, i55]) = s8
    rw [List.foldl_append, hfold1, hfold2]
  · intro f tr hrun; rw [List.append_assoc]; exact hrun1 f (p2 ++ tr) (hrun2 f tr hrun)
  · intro tr hcl; rw [List.append_assoc]; exact hcl1 (p2 ++ tr) (hcl2 tr hcl)
  · rw [show [i33, i36, i38, i41, i45, i48, i51, i55] = [i33, i36, i38, i41] ++ [i45, i48, i51, i55] from rfl,
      observe_append, hfold1, dataBytes_append, hr1, hnil2 false, List.append_nil]
  · rw [show [i33, i36, i38, i41, i45, i48, i51, i55] = [i33, i36, i38, i41] ++ [i45, i48, i51, i55] from rfl,
      observe_append, hfold1, dataBytes_append, hw1, hnil2 true, List.nil_append]
  · intro x hx
    rw [show [i33, i36, i38, i41, i45, i48, i51, i55] = [i33, i36, i38, i41] ++ [i45, i48, i51, i55] from rfl,
      observe_append, hfold1, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact hca1 x h1
    · exact hca2 x h2
  · intro x hx
    rw [show [i33, i36, i38, i41, i45, i48, i51, i55] = [i33, i36, i38, i41] ++ [i45, i48, i51, i55] from rfl,
      observe_append, hfold1, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact hsp1 x h1
    · exact hsp2 x h2

set_option maxRecDepth 524288 in
private theorem loop_eval (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (htext : e.textSize = bytes0.size)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hfit_c : Fits a.config configSize)
    (hfit_o : Fits a.out 8)
    (hdataApart : ∀ p, spec.writable m a p → ¬code e p)
    (hstackApart : ∀ p, stack e p → ¬code e p ∧ ¬spec.readable m a p ∧ ¬spec.writable m a p)
    (hbound : e.bound = 8)
    (hbound_lt : e.bound < 2 ^ 64)
    (hm_eq : ∀ p, e.cpu.mem.read p = m p)
    (hret_can : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true) :
    ∀ (rem idx curMax : Nat) (s : Cpu),
      idx + rem = blobScheduleCount m a.config →
      blobScheduleCount m a.config ≤ blobScheduleMax →
      curMax < 2 ^ 64 →
      s.ms = none →
      s.mem = e.cpu.mem →
      s.rip = e.base + 33#64 →
      s.regs.get .rax = BitVec.ofNat 64 curMax →
      s.regs.get .rcx = BitVec.ofNat 64 rem →
      s.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * idx + 8) →
      s.regs.get .rsi = addr a.out →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
      s.flags.df = false →
      ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧
        (let obs := observe s (tr.map Prod.snd)
         (if sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes < 2 ^ 64 then
            (f.regs.get .rax).toNat = Status.OK ∧
            HoldsU64 f.mem.read a.out (sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes) ∧
            f.mem.read = (e.cpu.mem.writeSize .q (addr a.out)
              (BitVec.ofNat 64 (sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes))).read
          else
            (f.regs.get .rax).toNat = Status.INVALID_OVERFLOW ∧
            f.mem.read = m) ∧
         dataBytes e false obs = (loopReadAddrs a.config idx rem).filter (filtAddr e) ∧
         dataBytes e true obs =
           (if sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes < 2 ^ 64 then
             ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter (filtAddr e)
            else []) ∧
         (∀ x ∈ obs, isCall x.2 = false) ∧
         (∀ x ∈ obs, x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
         f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
         f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
         (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
         f.flags.df = false ∧
         tr.length = 8 * rem + 2 + (if scanMaxBlobs m a.config idx rem curMax * 2096 < 2 ^ 64 then
           (if sidecarFixedBytes + scanMaxBlobs m a.config idx rem curMax * sidecarBlobBytes < 2 ^ 64 then 8 else 7)
           else 5)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx curMax s _ _ hcur hlive hmem hrip hrax hrcx _ hrsi hrsp hcal hdf
    have hf33 : e.fetch s = some i33 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s 33 i33 (by rw [hmem]; exact hload) hrip rfl (by decide)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i33 s := ⟨_, rfl⟩
    have h33 := step_i33 s hlive; rw [← hs1] at h33
    obtain ⟨hlive1, hmem1, hrip1, hdf1, hzf1, hreg1⟩ := h33
    have hrip1' : s1.rip = e.base + 36#64 := by
      rw [hrip1, hrip]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hzf1_t : s1.flags.zf = true := by rw [hzf1, hrcx]; decide
    have hf36 : e.fetch s1 = some i36 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 36 i36
        (by rw [hmem1, hmem]; exact hload) hrip1' rfl (by decide)
    have hcan57 : canonical (s1.rip + 2#64 + 19#64) = true := by
      have heq57 : s1.rip + 2#64 + 19#64 = e.base + BitVec.ofNat 64 57 := by
        rw [hrip1']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      rw [heq57]; exact bytesLoaded_canonical_at hload 57 (by decide)
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i36 s1 := ⟨_, rfl⟩
    have h36 := step_i36_taken s1 hlive1 hzf1_t hcan57; rw [← hs2] at h36
    obtain ⟨hlive2, hmem2, hrip2, hdf2, hreg2⟩ := h36
    have hrip2' : s2.rip = e.base + 57#64 := by
      rw [hrip2, hrip1']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hmem2' : s2.mem = e.cpu.mem := by rw [hmem2, hmem1, hmem]
    have hrax2 : s2.regs.get .rax = BitVec.ofNat 64 curMax := by rw [hreg2 .rax, hreg1 .rax, hrax]
    have hrsi2 : s2.regs.get .rsi = addr a.out := by rw [hreg2 .rsi, hreg1 .rsi, hrsi]
    have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg2 .rsp, hreg1 .rsp, hrsp]
    have hcal2 : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hreg2 g, hreg1 g, hcal g hg]
    have hdf2' : s2.flags.df = false := by rw [hdf2, hdf1, hdf]
    obtain ⟨f, tr, hrun, hcl, hres, hdr, hdw, hca, hsp, hrip_f, hrsp_f, hcal_f, hdf_f, hlen⟩ :=
      epilogue_eval e m a htext hload hfetch hfit_o hdataApart hstackApart hbound hbound_lt hm_eq hret_can
        curMax hcur s2 hlive2 hmem2' hrip2' hrax2 hrsi2 hrsp2 hcal2 hdf2'
    let tr0 := [(s.rip, i33), (s1.rip, i36)] ++ tr
    have hrun0 : Run e.fetch s tr0 f :=
      rstep hlive hf33 rfl (hs1 ▸ rstep hlive1 hf36 rfl (hs2 ▸ hrun))
    have hcl0 : closes 0 tr0 = true := by
      simpa [tr0, closes, isReturn, isCall, i33, i36] using hcl
    have hfold : List.foldl (fun st i => X86.step i st) s [i33, i36] = s2 := by
      simp [List.foldl, hs1, hs2]
    refine ⟨f, tr0, hrun0, hcl0, ?_, ?_, ?_, ?_, ?_, hrip_f, hrsp_f, hcal_f, hdf_f, ?_⟩
    · dsimp only [scanMaxBlobs]; exact hres
    · simp only [tr0, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, dataBytes_append]
      rw [hdr, List.append_nil]
      simp only [loopReadAddrs, List.filter_nil]
      apply dataBytes_eq_nil_of_no_access
      intro acc hacc
      simp only [observe_cons, observe_nil, accessList,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, ← hs1] at hacc
      rcases List.mem_append.mp hacc with h1 | h2
      · exact dataAccesses_no_access_other s i33 (by simp) acc h1
      · exact dataAccesses_no_access_other s1 i36 (by simp) acc h2
    · simp only [tr0, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, dataBytes_append]
      rw [hdw, scanMaxBlobs]
      have hnil_pre : dataBytes e true (observe s [i33, i36]) = [] := by
        rw [show observe s [i33, i36] = [(s, i33), (s1, i36)] from by simp [observe_cons, observe_nil, ← hs1]]
        apply dataBytes_eq_nil_of_no_access
        intro acc hacc
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hacc
        rcases List.mem_append.mp hacc with h1 | h2
        · exact dataAccesses_no_access_other s i33 (by simp) acc h1
        · exact dataAccesses_no_access_other s1 i36 (by simp) acc h2
      rw [hnil_pre, List.nil_append]
    · intro x hx
      simp only [tr0, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, List.mem_append] at hx
      rcases hx with hpref | hsuf
      · simp only [observe_cons, observe_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hpref
        rcases hpref with rfl | rfl <;> rfl
      · exact hca x hsuf
    · intro x hx
      simp only [tr0, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, List.mem_append] at hx
      rcases hx with hpref | hsuf
      · simp only [observe_cons, observe_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hpref
        rcases hpref with rfl | rfl
        · exact hrsp
        · rw [← hs1, hreg1 .rsp, hrsp]
      · exact hsp x hsuf
    · dsimp only [tr0]; rw [List.length_append, List.length_cons, List.length_cons, List.length_nil, hlen]; dsimp only [scanMaxBlobs]; rw [Nat.mul_zero, Nat.zero_add]; rfl
  | succ rem ih =>
    intro idx curMax s hidx hcnt hcur hlive hmem hrip hrax hrcx hr8 hrsi hrsp hcal hdf
    let nxtMax := if curMax < blobEntryLimit m a.config idx then blobEntryLimit m a.config idx else curMax
    obtain ⟨s8, pref, hpref_len, hpref_map, hfold, hrun_ext, hcl_ext, hr_pref, hw_pref, hca_pref, hsp_pref,
        hnxt_lt, hlive8, hmem8', hrip8', hrax8_val, hrcx8_val, hr8_8_val, hrsi8, hrsp8, hcal8, hdf8'⟩ :=
      loop_step e m a hload hfetch hfit_c hm_eq rem idx curMax s (by omega) (by omega)
        hcur hlive hmem hrip hrax hrcx hr8 hrsi hrsp hcal hdf
    obtain ⟨f, tr, hrun, hcl, hres, hdr, hdw, hca, hsp, hrip_f, hrsp_f, hcal_f, hdf_f, hlen⟩ :=
      ih (idx + 1) nxtMax s8 (by omega) hcnt hnxt_lt hlive8 hmem8' hrip8'
        hrax8_val hrcx8_val hr8_8_val hrsi8 hrsp8 hcal8 hdf8'
    let tr0 := pref ++ tr
    refine ⟨f, tr0, hrun_ext f tr hrun, hcl_ext tr hcl, ?_, ?_, ?_, ?_, ?_, hrip_f, hrsp_f, hcal_f, hdf_f, ?_⟩
    · dsimp only [scanMaxBlobs, nxtMax]; exact hres
    · simp only [tr0, List.map_append, hpref_map, observe_append, hfold]
      rw [dataBytes_append, hr_pref, hdr]
      simp only [loopReadAddrs, List.filter_append]
    · simp only [tr0, List.map_append, hpref_map, observe_append, hfold]
      rw [dataBytes_append, hw_pref, hdw, List.nil_append]
      rfl
    · intro x hx
      simp only [tr0, List.map_append, hpref_map, observe_append, hfold, List.mem_append] at hx
      rcases hx with hpref | hsuf
      · exact hca_pref x hpref
      · exact hca x hsuf
    · intro x hx
      simp only [tr0, List.map_append, hpref_map, observe_append, hfold, List.mem_append] at hx
      rcases hx with hpref | hsuf
      · exact hsp_pref x hpref
      · exact hsp x hsuf
    · dsimp only [tr0]
      rw [List.length_append, hpref_len, hlen]
      have htail : (if scanMaxBlobs m a.config (idx + 1) rem nxtMax * 2096 < 2 ^ 64 then
            if sidecarFixedBytes + scanMaxBlobs m a.config (idx + 1) rem nxtMax * sidecarBlobBytes < 2 ^ 64 then 8 else 7
          else 5) =
          (if scanMaxBlobs m a.config idx (rem + 1) curMax * 2096 < 2 ^ 64 then
            if sidecarFixedBytes + scanMaxBlobs m a.config idx (rem + 1) curMax * sidecarBlobBytes < 2 ^ 64 then 8 else 7
          else 5) := by
        dsimp only [scanMaxBlobs, nxtMax]; rfl
      rw [htail]; omega
set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 800000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (let obs := observe e.cpu (trace.map Prod.snd)
       dataBytes e false obs =
         (((List.range 8).map fun k => addr a.config + 208#64 + BitVec.ofNat 64 k) ++
          ((List.range 8).map fun k => addr a.config + 400#64 + BitVec.ofNat 64 k) ++
          loopReadAddrs a.config 0 (blobScheduleCount m a.config)).filter (filtAddr e) ∧
       dataBytes e true obs =
         (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then
           ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter (filtAddr e)
          else []) ∧
       calls e obs = [] ∧
       trace.length = 8 + 8 * blobScheduleCount m a.config +
         (if maxBlobs m a.config * 2096 < 2 ^ 64 then
           (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then 8 else 7)
          else 5)) := by
  obtain ⟨htext, hfetch, hload_fn, heoff, _⟩ := hfix
  obtain ⟨hca, hoa, hfit_c, hfit_o, hapart, hcnt_max⟩ := hent
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hlive : e.cpu.ms = none := hadm.live
  have hrip : e.cpu.rip = e.base + 0#64 := by
    rw [hadm.pc, heoff]
  have hm_eq : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hrdi : e.cpu.regs.get .rdi = addr a.config := by
    have h := hadm.argValues 0 (by simp [argsList, Lantern.Reference.ComputeMaxDataColumnSidecarSize.argsList])
    simpa [argsList, Lantern.Reference.ComputeMaxDataColumnSidecarSize.argsList, sysvArgRegs] using h
  have hrsi : e.cpu.regs.get .rsi = addr a.out := by
    have h := hadm.argValues 1 (by simp [argsList, Lantern.Reference.ComputeMaxDataColumnSidecarSize.argsList])
    simpa [argsList, Lantern.Reference.ComputeMaxDataColumnSidecarSize.argsList, sysvArgRegs] using h
  have hdf : e.cpu.flags.df = false := hadm.direction
  have hbound_val : e.bound = 8 := by rw [hbound]; rfl
  have hbound_lt : e.bound < 2 ^ 64 := by rw [hbound_val]; decide
  have hret_can : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true := hadm.returnCanonical
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload hrip rfl (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have h0 := step_i0 e.cpu hlive; rw [← hs1] at h0
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrax1, hreg1⟩ := h0
  have hrip1' : s1.rip = e.base + 7#64 := by
    rw [hrip1, hrip]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hf7 : e.fetch s1 = some i7 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 7 i7
      (by rw [hmem1]; exact hload) hrip1' rfl (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i7 s1 := ⟨_, rfl⟩
  have h7 := step_i7 s1 hlive1; rw [← hs2] at h7
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hrcx2, hreg2⟩ := h7
  have hrip2' : s2.rip = e.base + 14#64 := by
    rw [hrip2, hrip1']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hf14 : e.fetch s2 = some i14 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 14 i14
      (by rw [hmem2, hmem1]; exact hload) hrip2' rfl (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i14 s2 := ⟨_, rfl⟩
  have h14 := step_i14 s2 hlive2; rw [← hs3] at h14
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hrdx3, hreg3⟩ := h14
  have hrip3' : s3.rip = e.base + 19#64 := by
    rw [hrip3, hrip2']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hf19 : e.fetch s3 = some i19 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 19 i19
      (by rw [hmem3, hmem2, hmem1]; exact hload) hrip3' rfl (by decide)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i19 s3 := ⟨_, rfl⟩
  have h19 := step_i19 s3 hlive3; rw [← hs4] at h19
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hcf4, hzf4, hreg4⟩ := h19
  have hrip4' : s4.rip = e.base + 22#64 := by
    rw [hrip4, hrip3']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hfit_208 : Fits (a.config + 208) 8 := by
    unfold Fits at hfit_c ⊢; unfold maxBlobsPerBlockElectraOffset configSize at *; omega
  have hfit_400 : Fits (a.config + 400) 8 := by
    unfold Fits at hfit_c ⊢; unfold blobScheduleCountOffset configSize at *; omega
  have hrcx2_val : s2.regs.get .rcx = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hrcx2, hmem1, hreg1 .rdi (by decide), hrdi]
    have ha : addr a.config + 400#64 = addr (a.config + 400) := by
      apply BitVec.eq_of_toNat_eq; unfold Fits at hfit_c; unfold configSize at hfit_c
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 400 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.config + 400 < 2 ^ 64)]
    rw [ha]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.config + 400) hm_eq hfit_400
  have hrcx4_val : s4.regs.get .rcx = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hreg4 .rcx, hreg3 .rcx (by decide), hrcx2_val]
  have hrdx4_val : s4.regs.get .rdx = 32#64 := by rw [hreg4 .rdx, hrdx3]
  have hle_cnt : (s4.regs.get .rcx).toNat ≤ (s4.regs.get .rdx).toNat := by
    rw [hrcx4_val, hrdx4_val]
    have hlt : blobScheduleCount m a.config < 2 ^ 64 := ComputeMaxDataColumnSidecarSize.u64At_lt m _
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact hcnt_max
  have hf22 : e.fetch s4 = some i22 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 22 i22
      (by rw [hmem4, hmem3, hmem2, hmem1]; exact hload) hrip4' rfl (by decide)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i22 s4 := ⟨_, rfl⟩
  have hcf4' : s4.flags.cf = decide ((s4.regs.get .rcx).toNat < (s4.regs.get .rdx).toNat) := by rw [hreg4 .rcx, hreg4 .rdx]; exact hcf4
  have hzf4' : s4.flags.zf = decide (s4.regs.get .rcx == s4.regs.get .rdx) := by rw [hreg4 .rcx, hreg4 .rdx]; exact hzf4
  have h22 := step_i22 s4 hlive4 hle_cnt hcf4' hzf4'; rw [← hs5] at h22
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hreg5⟩ := h22
  have hrip5' : s5.rip = e.base + 26#64 := by
    rw [hrip5, hrip4']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hf26 : e.fetch s5 = some i26 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 26 i26
      (by rw [hmem5, hmem4, hmem3, hmem2, hmem1]; exact hload) hrip5' rfl (by decide)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step i26 s5 := ⟨_, rfl⟩
  have h26 := step_i26 s5 hlive5; rw [← hs6] at h26
  obtain ⟨hlive6, hmem6, hrip6, hdf6, hr8_6, hreg6⟩ := h26
  have hrip6' : s6.rip = e.base + 33#64 := by
    rw [hrip6, hrip5']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hmem6' : s6.mem = e.cpu.mem := by rw [hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hrax6 : s6.regs.get .rax = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
    rw [hreg6 .rax (by decide), hreg5 .rax, hreg4 .rax, hreg3 .rax (by decide), hreg2 .rax (by decide), hrax1, hrdi]
    have ha : addr a.config + 208#64 = addr (a.config + 208) := by
      apply BitVec.eq_of_toNat_eq; unfold Fits at hfit_c; unfold configSize at hfit_c
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 208 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.config + 208 < 2 ^ 64)]
    rw [ha]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.config + 208) hm_eq hfit_208
  have hrcx6 : s6.regs.get .rcx = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hreg6 .rcx (by decide), hreg5 .rcx, hrcx4_val]
  have hr8_6' : s6.regs.get .r8 = addr a.config + BitVec.ofNat 64 (blobScheduleOffset + 16 * 0 + 8) := by
    rw [hr8_6, hreg5 .rdi, hreg4 .rdi, hreg3 .rdi (by decide), hreg2 .rdi (by decide),
        hreg1 .rdi (by decide), hrdi]
    rfl
  have hrsi6 : s6.regs.get .rsi = addr a.out := by
    rw [hreg6 .rsi (by decide), hreg5 .rsi, hreg4 .rsi, hreg3 .rsi (by decide),
        hreg2 .rsi (by decide), hreg1 .rsi (by decide), hrsi]
  have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg1 .rsp (by decide)]
  have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg2 .rsp (by decide), hrsp1]
  have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg3 .rsp (by decide), hrsp2]
  have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg4 .rsp, hrsp3]
  have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg5 .rsp, hrsp4]
  have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg6 .rsp (by decide), hrsp5]
  have hcal6 : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    have h1 : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : g ≠ .rcx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h3 : g ≠ .rdx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h4 : g ≠ .r8 := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hreg6 g h4, hreg5 g, hreg4 g, hreg3 g h3, hreg2 g h2, hreg1 g h1]
  have hdf6' : s6.flags.df = false := by rw [hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hdf]
  obtain ⟨f, tr, hrun, hcl, hres, hdr, hdw, hca, hsp, hrip_f, hrsp_f, hcal_f, hdf_f, hlen⟩ :=
    loop_eval e m a htext hload hfetch hfit_c hfit_o hadm.dataApart hadm.stackApart
      hbound_val hbound_lt hm_eq hret_can
      (blobScheduleCount m a.config) 0 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) s6
      (Nat.zero_add _) hcnt_max (ComputeMaxDataColumnSidecarSize.u64At_lt m _) hlive6 hmem6' hrip6' hrax6 hrcx6 hr8_6' hrsi6 hrsp6 hcal6 hdf6'
  let pref : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i7), (s2.rip, i14), (s3.rip, i19), (s4.rip, i22), (s5.rip, i26)]
  let tr0 := pref ++ tr
  have hrun0 : Run e.fetch e.cpu tr0 f :=
    rstep hlive hf0 rfl (hs1 ▸
    rstep hlive1 hf7 rfl (hs2 ▸
    rstep hlive2 hf14 rfl (hs3 ▸
    rstep hlive3 hf19 rfl (hs4 ▸
    rstep hlive4 hf22 rfl (hs5 ▸
    rstep hlive5 hf26 rfl (hs6 ▸ hrun))))))
  have hcl0 : closes 0 tr0 = true := by
    simpa [tr0, pref, closes, isReturn, isCall, i0, i7, i14, i19, i22, i26] using hcl
  have hfold : List.foldl (fun st i => X86.step i st) e.cpu [i0, i7, i14, i19, i22, i26] = s6 := by
    simp [List.foldl, hs1, hs2, hs3, hs4, hs5, hs6]
  have hobs_pref : observe e.cpu [i0, i7, i14, i19, i22, i26] =
      [(e.cpu, i0)] ++ [(s1, i7)] ++ [(s2, i14), (s3, i19), (s4, i22), (s5, i26)] := by
    simp [observe_cons, observe_nil, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5]
  have hr0 := dataBytes_read_mem e e.cpu i0 (e.cpu.regs.get .rdi + 208#64) (Or.inl ⟨rfl, rfl⟩)
  rw [hrdi] at hr0
  have hr7 := dataBytes_read_mem e s1 i7 (s1.regs.get .rdi + 400#64) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  rw [hreg1 .rdi (by decide), hrdi] at hr7
  have hnil_mid : ∀ b, dataBytes e b [(s2, i14), (s3, i19), (s4, i22), (s5, i26)] = [] := fun b => by
    apply dataBytes_eq_nil_of_no_access
    intro acc hacc
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hacc
    rcases List.mem_append.mp hacc with h1 | hrest
    · exact dataAccesses_no_access_other s2 i14 (by simp) acc h1
    · rcases List.mem_append.mp hrest with h2 | hrest
      · exact dataAccesses_no_access_other s3 i19 (by simp) acc h2
      · rcases List.mem_append.mp hrest with h3 | h4
        · exact dataAccesses_no_access_other s4 i22 (by simp) acc h3
        · exact dataAccesses_no_access_other s5 i26 (by simp) acc h4
  have hdr0 : dataBytes e false (observe e.cpu (tr0.map Prod.snd)) =
      (((List.range 8).map fun k => addr a.config + 208#64 + BitVec.ofNat 64 k) ++
       ((List.range 8).map fun k => addr a.config + 400#64 + BitVec.ofNat 64 k) ++
       loopReadAddrs a.config 0 (blobScheduleCount m a.config)).filter (filtAddr e) := by
    simp only [tr0, pref, List.map_append, List.map_cons, List.map_nil, observe_append, hfold]
    rw [dataBytes_append, hobs_pref, dataBytes_append, dataBytes_append]
    rw [hr0.1, hr7.1, hnil_mid false, List.append_nil, hdr]
    simp only [List.filter_append, List.append_assoc]
  have hdw0 : dataBytes e true (observe e.cpu (tr0.map Prod.snd)) =
      (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then
        ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter (filtAddr e)
       else []) := by
    simp only [tr0, pref, List.map_append, List.map_cons, List.map_nil, observe_append, hfold]
    rw [dataBytes_append, hobs_pref, dataBytes_append, dataBytes_append]
    rw [hr0.2, hr7.2, hnil_mid true, List.nil_append, List.nil_append, List.nil_append, hdw]
    rfl
  have hca0 : calls e (observe e.cpu (tr0.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [tr0, pref, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, List.mem_append] at hx
    rcases hx with hpref | hsuf
    · rw [hobs_pref] at hpref
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpref
      rcases hpref with (rfl | rfl) | h1
      · rfl
      · rfl
      · rcases h1 with rfl | rfl | rfl | rfl <;> rfl
    · exact hca x hsuf
  have hstk0 : stackUse e (observe e.cpu (tr0.map Prod.snd)) = 8 := by
    apply stackUse_eq_of_const e _ 8
    · intro x hx
      have hxrsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        simp only [tr0, pref, List.map_append, List.map_cons, List.map_nil, observe_append, hfold, List.mem_append] at hx
        rcases hx with hpref | hsuf
        · rw [hobs_pref] at hpref
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpref
          rcases hpref with (rfl | rfl) | h1
          · rfl
          · exact hrsp1
          · rcases h1 with rfl | rfl | rfl | rfl
            · exact hrsp2
            · exact hrsp3
            · exact hrsp4
            · exact hrsp5
        · exact hsp x hsuf
      have hsub : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
      rw [hxrsp, hsub]; decide
    · simp [tr0, pref, observe_cons]
  have hlen0 : tr0.length = 8 + 8 * blobScheduleCount m a.config +
      (if maxBlobs m a.config * 2096 < 2 ^ 64 then
        (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then 8 else 7)
       else 5) := by
    simp only [tr0, pref, List.length_append, List.length_cons, List.length_nil] at *
    change 6 + tr.length = _
    rw [hlen]; change 6 + (8 * blobScheduleCount m a.config + 2 + _) = _
    unfold maxBlobs; omega
  refine ⟨f, tr0, hrun0, hcl0, ?_, ⟨hrip_f, hrsp_f, hcal_f, hdf_f⟩, hdr0, hdw0, hca0, hlen0⟩
  dsimp only [project]
  change (if sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 then
      (f.regs.get .rax).toNat = Status.OK ∧
      HoldsU64 f.mem.read a.out (sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes) ∧
      f.mem.read = (e.cpu.mem.writeSize .q (addr a.out)
        (BitVec.ofNat 64 (sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes))).read
    else
      (f.regs.get .rax).toNat = Status.INVALID_OVERFLOW ∧
      f.mem.read = m) at hres
  refine
    { result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := ?_
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hca0] at hc; simp at hc
      stack := by rw [hstk0, ← hbound, hbound_val]; exact Nat.le_refl _
      steps := by
        rw [hlen0]
        have h1 : blobScheduleCount m a.config ≤ 32 := hcnt_max
        unfold stepBound
        by_cases hb1 : maxBlobs m a.config * 2096 < 2 ^ 64 <;>
          by_cases hb2 : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64 <;>
          simp [hb1, hb2] <;> omega
      effects := rfl }
  · change result m a (f.regs.get .rax).toNat f.mem.read
    by_cases hsum : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64
    · rw [result_no_overflow hsum]
      simp only [hsum, ↓reduceIte] at hres
      exact ⟨hres.1, hres.2.1⟩
    · rw [result_overflow (by omega)]
      simp only [hsum, ↓reduceIte] at hres
      exact ⟨hres.1, fun p => congrFun hres.2 p⟩
  · intro p hp
    change writable m a p ∨ _
    rw [hdw0] at hp
    split at hp
    · simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
      exact Or.inl (within_of_out_offset hfit_o k hk)
    · simp at hp
  · intro p hp
    rw [hdr0] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨(⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | hloop, _⟩
    · exact Or.inl (within_of_ea_offset hfit_c (by unfold configSize; omega) k hk)
    · exact Or.inl (within_of_ea_offset hfit_c (by unfold configSize; omega) k hk)
    · refine Or.inl ?_
      change Within a.config configSize p
      exact loopReadAddrs_within hfit_c (by omega) hloop
  · intro p hnw _ _
    change ¬writable m a p at hnw
    change f.mem.read p = m p
    by_cases hsum : sidecarFixedBytes + maxBlobs m a.config * sidecarBlobBytes < 2 ^ 64
    · simp only [hsum, ↓reduceIte] at hres
      rw [hres.2.2]
      have hne : ∀ k, k < 8 → p ≠ addr a.out + BitVec.ofNat 64 k := by
        intro k hk heq
        apply hnw; rw [heq]; exact within_of_out_offset hfit_o k hk
      rw [Mem.writeSize, Size.bytes, writeN_read_outside _ _ _ _ _ hne, hm_eq]
    · simp only [hsum, ↓reduceIte] at hres
      exact congrFun hres.2 p
  · intro _ p hst
    exact False.elim hst

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem same_stack_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    ∀ p, stack e₁ p ↔ stack e₂ p := by
  intro p
  unfold stack stackLow
  rw [hpub.2.2.2.2.2.1, hpub.2.2.2.1]

private theorem same_code_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    ∀ p, code e₁ p ↔ code e₂ p := by
  intro p
  unfold code
  rw [hpub.1, hpub.2.1]

private theorem same_filtAddr {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) (p : Lantern.Reference.Address) :
    filtAddr e₁ p = filtAddr e₂ p := by
  unfold filtAddr
  simp [same_stack_eq hpub p, same_code_eq hpub p]

private theorem readLE_eq_of_eq {m₁ m₂ : Lantern.Reference.Memory} (a : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (a + j)) = m₂ (addr (a + j))) → readLE m₁ a w = readLE m₂ a w
  | 0, _ => rfl
  | w + 1, h => by
    simp only [readLE, byteAt]
    have h0 : m₁ (addr a) = m₂ (addr a) := by simpa using h 0 (by omega)
    have hrec : readLE m₁ (a + 1) w = readLE m₂ (a + 1) w := by
      apply readLE_eq_of_eq (a + 1) w
      intro j hj
      have := h (j + 1) (by omega)
      rwa [Nat.add_right_comm a 1 j, Nat.add_assoc a j 1]
    rw [h0, hrec]

private theorem u64At_eq_of_within {m₁ m₂ : Lantern.Reference.Memory} {base n a : Nat}
    (hfit : Fits base n) (ha : base ≤ a ∧ a + 8 ≤ base + n)
    (heq : ∀ p, Within base n p → m₁ p = m₂ p) :
    u64At m₁ a = u64At m₂ a := by
  apply readLE_eq_of_eq a 8
  intro j hj
  apply heq (addr (a + j))
  unfold Within
  unfold Fits at hfit
  change base ≤ (BitVec.ofNat 64 (a + j)).toNat ∧ (BitVec.ofNat 64 (a + j)).toNat < base + n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hnonsec ⟨tr₁, hrun₁, hcl₁, hproj₁⟩ ⟨tr₂, hrun₂, hcl₂, hproj₂⟩
  obtain ⟨f₁', tr₁', hrun₁', hcl₁', _, _, hdr₁, hdw₁, hca₁, hlen₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', tr₂', hrun₂', hcl₂', _, _, hdr₂, hdw₂, hca₂, hlen₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
  rw [hproj₁, hproj₂]
  have hm_eq : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp (fun hc => hc)
  have hfit_c := hent1.2.2.1
  have hcnt_eq : blobScheduleCount m₁ a.config = blobScheduleCount m₂ a.config :=
    u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleCountOffset; omega, by unfold blobScheduleCountOffset configSize; omega⟩
      hm_eq
  have helec_eq : u64At m₁ (a.config + maxBlobsPerBlockElectraOffset) =
      u64At m₂ (a.config + maxBlobsPerBlockElectraOffset) :=
    u64At_eq_of_within hfit_c
      ⟨by unfold maxBlobsPerBlockElectraOffset; omega, by unfold maxBlobsPerBlockElectraOffset configSize; omega⟩
      hm_eq
  have hentry_eq : ∀ i, i < blobScheduleCount m₁ a.config →
      blobEntryLimit m₁ a.config i = blobEntryLimit m₂ a.config i := fun i hi => by
    have hcnt1 := hent1.2.2.2.2.2
    exact u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleOffset; omega,
       by unfold blobScheduleOffset blobScheduleMax configSize at *; omega⟩
      hm_eq
  have hscan_eq : ∀ rem idx curMax, idx + rem = blobScheduleCount m₁ a.config →
      scanMaxBlobs m₁ a.config idx rem curMax = scanMaxBlobs m₂ a.config idx rem curMax := by
    intro rem
    induction rem with
    | zero => intro idx curMax _; simp [scanMaxBlobs]
    | succ rem ih =>
      intro idx curMax hidx
      simp only [scanMaxBlobs, hentry_eq idx (by omega)]
      exact ih (idx + 1) _ (by omega)
  have hmbl_eq : maxBlobs m₁ a.config = maxBlobs m₂ a.config := by
    unfold maxBlobs
    rw [helec_eq, ← hcnt_eq]
    exact hscan_eq (blobScheduleCount m₁ a.config) 0 _ (Nat.zero_add _)
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hdr₁, hdr₂, hcnt_eq]
    exact List.filter_congr fun p _ => by simp [same_filtAddr hpub p]
  · rw [hdw₁, hdw₂, hmbl_eq]
    split
    · exact List.filter_congr fun p _ => by simp [same_filtAddr hpub p]
    · rfl
  · rw [hca₁, hca₂]
  · rw [hlen₁, hlen₂, hcnt_eq, hmbl_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 0x21000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.config)).set .rsi (addr a.out))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.readable mem.read a p ∨ spec.writable mem.read a p
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.writable mem.read a p
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hcnt0 : blobScheduleCount mem.read a.config ≤ blobScheduleMax := by
    decide
  refine ⟨e, mem.read, a, ⟨by decide, by decide,
    by unfold Fits configSize; decide, by unfold Fits; decide,
    by unfold Apart configSize; dsimp [a]; omega, hcnt0⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, Lantern.Reference.ComputeMaxDataColumnSidecarSize.argsList,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 =>
          simp [argsList, Lantern.Reference.ComputeMaxDataColumnSidecarSize.argsList] at hi
          omega
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        change (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : rsp + 8 - BitVec.ofNat 64 8 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          have plt := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬(p - 0x1000#64).toNat < 85; bv_omega
        · rintro ⟨h1, h2⟩; dsimp [a, configSize] at h1 h2; omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 85
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.X86_64.lantern_compute_max_data_column_sidecar_size
