import LanternReference.ComputeColumnsForCustodyGroup
import LanternModels.X86_64.lantern_compute_columns_for_custody_groupImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_compute_columns_for_custody_group` (`fork` object, 97 bytes,
presets `mainnet` and `minimal`, forks `fulu` and `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.Proofs.X86_64.lantern_compute_columns_for_custody_group

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_columns_for_custody_group
open Lantern.Reference
open Lantern.Reference.ComputeColumnsForCustodyGroup
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeColumnsForCustodyGroup.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.ComputeColumnsForCustodyGroup.argsList a

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 661

private theorem bytes0_size : bytes0.size = 97 := by decide

private abbrev i0  : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := 0x128#64 }), 7⟩
private abbrev i7  : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
private abbrev i10 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩
private abbrev i13 : Instr := ⟨.jcc .ae 0x46#64, 2⟩
private abbrev i15 : Instr := ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩
private abbrev i18 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x80#64), 5⟩
private abbrev i23 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private abbrev i25 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
private abbrev i28 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .r9 }), 3⟩
private abbrev i31 : Instr := ⟨.bin .sub .q (.reg .rdx) (.imm 0x18#64), 4⟩
private abbrev i35 : Instr := ⟨.jcc .b 0x36#64, 2⟩
private abbrev i37 : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 3#8), 4⟩
private abbrev i41 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩
private abbrev i44 : Instr := ⟨.jcc .a 0x2d#64, 2⟩
private abbrev i46 : Instr := ⟨.mov .q (.mem { base := some .r9, disp := 8#64 }) (.imm 0x18#64), 8⟩
private abbrev i54 : Instr := ⟨.mov .q (.mem { base := some .r9, disp := 0x10#64 }) (.reg .rax), 4⟩
private abbrev i58 : Instr := ⟨.lea .q .rdx { base := some .r9, disp := 0x18#64 }, 4⟩
private abbrev i62 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private abbrev i65 : Instr := ⟨.jcc .e 0xf#64, 2⟩
private abbrev i67 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .r8), 3⟩
private abbrev i70 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 8#64), 4⟩
private abbrev i74 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩
private abbrev i77 : Instr := ⟨.un .dec .q (.reg .rax), 3⟩
private abbrev i80 : Instr := ⟨.jcc .ne 0xfffffffffffffff1#64, 2⟩
private abbrev i82 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i84 : Instr := ⟨.ret, 1⟩
private abbrev i85 : Instr := ⟨.mov .d (.reg .rax) (.imm 0x2a#64), 5⟩
private abbrev i90 : Instr := ⟨.ret, 1⟩
private abbrev i91 : Instr := ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩
private abbrev i96 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 7  => some i7
  | 10 => some i10
  | 13 => some i13
  | 15 => some i15
  | 18 => some i18
  | 23 => some i23
  | 25 => some i25
  | 28 => some i28
  | 31 => some i31
  | 35 => some i35
  | 37 => some i37
  | 41 => some i41
  | 44 => some i44
  | 46 => some i46
  | 54 => some i54
  | 58 => some i58
  | 62 => some i62
  | 65 => some i65
  | 67 => some i67
  | 70 => some i70
  | 74 => some i74
  | 77 => some i77
  | 80 => some i80
  | 82 => some i82
  | 84 => some i84
  | 85 => some i85
  | 90 => some i90
  | 91 => some i91
  | 96 => some i96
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

/-! ### Instruction Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.mem.readSize .q (s.regs.get .rsi + 0x128#64) ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi + 0x128#64))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i7 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .r8 = s.mem.readSize .q (s.regs.get .rdi) ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i7 s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i10 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i10 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .r8).toNat < (s.regs.get .rcx).toNat) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i10 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .r8) (s.getReg .q .rcx) s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  simp [Flags.sub, Flags.subCF, uval_q, getReg_q]

private theorem step_jcc_ae (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = false → canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc .ae d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf = false then s.rip + BitVec.ofNat 64 len + d else s.rip + BitVec.ofNat 64 len) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = false
  · have hev : Cc.eval .ae s.flags = true := by simp [Cc.eval, hcf]
    have heq : X86.step ⟨.jcc .ae d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len + d) := by
      simp [X86.step, hstop, Op.lockIllegal, hev, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq]; simp only [hcf, ↓reduceIte]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hcf' : s.flags.cf = true := by cases h : s.flags.cf <;> simp_all
    have hev : Cc.eval .ae s.flags = false := by simp [Cc.eval, hcf']
    have heq : X86.step ⟨.jcc .ae d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, hstop, Op.lockIllegal, hev, Cpu.setRip]
    rw [heq]; simp only [hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_b (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc .b d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf = true then s.rip + BitVec.ofNat 64 len + d else s.rip + BitVec.ofNat 64 len) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have hev : Cc.eval .b s.flags = true := by simp [Cc.eval, hcf]
    have heq : X86.step ⟨.jcc .b d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len + d) := by
      simp [X86.step, hstop, Op.lockIllegal, hev, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq]; simp only [hcf, ↓reduceIte]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hev : Cc.eval .b s.flags = false := by simp [Cc.eval, hcf]
    have heq : X86.step ⟨.jcc .b d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, hstop, Op.lockIllegal, hev, Cpu.setRip]
    rw [heq]; simp only [hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_a (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : (s.flags.cf = false ∧ s.flags.zf = false) → canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc .a d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf = false ∧ s.flags.zf = false then s.rip + BitVec.ofNat 64 len + d else s.rip + BitVec.ofNat 64 len) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcond : s.flags.cf = false ∧ s.flags.zf = false
  · have hev : Cc.eval .a s.flags = true := by simp [Cc.eval, hcond.1, hcond.2]
    have heq : X86.step ⟨.jcc .a d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len + d) := by
      simp [X86.step, hstop, Op.lockIllegal, hev, Cpu.setRipChecked, hcan hcond, Cpu.setRip]
    rw [heq]; simp only [hcond]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hev : Cc.eval .a s.flags = false := by
      cases h1 : s.flags.cf <;> cases h2 : s.flags.zf <;> simp_all [Cc.eval]
    have heq : X86.step ⟨.jcc .a d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, hstop, Op.lockIllegal, hev, Cpu.setRip]
    rw [heq]; simp only [hcond, ↓reduceIte]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_e (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.zf = true → canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc .e d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.zf = true then s.rip + BitVec.ofNat 64 len + d else s.rip + BitVec.ofNat 64 len) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = true
  · have hev : Cc.eval .e s.flags = true := by simp [Cc.eval, hzf]
    have heq : X86.step ⟨.jcc .e d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len + d) := by
      simp [X86.step, hstop, Op.lockIllegal, hev, Cpu.setRipChecked, hcan hzf, Cpu.setRip]
    rw [heq]; simp only [hzf, ↓reduceIte]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hev : Cc.eval .e s.flags = false := by simp [Cc.eval, hzf]
    have heq : X86.step ⟨.jcc .e d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, hstop, Op.lockIllegal, hev, Cpu.setRip]
    rw [heq]; simp only [hzf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_ne (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.zf = false → canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc .ne d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.zf = false then s.rip + BitVec.ofNat 64 len + d else s.rip + BitVec.ofNat 64 len) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = false
  · have hev : Cc.eval .ne s.flags = true := by simp [Cc.eval, hzf]
    have heq : X86.step ⟨.jcc .ne d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len + d) := by
      simp [X86.step, hstop, Op.lockIllegal, hev, Cpu.setRipChecked, hcan hzf, Cpu.setRip]
    rw [heq]; simp only [hzf, ↓reduceIte]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hev : Cc.eval .ne s.flags = false := by
      cases h : s.flags.zf <;> simp_all [Cc.eval]
    have heq : X86.step ⟨.jcc .ne d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, hstop, Op.lockIllegal, hev, Cpu.setRip]
    rw [heq]; simp only [hzf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i15 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i15 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .r9 = s.regs.get .rdx ∧
    (∀ g, g ≠ .r9 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i15 s = (s.setReg .q .r9 (s.getReg .q .rdx)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_d_imm (r : GPR) (imm : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (himm : imm.toNat < 2 ^ 32) :
    let s' := X86.step ⟨.mov .d (.reg r) (.imm imm), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get r = imm ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .d (.reg r) (.imm imm), len⟩ s =
      (s.setReg .d r (Value.trunc .d imm)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have hwv : Value.writeView .d (s.regs.get r) (Value.trunc .d imm) = imm := by
    simp only [Value.writeView, Value.trunc]
    apply BitVec.eq_of_toNat_eq
    have hmask : (Size.d.mask).toNat = 2 ^ 32 - 1 := rfl
    rw [BitVec.toNat_and _ Size.d.mask, BitVec.toNat_and imm Size.d.mask, hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt himm, Nat.mod_eq_of_lt himm]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, hwv]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ _ g hg.symm]

private theorem step_xor_zero_d (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_xor_reg_reg .d r r (len := len) hlive
  rw [h]
  have hxor : Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r) = 0#64 := by
    have hx : s.getReg .d r ^^^ s.getReg .d r = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_xor, Nat.xor_self]; rfl)
    rw [hx]; simp [Value.trunc]
  have hwv : ∀ old : Val, Value.writeView .d old 0#64 = 0#64 := fun old => by
    simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hxor, hwv]; exact Regs.get_set_same _ _ _
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_i25 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let s' := X86.step i25 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat) ∧
    s'.regs.get .rdx = BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rcx) = s.regs.get .rcx := by
    simp [Cpu.readOperand, getReg_q]
  have hcnz : (s.regs.get .rcx).toNat ≠ 0 := by
    intro h0; exact hrcx (BitVec.eq_of_toNat_eq h0)
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .rcx).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i25 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit]
    rw [setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · simp only [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit]
    rw [setReg_q_same]
  · intro g hg1 hg2
    simp only [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit]
    rw [setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem step_i28 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i28 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rdx = s.mem.readSize .q (s.regs.get .r9) ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i28 s =
      (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .r9))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i31 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i31 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rdx).toNat < 24) ∧
    s'.regs.get .rdx = s.regs.get .rdx - 24#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i31 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rdx) 0x18#64 s.flags)).setReg .q .rdx
        (Flags.subResult .q (s.getReg .q .rdx) 0x18#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.sub, Flags.subCF, uval_q, getReg_q]
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.subResult, getReg_q]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i37 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i37 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.regs.get .rdx >>> 3 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hcnt : Flags.shiftCount .q 3#8 ≠ 0 := by decide
  have hstep := step_shift_reg_nonzero .shr .q .rdx 3#8 (s := s) (len := 4) (by simp [Live, hlive]) hcnt
  rw [hstep]
  dsimp only
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, getReg_q, Flags.shiftCount]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_i41 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i41 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rax).toNat < (s.regs.get .rdx).toNat) ∧
    s'.flags.zf = ((s.regs.get .rax - s.regs.get .rdx) == 0#64) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i41 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rax) (s.getReg .q .rdx) s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · simp [Flags.sub, Flags.subCF, uval_q, getReg_q]
  · simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q]

private theorem step_i46 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i46 s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .r9 + 8#64) 0x18#64 ∧
    s'.rip = s.rip + 8#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i46 s =
      (s.writeMem .q (s.regs.get .r9 + 8#64) (Value.trunc .q 0x18#64)).setRip (s.rip + 8#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset]
  rw [heq, trunc_q]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i54 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i54 s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .r9 + 0x10#64) (s.regs.get .rax) ∧
    s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i54 s =
      (s.writeMem .q (s.regs.get .r9 + 0x10#64) (s.getReg .q .rax)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i58 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i58 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rdx = s.regs.get .r9 + 0x18#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i58 s =
      (s.setReg .q .rdx (s.regs.get .r9 + 0x18#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i62 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i62 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.zf = (s.regs.get .rax == 0#64) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i62 s =
      (s.undefBit.2.setFlags (Flags.logic .q (Value.trunc .q (s.getReg .q .rax &&& s.getReg .q .rax))
        s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.logic, Flags.fromResult,
    Value.isZero, getReg_q, trunc_q, BitVec.and_self]
  rfl

private theorem step_i67 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i67 s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .r8) ∧
    s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i67 s =
      (s.writeMem .q (s.regs.get .rdx) (s.getReg .q .r8)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i70 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i70 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rdx = s.regs.get .rdx + 8#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i70 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rdx) 8#64 s.flags)).setReg .q .rdx
        (Flags.addResult .q (s.getReg .q .rdx) 8#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.addResult, getReg_q]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i74 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i74 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .r8 = s.regs.get .r8 + s.regs.get .rcx ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i74 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .r8) (s.getReg .q .rcx) s.flags)).setReg .q .r8
        (Flags.addResult .q (s.getReg .q .r8) (s.getReg .q .rcx))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.addResult, getReg_q]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i77 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i77 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = ((s.regs.get .rax - 1#64) == 0#64) ∧
    s'.regs.get .rax = s.regs.get .rax - 1#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_dec_reg .q .rax (s := s) (len := 3) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.dec, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q]
  · simp [Flags.subResult, getReg_q, Value.writeView_q]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, 1⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_ret_taken (s := s) (len := 1) (by simp [Live, hlive]) (by simpa [Cpu.readMem] using hcan)
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [setReg_q_same]
  · intro g hg; simp [setReg_q_ne _ _ _ _ hg]

/-! ### Memory & Arithmetic Helpers -/

private theorem bytesLoaded_writeSize_q {bytes : ByteArray} {base : Val} {mem : Mem}
    {a : Nat} {v : Val}
    (hload : bytesLoaded bytes base mem)
    (hdisj : ∀ p, Within a 8 p → ¬(p - base).toNat < bytes.size)
    (hfit : Fits a 8) :
    bytesLoaded bytes base (mem.writeSize .q (addr a) v) := by
  refine ⟨hload.1, fun k => ?_⟩
  refine ⟨(hload.2 k).1, ?_⟩
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw
    have hcd := hdisj _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hcd
    exact hcd k.isLt
  rw [writeSize_q_unchanged mem a v hfit _ hnw]
  exact (hload.2 k).2

private theorem readLE_eq_of_agree (m1 m2 : Lantern.Reference.Memory) :
    ∀ w a, (∀ k < w, m1 (addr (a + k)) = m2 (addr (a + k))) → readLE m1 a w = readLE m2 a w
  | 0, _, _ => rfl
  | w + 1, a, h => by
    have h0 : m1 (addr a) = m2 (addr a) := by simpa using h 0 (Nat.zero_lt_succ w)
    have hrest := readLE_eq_of_agree m1 m2 w (a + 1) (fun k hk => by
      have ha : a + 1 + k = a + (k + 1) := by omega
      rw [ha]; exact h (k + 1) (by omega))
    simp only [readLE, byteAt, h0, hrest]

private theorem readN_eq_of_agree (m1 m2 : Mem) :
    ∀ n a, (∀ j < n, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) →
      m1.readN a n = m2.readN a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 : m1.read a = m2.read a := by simpa using h 0 (Nat.zero_lt_succ n)
    have hrest := readN_eq_of_agree m1 m2 n (a + 1) (fun j hj => by
      have ha : a + 1 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc]; congr 1
        change (1#64 : Val) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1)
        bv_omega
      rw [ha]
      exact h (j + 1) (by omega))
    unfold Mem.readN
    rw [h0, hrest]

private theorem readSize_q_eq_of_agree (m1 m2 : Mem) (a : Val)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  have h1 := readN_eq_of_agree m1 m2 8 a h
  simpa [Mem.readSize] using h1

private theorem readSize_q_writeSize_q_stack (mem : Mem) (rsp : Val) (b : Nat) (v : Val)
    (hfitb : Fits b 8) (hapart : ∀ p, Within b 8 p → ∀ k < 8, p ≠ rsp + BitVec.ofNat 64 k) :
    (mem.writeSize .q (addr b) v).readSize .q rsp = mem.readSize .q rsp := by
  apply readSize_q_eq_of_agree
  intro j hj
  have hnw : ¬Within b 8 (rsp + BitVec.ofNat 64 j) := fun hw => hapart _ hw j hj rfl
  exact writeSize_q_unchanged mem b v hfitb _ hnw

private theorem dataBytes_cons_no_access (e : Env) (b : Bool) (s : Cpu) (i : Instr)
    (hi : dataAccesses i s = some []) (obs : List (Cpu × Instr)) :
    dataBytes e b ((s, i) :: obs) = dataBytes e b obs := by
  simp [dataBytes, accessList, accessOf, hi]

private theorem dataBytes_cons_access (e : Env) (b : Bool) (s : Cpu) (i : Instr)
    (da : DataAccess) (hi : dataAccesses i s = some [da]) (obs : List (Cpu × Instr)) :
    dataBytes e b ((s, i) :: obs) =
      (if da.write == b then da.addresses.filter (fun p => !(decide (stack e p)) && !(decide (code e p))) else []) ++
      dataBytes e b obs := by
  cases hb : (da.write == b) <;>
    simp [dataBytes, accessList, accessOf, hi, hb, List.filter_append]

private theorem run_append {fetch : Cpu → Option Instr} {s1 s2 s3 : Cpu}
    {t1 t2 : List (Val × Instr)}
    (h1 : Run fetch s1 t1 s2) (h2 : Run fetch s2 t2 s3) :
    Run fetch s1 (t1 ++ t2) s3 := by
  induction h1 with
  | nil => exact h2
  | step hlive hfetch _ ih => exact .step hlive hfetch (ih h2)

private theorem stack_slot_apart {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (hbound : e.bound = 8)
    (hwrit : ∀ p, spec.writable m a p → ¬stack e p)
    (b len : Nat) (hb_sub : ∀ p, Within b len p → spec.writable m a p) :
    ∀ p, Within b len p → ∀ k < 8, p ≠ e.cpu.regs.get .rsp + BitVec.ofNat 64 k := by
  intro p hp k hk heq
  apply hwrit p (hb_sub p hp)
  rw [heq]
  unfold stack stackLow
  rw [hbound]
  have h8 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
    change e.cpu.regs.get .rsp + 8#64 - 8#64 = e.cpu.regs.get .rsp
    exact BitVec.add_sub_cancel _ _
  rw [h8, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  exact hk

private theorem u64At_eq_readLE (m : Lantern.Reference.Memory) (a : Nat) :
    u64At m a = readLE m a 8 := rfl

private theorem holdsU64_of_readLE {m : Lantern.Reference.Memory} {a v : Nat}
    (hv : v < 2 ^ 64) (hr : readLE m a 8 = v) : HoldsU64 m a v :=
  ⟨hv, hr⟩

/-! ### Loop Execution (`run_loop`) -/

private def loopInstrs : Nat → List Instr
  | 0 => []
  | k + 1 => [i67, i70, i74, i77, i80] ++ loopInstrs k

private def loopTrace (base : Val) : Nat → List (Val × Instr)
  | 0 => []
  | k + 1 =>
    [(base + 67#64, i67), (base + 70#64, i70), (base + 74#64, i74),
     (base + 77#64, i77), (base + 80#64, i80)] ++ loopTrace base k

private theorem loopTrace_map (base : Val) : ∀ k, (loopTrace base k).map Prod.snd = loopInstrs k
  | 0 => rfl
  | k + 1 => by simp [loopTrace, loopInstrs, loopTrace_map base k]

private theorem loopTrace_len (base : Val) : ∀ k, (loopTrace base k).length = 5 * k
  | 0 => rfl
  | k + 1 => by simp [loopTrace, loopTrace_len base k]; omega

private theorem loopTrace_no_call (base : Val) : ∀ k, ∀ x ∈ loopTrace base k, isCall x.2 = false ∧ isReturn x.2 = false
  | 0, _, hx => by cases hx
  | k + 1, x, hx => by
    dsimp only [loopTrace] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | h | h | h | h) | hrest
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · exact loopTrace_no_call base k x hrest

private theorem run_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : HasImage e)
    (hdisjCode : ∀ p, Within a.out (listSize m a.out) p → ¬(p - e.base).toNat < bytes0.size)
    (hfitOut : Fits a.out (listSize m a.out))
    (hlt : custodyGroupVal m a < custodyGroups m a)
    (hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out) :
    ∀ (rem idx : Nat) (s : Cpu),
      0 < rem →
      idx + rem = 128 / custodyGroups m a →
      s.ms = none →
      s.flags.df = false →
      s.rip = e.base + 67#64 →
      bytesLoaded bytes0 e.base s.mem →
      s.regs.get .rcx = BitVec.ofNat 64 (custodyGroups m a) →
      s.regs.get .r8 = BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a) →
      s.regs.get .rdx = addr (a.out + 24 + 8 * idx) →
      s.regs.get .rax = BitVec.ofNat 64 rem →
      ∃ f : Cpu,
        Run e.fetch s (loopTrace e.base rem) f ∧
        f.ms = none ∧ f.flags.df = false ∧ f.rip = e.base + 82#64 ∧
        f.regs.get .rsp = s.regs.get .rsp ∧
        (∀ g, g ∈ sysvCalleeSaved → f.regs.get g = s.regs.get g) ∧
        bytesLoaded bytes0 e.base f.mem ∧
        (∀ p, ¬Within (a.out + 24 + 8 * idx) (8 * rem) p → f.mem.read p = s.mem.read p) ∧
        (∀ j : Fin rem, readLE f.mem.read (a.out + 24 + 8 * (idx + j.val)) 8 =
          custodyGroups m a * (idx + j.val) + custodyGroupVal m a) ∧
        (∀ x ∈ observe s ((loopTrace e.base rem).map Prod.snd),
          x.1.regs.get .rsp = s.regs.get .rsp ∧ isCall x.2 = false ∧ isReturn x.2 = false) ∧
        dataBytes e false (observe s ((loopTrace e.base rem).map Prod.snd)) = [] ∧
        dataBytes e true (observe s ((loopTrace e.base rem).map Prod.snd)) =
          ((List.range rem).flatMap fun j =>
            (DataAccess.addresses ⟨true, addr (a.out + 24 + 8 * (idx + j)), 8⟩).filter
              (fun p => !(decide (stack e p)) && !(decide (code e p)))) := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro idx s _ hsum hms hdf hrip hload hrcx hr8 hrdx hrax
    have hfit_slot : Fits (a.out + 24 + 8 * idx) 8 := by
      unfold Fits at hfitOut ⊢; omega
    have hdisj_slot : ∀ p, Within (a.out + 24 + 8 * idx) 8 p → ¬(p - e.base).toNat < bytes0.size := by
      intro p hp
      apply hdisjCode
      unfold Within at hp ⊢; omega
    have hf67 : e.fetch s = some i67 := by
      rw [himg.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 67 i67 hload hrip rfl (by rw [bytes0_size]; decide)
    obtain ⟨s1, hs_s1⟩ : ∃ s1 : Cpu, s1 = X86.step i67 s := ⟨_, rfl⟩
    have hstep_s1 := step_i67 s hms
    rw [← hs_s1] at hstep_s1
    obtain ⟨s1_ms, s1_mem, s1_rip, s1_df, s1_regs⟩ := hstep_s1
    have hrip1 : s1.rip = e.base + 70#64 := by
      rw [s1_rip, hrip, BitVec.add_assoc]; congr 1
    have hload1 : bytesLoaded bytes0 e.base s1.mem := by
      rw [s1_mem, hrdx]
      exact bytesLoaded_writeSize_q hload hdisj_slot hfit_slot
    have hf70 : e.fetch s1 = some i70 := by
      rw [himg.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s1 70 i70 hload1 hrip1 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s2, hs_s2⟩ : ∃ s2 : Cpu, s2 = X86.step i70 s1 := ⟨_, rfl⟩
    have hstep_s2 := step_i70 s1 s1_ms
    rw [← hs_s2] at hstep_s2
    obtain ⟨s2_ms, s2_mem, s2_rip, s2_df, s2_rdx, s2_other⟩ := hstep_s2
    have hrip2 : s2.rip = e.base + 74#64 := by
      rw [s2_rip, hrip1, BitVec.add_assoc]; congr 1
    have hf74 : e.fetch s2 = some i74 := by
      rw [himg.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s2 74 i74 (s2_mem ▸ hload1) hrip2 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s3, hs_s3⟩ : ∃ s3 : Cpu, s3 = X86.step i74 s2 := ⟨_, rfl⟩
    have hstep_s3 := step_i74 s2 s2_ms
    rw [← hs_s3] at hstep_s3
    obtain ⟨s3_ms, s3_mem, s3_rip, s3_df, s3_r8, s3_other⟩ := hstep_s3
    have hrip3 : s3.rip = e.base + 77#64 := by
      rw [s3_rip, hrip2, BitVec.add_assoc]; congr 1
    have hf77 : e.fetch s3 = some i77 := by
      rw [himg.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s3 77 i77 (s3_mem ▸ s2_mem ▸ hload1) hrip3 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs_s4⟩ : ∃ s4 : Cpu, s4 = X86.step i77 s3 := ⟨_, rfl⟩
    have hstep_s4 := step_i77 s3 s3_ms
    rw [← hs_s4] at hstep_s4
    obtain ⟨s4_ms, s4_mem, s4_rip, s4_df, s4_zf, s4_rax, s4_other⟩ := hstep_s4
    have hrip4 : s4.rip = e.base + 80#64 := by
      rw [s4_rip, hrip3, BitVec.add_assoc]; congr 1
    have hcan67 : canonical (s4.rip + 2#64 + 0xfffffffffffffff1#64) = true := by
      have ht : s4.rip + 2#64 + 0xfffffffffffffff1#64 = e.base + 67#64 := by
        rw [hrip4]; simp only [BitVec.add_assoc]; congr 1
      rw [ht]
      exact bytesLoaded_canonical_at hload 67 (by rw [bytes0_size]; decide)
    have hf80 : e.fetch s4 = some i80 := by
      rw [himg.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 80 i80 (s4_mem ▸ s3_mem ▸ s2_mem ▸ hload1) hrip4 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs_s5⟩ : ∃ s5 : Cpu, s5 = X86.step i80 s4 := ⟨_, rfl⟩
    have hstep_s5 := step_jcc_ne 0xfffffffffffffff1#64 2 s4 s4_ms (fun _ => hcan67)
    rw [← hs_s5] at hstep_s5
    obtain ⟨s5_ms, s5_mem, s5_rip, s5_df, s5_regs⟩ := hstep_s5
    have hrax_val : s3.regs.get .rax = BitVec.ofNat 64 (rem + 1) := by
      rw [s3_other .rax (by decide), s2_other .rax (by decide), s1_regs]
      exact hrax
    have hrcx_val : s3.regs.get .rcx = BitVec.ofNat 64 (custodyGroups m a) := by
      rw [s3_other .rcx (by decide), s2_other .rcx (by decide), s1_regs]
      exact hrcx
    have hr8_val : s2.regs.get .r8 = BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a) := by
      rw [s2_other .r8 (by decide), s1_regs]
      exact hr8
    have hrsp_eq5 : s5.regs.get .rsp = s.regs.get .rsp := by
      rw [s5_regs, s4_other .rsp (by decide), s3_other .rsp (by decide),
          s2_other .rsp (by decide), s1_regs]
    have hpres_eq5 : ∀ g, g ∈ sysvCalleeSaved → s5.regs.get g = s.regs.get g := by
      intro g hg
      have hne : g ≠ .rdx ∧ g ≠ .r8 ∧ g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [s5_regs, s4_other g hne.2.2, s3_other g hne.2.1, s2_other g hne.1, s1_regs]
    have hrcx5 : s5.regs.get .rcx = BitVec.ofNat 64 (custodyGroups m a) := by
      rw [s5_regs, s4_other .rcx (by decide)]; exact hrcx_val
    have hr8_5 : s5.regs.get .r8 = BitVec.ofNat 64 (custodyGroups m a * (idx + 1) + custodyGroupVal m a) := by
      rw [s5_regs, s4_other .r8 (by decide), s3_r8, hr8_val, s2_other .rcx (by decide), s1_regs, hrcx]
      have hmul : custodyGroups m a * (idx + 1) + custodyGroupVal m a =
          (custodyGroups m a * idx + custodyGroupVal m a) + custodyGroups m a := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hmul, ← BitVec.ofNat_add]
    have hrdx5 : s5.regs.get .rdx = addr (a.out + 24 + 8 * (idx + 1)) := by
      rw [s5_regs, s4_other .rdx (by decide), s3_other .rdx (by decide), s2_rdx, s1_regs, hrdx]
      have hadd : a.out + 24 + 8 * (idx + 1) = (a.out + 24 + 8 * idx) + 8 := by omega
      unfold addr
      rw [hadd, ← BitVec.ofNat_add]
    have hrax5 : s5.regs.get .rax = BitVec.ofNat 64 rem := by
      rw [s5_regs, s4_rax, hrax_val]
      have hadd : BitVec.ofNat 64 (rem + 1) = BitVec.ofNat 64 rem + 1#64 := @BitVec.ofNat_add 64 rem 1
      rw [hadd, BitVec.add_sub_cancel]
    have hzf_val : s4.flags.zf = decide (rem = 0) := by
      rw [s4_zf, hrax_val]
      have hsub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
        have hadd : BitVec.ofNat 64 (rem + 1) = BitVec.ofNat 64 rem + 1#64 := @BitVec.ofNat_add 64 rem 1
        rw [hadd, BitVec.add_sub_cancel]
      rw [hsub]
      have hrem_lt : rem < 2 ^ 64 := by
        have : 128 / custodyGroups m a ≤ 128 := Nat.div_le_self 128 _
        omega
      cases rem with
      | zero => rfl
      | succ k =>
        change (((BitVec.ofNat 64 (k + 1) == 0#64)) = decide (Nat.succ k = 0))
        rw [decide_eq_false (Nat.succ_ne_zero k), beq_eq_false_iff_ne]
        intro h0
        have ht := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
        omega
    have hrun5 : Run e.fetch s
        [(e.base + 67#64, i67), (e.base + 70#64, i70), (e.base + 74#64, i74),
         (e.base + 77#64, i77), (e.base + 80#64, i80)] s5 := by
      rw [← hrip]; refine .step hms hf67 ?_; rw [← hs_s1]
      rw [← hrip1]; refine .step s1_ms hf70 ?_; rw [← hs_s2]
      rw [← hrip2]; refine .step s2_ms hf74 ?_; rw [← hs_s3]
      rw [← hrip3]; refine .step s3_ms hf77 ?_; rw [← hs_s4]
      rw [← hrip4]; exact hs_s5 ▸ .step s4_ms hf80 (.nil _)
    have hobs5 :
        observe s [i67, i70, i74, i77, i80] =
        [(s, i67), (s1, i70), (s2, i74), (s3, i77), (s4, i80)] := by
      rw [observe, ← hs_s1, observe, ← hs_s2, observe, ← hs_s3, observe, ← hs_s4, observe]; rfl
    have hrsp_all5 : ∀ x ∈ observe s [i67, i70, i74, i77, i80],
        x.1.regs.get .rsp = s.regs.get .rsp ∧ isCall x.2 = false ∧ isReturn x.2 = false := by
      intro x hx
      rw [hobs5] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨s1_regs ▸ rfl, rfl, rfl⟩
      · exact ⟨by rw [s2_other .rsp (by decide), s1_regs], rfl, rfl⟩
      · exact ⟨by rw [s3_other .rsp (by decide), s2_other .rsp (by decide), s1_regs], rfl, rfl⟩
      · exact ⟨by rw [s4_other .rsp (by decide), s3_other .rsp (by decide), s2_other .rsp (by decide), s1_regs], rfl, rfl⟩
    have hmem5 : s5.mem = s.mem.writeSize .q (addr (a.out + 24 + 8 * idx))
        (BitVec.ofNat 64 (custodyGroups m a * idx + custodyGroupVal m a)) := by
      rw [s5_mem, s4_mem, s3_mem, s2_mem, s1_mem, hrdx, hr8]
    have hval_lt128 : custodyGroups m a * idx + custodyGroupVal m a < 128 :=
      expectedCols_lt hlt (by
        simp only [expectedCols, List.mem_map, List.mem_range]
        exact ⟨idx, by omega, rfl⟩)
    have hval_lt64 : custodyGroups m a * idx + custodyGroupVal m a < 2 ^ 64 := by omega
    have hacc67 : dataAccesses i67 s = some [⟨true, addr (a.out + 24 + 8 * idx), 8⟩] := by
      change dataAccesses ⟨.mov .q (.mem { base := some .rdx }) (.reg .r8), 3⟩ s = _
      simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdx]
    have hacc70 : dataAccesses i70 s1 = some [] := rfl
    have hacc74 : dataAccesses i74 s2 = some [] := rfl
    have hacc77 : dataAccesses i77 s3 = some [] := rfl
    have hacc80 : dataAccesses i80 s4 = some [] := rfl
    have hreads5 : dataBytes e false (observe s [i67, i70, i74, i77, i80]) = [] := by
      rw [hobs5, dataBytes_cons_access e false s i67 _ hacc67,
        dataBytes_cons_no_access e false s1 i70 hacc70,
        dataBytes_cons_no_access e false s2 i74 hacc74,
        dataBytes_cons_no_access e false s3 i77 hacc77,
        dataBytes_cons_no_access e false s4 i80 hacc80]
      simp [dataBytes, accessList]
    have hwrites5 : dataBytes e true (observe s [i67, i70, i74, i77, i80]) =
        (DataAccess.addresses ⟨true, addr (a.out + 24 + 8 * idx), 8⟩).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      rw [hobs5, dataBytes_cons_access e true s i67 _ hacc67,
        dataBytes_cons_no_access e true s1 i70 hacc70,
        dataBytes_cons_no_access e true s2 i74 hacc74,
        dataBytes_cons_no_access e true s3 i77 hacc77,
        dataBytes_cons_no_access e true s4 i80 hacc80]
      simp [dataBytes, accessList]
    cases rem with
    | zero =>
      have hzf_true : s4.flags.zf = true := hzf_val
      have hrip5 : s5.rip = e.base + 82#64 := by
        rw [s5_rip]; simp only [hzf_true, Bool.true_eq_false, ↓reduceIte]; rw [hrip4, BitVec.add_assoc]; congr 1
      have hload5 : bytesLoaded bytes0 e.base s5.mem := by
        rw [s5_mem, s4_mem, s3_mem, s2_mem]; exact hload1
      refine ⟨s5, ?_, s5_ms, s5_df.trans (s4_df.trans (s3_df.trans (s2_df.trans (s1_df.trans hdf)))), hrip5, hrsp_eq5, hpres_eq5, hload5, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [loopTrace, hrip, hrip1, hrip2, hrip3, hrip4] using hrun5
      · intro p hp
        rw [hmem5]
        exact writeSize_q_unchanged s.mem (a.out + 24 + 8 * idx) _ hfit_slot p (by simpa using hp)
      · intro j
        have hj0 : j.val = 0 := by omega
        rw [hj0, Nat.add_zero, Nat.add_zero, hmem5]
        change readLE (s.mem.writeN (addr (a.out + 24 + 8 * idx)) _ 8).read (a.out + 24 + 8 * idx) 8 = _
        rw [readLE_write8 s.mem (a.out + 24 + 8 * idx) _ hfit_slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt64, Nat.add_zero]
      · intro x hx
        simp only [loopTrace_map, loopInstrs, List.append_nil] at hx
        exact hrsp_all5 x hx
      · simpa [loopTrace_map, loopInstrs] using hreads5
      · simpa [loopTrace_map, loopInstrs] using hwrites5
    | succ rem' =>
      have hzf_false : s4.flags.zf = false := hzf_val
      have hrip5 : s5.rip = e.base + 67#64 := by
        rw [s5_rip]; simp only [hzf_false, ↓reduceIte]; rw [hrip4]; simp only [BitVec.add_assoc]; congr 1
      have hload5 : bytesLoaded bytes0 e.base s5.mem := by
        rw [s5_mem, s4_mem, s3_mem, s2_mem]; exact hload1
      obtain ⟨f, hrun_tail, hf_ms, hf_df, hf_rip, hf_rsp, hf_pres, hf_load, hf_out, hf_vals,
              hf_obs, hf_reads, hf_writes⟩ :=
        ih (idx + 1) s5 (Nat.zero_lt_succ rem') (by omega) s5_ms (s5_df.trans (s4_df.trans (s3_df.trans (s2_df.trans (s1_df.trans hdf))))) hrip5 hload5
          hrcx5 hr8_5 hrdx5 hrax5
      have hfold5 : [i67, i70, i74, i77, i80].foldl (fun c i => X86.step i c) s = s5 :=
        run_foldl_eq hrun5
      have hsplit' : observe s ((loopTrace e.base (rem' + 1 + 1)).map Prod.snd) =
          observe s [i67, i70, i74, i77, i80] ++
          observe s5 ((loopTrace e.base (rem' + 1)).map Prod.snd) := by
        rw [loopTrace_map]
        change observe s ([i67, i70, i74, i77, i80] ++ loopInstrs (rem' + 1)) = _
        rw [observe_append, hfold5, ← loopTrace_map e.base (rem' + 1)]
      refine ⟨f, ?_, hf_ms, hf_df, hf_rip, ?_, ?_, hf_load, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [loopTrace, hrip, hrip1, hrip2, hrip3, hrip4] using run_append hrun5 hrun_tail
      · rw [hf_rsp, hrsp_eq5]
      · intro g hg; rw [hf_pres g hg, hpres_eq5 g hg]
      · intro p hp
        have hnot1 : ¬Within (a.out + 24 + 8 * (idx + 1)) (8 * (rem' + 1)) p := by
          intro h; apply hp; unfold Within at h ⊢; omega
        have hnot0 : ¬Within (a.out + 24 + 8 * idx) 8 p := by
          intro h; apply hp; unfold Within at h ⊢; omega
        rw [hf_out p hnot1, hmem5]
        exact writeSize_q_unchanged s.mem (a.out + 24 + 8 * idx) _ hfit_slot p hnot0
      · intro j
        rcases j with ⟨jval, hjlt⟩
        cases jval with
        | zero =>
          simp only [Nat.add_zero]
          have hapart : ∀ k < 8, ¬Within (a.out + 24 + 8 * (idx + 1)) (8 * (rem' + 1))
              (addr ((a.out + 24 + 8 * idx) + k)) := by
            intro k hk hw
            unfold Within addr at hw
            have hk64 : a.out + 24 + 8 * idx + k < 2 ^ 64 := by unfold Fits at hfit_slot; omega
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at hw
            omega
          have hagree : readLE f.mem.read (a.out + 24 + 8 * idx) 8 =
              readLE s5.mem.read (a.out + 24 + 8 * idx) 8 :=
            readLE_eq_of_agree f.mem.read s5.mem.read 8 (a.out + 24 + 8 * idx)
              fun k hk => hf_out _ (hapart k hk)
          rw [hagree, hmem5]
          change readLE (s.mem.writeN (addr (a.out + 24 + 8 * idx)) _ 8).read (a.out + 24 + 8 * idx) 8 = _
          rw [readLE_write8 s.mem (a.out + 24 + 8 * idx) _ hfit_slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval_lt64]
        | succ j' =>
          have h1 := hf_vals ⟨j', by omega⟩
          have ha : idx + 1 + j' = idx + (j' + 1) := by omega
          simpa only [ha] using h1
      · intro x hx
        rw [hsplit'] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hrsp_all5 x h1
        · have hx2 := hf_obs x h2
          exact ⟨hx2.1.trans hrsp_eq5, hx2.2⟩
      · rw [hsplit', dataBytes_append, hreads5, hf_reads, List.append_nil]
      · rw [hsplit', dataBytes_append, hwrites5, hf_writes]
        have hrange : List.range (rem' + 2) = 0 :: (List.range (rem' + 1)).map Nat.succ := by
          rw [List.range_succ_eq_map]
        rw [hrange, List.flatMap_cons, Nat.add_zero, List.flatMap_map]
        congr 1
        have hfc : ∀ (l : List Nat) (f g : Nat → List Lantern.Reference.Address), (∀ x, f x = g x) → l.flatMap f = l.flatMap g := by
          intro l f g hfg; induction l with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, hfg x, ih]
        apply hfc
        intro j
        have ha : idx + 1 + j = idx + j.succ := by omega
        rw [ha]

/-! ### Full Execution (`eval_fn`) -/

private noncomputable def expectedReads (a : Args) (groups group : Nat) : List Lantern.Reference.Address :=
  let r0 := DataAccess.addresses ⟨false, addr (a.config + 296), 8⟩ ++
            DataAccess.addresses ⟨false, addr a.custodyGroup, 8⟩
  if groups ≤ group then r0
  else r0 ++ DataAccess.addresses ⟨false, addr a.out, 8⟩

private noncomputable def expectedWrites (a : Args) (groups group outSz : Nat) : List Lantern.Reference.Address :=
  if groups ≤ group then []
  else if outSz < 24 + 8 * (128 / groups) then []
  else
    DataAccess.addresses ⟨true, addr (a.out + 8), 8⟩ ++
    DataAccess.addresses ⟨true, addr (a.out + 16), 8⟩ ++
    ((List.range (128 / groups)).flatMap fun j =>
      DataAccess.addresses ⟨true, addr (a.out + 24 + 8 * j), 8⟩)

private def expectedSteps (groups group outSz : Nat) : Nat :=
  if groups ≤ group then 6
  else if outSz < 24 then 13
  else if outSz < 24 + 8 * (128 / groups) then 16
  else 21 + 5 * (128 / groups)

private theorem eval_ok_finish (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hcfg_fit : Fits a.config configSize)
    (hcg_fit : Fits a.custodyGroup 8)
    (hout_fit : Fits a.out (listSize m a.out))
    (hfit_out8 : Fits a.out 8)
    (hfit8 : Fits (a.out + 8) 8)
    (hfit16 : Fits (a.out + 16) 8)
    (hlt : custodyGroupVal m a < custodyGroups m a)
    (hlt24 : ¬(listSize m a.out < 24))
    (hsmall : ¬(listSize m a.out < 24 + 8 * (128 / custodyGroups m a)))
    (hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out)
    (s19 s_end : Cpu) (preTr midTr : List (Val × Instr))
    (hrun_pre : Run e.fetch e.cpu preTr s19)
    (hrun_mid : Run e.fetch s19 midTr s_end)
    (hpre_len : preTr.length = 19)
    (hpre_nc : ∀ x ∈ preTr, isCall x.2 = false ∧ isReturn x.2 = false)
    (hpre_rsp : ∀ x ∈ observe e.cpu (preTr.map Prod.snd),
      x.1.regs.get .rsp = e.cpu.regs.get .rsp ∧ isCall x.2 = false ∧ isReturn x.2 = false)
    (hpre_reads : dataBytes e false (observe e.cpu (preTr.map Prod.snd)) =
      (DataAccess.addresses ⟨false, addr (a.config + 296), 8⟩ ++
       DataAccess.addresses ⟨false, addr a.custodyGroup, 8⟩ ++
       DataAccess.addresses ⟨false, addr a.out, 8⟩).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))))
    (hpre_writes : dataBytes e true (observe e.cpu (preTr.map Prod.snd)) =
      (DataAccess.addresses ⟨true, addr (a.out + 8), 8⟩ ++
       DataAccess.addresses ⟨true, addr (a.out + 16), 8⟩).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))))
    (hmem19 : s19.mem =
      (e.cpu.mem.writeSize .q (addr (a.out + 8)) 0x18#64).writeSize .q (addr (a.out + 16))
        (BitVec.ofNat 64 (128 / custodyGroups m a)))
    (he_ms : s_end.ms = none) (he_df : s_end.flags.df = false) (he_rip : s_end.rip = e.base + 82#64)
    (he_rsp : s_end.regs.get .rsp = e.cpu.regs.get .rsp)
    (he_pres : ∀ g, g ∈ sysvCalleeSaved → s_end.regs.get g = e.cpu.regs.get g)
    (he_load : bytesLoaded bytes0 e.base s_end.mem)
    (he_len : midTr.length = 5 * (128 / custodyGroups m a))
    (he_nc : ∀ x ∈ midTr, isCall x.2 = false ∧ isReturn x.2 = false)
    (he_obs : ∀ x ∈ observe s19 (midTr.map Prod.snd),
      x.1.regs.get .rsp = e.cpu.regs.get .rsp ∧ isCall x.2 = false ∧ isReturn x.2 = false)
    (he_reads : dataBytes e false (observe s19 (midTr.map Prod.snd)) = [])
    (he_writes : dataBytes e true (observe s19 (midTr.map Prod.snd)) =
      ((List.range (128 / custodyGroups m a)).flatMap fun j =>
        (DataAccess.addresses ⟨true, addr (a.out + 24 + 8 * j), 8⟩).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p)))))
    (he_out : ∀ p, ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) p → s_end.mem.read p = s19.mem.read p)
    (he_vals : ∀ j : Fin (128 / custodyGroups m a),
      readLE s_end.mem.read (a.out + 24 + 8 * j.val) 8 = custodyGroups m a * j.val + custodyGroupVal m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads = (expectedReads a (custodyGroups m a) (custodyGroupVal m a)).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes = (expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out)).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).steps = expectedSteps (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
  -- Step at 82: xor %eax, %eax; then ret at 84
  have hf82 : e.fetch s_end = some i82 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base s_end 82 i82 he_load he_rip rfl (by rw [bytes0_size]; decide)
  obtain ⟨s_ret, hs_s_ret⟩ : ∃ s_ret : Cpu, s_ret = X86.step i82 s_end := ⟨_, rfl⟩
  have hstep_s_ret := step_xor_zero_d .rax 2 s_end he_ms
  rw [← hs_s_ret] at hstep_s_ret
  obtain ⟨s_ret_ms, s_ret_mem, s_ret_rip, s_ret_df, s_ret_rax, s_ret_other⟩ := hstep_s_ret
  have hrip_ret : s_ret.rip = e.base + 84#64 := by
    rw [s_ret_rip, he_rip, BitVec.add_assoc]; congr 1
  have hf84 : e.fetch s_ret = some i84 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base s_ret 84 i84 (s_ret_mem ▸ he_load) hrip_ret rfl (by rw [bytes0_size]; decide)
  have hwrit_stack : ∀ p, spec.writable m a p → ¬stack e p :=
    fun p hw hstk => (hadm.stackApart p hstk).2.2 hw
  have hap_mid : ∀ p, Within (a.out + 24) (8 * (128 / custodyGroups m a)) p →
      ∀ k < 8, p ≠ e.cpu.regs.get .rsp + BitVec.ofNat 64 k :=
    stack_slot_apart hbound hwrit_stack (a.out + 24) (8 * (128 / custodyGroups m a))
      (fun p hp => by change Within a.out (listSize m a.out) p; unfold Within at hp ⊢; omega)
  have hap_16 : ∀ p, Within (a.out + 16) 8 p →
      ∀ k < 8, p ≠ e.cpu.regs.get .rsp + BitVec.ofNat 64 k :=
    stack_slot_apart hbound hwrit_stack (a.out + 16) 8
      (fun p hp => by change Within a.out (listSize m a.out) p; unfold Within at hp ⊢; omega)
  have hap_8 : ∀ p, Within (a.out + 8) 8 p →
      ∀ k < 8, p ≠ e.cpu.regs.get .rsp + BitVec.ofNat 64 k :=
    stack_slot_apart hbound hwrit_stack (a.out + 8) 8
      (fun p hp => by change Within a.out (listSize m a.out) p; unfold Within at hp ⊢; omega)
  have hcan_ret : canonical (s_ret.mem.readSize .q (s_ret.regs.get .rsp)) = true := by
    rw [s_ret_mem, s_ret_other .rsp (by decide), he_rsp]
    have h1 : s_end.mem.readSize .q (e.cpu.regs.get .rsp) =
        s19.mem.readSize .q (e.cpu.regs.get .rsp) := by
      apply readSize_q_eq_of_agree
      intro k hk; apply he_out; intro hw; exact hap_mid _ hw k hk rfl
    rw [h1, hmem19, readSize_q_writeSize_q_stack _ _ (a.out + 16) _ hfit16 hap_16,
      readSize_q_writeSize_q_stack _ _ (a.out + 8) _ hfit8 hap_8]
    exact hadm.returnCanonical
  obtain ⟨f, hs_f⟩ : ∃ f : Cpu, f = X86.step i84 s_ret := ⟨_, rfl⟩
  have hstep_f := step_ret s_ret s_ret_ms hcan_ret
  rw [← hs_f] at hstep_f
  obtain ⟨f_ms, f_mem, f_rip, f_df, f_rsp, f_other⟩ := hstep_f
  let preMid := preTr ++ midTr ++ [(e.base + 82#64, i82)]
  let tr := preMid ++ [(e.base + 84#64, i84)]
  have hrun_tail : Run e.fetch s_end [(e.base + 82#64, i82), (e.base + 84#64, i84)] f := by
    rw [← he_rip]; refine .step he_ms hf82 ?_; rw [← hs_s_ret]
    rw [← hrip_ret]; exact hs_f ▸ .step s_ret_ms hf84 (.nil _)
  have hrun : Run e.fetch e.cpu tr f := by
    rw [show tr = (preTr ++ midTr) ++ [(e.base + 82#64, i82), (e.base + 84#64, i84)] by simp [tr, preMid, List.append_assoc]]
    exact run_append (run_append hrun_pre hrun_mid) hrun_tail
  have hpre_nc : ∀ x ∈ preMid, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [preMid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h1 | h2) | rfl
    · exact hpre_nc x h1
    · exact he_nc x h2
    · exact ⟨rfl, rfl⟩
  have hcl : closes 0 tr = true := closes_append_ret hpre_nc rfl
  have hobs_full : observe e.cpu (tr.map Prod.snd) =
      observe e.cpu (preTr.map Prod.snd) ++
      observe s19 (midTr.map Prod.snd) ++
      [(s_end, i82), (s_ret, i84)] := by
    have h1 : tr.map Prod.snd = preTr.map Prod.snd ++ midTr.map Prod.snd ++ [i82, i84] := by
      simp [tr, preMid, List.map_append]
    rw [h1, observe_append, observe_append, List.foldl_append, run_foldl_eq hrun_pre, run_foldl_eq hrun_mid]
    rw [observe, ← hs_s_ret, observe]; rfl
  have hret_filt : ∀ b, dataBytes e b [(s_end, i82), (s_ret, i84)] = [] := fun b => by
    rw [dataBytes_cons_no_access e b s_end i82 rfl]
    have hda := ret_accesses_filtered e s_ret i84 rfl
      (by rw [hbound]; exact Nat.le_refl 8)
      (by rw [hbound]; change 8 < 2 ^ 64; decide)
      (by rw [s_ret_other .rsp (by decide), he_rsp])
    cases b
    · simpa [dataBytes, accessList, accessOf] using hda.1
    · simpa [dataBytes, accessList, accessOf] using hda.2
  have hreads : (project e f tr).reads =
      (expectedReads a (custodyGroups m a) (custodyGroupVal m a)).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    change dataBytes e false (observe e.cpu (tr.map Prod.snd)) = _
    rw [hobs_full, dataBytes_append, dataBytes_append, hpre_reads, he_reads, hret_filt false]
    simp [expectedReads, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, List.filter_append]
  have hwrites : (project e f tr).writes =
      (expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out)).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    change dataBytes e true (observe e.cpu (tr.map Prod.snd)) = _
    rw [hobs_full, dataBytes_append, dataBytes_append, hpre_writes, he_writes, hret_filt true]
    simp [expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
      show ¬(listSize m a.out < 24 + 8 * (128 / custodyGroups m a)) by omega,
      List.filter_append, List.append_nil]
    congr 1
    rw [List.filter_flatMap]
  have hcalls : (project e f tr).calls = [] := by
    change calls e (observe e.cpu (tr.map Prod.snd)) = []
    rw [hobs_full, calls_append, calls_append]
    have hc1 : calls e (observe e.cpu (preTr.map Prod.snd)) = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx; exact (hpre_rsp x hx).2.1
    have hc2 : calls e (observe s19 (midTr.map Prod.snd)) = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx; exact (he_obs x hx).2.1
    have hc3 : calls e [(s_end, i82), (s_ret, i84)] = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    rw [hc1, hc2, hc3]; rfl
  have hstack : (project e f tr).stack ≤ spec.stackBound .x86_64 m a := by
    apply stackUse_le_of_all
    intro x hx
    rw [hobs_full] at hx
    have heq_rsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      rcases List.mem_append.mp hx with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact (hpre_rsp x h1).1
        · exact (he_obs x h2).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl
        · exact he_rsp
        · rw [s_ret_other .rsp (by decide), he_rsp]
    rw [heq_rsp]
    have hsub : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by change (e.cpu.regs.get .rsp + 8#64) - e.cpu.regs.get .rsp = 8#64; rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hsub]; change 8 ≤ stackBytes .x86_64; simp [stackBytes]
  have hreads_ok : ∀ p ∈ (project e f tr).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hreads] at hp
    simp only [expectedReads, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, ↓reduceIte,
      List.mem_filter, List.mem_append] at hp
    rcases hp.1 with (hc | hg) | ho
    · left; right; left
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hc
      rcases hc with ⟨j, hj, rfl⟩
      rw [addr_add_nat (a.config + 296) j (by unfold Fits configSize at hcfg_fit; omega)]
      unfold Within addr at *; dsimp only [configSize]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize at hcfg_fit; omega)]; omega
    · left; left
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hg
      rcases hg with ⟨j, hj, rfl⟩
      exact within_of_add hcg_fit hj
    · left; right; right
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at ho
      rcases ho with ⟨j, hj, rfl⟩
      exact within_of_add hfit_out8 hj
  have hwrites_ok : ∀ p ∈ (project e f tr).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hwrites] at hp
    simp only [expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, ↓reduceIte,
      show ¬(listSize m a.out < 24 + 8 * (128 / custodyGroups m a)) by omega,
      List.mem_filter, List.mem_append, List.mem_flatMap, List.mem_range] at hp
    left
    rcases hp.1 with (h8 | h16) | ⟨j, hj, hpj⟩
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at h8
      rcases h8 with ⟨k, hk, rfl⟩
      rw [addr_add_nat (a.out + 8) k (by unfold Fits at hfit8; omega)]
      change Within a.out (listSize m a.out) (addr (a.out + 8 + k)); unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega)]
      omega
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at h16
      rcases h16 with ⟨k, hk, rfl⟩
      rw [addr_add_nat (a.out + 16) k (by unfold Fits at hfit16; omega)]
      change Within a.out (listSize m a.out) (addr (a.out + 16 + k)); unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit16; omega)]
      omega
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpj
      rcases hpj with ⟨k, hk, rfl⟩
      have hfitj : Fits (a.out + 24 + 8 * j) 8 := by unfold Fits at hout_fit ⊢; omega
      rw [addr_add_nat (a.out + 24 + 8 * j) k (by unfold Fits at hfitj; omega)]
      change Within a.out (listSize m a.out) (addr (a.out + 24 + 8 * j + k)); unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitj; omega)]
      omega
  have hfmem_eq : f.mem = s_end.mem := by rw [f_mem, s_ret_mem]
  have hf_unchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
      f.mem.read p = m p := by
    intro p hnw _ _
    have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) p := by
      intro h; apply hnw; change Within a.out (listSize m a.out) p; unfold Within at h ⊢; omega
    have hnot_16 : ¬Within (a.out + 16) 8 p := by
      intro h; apply hnw; change Within a.out (listSize m a.out) p; unfold Within at h ⊢; omega
    have hnot_8 : ¬Within (a.out + 8) 8 p := by
      intro h; apply hnw; change Within a.out (listSize m a.out) p; unfold Within at h ⊢; omega
    rw [hfmem_eq, he_out p hnot_mid, hmem19,
      writeSize_q_unchanged _ (a.out + 16) _ hfit16 p hnot_16,
      writeSize_q_unchanged _ (a.out + 8) _ hfit8 p hnot_8]
    exact hadm.memory p
  have hf_out_size : HoldsU64 f.mem.read a.out (listSize m a.out) := by
    refine ⟨Mem.u64At_lt m a.out, ?_⟩
    rw [u64At_eq_readLE]
    have hagree : readLE f.mem.read a.out 8 = readLE m a.out 8 := by
      apply readLE_eq_of_agree
      intro k hk
      have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) (addr (a.out + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)] at h; omega
      have hnot_16 : ¬Within (a.out + 16) 8 (addr (a.out + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)] at h; omega
      have hnot_8 : ¬Within (a.out + 8) 8 (addr (a.out + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)] at h; omega
      rw [hfmem_eq, he_out _ hnot_mid, hmem19,
        writeSize_q_unchanged _ (a.out + 16) _ hfit16 _ hnot_16,
        writeSize_q_unchanged _ (a.out + 8) _ hfit8 _ hnot_8]
      exact hadm.memory _
    rw [hagree]; rfl
  have hf_offset : listOffset f.mem.read a.out = 24 := by
    change readLE f.mem.read (a.out + 8) 8 = 24
    have hagree : readLE f.mem.read (a.out + 8) 8 = readLE (s19.mem.read) (a.out + 8) 8 := by
      apply readLE_eq_of_agree
      intro k hk
      have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) (addr (a.out + 8 + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega)] at h; omega
      rw [hfmem_eq, he_out _ hnot_mid]
    have hagree2 : readLE s19.mem.read (a.out + 8) 8 =
        readLE (e.cpu.mem.writeSize .q (addr (a.out + 8)) 0x18#64).read (a.out + 8) 8 := by
      apply readLE_eq_of_agree
      intro k hk
      have hnot_16 : ¬Within (a.out + 16) 8 (addr (a.out + 8 + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit8; omega)] at h; omega
      rw [hmem19]
      exact writeSize_q_unchanged _ (a.out + 16) _ hfit16 _ hnot_16
    rw [hagree, hagree2]; change readLE (e.cpu.mem.writeN (addr (a.out + 8)) _ 8).read (a.out + 8) 8 = _; rw [readLE_write8 _ (a.out + 8) 0x18#64 hfit8]; rfl
  have hf_count : listCount f.mem.read a.out =
      (expectedCols (custodyGroups m a) (custodyGroupVal m a)).length := by
    rw [expectedCols_length]
    change readLE f.mem.read (a.out + 16) 8 = 128 / custodyGroups m a
    have hagree : readLE f.mem.read (a.out + 16) 8 = readLE (s19.mem.read) (a.out + 16) 8 := by
      apply readLE_eq_of_agree
      intro k hk
      have hnot_mid : ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) (addr (a.out + 16 + k)) := by
        intro h; unfold Within addr at h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit16; omega)] at h; omega
      rw [hfmem_eq, he_out _ hnot_mid]
    have hcols_lt : 128 / custodyGroups m a < 2 ^ 64 := by
      have := Nat.div_le_self 128 (custodyGroups m a); omega
    rw [hagree, hmem19]; change readLE ((e.cpu.mem.writeSize .q (addr (a.out + 8)) 0x18#64).writeN (addr (a.out + 16)) _ 8).read (a.out + 16) 8 = _; rw [readLE_write8 _ (a.out + 16) _ hfit16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcols_lt]
  have hf_entries : ∀ i : Fin (expectedCols (custodyGroups m a) (custodyGroupVal m a)).length,
      HoldsU64 f.mem.read (a.out + 24 + 8 * i.val)
        (expectedCols (custodyGroups m a) (custodyGroupVal m a))[i] := by
    intro ⟨ival, hilt⟩
    have hilt' : ival < 128 / custodyGroups m a := by rw [expectedCols_length] at hilt; exact hilt
    change HoldsU64 f.mem.read (a.out + 24 + 8 * ival) (expectedCols (custodyGroups m a) (custodyGroupVal m a))[ival]; rw [expectedCols_getElem ival hilt']
    have hval_lt : custodyGroups m a * ival + custodyGroupVal m a < 2 ^ 64 := by
      have := expectedCols_lt hlt (by
        simp only [expectedCols, List.mem_map, List.mem_range]; exact ⟨ival, hilt', rfl⟩)
      omega
    refine ⟨hval_lt, ?_⟩
    change readLE f.mem.read (a.out + 24 + 8 * ival) 8 = _
    rw [hfmem_eq]
    exact he_vals ⟨ival, hilt'⟩
  have hstatus : (project e f tr).status = Status.OK := by
    change (f.regs.get .rax).toNat = 0
    rw [f_other .rax (by decide), s_ret_rax]; rfl
  have hsteps_eq : (project e f tr).steps =
      expectedSteps (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
    change tr.length = _
    have htrlen : tr.length = 21 + 5 * (128 / custodyGroups m a) := by
      simp [tr, preMid, hpre_len, he_len]; omega
    rw [htrlen]
    simp [expectedSteps, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
      show ¬(listSize m a.out < 24) by omega, hsmall]
  refine ⟨f, tr, hrun, hcl, ?_, ?_, hreads, hwrites, hcalls, hsteps_eq⟩
  · refine
      { result := (result_ok hlt hlarge).mpr ⟨hstatus, hf_out_size, hf_offset, hf_count, hf_entries⟩
        writes := hwrites_ok
        reads := hreads_ok
        unchanged := hf_unchanged
        rollback := fun hst _ _ => absurd hstatus hst
        noFailedEffects := fun hst => absurd hstatus hst
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := hstack
        steps := by
          rw [hsteps_eq]
          simp [expectedSteps, stepBound, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
            show ¬(listSize m a.out < 24) by omega, hsmall]
          have := Nat.div_le_self 128 (custodyGroups m a)
          omega
        effects := rfl }
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [f_rip, s_ret_mem, s_ret_other .rsp (by decide), he_rsp]
      have h1 : s_end.mem.readSize .q (e.cpu.regs.get .rsp) =
          s19.mem.readSize .q (e.cpu.regs.get .rsp) := by
        apply readSize_q_eq_of_agree
        intro k hk; apply he_out; intro hw; exact hap_mid _ hw k hk rfl
      rw [h1, hmem19, readSize_q_writeSize_q_stack _ _ (a.out + 16) _ hfit16 hap_16,
        readSize_q_writeSize_q_stack _ _ (a.out + 8) _ hfit8 hap_8]
    · rw [f_rsp, s_ret_other .rsp (by decide), he_rsp]; rfl
    · intro g hg
      have hne : g ≠ .rsp ∧ g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [f_other g hne.1, s_ret_other g hne.2, he_pres g hg]
    · rw [f_df, s_ret_df, he_df]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads = (expectedReads a (custodyGroups m a) (custodyGroupVal m a)).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes = (expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out)).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).steps = expectedSteps (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out) := by
  rcases hent with ⟨hfork, hcg_al, hcg_fit, hcfg_al, hcfg_fit, hout_al, hout_ge8, hout_fit, hap_cg, hap_cfg⟩
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := hfix.2.2.1 ▸ hadm.loaded
  have hrip0 : e.cpu.rip = e.base + 0#64 := by
    rw [hadm.pc, hfix.2.2.2.1]
  have hlive0 : e.cpu.ms = none := hadm.live
  have hdf0 : e.cpu.flags.df = false := hadm.direction
  have hrdi0 : e.cpu.regs.get .rdi = addr a.custodyGroup := hadm.argValues 0 (by simp [argsList, ComputeColumnsForCustodyGroup.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.config := hadm.argValues 1 (by simp [argsList, ComputeColumnsForCustodyGroup.argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out := hadm.argValues 2 (by simp [argsList, ComputeColumnsForCustodyGroup.argsList])
  have hfit_cfg_field : Fits (a.config + 296) 8 := by
    dsimp [Fits, configSize] at hcfg_fit ⊢; omega
  have hcfg_addr : e.cpu.regs.get .rsi + 0x128#64 = addr (a.config + 296) := by
    rw [hrsi0, addr_add_nat a.config 296 (by dsimp [Fits, configSize] at hcfg_fit; omega)]
  have hrcx_val : e.cpu.mem.readSize .q (e.cpu.regs.get .rsi + 0x128#64) =
      BitVec.ofNat 64 (custodyGroups m a) := by
    rw [hcfg_addr]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.config + 296) hadm.memory hfit_cfg_field
  have hr8_val : e.cpu.mem.readSize .q (e.cpu.regs.get .rdi) =
      BitVec.ofNat 64 (custodyGroupVal m a) := by
    rw [hrdi0]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.custodyGroup hadm.memory hcg_fit
  -- Step 0: i0 @ 0
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload0 hrip0 rfl (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs_s1⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hstep_s1 := step_i0 e.cpu hlive0
  rw [← hs_s1] at hstep_s1
  obtain ⟨s1_ms, s1_mem, s1_rip, s1_df, s1_rcx, s1_other⟩ := hstep_s1
  have hrip1 : s1.rip = e.base + 7#64 := by rw [s1_rip, hrip0, BitVec.add_assoc]; congr 1
  -- Step 1: i7 @ 7
  have hf7 : e.fetch s1 = some i7 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 7 i7 (s1_mem ▸ hload0) hrip1 rfl (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs_s2⟩ : ∃ s2 : Cpu, s2 = X86.step i7 s1 := ⟨_, rfl⟩
  have hstep_s2 := step_i7 s1 s1_ms
  rw [← hs_s2] at hstep_s2
  obtain ⟨s2_ms, s2_mem, s2_rip, s2_df, s2_r8, s2_other⟩ := hstep_s2
  have hrip2 : s2.rip = e.base + 10#64 := by rw [s2_rip, hrip1, BitVec.add_assoc]; congr 1
  -- Step 2: i10 @ 10
  have hf10 : e.fetch s2 = some i10 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 10 i10 (s2_mem ▸ s1_mem ▸ hload0) hrip2 rfl (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs_s3⟩ : ∃ s3 : Cpu, s3 = X86.step i10 s2 := ⟨_, rfl⟩
  have hstep_s3 := step_i10 s2 s2_ms
  rw [← hs_s3] at hstep_s3
  obtain ⟨s3_ms, s3_mem, s3_rip, s3_df, s3_cf, s3_regs⟩ := hstep_s3
  have hrip3 : s3.rip = e.base + 13#64 := by rw [s3_rip, hrip2, BitVec.add_assoc]; congr 1
  have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 (custodyGroups m a) := by
    rw [s2_other .rcx (by decide), s1_rcx, hrcx_val]
  have hs2_r8 : s2.regs.get .r8 = BitVec.ofNat 64 (custodyGroupVal m a) := by
    rw [s2_r8, s1_mem, s1_other .rdi (by decide), hr8_val]
  have hcf3 : s3.flags.cf = decide (custodyGroupVal m a < custodyGroups m a) := by
    rw [s3_cf, s2_r8, s2_other .rcx (by decide), s1_rcx, s1_mem, s1_other .rdi (by decide),
      hrcx_val, hr8_val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (custodyGroupVal_lt m a), Nat.mod_eq_of_lt (custodyGroups_lt m a)]
  -- Step 3: i13 @ 13 (jae +0x46 -> 85)
  have hcan85 : s3.flags.cf = false → canonical (s3.rip + 2#64 + 0x46#64) = true := by
    intro _
    have ht : s3.rip + 2#64 + 0x46#64 = e.base + 85#64 := by rw [hrip3]; simp only [BitVec.add_assoc]; congr 1
    rw [ht]
    exact bytesLoaded_canonical_at hload0 85 (by rw [bytes0_size]; decide)
  have hf13 : e.fetch s3 = some i13 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base s3 13 i13 (s3_mem ▸ s2_mem ▸ s1_mem ▸ hload0) hrip3 rfl (by rw [bytes0_size]; decide)
  obtain ⟨s4, hs_s4⟩ : ∃ s4 : Cpu, s4 = X86.step i13 s3 := ⟨_, rfl⟩
  have hstep_s4 := step_jcc_ae 0x46#64 2 s3 s3_ms hcan85
  rw [← hs_s4] at hstep_s4
  obtain ⟨s4_ms, s4_mem, s4_rip, s4_df, s4_regs⟩ := hstep_s4
  have hmem4 : s4.mem = e.cpu.mem := by rw [s4_mem, s3_mem, s2_mem, s1_mem]
  have hregs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [s4_regs, s3_regs, s2_other .rsp (by decide), s1_other .rsp (by decide)]
  have hregs4_rdx : s4.regs.get .rdx = addr a.out := by
    rw [s4_regs, s3_regs, s2_other .rdx (by decide), s1_other .rdx (by decide), hrdx0]
  have hregs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (custodyGroups m a) := by
    rw [s4_regs, s3_regs, hs2_rcx]
  have hregs4_r8 : s4.regs.get .r8 = BitVec.ofNat 64 (custodyGroupVal m a) := by
    rw [s4_regs, s3_regs, hs2_r8]
  have hpres4 : ∀ g, g ∈ sysvCalleeSaved → s4.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : g ≠ .rcx ∧ g ≠ .r8 := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [s4_regs, s3_regs, s2_other g hne.2, s1_other g hne.1]
  have hacc0 : dataAccesses i0 e.cpu = some [⟨false, addr (a.config + 296), 8⟩] := by
    change dataAccesses ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := 0x128#64 }), 7⟩ e.cpu = _
    simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, hcfg_addr]
  have hacc7 : dataAccesses i7 s1 = some [⟨false, addr a.custodyGroup, 8⟩] := by
    change dataAccesses ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩ s1 = _
    simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, s1_other .rdi (by decide), hrdi0]
  have hacc10 : dataAccesses i10 s2 = some [] := rfl
  have hacc13 : dataAccesses i13 s3 = some [] := rfl
  by_cases hlt : custodyGroupVal m a < custodyGroups m a
  · -- Branch: custodyGroupVal < custodyGroups
    have hcf_true : s3.flags.cf = true := by rw [hcf3]; exact decide_eq_true hlt
    have hrip4 : s4.rip = e.base + 15#64 := by
      rw [s4_rip]; simp only [hcf_true, Bool.true_eq_false, ↓reduceIte]; rw [hrip3, BitVec.add_assoc]; congr 1
    -- Step 4: i15 @ 15
    have hf15 : e.fetch s4 = some i15 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 15 i15 (hmem4 ▸ hload0) hrip4 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs_s5⟩ : ∃ s5 : Cpu, s5 = X86.step i15 s4 := ⟨_, rfl⟩
    have hstep_s5 := step_i15 s4 s4_ms
    rw [← hs_s5] at hstep_s5
    obtain ⟨s5_ms, s5_mem, s5_rip, s5_df, s5_r9, s5_other⟩ := hstep_s5
    have hrip5 : s5.rip = e.base + 18#64 := by rw [s5_rip, hrip4, BitVec.add_assoc]; congr 1
    -- Step 5: i18 @ 18
    have hf18 : e.fetch s5 = some i18 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s5 18 i18 (s5_mem ▸ hmem4 ▸ hload0) hrip5 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s6, hs_s6⟩ : ∃ s6 : Cpu, s6 = X86.step i18 s5 := ⟨_, rfl⟩
    have hstep_s6 := step_mov_d_imm .rax 0x80#64 5 s5 s5_ms (by decide)
    rw [← hs_s6] at hstep_s6
    obtain ⟨s6_ms, s6_mem, s6_rip, s6_df, s6_rax, s6_other⟩ := hstep_s6
    have hrip6 : s6.rip = e.base + 23#64 := by rw [s6_rip, hrip5, BitVec.add_assoc]; congr 1
    -- Step 6: i23 @ 23
    have hf23 : e.fetch s6 = some i23 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s6 23 i23 (s6_mem ▸ s5_mem ▸ hmem4 ▸ hload0) hrip6 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s7, hs_s7⟩ : ∃ s7 : Cpu, s7 = X86.step i23 s6 := ⟨_, rfl⟩
    have hstep_s7 := step_xor_zero_d .rdx 2 s6 s6_ms
    rw [← hs_s7] at hstep_s7
    obtain ⟨s7_ms, s7_mem, s7_rip, s7_df, s7_rdx, s7_other⟩ := hstep_s7
    have hrip7 : s7.rip = e.base + 25#64 := by rw [s7_rip, hrip6, BitVec.add_assoc]; congr 1
    -- Step 7: i25 @ 25 (div %rcx)
    have hrcx7 : s7.regs.get .rcx = BitVec.ofNat 64 (custodyGroups m a) := by
      rw [s7_other .rcx (by decide), s6_other .rcx (by decide), s5_other .rcx (by decide), hregs4_rcx]
    have hrcx7_nz : s7.regs.get .rcx ≠ 0#64 := by
      rw [hrcx7]
      intro h0
      have ht := congrArg BitVec.toNat h0
      have h0n : (0#64 : Val).toNat = 0 := rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (custodyGroups_lt m a), h0n] at ht
      omega
    have hrax7 : s7.regs.get .rax = 128#64 := by
      rw [s7_other .rax (by decide), s6_rax]
    have hf25 : e.fetch s7 = some i25 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s7 25 i25 (s7_mem ▸ s6_mem ▸ s5_mem ▸ hmem4 ▸ hload0) hrip7 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s8, hs_s8⟩ : ∃ s8 : Cpu, s8 = X86.step i25 s7 := ⟨_, rfl⟩
    have hstep_s8 := step_i25 s7 s7_ms s7_rdx hrcx7_nz
    rw [← hs_s8] at hstep_s8
    obtain ⟨s8_ms, s8_mem, s8_rip, s8_df, s8_rax, _, s8_other⟩ := hstep_s8
    have hrip8 : s8.rip = e.base + 28#64 := by rw [s8_rip, hrip7, BitVec.add_assoc]; congr 1
    have hrax8_val : s8.regs.get .rax = BitVec.ofNat 64 (128 / custodyGroups m a) := by
      have h128 : (128#64 : Val).toNat = 128 := rfl
      rw [s8_rax, hrax7, hrcx7, h128, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (custodyGroups_lt m a)]
    have hr9_8 : s8.regs.get .r9 = addr a.out := by
      rw [s8_other .r9 (by decide) (by decide), s7_other .r9 (by decide), s6_other .r9 (by decide),
        s5_r9, hregs4_rdx]
    -- Step 8: i28 @ 28
    have hf28 : e.fetch s8 = some i28 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s8 28 i28 (s8_mem ▸ s7_mem ▸ s6_mem ▸ s5_mem ▸ hmem4 ▸ hload0) hrip8 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s9, hs_s9⟩ : ∃ s9 : Cpu, s9 = X86.step i28 s8 := ⟨_, rfl⟩
    have hstep_s9 := step_i28 s8 s8_ms
    rw [← hs_s9] at hstep_s9
    obtain ⟨s9_ms, s9_mem, s9_rip, s9_df, s9_rdx, s9_other⟩ := hstep_s9
    have hrip9 : s9.rip = e.base + 31#64 := by rw [s9_rip, hrip8, BitVec.add_assoc]; congr 1
    have hfit_out8 : Fits a.out 8 := by unfold Fits at hout_fit ⊢; omega
    have hmem9 : s9.mem = e.cpu.mem := by rw [s9_mem, s8_mem, s7_mem, s6_mem, s5_mem, hmem4]
    have hrdx9_val : s9.regs.get .rdx = BitVec.ofNat 64 (listSize m a.out) := by
      rw [s9_rdx, hr9_8, s8_mem, s7_mem, s6_mem, s5_mem, hmem4]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.out hadm.memory hfit_out8
    -- Step 9: i31 @ 31 (sub $0x18, %rdx)
    have hf31 : e.fetch s9 = some i31 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s9 31 i31 (hmem9 ▸ hload0) hrip9 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s10, hs_s10⟩ : ∃ s10 : Cpu, s10 = X86.step i31 s9 := ⟨_, rfl⟩
    have hstep_s10 := step_i31 s9 s9_ms
    rw [← hs_s10] at hstep_s10
    obtain ⟨s10_ms, s10_mem, s10_rip, s10_df, s10_cf, s10_rdx, s10_other⟩ := hstep_s10
    have hrip10 : s10.rip = e.base + 35#64 := by rw [s10_rip, hrip9, BitVec.add_assoc]; congr 1
    have hcf10 : s10.flags.cf = decide (listSize m a.out < 24) := by
      have hls_lt : listSize m a.out < 2 ^ 64 := by simpa [listSize, UInt64.size] using Mem.u64At_lt m a.out
      rw [s10_cf, hrdx9_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hls_lt]
    -- Step 10: i35 @ 35 (jb +0x36 -> 91)
    have hcan91 : s10.flags.cf = true → canonical (s10.rip + 2#64 + 0x36#64) = true := by
      intro _
      have ht : s10.rip + 2#64 + 0x36#64 = e.base + 91#64 := by rw [hrip10]; simp only [BitVec.add_assoc]; congr 1
      rw [ht]
      exact bytesLoaded_canonical_at hload0 91 (by rw [bytes0_size]; decide)
    have hf35 : e.fetch s10 = some i35 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s10 35 i35 (s10_mem ▸ hmem9 ▸ hload0) hrip10 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s11, hs_s11⟩ : ∃ s11 : Cpu, s11 = X86.step i35 s10 := ⟨_, rfl⟩
    have hstep_s11 := step_jcc_b 0x36#64 2 s10 s10_ms hcan91
    rw [← hs_s11] at hstep_s11
    obtain ⟨s11_ms, s11_mem, s11_rip, s11_df, s11_regs⟩ := hstep_s11
    have hmem11 : s11.mem = e.cpu.mem := by rw [s11_mem, s10_mem, hmem9]
    have hpres11 : ∀ g, g ∈ sysvCalleeSaved → s11.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne : g ≠ .r9 ∧ g ≠ .rax ∧ g ≠ .rdx := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [s11_regs, s10_other g hne.2.2, s9_other g hne.2.2,
        s8_other g hne.2.1 hne.2.2, s7_other g hne.2.2, s6_other g hne.2.1,
        s5_other g hne.1, hpres4 g hg]
    have hrsp11 : s11.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [s11_regs, s10_other .rsp (by decide), s9_other .rsp (by decide),
        s8_other .rsp (by decide) (by decide), s7_other .rsp (by decide),
        s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
    have hacc15 : dataAccesses i15 s4 = some [] := rfl
    have hacc18 : dataAccesses i18 s5 = some [] := rfl
    have hacc23 : dataAccesses i23 s6 = some [] := rfl
    have hacc25 : dataAccesses i25 s7 = some [] := rfl
    have hacc28 : dataAccesses i28 s8 = some [⟨false, addr a.out, 8⟩] := by
      change dataAccesses ⟨.mov .q (.reg .rdx) (.mem { base := some .r9 }), 3⟩ s8 = _
      simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, hr9_8]
    have hacc31 : dataAccesses i31 s9 = some [] := rfl
    have hacc35 : dataAccesses i35 s10 = some [] := rfl
    by_cases hlt24 : listSize m a.out < 24
    · -- Branch: listSize < 24 -> BUFFER_TOO_SMALL (13 steps)
      have hcf_true10 : s10.flags.cf = true := by rw [hcf10]; exact decide_eq_true hlt24
      have hrip11 : s11.rip = e.base + 91#64 := by
        rw [s11_rip]; simp only [hcf_true10, ↓reduceIte]; rw [hrip10]; simp only [BitVec.add_assoc]; congr 1
      have hf91 : e.fetch s11 = some i91 := by
        rw [hfix.2.1]
        exact fetchAt_of_loaded bytes0 instrAt e.base s11 91 i91 (hmem11 ▸ hload0) hrip11 rfl (by rw [bytes0_size]; decide)
      obtain ⟨s12, hs_s12⟩ : ∃ s12 : Cpu, s12 = X86.step i91 s11 := ⟨_, rfl⟩
      have hstep_s12 := step_mov_d_imm .rax 1#64 5 s11 s11_ms (by decide)
      rw [← hs_s12] at hstep_s12
      obtain ⟨s12_ms, s12_mem, s12_rip, s12_df, s12_rax, s12_other⟩ := hstep_s12
      have hrip12 : s12.rip = e.base + 96#64 := by
        rw [s12_rip, hrip11, BitVec.add_assoc]; congr 1
      have hf96 : e.fetch s12 = some i96 := by
        rw [hfix.2.1]
        exact fetchAt_of_loaded bytes0 instrAt e.base s12 96 i96 (s12_mem ▸ hmem11 ▸ hload0) hrip12 rfl (by rw [bytes0_size]; decide)
      have hcan_ret : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
        rw [s12_mem, hmem11, s12_other .rsp (by decide), hrsp11]
        exact hadm.returnCanonical
      obtain ⟨f, hs_f⟩ : ∃ f : Cpu, f = X86.step i96 s12 := ⟨_, rfl⟩
      have hstep_f := step_ret s12 s12_ms hcan_ret
      rw [← hs_f] at hstep_f
      obtain ⟨f_ms, f_mem, f_rip, f_df, f_rsp, f_other⟩ := hstep_f
      let tr :=
        [(e.base + 0#64, i0), (e.base + 7#64, i7), (e.base + 10#64, i10), (e.base + 13#64, i13),
         (e.base + 15#64, i15), (e.base + 18#64, i18), (e.base + 23#64, i23), (e.base + 25#64, i25),
         (e.base + 28#64, i28), (e.base + 31#64, i31), (e.base + 35#64, i35), (e.base + 91#64, i91),
         (e.base + 96#64, i96)]
      have hrun : Run e.fetch e.cpu tr f := by
        dsimp only [tr]
        rw [← hrip0]; refine .step hadm.live hf0 ?_; rw [← hs_s1]
        rw [← hrip1]; refine .step s1_ms hf7 ?_; rw [← hs_s2]
        rw [← hrip2]; refine .step s2_ms hf10 ?_; rw [← hs_s3]
        rw [← hrip3]; refine .step s3_ms hf13 ?_; rw [← hs_s4]
        rw [← hrip4]; refine .step s4_ms hf15 ?_; rw [← hs_s5]
        rw [← hrip5]; refine .step s5_ms hf18 ?_; rw [← hs_s6]
        rw [← hrip6]; refine .step s6_ms hf23 ?_; rw [← hs_s7]
        rw [← hrip7]; refine .step s7_ms hf25 ?_; rw [← hs_s8]
        rw [← hrip8]; refine .step s8_ms hf28 ?_; rw [← hs_s9]
        rw [← hrip9]; refine .step s9_ms hf31 ?_; rw [← hs_s10]
        rw [← hrip10]; refine .step s10_ms hf35 ?_; rw [← hs_s11]
        rw [← hrip11]; refine .step s11_ms hf91 ?_; rw [← hs_s12]
        rw [← hrip12]; exact hs_f ▸ .step s12_ms hf96 (.nil _)
      have hcl : closes 0 tr = true := by simp [tr, closes, isCall, isReturn]
      have hfmem : f.mem = e.cpu.mem := by rw [f_mem, s12_mem, hmem11]
      have hf_after : ∀ p, f.mem.read p = m p := fun p => by rw [hfmem]; exact hadm.memory p
      have hobs : observe e.cpu (tr.map Prod.snd) =
          [(e.cpu, i0), (s1, i7), (s2, i10), (s3, i13), (s4, i15), (s5, i18),
           (s6, i23), (s7, i25), (s8, i28), (s9, i31), (s10, i35), (s11, i91), (s12, i96)] := by dsimp only [tr, List.map]; rw [observe, ← hs_s1, observe, ← hs_s2, observe, ← hs_s3, observe, ← hs_s4, observe, ← hs_s5, observe, ← hs_s6, observe, ← hs_s7, observe, ← hs_s8, observe, ← hs_s9, observe, ← hs_s10, observe, ← hs_s11, observe, ← hs_s12, observe]; rfl
      have hret_filt : ∀ b, dataBytes e b [(s12, i96)] = [] := fun b => by
        have hda := ret_accesses_filtered e s12 i96 rfl
          (by rw [hbound]; exact Nat.le_refl 8)
          (by rw [hbound]; change 8 < 2 ^ 64; decide)
          (by rw [s12_other .rsp (by decide), hrsp11])
        cases b
        · simpa [dataBytes, accessList, accessOf] using hda.1
        · simpa [dataBytes, accessList, accessOf] using hda.2
      have hreads : (project e f tr).reads =
          (expectedReads a (custodyGroups m a) (custodyGroupVal m a)).filter
            (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        change dataBytes e false (observe e.cpu (tr.map Prod.snd)) = _
        rw [hobs, dataBytes_cons_access e false e.cpu i0 _ hacc0,
          dataBytes_cons_access e false s1 i7 _ hacc7,
          dataBytes_cons_no_access e false s2 i10 hacc10,
          dataBytes_cons_no_access e false s3 i13 hacc13,
          dataBytes_cons_no_access e false s4 i15 hacc15,
          dataBytes_cons_no_access e false s5 i18 hacc18,
          dataBytes_cons_no_access e false s6 i23 hacc23,
          dataBytes_cons_no_access e false s7 i25 hacc25,
          dataBytes_cons_access e false s8 i28 _ hacc28,
          dataBytes_cons_no_access e false s9 i31 hacc31,
          dataBytes_cons_no_access e false s10 i35 hacc35,
          dataBytes_cons_no_access e false s11 i91 rfl, hret_filt false]
        simp [expectedReads, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, List.filter_append]
      have hwrites : (project e f tr).writes =
          (expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out)).filter
            (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        change dataBytes e true (observe e.cpu (tr.map Prod.snd)) = _
        rw [hobs, dataBytes_cons_access e true e.cpu i0 _ hacc0,
          dataBytes_cons_access e true s1 i7 _ hacc7,
          dataBytes_cons_no_access e true s2 i10 hacc10,
          dataBytes_cons_no_access e true s3 i13 hacc13,
          dataBytes_cons_no_access e true s4 i15 hacc15,
          dataBytes_cons_no_access e true s5 i18 hacc18,
          dataBytes_cons_no_access e true s6 i23 hacc23,
          dataBytes_cons_no_access e true s7 i25 hacc25,
          dataBytes_cons_access e true s8 i28 _ hacc28,
          dataBytes_cons_no_access e true s9 i31 hacc31,
          dataBytes_cons_no_access e true s10 i35 hacc35,
          dataBytes_cons_no_access e true s11 i91 rfl, hret_filt true]
        simp [expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega,
          show listSize m a.out < 24 + 8 * (128 / custodyGroups m a) by omega]
      have hcalls : (project e f tr).calls = [] := by
        apply calls_eq_nil_of_no_call
        intro x hx; rw [hobs] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hstack : (project e f tr).stack ≤ spec.stackBound .x86_64 m a := by
        apply stackUse_le_of_all
        intro x hx; rw [hobs] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have heq_rsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · exact s1_other .rsp (by decide)
          · rw [s2_other .rsp (by decide), s1_other .rsp (by decide)]
          · rw [s3_regs, s2_other .rsp (by decide), s1_other .rsp (by decide)]
          · exact hregs4_rsp
          · rw [s5_other .rsp (by decide), hregs4_rsp]
          · rw [s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
          · rw [s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
          · rw [s8_other .rsp (by decide) (by decide), s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
          · rw [s9_other .rsp (by decide), s8_other .rsp (by decide) (by decide), s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
          · rw [s10_other .rsp (by decide), s9_other .rsp (by decide), s8_other .rsp (by decide) (by decide), s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
          · exact hrsp11
          · rw [s12_other .rsp (by decide), hrsp11]
        rw [heq_rsp]
        have hsub : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by change (e.cpu.regs.get .rsp + 8#64) - e.cpu.regs.get .rsp = 8#64; rw [BitVec.add_comm, BitVec.add_sub_cancel]
        rw [hsub]; change 8 ≤ stackBytes .x86_64; simp [stackBytes]
      have hreads_ok : ∀ p ∈ (project e f tr).reads,
          spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
        intro p hp
        rw [hreads] at hp
        simp only [expectedReads, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, ↓reduceIte,
          List.mem_filter, List.mem_append] at hp
        rcases hp.1 with (hc | hg) | ho
        · left; right; left
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hc
          rcases hc with ⟨j, hj, rfl⟩
          rw [addr_add_nat (a.config + 296) j (by unfold Fits configSize at hcfg_fit; omega)]
          unfold Within addr at *; dsimp only [configSize]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize at hcfg_fit; omega)]; omega
        · left; left
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hg
          rcases hg with ⟨j, hj, rfl⟩
          exact within_of_add hcg_fit hj
        · left; right; right
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at ho
          rcases ho with ⟨j, hj, rfl⟩
          exact within_of_add hfit_out8 hj
      have hstatus : (project e f tr).status = Status.BUFFER_TOO_SMALL := by
        change (f.regs.get .rax).toNat = 1
        rw [f_other .rax (by decide), s12_rax]; rfl
      refine ⟨f, tr, hrun, hcl, ?_, ?_, hreads, hwrites, hcalls, ?_⟩
      · refine
          { result := (result_tooSmall hlt (by omega)).mpr hstatus
            writes := fun p hp => by rw [hwrites] at hp; simp [expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, show listSize m a.out < 24 + 8 * (128 / custodyGroups m a) by omega] at hp
            reads := hreads_ok
            unchanged := fun p _ _ _ => hf_after p
            rollback := fun _ p hst => by cases hst
            noFailedEffects := fun _ => rfl
            calls := fun c hc => by rw [hcalls] at hc; cases hc
            stack := hstack
            steps := by change tr.length ≤ stepBound m a; dsimp only [tr]; simp [stepBound]
            effects := rfl }
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [f_rip, s12_mem, hmem11, s12_other .rsp (by decide), hrsp11]
        · rw [f_rsp, s12_other .rsp (by decide), hrsp11]; rfl
        · intro g hg
          have hne : g ≠ .rsp ∧ g ≠ .rax := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [f_other g hne.1, s12_other g hne.2, hpres11 g hg]
        · rw [f_df, s12_df, s11_df, s10_df, s9_df, s8_df, s7_df, s6_df, s5_df, s4_df, s3_df, s2_df, s1_df, hdf0]
      · simp [expectedSteps, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hlt24]; rfl
    · -- Branch: 24 ≤ listSize m a.out
      have hge24 : 24 ≤ listSize m a.out := Nat.le_of_not_lt hlt24
      have hcf_false10 : s10.flags.cf = false := by
        rw [hcf10]; exact decide_eq_false hlt24
      have hrip11 : s11.rip = e.base + 37#64 := by
        rw [s11_rip]; simp only [hcf_false10, Bool.false_eq_true, ↓reduceIte]; rw [hrip10, BitVec.add_assoc]; congr 1
      have hrdx11 : s11.regs.get .rdx = BitVec.ofNat 64 (listSize m a.out - 24) := by
        rw [s11_regs, s10_rdx, hrdx9_val]
        have hlt64 : listSize m a.out < 2 ^ 64 := by simpa [listSize, UInt64.size] using Mem.u64At_lt m a.out
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega : listSize m a.out - 24 < 2 ^ 64)]
        omega
      have hrax11 : s11.regs.get .rax = BitVec.ofNat 64 (128 / custodyGroups m a) := by
        rw [s11_regs, s10_other .rax (by decide), s9_other .rax (by decide), hrax8_val]
      -- Step 11: i37 @ 37 (shr $3, %rdx)
      have hf37 : e.fetch s11 = some i37 := by
        rw [hfix.2.1]
        exact fetchAt_of_loaded bytes0 instrAt e.base s11 37 i37 (hmem11 ▸ hload0) hrip11 rfl (by rw [bytes0_size]; decide)
      obtain ⟨s12, hs_s12⟩ : ∃ s12 : Cpu, s12 = X86.step i37 s11 := ⟨_, rfl⟩
      have hstep_s12 := step_i37 s11 s11_ms
      rw [← hs_s12] at hstep_s12
      obtain ⟨s12_ms, s12_mem, s12_rip, s12_df, s12_rdx, s12_other⟩ := hstep_s12
      have hrip12 : s12.rip = e.base + 41#64 := by rw [s12_rip, hrip11, BitVec.add_assoc]; congr 1
      have hrdx12 : s12.regs.get .rdx = BitVec.ofNat 64 ((listSize m a.out - 24) / 8) := by
        rw [s12_rdx, hrdx11]
        apply BitVec.eq_of_toNat_eq
        have hlt64 : listSize m a.out < 2 ^ 64 := by simpa [listSize, UInt64.size] using Mem.u64At_lt m a.out
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : listSize m a.out - 24 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (listSize m a.out - 24) / 8 < 2 ^ 64),
          Nat.shiftRight_eq_div_pow]
      -- Step 12: i41 @ 41 (cmp %rdx, %rax)
      have hf41 : e.fetch s12 = some i41 := by
        rw [hfix.2.1]
        exact fetchAt_of_loaded bytes0 instrAt e.base s12 41 i41 (s12_mem ▸ hmem11 ▸ hload0) hrip12 rfl (by rw [bytes0_size]; decide)
      obtain ⟨s13, hs_s13⟩ : ∃ s13 : Cpu, s13 = X86.step i41 s12 := ⟨_, rfl⟩
      have hstep_s13 := step_i41 s12 s12_ms
      rw [← hs_s13] at hstep_s13
      obtain ⟨s13_ms, s13_mem, s13_rip, s13_df, s13_cf, s13_zf, s13_regs⟩ := hstep_s13
      have hrip13 : s13.rip = e.base + 44#64 := by rw [s13_rip, hrip12, BitVec.add_assoc]; congr 1
      have hrax12 : s12.regs.get .rax = BitVec.ofNat 64 (128 / custodyGroups m a) := by
        rw [s12_other .rax (by decide), hrax11]
      have hcond13 : (s13.flags.cf = false ∧ s13.flags.zf = false) ↔
          (listSize m a.out - 24) / 8 < 128 / custodyGroups m a := by
        have hcols_lt : 128 / custodyGroups m a < 2 ^ 64 := by
          have := Nat.div_le_self 128 (custodyGroups m a); omega
        have hcap_lt : (listSize m a.out - 24) / 8 < 2 ^ 64 := by
          have : listSize m a.out < 2 ^ 64 := by simpa [listSize, UInt64.size] using Mem.u64At_lt m a.out
          omega
        rw [s13_cf, s13_zf, hrax12, hrdx12]
        have hnat1 : (BitVec.ofNat 64 (128 / custodyGroups m a)).toNat = 128 / custodyGroups m a := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcols_lt]
        have hnat2 : (BitVec.ofNat 64 ((listSize m a.out - 24) / 8)).toNat = (listSize m a.out - 24) / 8 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
        rw [hnat1, hnat2]
        constructor
        · rintro ⟨h1, h2⟩
          have hnlt : ¬(128 / custodyGroups m a < (listSize m a.out - 24) / 8) := by
            intro hc; simp [hc] at h1
          have hne : BitVec.ofNat 64 (128 / custodyGroups m a) ≠ BitVec.ofNat 64 ((listSize m a.out - 24) / 8) := by
            intro heq
            have hsub : BitVec.ofNat 64 (128 / custodyGroups m a) - BitVec.ofNat 64 ((listSize m a.out - 24) / 8) = 0#64 := by
              rw [heq, BitVec.sub_self]
            simp [hsub] at h2
          have hne_nat : 128 / custodyGroups m a ≠ (listSize m a.out - 24) / 8 := by
            intro heq; apply hne; rw [heq]
          omega
        · intro hlt_cap
          refine ⟨by simp [show ¬(128 / custodyGroups m a < (listSize m a.out - 24) / 8) by omega], ?_⟩
          simp only [beq_eq_false_iff_ne]
          intro heq
          have hadd := congrArg (· + BitVec.ofNat 64 ((listSize m a.out - 24) / 8)) heq
          rw [BitVec.sub_add_cancel, BitVec.zero_add] at hadd
          have htn := congrArg BitVec.toNat hadd
          rw [hnat1, hnat2] at htn
          omega
      -- Step 13: i44 @ 44 (ja +0x2d -> 91)
      have hcan91' : (s13.flags.cf = false ∧ s13.flags.zf = false) → canonical (s13.rip + 2#64 + 0x2d#64) = true := by
        intro _
        have ht : s13.rip + 2#64 + 0x2d#64 = e.base + 91#64 := by rw [hrip13]; simp only [BitVec.add_assoc]; congr 1
        rw [ht]
        exact bytesLoaded_canonical_at hload0 91 (by rw [bytes0_size]; decide)
      have hf44 : e.fetch s13 = some i44 := by
        rw [hfix.2.1]
        exact fetchAt_of_loaded bytes0 instrAt e.base s13 44 i44 (s13_mem ▸ s12_mem ▸ hmem11 ▸ hload0) hrip13 rfl (by rw [bytes0_size]; decide)
      obtain ⟨s14, hs_s14⟩ : ∃ s14 : Cpu, s14 = X86.step i44 s13 := ⟨_, rfl⟩
      have hstep_s14 := step_jcc_a 0x2d#64 2 s13 s13_ms hcan91'
      rw [← hs_s14] at hstep_s14
      obtain ⟨s14_ms, s14_mem, s14_rip, s14_df, s14_regs⟩ := hstep_s14
      have hmem14 : s14.mem = e.cpu.mem := by rw [s14_mem, s13_mem, s12_mem, hmem11]
      have hrsp14 : s14.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [s14_regs, s13_regs, s12_other .rsp (by decide), hrsp11]
      have hpres14 : ∀ g, g ∈ sysvCalleeSaved → s14.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hne : g ≠ .rdx := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [s14_regs, s13_regs, s12_other g hne, hpres11 g hg]
      have hacc37 : dataAccesses i37 s11 = some [] := rfl
      have hacc41 : dataAccesses i41 s12 = some [] := rfl
      have hacc44 : dataAccesses i44 s13 = some [] := rfl
      by_cases hsmall : listSize m a.out < 24 + 8 * (128 / custodyGroups m a)
      · -- Branch: 24 ≤ listSize < 24 + 8 * cols -> BUFFER_TOO_SMALL (16 steps)
        have hcap_lt : (listSize m a.out - 24) / 8 < 128 / custodyGroups m a := by omega
        have hcond_t : s13.flags.cf = false ∧ s13.flags.zf = false := hcond13.mpr hcap_lt
        have hrip14 : s14.rip = e.base + 91#64 := by
          rw [s14_rip]; simp only [hcond_t, and_self, ↓reduceIte]; rw [hrip13]; simp only [BitVec.add_assoc]; congr 1
        have hf91 : e.fetch s14 = some i91 := by
          rw [hfix.2.1]
          exact fetchAt_of_loaded bytes0 instrAt e.base s14 91 i91 (hmem14 ▸ hload0) hrip14 rfl (by rw [bytes0_size]; decide)
        obtain ⟨s15, hs_s15⟩ : ∃ s15 : Cpu, s15 = X86.step i91 s14 := ⟨_, rfl⟩
        have hstep_s15 := step_mov_d_imm .rax 1#64 5 s14 s14_ms (by decide)
        rw [← hs_s15] at hstep_s15
        obtain ⟨s15_ms, s15_mem, s15_rip, s15_df, s15_rax, s15_other⟩ := hstep_s15
        have hrip15 : s15.rip = e.base + 96#64 := by
          rw [s15_rip, hrip14, BitVec.add_assoc]; congr 1
        have hf96 : e.fetch s15 = some i96 := by
          rw [hfix.2.1]
          exact fetchAt_of_loaded bytes0 instrAt e.base s15 96 i96 (s15_mem ▸ hmem14 ▸ hload0) hrip15 rfl (by rw [bytes0_size]; decide)
        have hcan_ret : canonical (s15.mem.readSize .q (s15.regs.get .rsp)) = true := by
          rw [s15_mem, hmem14, s15_other .rsp (by decide), hrsp14]
          exact hadm.returnCanonical
        obtain ⟨f, hs_f⟩ : ∃ f : Cpu, f = X86.step i96 s15 := ⟨_, rfl⟩
        have hstep_f := step_ret s15 s15_ms hcan_ret
        rw [← hs_f] at hstep_f
        obtain ⟨f_ms, f_mem, f_rip, f_df, f_rsp, f_other⟩ := hstep_f
        let tr :=
          [(e.base + 0#64, i0), (e.base + 7#64, i7), (e.base + 10#64, i10), (e.base + 13#64, i13),
           (e.base + 15#64, i15), (e.base + 18#64, i18), (e.base + 23#64, i23), (e.base + 25#64, i25),
           (e.base + 28#64, i28), (e.base + 31#64, i31), (e.base + 35#64, i35), (e.base + 37#64, i37),
           (e.base + 41#64, i41), (e.base + 44#64, i44), (e.base + 91#64, i91), (e.base + 96#64, i96)]
        have hrun : Run e.fetch e.cpu tr f := by
          dsimp only [tr]
          rw [← hrip0]; refine .step hadm.live hf0 ?_; rw [← hs_s1]
          rw [← hrip1]; refine .step s1_ms hf7 ?_; rw [← hs_s2]
          rw [← hrip2]; refine .step s2_ms hf10 ?_; rw [← hs_s3]
          rw [← hrip3]; refine .step s3_ms hf13 ?_; rw [← hs_s4]
          rw [← hrip4]; refine .step s4_ms hf15 ?_; rw [← hs_s5]
          rw [← hrip5]; refine .step s5_ms hf18 ?_; rw [← hs_s6]
          rw [← hrip6]; refine .step s6_ms hf23 ?_; rw [← hs_s7]
          rw [← hrip7]; refine .step s7_ms hf25 ?_; rw [← hs_s8]
          rw [← hrip8]; refine .step s8_ms hf28 ?_; rw [← hs_s9]
          rw [← hrip9]; refine .step s9_ms hf31 ?_; rw [← hs_s10]
          rw [← hrip10]; refine .step s10_ms hf35 ?_; rw [← hs_s11]
          rw [← hrip11]; refine .step s11_ms hf37 ?_; rw [← hs_s12]
          rw [← hrip12]; refine .step s12_ms hf41 ?_; rw [← hs_s13]
          rw [← hrip13]; refine .step s13_ms hf44 ?_; rw [← hs_s14]
          rw [← hrip14]; refine .step s14_ms hf91 ?_; rw [← hs_s15]
          rw [← hrip15]; exact hs_f ▸ .step s15_ms hf96 (.nil _)
        have hcl : closes 0 tr = true := by simp [tr, closes, isCall, isReturn]
        have hfmem : f.mem = e.cpu.mem := by rw [f_mem, s15_mem, hmem14]
        have hf_after : ∀ p, f.mem.read p = m p := fun p => by rw [hfmem]; exact hadm.memory p
        have hobs : observe e.cpu (tr.map Prod.snd) =
            [(e.cpu, i0), (s1, i7), (s2, i10), (s3, i13), (s4, i15), (s5, i18),
             (s6, i23), (s7, i25), (s8, i28), (s9, i31), (s10, i35), (s11, i37),
             (s12, i41), (s13, i44), (s14, i91), (s15, i96)] := by dsimp only [tr, List.map]; rw [observe, ← hs_s1, observe, ← hs_s2, observe, ← hs_s3, observe, ← hs_s4, observe, ← hs_s5, observe, ← hs_s6, observe, ← hs_s7, observe, ← hs_s8, observe, ← hs_s9, observe, ← hs_s10, observe, ← hs_s11, observe, ← hs_s12, observe, ← hs_s13, observe, ← hs_s14, observe, ← hs_s15, observe]; rfl
        have hret_filt : ∀ b, dataBytes e b [(s15, i96)] = [] := fun b => by
          have hda := ret_accesses_filtered e s15 i96 rfl
            (by rw [hbound]; exact Nat.le_refl 8)
            (by rw [hbound]; change 8 < 2 ^ 64; decide)
            (by rw [s15_other .rsp (by decide), hrsp14])
          cases b
          · simpa [dataBytes, accessList, accessOf] using hda.1
          · simpa [dataBytes, accessList, accessOf] using hda.2
        have hreads : (project e f tr).reads =
            (expectedReads a (custodyGroups m a) (custodyGroupVal m a)).filter
              (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
          change dataBytes e false (observe e.cpu (tr.map Prod.snd)) = _
          rw [hobs, dataBytes_cons_access e false e.cpu i0 _ hacc0,
            dataBytes_cons_access e false s1 i7 _ hacc7,
            dataBytes_cons_no_access e false s2 i10 hacc10,
            dataBytes_cons_no_access e false s3 i13 hacc13,
            dataBytes_cons_no_access e false s4 i15 hacc15,
            dataBytes_cons_no_access e false s5 i18 hacc18,
            dataBytes_cons_no_access e false s6 i23 hacc23,
            dataBytes_cons_no_access e false s7 i25 hacc25,
            dataBytes_cons_access e false s8 i28 _ hacc28,
            dataBytes_cons_no_access e false s9 i31 hacc31,
            dataBytes_cons_no_access e false s10 i35 hacc35,
            dataBytes_cons_no_access e false s11 i37 hacc37,
            dataBytes_cons_no_access e false s12 i41 hacc41,
            dataBytes_cons_no_access e false s13 i44 hacc44,
            dataBytes_cons_no_access e false s14 i91 rfl, hret_filt false]
          simp [expectedReads, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, List.filter_append]
        have hwrites : (project e f tr).writes =
            (expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out)).filter
              (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
          change dataBytes e true (observe e.cpu (tr.map Prod.snd)) = _
          rw [hobs, dataBytes_cons_access e true e.cpu i0 _ hacc0,
            dataBytes_cons_access e true s1 i7 _ hacc7,
            dataBytes_cons_no_access e true s2 i10 hacc10,
            dataBytes_cons_no_access e true s3 i13 hacc13,
            dataBytes_cons_no_access e true s4 i15 hacc15,
            dataBytes_cons_no_access e true s5 i18 hacc18,
            dataBytes_cons_no_access e true s6 i23 hacc23,
            dataBytes_cons_no_access e true s7 i25 hacc25,
            dataBytes_cons_access e true s8 i28 _ hacc28,
            dataBytes_cons_no_access e true s9 i31 hacc31,
            dataBytes_cons_no_access e true s10 i35 hacc35,
            dataBytes_cons_no_access e true s11 i37 hacc37,
            dataBytes_cons_no_access e true s12 i41 hacc41,
            dataBytes_cons_no_access e true s13 i44 hacc44,
            dataBytes_cons_no_access e true s14 i91 rfl, hret_filt true]
          simp [expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hsmall]
        have hcalls : (project e f tr).calls = [] := by
          apply calls_eq_nil_of_no_call
          intro x hx; rw [hobs] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hstack : (project e f tr).stack ≤ spec.stackBound .x86_64 m a := by
          apply stackUse_le_of_all
          intro x hx; rw [hobs] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          have heq_rsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rfl
            · exact s1_other .rsp (by decide)
            · rw [s2_other .rsp (by decide), s1_other .rsp (by decide)]
            · rw [s3_regs, s2_other .rsp (by decide), s1_other .rsp (by decide)]
            · exact hregs4_rsp
            · rw [s5_other .rsp (by decide), hregs4_rsp]
            · rw [s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
            · rw [s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
            · rw [s8_other .rsp (by decide) (by decide), s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
            · rw [s9_other .rsp (by decide), s8_other .rsp (by decide) (by decide), s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
            · rw [s10_other .rsp (by decide), s9_other .rsp (by decide), s8_other .rsp (by decide) (by decide), s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp]
            · exact hrsp11
            · rw [s12_other .rsp (by decide), hrsp11]
            · rw [s13_regs, s12_other .rsp (by decide), hrsp11]
            · exact hrsp14
            · rw [s15_other .rsp (by decide), hrsp14]
          rw [heq_rsp]
          have hsub : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by change (e.cpu.regs.get .rsp + 8#64) - e.cpu.regs.get .rsp = 8#64; rw [BitVec.add_comm, BitVec.add_sub_cancel]
          rw [hsub]; change 8 ≤ stackBytes .x86_64; simp [stackBytes]
        have hreads_ok : ∀ p ∈ (project e f tr).reads,
            spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
          intro p hp
          rw [hreads] at hp
          simp only [expectedReads, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, ↓reduceIte,
            List.mem_filter, List.mem_append] at hp
          rcases hp.1 with (hc | hg) | ho
          · left; right; left
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hc
            rcases hc with ⟨j, hj, rfl⟩
            rw [addr_add_nat (a.config + 296) j (by unfold Fits configSize at hcfg_fit; omega)]
            unfold Within addr at *; dsimp only [configSize]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize at hcfg_fit; omega)]; omega
          · left; left
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hg
            rcases hg with ⟨j, hj, rfl⟩
            exact within_of_add hcg_fit hj
          · left; right; right
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at ho
            rcases ho with ⟨j, hj, rfl⟩
            exact within_of_add hfit_out8 hj
        have hstatus : (project e f tr).status = Status.BUFFER_TOO_SMALL := by
          change (f.regs.get .rax).toNat = 1
          rw [f_other .rax (by decide), s15_rax]; rfl
        refine ⟨f, tr, hrun, hcl, ?_, ?_, hreads, hwrites, hcalls, ?_⟩
        · refine
            { result := (result_tooSmall hlt hsmall).mpr hstatus
              writes := fun p hp => by rw [hwrites] at hp; simp [expectedWrites, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hsmall] at hp
              reads := hreads_ok
              unchanged := fun p _ _ _ => hf_after p
              rollback := fun _ p hst => by cases hst
              noFailedEffects := fun _ => rfl
              calls := fun c hc => by rw [hcalls] at hc; cases hc
              stack := hstack
              steps := by change tr.length ≤ stepBound m a; dsimp only [tr]; simp [stepBound]
              effects := rfl }
        · refine ⟨?_, ?_, ?_, ?_⟩
          · rw [f_rip, s15_mem, hmem14, s15_other .rsp (by decide), hrsp14]
          · rw [f_rsp, s15_other .rsp (by decide), hrsp14]; rfl
          · intro g hg
            have hne : g ≠ .rsp ∧ g ≠ .rax := by
              simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            rw [f_other g hne.1, s15_other g hne.2, hpres14 g hg]
          · rw [f_df, s15_df, s14_df, s13_df, s12_df, s11_df, s10_df, s9_df, s8_df, s7_df, s6_df, s5_df, s4_df, s3_df, s2_df, s1_df, hdf0]
        · simp [expectedSteps, show ¬(custodyGroups m a ≤ custodyGroupVal m a) by omega, hlt24, hsmall]; rfl
      · -- Branch: 24 + 8 * cols ≤ listSize m a.out -> OK
        have hlarge : 24 + 8 * (128 / custodyGroups m a) ≤ listSize m a.out := Nat.le_of_not_lt hsmall
        have hcap_ge : ¬((listSize m a.out - 24) / 8 < 128 / custodyGroups m a) := by omega
        have hcond_f : ¬(s13.flags.cf = false ∧ s13.flags.zf = false) := fun hc => hcap_ge (hcond13.mp hc)
        have hrip14 : s14.rip = e.base + 46#64 := by
          rw [s14_rip]; simp only [hcond_f, ↓reduceIte]; rw [hrip13, BitVec.add_assoc]; congr 1
        have hdisjCode : ∀ p, Within a.out (listSize m a.out) p → ¬(p - e.base).toNat < bytes0.size := by
          intro p hp hc
          exact hadm.dataApart p hp (by unfold code; rw [hfix.1]; exact hc)
        have hfit8 : Fits (a.out + 8) 8 := by unfold Fits at hout_fit ⊢; omega
        have hfit16 : Fits (a.out + 16) 8 := by unfold Fits at hout_fit ⊢; omega
        have hr9_14 : s14.regs.get .r9 = addr a.out := by
          rw [s14_regs, s13_regs, s12_other .r9 (by decide), s11_regs, s10_other .r9 (by decide),
            s9_other .r9 (by decide), hr9_8]
        have hrax14 : s14.regs.get .rax = BitVec.ofNat 64 (128 / custodyGroups m a) := by
          rw [s14_regs, s13_regs, hrax12]
        have hrcx14 : s14.regs.get .rcx = BitVec.ofNat 64 (custodyGroups m a) := by
          rw [s14_regs, s13_regs, s12_other .rcx (by decide), s11_regs, s10_other .rcx (by decide),
            s9_other .rcx (by decide), s8_other .rcx (by decide) (by decide), hrcx7]
        have hr8_14 : s14.regs.get .r8 = BitVec.ofNat 64 (custodyGroupVal m a) := by
          rw [s14_regs, s13_regs, s12_other .r8 (by decide), s11_regs, s10_other .r8 (by decide),
            s9_other .r8 (by decide), s8_other .r8 (by decide) (by decide), s7_other .r8 (by decide),
            s6_other .r8 (by decide), s5_other .r8 (by decide), hregs4_r8]
        -- Step 14: i46 @ 46 (movq $0x18, 8(%r9))
        have hf46 : e.fetch s14 = some i46 := by
          rw [hfix.2.1]
          exact fetchAt_of_loaded bytes0 instrAt e.base s14 46 i46 (hmem14 ▸ hload0) hrip14 rfl (by rw [bytes0_size]; decide)
        obtain ⟨s15, hs_s15⟩ : ∃ s15 : Cpu, s15 = X86.step i46 s14 := ⟨_, rfl⟩
        have hstep_s15 := step_i46 s14 s14_ms
        rw [← hs_s15] at hstep_s15
        obtain ⟨s15_ms, s15_mem, s15_rip, s15_df, s15_regs⟩ := hstep_s15
        have hrip15 : s15.rip = e.base + 54#64 := by rw [s15_rip, hrip14, BitVec.add_assoc]; congr 1
        have hr9_8_addr : s14.regs.get .r9 + 8#64 = addr (a.out + 8) := by
          rw [hr9_14, addr_add_nat a.out 8 (by unfold Fits at hout_fit; omega)]
        have hload15 : bytesLoaded bytes0 e.base s15.mem := by
          rw [s15_mem, hr9_8_addr, hmem14]
          exact bytesLoaded_writeSize_q hload0 (fun p hp => hdisjCode p (by unfold Within at hp ⊢; omega)) hfit8
        -- Step 15: i54 @ 54 (movq %rax, 16(%r9))
        have hf54 : e.fetch s15 = some i54 := by
          rw [hfix.2.1]
          exact fetchAt_of_loaded bytes0 instrAt e.base s15 54 i54 hload15 hrip15 rfl (by rw [bytes0_size]; decide)
        obtain ⟨s16, hs_s16⟩ : ∃ s16 : Cpu, s16 = X86.step i54 s15 := ⟨_, rfl⟩
        have hstep_s16 := step_i54 s15 s15_ms
        rw [← hs_s16] at hstep_s16
        obtain ⟨s16_ms, s16_mem, s16_rip, s16_df, s16_regs⟩ := hstep_s16
        have hrip16 : s16.rip = e.base + 58#64 := by rw [s16_rip, hrip15, BitVec.add_assoc]; congr 1
        have hr9_16_addr : s15.regs.get .r9 + 0x10#64 = addr (a.out + 16) := by
          rw [s15_regs, hr9_14, addr_add_nat a.out 16 (by unfold Fits at hout_fit; omega)]
        have hload16 : bytesLoaded bytes0 e.base s16.mem := by
          rw [s16_mem, hr9_16_addr]
          exact bytesLoaded_writeSize_q hload15 (fun p hp => hdisjCode p (by unfold Within at hp ⊢; omega)) hfit16
        -- Step 16: i58 @ 58 (leaq 24(%r9), %rdx)
        have hf58 : e.fetch s16 = some i58 := by
          rw [hfix.2.1]
          exact fetchAt_of_loaded bytes0 instrAt e.base s16 58 i58 hload16 hrip16 rfl (by rw [bytes0_size]; decide)
        obtain ⟨s17, hs_s17⟩ : ∃ s17 : Cpu, s17 = X86.step i58 s16 := ⟨_, rfl⟩
        have hstep_s17 := step_i58 s16 s16_ms
        rw [← hs_s17] at hstep_s17
        obtain ⟨s17_ms, s17_mem, s17_rip, s17_df, s17_rdx, s17_other⟩ := hstep_s17
        have hrip17 : s17.rip = e.base + 62#64 := by rw [s17_rip, hrip16, BitVec.add_assoc]; congr 1
        -- Step 17: i62 @ 62 (test %rax, %rax)
        have hf62 : e.fetch s17 = some i62 := by
          rw [hfix.2.1]
          exact fetchAt_of_loaded bytes0 instrAt e.base s17 62 i62 (s17_mem ▸ hload16) hrip17 rfl (by rw [bytes0_size]; decide)
        obtain ⟨s18, hs_s18⟩ : ∃ s18 : Cpu, s18 = X86.step i62 s17 := ⟨_, rfl⟩
        have hstep_s18 := step_i62 s17 s17_ms
        rw [← hs_s18] at hstep_s18
        obtain ⟨s18_ms, s18_mem, s18_rip, s18_df, s18_zf, s18_regs⟩ := hstep_s18
        have hrip18 : s18.rip = e.base + 65#64 := by rw [s18_rip, hrip17, BitVec.add_assoc]; congr 1
        have hrax17 : s17.regs.get .rax = BitVec.ofNat 64 (128 / custodyGroups m a) := by
          rw [s17_other .rax (by decide), s16_regs, s15_regs, hrax14]
        have hzf18 : s18.flags.zf = decide (128 / custodyGroups m a = 0) := by
          rw [s18_zf, hrax17]
          have hcols_lt : 128 / custodyGroups m a < 2 ^ 64 := by
            have := Nat.div_le_self 128 (custodyGroups m a); omega
          cases hc : 128 / custodyGroups m a with
          | zero => rfl
          | succ k =>
            change (BitVec.ofNat 64 (k + 1) == 0#64) = decide (Nat.succ k = 0)
            rw [decide_eq_false (Nat.succ_ne_zero k), beq_eq_false_iff_ne]
            intro h0
            have ht := congrArg BitVec.toNat h0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), show (0#64 : Val).toNat = 0 from rfl] at ht
            omega
        -- Step 18: i65 @ 65 (je +0xf -> 82)
        have hcan82 : s18.flags.zf = true → canonical (s18.rip + 2#64 + 0xf#64) = true := by
          intro _
          have ht : s18.rip + 2#64 + 0xf#64 = e.base + 82#64 := by rw [hrip18]; simp only [BitVec.add_assoc]; congr 1
          rw [ht]
          exact bytesLoaded_canonical_at hload0 82 (by rw [bytes0_size]; decide)
        have hf65 : e.fetch s18 = some i65 := by
          rw [hfix.2.1]
          exact fetchAt_of_loaded bytes0 instrAt e.base s18 65 i65 (s18_mem ▸ s17_mem ▸ hload16) hrip18 rfl (by rw [bytes0_size]; decide)
        obtain ⟨s19, hs_s19⟩ : ∃ s19 : Cpu, s19 = X86.step i65 s18 := ⟨_, rfl⟩
        have hstep_s19 := step_jcc_e 0xf#64 2 s18 s18_ms hcan82
        rw [← hs_s19] at hstep_s19
        obtain ⟨s19_ms, s19_mem, s19_rip, s19_df, s19_regs⟩ := hstep_s19
        have hmem19 : s19.mem =
            (e.cpu.mem.writeSize .q (addr (a.out + 8)) 0x18#64).writeSize .q (addr (a.out + 16))
              (BitVec.ofNat 64 (128 / custodyGroups m a)) := by
          rw [s19_mem, s18_mem, s17_mem, s16_mem, s15_mem, hr9_16_addr, hr9_8_addr, hmem14,
            s15_regs, hrax14]
        have hload19 : bytesLoaded bytes0 e.base s19.mem := by
          rw [s19_mem, s18_mem, s17_mem]; exact hload16
        have hrsp19 : s19.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [s19_regs, s18_regs, s17_other .rsp (by decide), s16_regs, s15_regs, hrsp14]
        have hpres19 : ∀ g, g ∈ sysvCalleeSaved → s19.regs.get g = e.cpu.regs.get g := by
          intro g hg
          have hne : g ≠ .rdx := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [s19_regs, s18_regs, s17_other g hne, s16_regs, s15_regs, hpres14 g hg]
        have hacc46 : dataAccesses i46 s14 = some [⟨true, addr (a.out + 8), 8⟩] := by
          change dataAccesses ⟨.mov .q (.mem { base := some .r9, disp := 8#64 }) (.imm 0x18#64), 8⟩ s14 = _
          simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, hr9_8_addr]
        have hacc54 : dataAccesses i54 s15 = some [⟨true, addr (a.out + 16), 8⟩] := by
          change dataAccesses ⟨.mov .q (.mem { base := some .r9, disp := 0x10#64 }) (.reg .rax), 4⟩ s15 = _
          simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, hr9_16_addr]
        have hacc58 : dataAccesses i58 s16 = some [] := rfl
        have hacc62 : dataAccesses i62 s17 = some [] := rfl
        have hacc65 : dataAccesses i65 s18 = some [] := rfl
        let preTr :=
          [(e.base + 0#64, i0), (e.base + 7#64, i7), (e.base + 10#64, i10), (e.base + 13#64, i13),
           (e.base + 15#64, i15), (e.base + 18#64, i18), (e.base + 23#64, i23), (e.base + 25#64, i25),
           (e.base + 28#64, i28), (e.base + 31#64, i31), (e.base + 35#64, i35), (e.base + 37#64, i37),
           (e.base + 41#64, i41), (e.base + 44#64, i44), (e.base + 46#64, i46), (e.base + 54#64, i54),
           (e.base + 58#64, i58), (e.base + 62#64, i62), (e.base + 65#64, i65)]
        have hrun_pre : Run e.fetch e.cpu preTr s19 := by
          dsimp only [preTr]
          rw [← hrip0]; refine .step hadm.live hf0 ?_; rw [← hs_s1]
          rw [← hrip1]; refine .step s1_ms hf7 ?_; rw [← hs_s2]
          rw [← hrip2]; refine .step s2_ms hf10 ?_; rw [← hs_s3]
          rw [← hrip3]; refine .step s3_ms hf13 ?_; rw [← hs_s4]
          rw [← hrip4]; refine .step s4_ms hf15 ?_; rw [← hs_s5]
          rw [← hrip5]; refine .step s5_ms hf18 ?_; rw [← hs_s6]
          rw [← hrip6]; refine .step s6_ms hf23 ?_; rw [← hs_s7]
          rw [← hrip7]; refine .step s7_ms hf25 ?_; rw [← hs_s8]
          rw [← hrip8]; refine .step s8_ms hf28 ?_; rw [← hs_s9]
          rw [← hrip9]; refine .step s9_ms hf31 ?_; rw [← hs_s10]
          rw [← hrip10]; refine .step s10_ms hf35 ?_; rw [← hs_s11]
          rw [← hrip11]; refine .step s11_ms hf37 ?_; rw [← hs_s12]
          rw [← hrip12]; refine .step s12_ms hf41 ?_; rw [← hs_s13]
          rw [← hrip13]; refine .step s13_ms hf44 ?_; rw [← hs_s14]
          rw [← hrip14]; refine .step s14_ms hf46 ?_; rw [← hs_s15]
          rw [← hrip15]; refine .step s15_ms hf54 ?_; rw [← hs_s16]
          rw [← hrip16]; refine .step s16_ms hf58 ?_; rw [← hs_s17]
          rw [← hrip17]; refine .step s17_ms hf62 ?_; rw [← hs_s18]
          rw [← hrip18]; exact hs_s19 ▸ .step s18_ms hf65 (.nil _)
        have hobs_pre : observe e.cpu (preTr.map Prod.snd) =
            [(e.cpu, i0), (s1, i7), (s2, i10), (s3, i13), (s4, i15), (s5, i18),
             (s6, i23), (s7, i25), (s8, i28), (s9, i31), (s10, i35), (s11, i37),
             (s12, i41), (s13, i44), (s14, i46), (s15, i54), (s16, i58), (s17, i62), (s18, i65)] := by dsimp only [preTr, List.map]; rw [observe, ← hs_s1, observe, ← hs_s2, observe, ← hs_s3, observe, ← hs_s4, observe, ← hs_s5, observe, ← hs_s6, observe, ← hs_s7, observe, ← hs_s8, observe, ← hs_s9, observe, ← hs_s10, observe, ← hs_s11, observe, ← hs_s12, observe, ← hs_s13, observe, ← hs_s14, observe, ← hs_s15, observe, ← hs_s16, observe, ← hs_s17, observe, ← hs_s18, observe]; rfl
        have hpre_rsp : ∀ x ∈ observe e.cpu (preTr.map Prod.snd),
            x.1.regs.get .rsp = e.cpu.regs.get .rsp ∧ isCall x.2 = false ∧ isReturn x.2 = false := by
          intro x hx; rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨rfl, rfl, rfl⟩
          · exact ⟨s1_other .rsp (by decide), rfl, rfl⟩
          · exact ⟨by rw [s2_other .rsp (by decide), s1_other .rsp (by decide)], rfl, rfl⟩
          · exact ⟨by rw [s3_regs, s2_other .rsp (by decide), s1_other .rsp (by decide)], rfl, rfl⟩
          · exact ⟨hregs4_rsp, rfl, rfl⟩
          · exact ⟨by rw [s5_other .rsp (by decide), hregs4_rsp], rfl, rfl⟩
          · exact ⟨by rw [s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp], rfl, rfl⟩
          · exact ⟨by rw [s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp], rfl, rfl⟩
          · exact ⟨by rw [s8_other .rsp (by decide) (by decide), s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp], rfl, rfl⟩
          · exact ⟨by rw [s9_other .rsp (by decide), s8_other .rsp (by decide) (by decide), s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp], rfl, rfl⟩
          · exact ⟨by rw [s10_other .rsp (by decide), s9_other .rsp (by decide), s8_other .rsp (by decide) (by decide), s7_other .rsp (by decide), s6_other .rsp (by decide), s5_other .rsp (by decide), hregs4_rsp], rfl, rfl⟩
          · exact ⟨hrsp11, rfl, rfl⟩
          · exact ⟨by rw [s12_other .rsp (by decide), hrsp11], rfl, rfl⟩
          · exact ⟨by rw [s13_regs, s12_other .rsp (by decide), hrsp11], rfl, rfl⟩
          · exact ⟨hrsp14, rfl, rfl⟩
          · exact ⟨by rw [s15_regs, hrsp14], rfl, rfl⟩
          · exact ⟨by rw [s16_regs, s15_regs, hrsp14], rfl, rfl⟩
          · exact ⟨by rw [s17_other .rsp (by decide), s16_regs, s15_regs, hrsp14], rfl, rfl⟩
          · exact ⟨by rw [s18_regs, s17_other .rsp (by decide), s16_regs, s15_regs, hrsp14], rfl, rfl⟩
        have hpre_reads : dataBytes e false (observe e.cpu (preTr.map Prod.snd)) =
            (DataAccess.addresses ⟨false, addr (a.config + 296), 8⟩ ++
             DataAccess.addresses ⟨false, addr a.custodyGroup, 8⟩ ++
             DataAccess.addresses ⟨false, addr a.out, 8⟩).filter
              (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
          rw [hobs_pre, dataBytes_cons_access e false e.cpu i0 _ hacc0,
            dataBytes_cons_access e false s1 i7 _ hacc7,
            dataBytes_cons_no_access e false s2 i10 hacc10,
            dataBytes_cons_no_access e false s3 i13 hacc13,
            dataBytes_cons_no_access e false s4 i15 hacc15,
            dataBytes_cons_no_access e false s5 i18 hacc18,
            dataBytes_cons_no_access e false s6 i23 hacc23,
            dataBytes_cons_no_access e false s7 i25 hacc25,
            dataBytes_cons_access e false s8 i28 _ hacc28,
            dataBytes_cons_no_access e false s9 i31 hacc31,
            dataBytes_cons_no_access e false s10 i35 hacc35,
            dataBytes_cons_no_access e false s11 i37 hacc37,
            dataBytes_cons_no_access e false s12 i41 hacc41,
            dataBytes_cons_no_access e false s13 i44 hacc44,
            dataBytes_cons_access e false s14 i46 _ hacc46,
            dataBytes_cons_access e false s15 i54 _ hacc54,
            dataBytes_cons_no_access e false s16 i58 hacc58,
            dataBytes_cons_no_access e false s17 i62 hacc62,
            dataBytes_cons_no_access e false s18 i65 hacc65]
          simp [dataBytes, accessList, List.filter_append, List.append_assoc]
        have hpre_writes : dataBytes e true (observe e.cpu (preTr.map Prod.snd)) =
            (DataAccess.addresses ⟨true, addr (a.out + 8), 8⟩ ++
             DataAccess.addresses ⟨true, addr (a.out + 16), 8⟩).filter
              (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
          rw [hobs_pre, dataBytes_cons_access e true e.cpu i0 _ hacc0,
            dataBytes_cons_access e true s1 i7 _ hacc7,
            dataBytes_cons_no_access e true s2 i10 hacc10,
            dataBytes_cons_no_access e true s3 i13 hacc13,
            dataBytes_cons_no_access e true s4 i15 hacc15,
            dataBytes_cons_no_access e true s5 i18 hacc18,
            dataBytes_cons_no_access e true s6 i23 hacc23,
            dataBytes_cons_no_access e true s7 i25 hacc25,
            dataBytes_cons_access e true s8 i28 _ hacc28,
            dataBytes_cons_no_access e true s9 i31 hacc31,
            dataBytes_cons_no_access e true s10 i35 hacc35,
            dataBytes_cons_no_access e true s11 i37 hacc37,
            dataBytes_cons_no_access e true s12 i41 hacc41,
            dataBytes_cons_no_access e true s13 i44 hacc44,
            dataBytes_cons_access e true s14 i46 _ hacc46,
            dataBytes_cons_access e true s15 i54 _ hacc54,
            dataBytes_cons_no_access e true s16 i58 hacc58,
            dataBytes_cons_no_access e true s17 i62 hacc62,
            dataBytes_cons_no_access e true s18 i65 hacc65]
          simp [dataBytes, accessList, List.filter_append]
        have hs19_df : s19.flags.df = false := by
          rw [s19_df, s18_df, s17_df, s16_df, s15_df, s14_df, s13_df, s12_df,
            s11_df, s10_df, s9_df, s8_df, s7_df, s6_df, s5_df, s4_df, s3_df, s2_df, s1_df, hdf0]
        have hexit82 : ∃ (s_end : Cpu) (midTr : List (Val × Instr)),
            Run e.fetch s19 midTr s_end ∧
            s_end.ms = none ∧ s_end.flags.df = false ∧ s_end.rip = e.base + 82#64 ∧
            s_end.regs.get .rsp = e.cpu.regs.get .rsp ∧
            (∀ g, g ∈ sysvCalleeSaved → s_end.regs.get g = e.cpu.regs.get g) ∧
            bytesLoaded bytes0 e.base s_end.mem ∧
            midTr.length = 5 * (128 / custodyGroups m a) ∧
            (∀ x ∈ midTr, isCall x.2 = false ∧ isReturn x.2 = false) ∧
            (∀ x ∈ observe s19 (midTr.map Prod.snd),
              x.1.regs.get .rsp = e.cpu.regs.get .rsp ∧ isCall x.2 = false ∧ isReturn x.2 = false) ∧
            dataBytes e false (observe s19 (midTr.map Prod.snd)) = [] ∧
            dataBytes e true (observe s19 (midTr.map Prod.snd)) =
              ((List.range (128 / custodyGroups m a)).flatMap fun j =>
                (DataAccess.addresses ⟨true, addr (a.out + 24 + 8 * j), 8⟩).filter
                  (fun p => !(decide (stack e p)) && !(decide (code e p)))) ∧
            (∀ p, ¬Within (a.out + 24) (8 * (128 / custodyGroups m a)) p → s_end.mem.read p = s19.mem.read p) ∧
            (∀ j : Fin (128 / custodyGroups m a),
              readLE s_end.mem.read (a.out + 24 + 8 * j.val) 8 =
                custodyGroups m a * j.val + custodyGroupVal m a) := by
          by_cases hcols0 : 128 / custodyGroups m a = 0
          · have hzf_t : s18.flags.zf = true := by rw [hzf18, hcols0]; rfl
            have hrip19 : s19.rip = e.base + 82#64 := by
              rw [s19_rip]; simp only [hzf_t, ↓reduceIte]; rw [hrip18]; simp only [BitVec.add_assoc]; congr 1
            refine ⟨s19, [], .nil _, s19_ms, hs19_df, hrip19, hrsp19, hpres19, hload19,
              by simp [hcols0], fun _ hx => by simp at hx, fun _ hx => by simp [observe] at hx, rfl,
              by simp only [hcols0, List.range_zero, List.flatMap_nil]; rfl, fun _ _ => rfl, fun j => by exfalso; have := j.isLt; omega⟩
          · have hcols_pos : 0 < 128 / custodyGroups m a := Nat.pos_of_ne_zero hcols0
            have hzf_f : s18.flags.zf = false := by rw [hzf18]; exact decide_eq_false hcols0
            have hrip19 : s19.rip = e.base + 67#64 := by
              rw [s19_rip]; simp only [hzf_f, Bool.false_eq_true, ↓reduceIte]; rw [hrip18]; simp only [BitVec.add_assoc]; congr 1
            have hrcx19 : s19.regs.get .rcx = BitVec.ofNat 64 (custodyGroups m a) := by
              rw [s19_regs, s18_regs, s17_other .rcx (by decide), s16_regs, s15_regs, hrcx14]
            have hr8_19 : s19.regs.get .r8 = BitVec.ofNat 64 (custodyGroups m a * 0 + custodyGroupVal m a) := by
              rw [s19_regs, s18_regs, s17_other .r8 (by decide), s16_regs, s15_regs, hr8_14,
                Nat.mul_zero, Nat.zero_add]
            have hrdx19 : s19.regs.get .rdx = addr (a.out + 24 + 8 * 0) := by
              rw [s19_regs, s18_regs, s17_rdx, s16_regs, s15_regs, hr9_14,
                addr_add_nat a.out 24 (by unfold Fits at hout_fit; omega), Nat.mul_zero, Nat.add_zero]
            have hrax19 : s19.regs.get .rax = BitVec.ofNat 64 (128 / custodyGroups m a) := by
              rw [s19_regs, s18_regs, hrax17]
            obtain ⟨s_end, hr_loop, he_ms, he_df, he_rip, he_rsp, he_pres, he_load, he_out, he_vals,
              he_obs, he_reads, he_writes⟩ :=
              run_loop e m a hfix hdisjCode hout_fit hlt hlarge (128 / custodyGroups m a) 0 s19
                hcols_pos (Nat.zero_add _) s19_ms hs19_df hrip19 hload19 hrcx19 hr8_19 hrdx19 hrax19
            refine ⟨s_end, loopTrace e.base (128 / custodyGroups m a), hr_loop, he_ms, he_df, he_rip,
              he_rsp.trans hrsp19, fun g hg => (he_pres g hg).trans (hpres19 g hg),
              he_load, loopTrace_len e.base _, loopTrace_no_call e.base _, ?_,
              he_reads, ?_, ?_, ?_⟩
            · intro x hx; have hx' := he_obs x hx; exact ⟨hx'.1.trans hrsp19, hx'.2⟩
            · simpa using he_writes
            · intro p hp; exact he_out p (by simpa using hp)
            · intro j; simpa using he_vals j
        obtain ⟨s_end, midTr, hrun_mid, he_ms, he_df, he_rip, he_rsp, he_pres, he_load, he_len,
          he_nc, he_obs, he_reads, he_writes, he_out, he_vals⟩ := hexit82
        have hpre_nc_only : ∀ x ∈ preTr, isCall x.2 = false ∧ isReturn x.2 = false := by
          intro x hx; simp only [preTr, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
        exact eval_ok_finish e m a hfix hadm hbound hcfg_fit hcg_fit hout_fit hfit_out8 hfit8 hfit16
          hlt hlt24 hsmall hlarge s19 s_end preTr midTr hrun_pre hrun_mid rfl hpre_nc_only
          hpre_rsp hpre_reads hpre_writes hmem19 he_ms he_df he_rip he_rsp he_pres he_load
          he_len he_nc he_obs he_reads he_writes he_out he_vals
  · -- Branch: custodyGroups ≤ custodyGroupVal -> INVALID_CUSTODY_GROUP (6 steps)
    have hge : custodyGroups m a ≤ custodyGroupVal m a := Nat.le_of_not_lt hlt
    have hcf_false : s3.flags.cf = false := by rw [hcf3]; exact decide_eq_false hlt
    have hrip4 : s4.rip = e.base + 85#64 := by
      rw [s4_rip]; simp only [hcf_false, ↓reduceIte]; rw [hrip3]; simp only [BitVec.add_assoc]; congr 1
    have hf85 : e.fetch s4 = some i85 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 85 i85 (hmem4 ▸ hload0) hrip4 rfl (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs_s5⟩ : ∃ s5 : Cpu, s5 = X86.step i85 s4 := ⟨_, rfl⟩
    have hstep_s5 := step_mov_d_imm .rax 0x2a#64 5 s4 s4_ms (by decide)
    rw [← hs_s5] at hstep_s5
    obtain ⟨s5_ms, s5_mem, s5_rip, s5_df, s5_rax, s5_other⟩ := hstep_s5
    have hrip5 : s5.rip = e.base + 90#64 := by
      rw [s5_rip, hrip4, BitVec.add_assoc]; congr 1
    have hf90 : e.fetch s5 = some i90 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s5 90 i90 (s5_mem ▸ hmem4 ▸ hload0) hrip5 rfl (by rw [bytes0_size]; decide)
    have hcan_ret : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
      rw [s5_mem, hmem4, s5_other .rsp (by decide), hregs4_rsp]
      exact hadm.returnCanonical
    obtain ⟨f, hs_f⟩ : ∃ f : Cpu, f = X86.step i90 s5 := ⟨_, rfl⟩
    have hstep_f := step_ret s5 s5_ms hcan_ret
    rw [← hs_f] at hstep_f
    obtain ⟨f_ms, f_mem, f_rip, f_df, f_rsp, f_other⟩ := hstep_f
    let tr :=
      [(e.base + 0#64, i0), (e.base + 7#64, i7), (e.base + 10#64, i10), (e.base + 13#64, i13),
       (e.base + 85#64, i85), (e.base + 90#64, i90)]
    have hrun : Run e.fetch e.cpu tr f := by
      dsimp only [tr]
      rw [← hrip0]; refine .step hadm.live hf0 ?_; rw [← hs_s1]
      rw [← hrip1]; refine .step s1_ms hf7 ?_; rw [← hs_s2]
      rw [← hrip2]; refine .step s2_ms hf10 ?_; rw [← hs_s3]
      rw [← hrip3]; refine .step s3_ms hf13 ?_; rw [← hs_s4]
      rw [← hrip4]; refine .step s4_ms hf85 ?_; rw [← hs_s5]
      rw [← hrip5]; exact hs_f ▸ .step s5_ms hf90 (.nil _)
    have hcl : closes 0 tr = true := by simp [tr, closes, isCall, isReturn]
    have hfmem : f.mem = e.cpu.mem := by rw [f_mem, s5_mem, hmem4]
    have hf_after : ∀ p, f.mem.read p = m p := fun p => by rw [hfmem]; exact hadm.memory p
    have hobs : observe e.cpu (tr.map Prod.snd) =
        [(e.cpu, i0), (s1, i7), (s2, i10), (s3, i13), (s4, i85), (s5, i90)] := by dsimp only [tr, List.map]; rw [observe, ← hs_s1, observe, ← hs_s2, observe, ← hs_s3, observe, ← hs_s4, observe, ← hs_s5, observe]; rfl
    have hret_filt : ∀ b, dataBytes e b [(s5, i90)] = [] := fun b => by
      have hda := ret_accesses_filtered e s5 i90 rfl
        (by rw [hbound]; exact Nat.le_refl 8)
        (by rw [hbound]; change 8 < 2 ^ 64; decide)
        (by rw [s5_other .rsp (by decide), hregs4_rsp])
      cases b
      · simpa [dataBytes, accessList, accessOf] using hda.1
      · simpa [dataBytes, accessList, accessOf] using hda.2
    have hreads : (project e f tr).reads =
        (expectedReads a (custodyGroups m a) (custodyGroupVal m a)).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      change dataBytes e false (observe e.cpu (tr.map Prod.snd)) = _
      rw [hobs, dataBytes_cons_access e false e.cpu i0 _ hacc0,
        dataBytes_cons_access e false s1 i7 _ hacc7,
        dataBytes_cons_no_access e false s2 i10 hacc10,
        dataBytes_cons_no_access e false s3 i13 hacc13,
        dataBytes_cons_no_access e false s4 i85 rfl, hret_filt false]
      simp [expectedReads, hge, List.filter_append]
    have hwrites : (project e f tr).writes =
        (expectedWrites a (custodyGroups m a) (custodyGroupVal m a) (listSize m a.out)).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      change dataBytes e true (observe e.cpu (tr.map Prod.snd)) = _
      rw [hobs, dataBytes_cons_access e true e.cpu i0 _ hacc0,
        dataBytes_cons_access e true s1 i7 _ hacc7,
        dataBytes_cons_no_access e true s2 i10 hacc10,
        dataBytes_cons_no_access e true s3 i13 hacc13,
        dataBytes_cons_no_access e true s4 i85 rfl, hret_filt true]
      simp [expectedWrites, hge]
    have hcalls : (project e f tr).calls = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx; rw [hobs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstack : (project e f tr).stack ≤ spec.stackBound .x86_64 m a := by
      apply stackUse_le_of_all
      intro x hx; rw [hobs] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have heq_rsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact s1_other .rsp (by decide)
        · rw [s2_other .rsp (by decide), s1_other .rsp (by decide)]
        · rw [s3_regs, s2_other .rsp (by decide), s1_other .rsp (by decide)]
        · exact hregs4_rsp
        · rw [s5_other .rsp (by decide), hregs4_rsp]
      rw [heq_rsp]
      have hsub : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by change (e.cpu.regs.get .rsp + 8#64) - e.cpu.regs.get .rsp = 8#64; rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub]; change 8 ≤ stackBytes .x86_64; simp [stackBytes]
    have hreads_ok : ∀ p ∈ (project e f tr).reads,
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      rw [hreads] at hp
      simp only [expectedReads, hge, ↓reduceIte, List.mem_filter, List.mem_append] at hp
      rcases hp.1 with hc | hg
      · left; right; left
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hc
        rcases hc with ⟨j, hj, rfl⟩
        rw [addr_add_nat (a.config + 296) j (by unfold Fits configSize at hcfg_fit; omega)]
        unfold Within addr at *; dsimp only [configSize]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize at hcfg_fit; omega)]; omega
      · left; left
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hg
        rcases hg with ⟨j, hj, rfl⟩
        exact within_of_add hcg_fit hj
    have hstatus : (project e f tr).status = Status.INVALID_CUSTODY_GROUP := by
      change (f.regs.get .rax).toNat = 42
      rw [f_other .rax (by decide), s5_rax]; rfl
    refine ⟨f, tr, hrun, hcl, ?_, ?_, hreads, hwrites, hcalls, ?_⟩
    · refine
        { result := (result_invalid hge).mpr hstatus
          writes := fun p hp => by rw [hwrites] at hp; simp [expectedWrites, hge] at hp
          reads := hreads_ok
          unchanged := fun p _ _ _ => hf_after p
          rollback := fun _ p hst => by cases hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by rw [hcalls] at hc; cases hc
          stack := hstack
          steps := by change tr.length ≤ stepBound m a; dsimp only [tr]; simp [stepBound]
          effects := rfl }
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [f_rip, s5_mem, hmem4, s5_other .rsp (by decide), hregs4_rsp]
      · rw [f_rsp, s5_other .rsp (by decide), hregs4_rsp]; rfl
      · intro g hg
        have hne : g ≠ .rsp ∧ g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [f_other g hne.1, s5_other g hne.2, hpres4 g hg]
      · rw [f_df, s5_df, s4_df, s3_df, s2_df, s1_df, hdf0]
    · simp [expectedSteps, hge]; rfl

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  change ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (f₁ f₂ : Cpu)
    (r₁ r₂ : Lantern.Contract.Run),
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a →
    SamePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    Exec e₁ f₁ r₁ → Exec e₂ f₂ r₂ →
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁, hr₁, hc₁, _, _, hrds₁, hwrs₁, hcls₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', tr₂, hr₂, hc₂, _, _, hrds₂, hwrs₂, hcls₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨t₁, htr₁, hcl₁, rfl⟩
  rcases hex2 with ⟨t₂, htr₂, hcl₂, rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr₁ hc₁ htr₁ hcl₁
  obtain ⟨rfl, rfl⟩ := closes_unique hr₂ hc₂ htr₂ hcl₂
  have hfit_cg : Fits a.custodyGroup 8 := hent1.2.2.1
  have hfit_cfg : Fits a.config configSize := hent1.2.2.2.2.1
  have hfit_out : Fits a.out (listSize m₁ a.out) := hent1.2.2.2.2.2.2.2.1
  have hout_ge8 : 8 ≤ listSize m₁ a.out := hent1.2.2.2.2.2.2.1
  have hcg_eq : custodyGroupVal m₁ a = custodyGroupVal m₂ a := by
    apply readLE_eq_of_agree
    intro k hk
    apply hnonsec (addr (a.custodyGroup + k))
    · left; rw [← addr_add_nat a.custodyGroup k (by dsimp [Fits] at hfit_cg; omega)]
      exact within_of_add hfit_cg hk
    · exact fun h => h
  have hgroups_eq : custodyGroups m₁ a = custodyGroups m₂ a := by
    apply readLE_eq_of_agree
    intro k hk
    apply hnonsec (addr (a.config + 296 + k))
    · right; left; unfold Within addr
      dsimp [Fits, configSize] at hfit_cfg ⊢
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact fun h => h
  have houtSz_eq : listSize m₁ a.out = listSize m₂ a.out := by
    apply readLE_eq_of_agree
    intro k hk
    apply hnonsec (addr (a.out + k))
    · right; right; rw [← addr_add_nat a.out k (by dsimp [Fits] at hfit_out; omega)]
      exact within_of_add (by dsimp [Fits] at hfit_out ⊢; omega) hk
    · exact fun h => h
  have hfilt : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    have hs : stack e₁ p ↔ stack e₂ p := by
      simp [stack, stackLow, hpub.2.2.2.1, hpub.2.2.2.2.2.1]
    have hc : code e₁ p ↔ code e₂ p := by
      simp [code, hpub.1, hfix1.1, hfix2.1]
    simp only [hs, hc]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hrds₁, hrds₂, hcg_eq, hgroups_eq, hfilt]
  · rw [hwrs₁, hwrs₂, hcg_eq, hgroups_eq, houtSz_eq, hfilt]
  · rw [hcls₁, hcls₂]
  · rw [hstp₁, hstp₂, hcg_eq, hgroups_eq, houtSz_eq]

private def nvArgs : Args := ⟨.mainnet, .fulu, 0x20000, 0x30000, 0x40000⟩
private def nvBase : Val := 0x1000#64
private def nvRsp : Val := 0x10008#64
private def nvMem0 : Mem := mkCodeMem nvBase bytes0
private def nvMem : Mem := nvMem0.writeSize .q (addr nvArgs.out) 8#64

private theorem nv_hload0 : bytesLoaded bytes0 nvBase nvMem0 :=
  mkCodeMem_bytesLoaded nvBase bytes0 (by decide) (by decide)

private theorem nv_hfit_out8 : Fits nvArgs.out 8 := by
  unfold Fits nvArgs; decide

private theorem nv_houtSz : listSize nvMem.read nvArgs.out = 8 := by
  change readLE nvMem.read nvArgs.out 8 = 8
  dsimp only [nvMem]
  change readLE (nvMem0.writeN (addr nvArgs.out) 8#64 8).read nvArgs.out 8 = 8
  rw [readLE_write8 nvMem0 nvArgs.out 8#64 nv_hfit_out8]; rfl

private theorem nv_hload : bytesLoaded bytes0 nvBase nvMem := by
  dsimp only [nvMem]
  apply bytesLoaded_writeSize_q nv_hload0 _ nv_hfit_out8
  intro p hp hc
  unfold Within at hp; dsimp [nvArgs] at hp
  have hp_lt : p.toNat < 0x40008 := hp.2
  have hp_ge : 0x40000 ≤ p.toNat := hp.1
  change (p - nvBase).toNat < 97 at hc
  dsimp [nvBase] at hc; bv_omega

private theorem nv_hret_can : canonical (nvMem.readSize .q nvRsp) = true := by
  have h0 : nvMem.readSize .q nvRsp = ({} : Mem).readSize .q nvRsp := by
    apply readSize_q_eq_of_agree
    intro j hj
    dsimp only [nvMem]
    have hnw : ¬Within nvArgs.out 8 (nvRsp + BitVec.ofNat 64 j) := by
      unfold Within; dsimp [nvArgs, nvRsp]; bv_omega
    rw [writeSize_q_unchanged nvMem0 nvArgs.out 8#64 nv_hfit_out8 _ hnw]
    dsimp only [nvMem0, mkCodeMem, Mem.read]
    have hfind : List.find? (fun p => p.fst == nvRsp + BitVec.ofNat 64 j)
        (List.map (fun i => (nvBase + BitVec.ofNat 64 i.val, bytes0[i.val].toBitVec))
          (List.finRange bytes0.size)) = none := by
      rw [List.find?_eq_none]
      intro ⟨p0, b0⟩ hab
      simp only [List.mem_map, List.mem_finRange] at hab
      rcases hab with ⟨k, _, hk⟩
      have hp0 : p0 = nvBase + BitVec.ofNat 64 k.val := congrArg Prod.fst hk.symm
      rw [hp0]; simp only [beq_iff_eq]
      intro heq
      have hklt : k.val < 97 := k.isLt
      dsimp [nvBase, nvRsp] at heq; bv_omega
    simp [hfind]
  rw [h0]; decide

private def nvRegs : Regs :=
  ((((({} : Regs).set .rsp nvRsp).set .rdi (addr nvArgs.custodyGroup)).set .rsi (addr nvArgs.config)).set .rdx (addr nvArgs.out))
private def nvCpu : Cpu := { regs := nvRegs, rip := nvBase, flags := {}, mem := nvMem }
private def nvAuth : Lantern.Reference.Authority :=
  { readable := fun p => (p - nvBase).toNat < bytes0.size ∨
      (p - (nvRsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
      spec.readable nvMem.read nvArgs p ∨ spec.writable nvMem.read nvArgs p
    writable := fun p => (p - (nvRsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
      spec.writable nvMem.read nvArgs p
    executable := fun p => (p - nvBase).toNat < bytes0.size }
private def nvEnv : Contract.Env :=
  { base := nvBase
    textSize := bytes0.size
    fetch := fetchAt bytes0 instrAt nvBase
    loaded := bytesLoaded bytes0 nvBase
    valid := True
    calleeName := fun _ => ""
    cpu := nvCpu
    authority := nvAuth
    bound := 8
    entryOffset := 0 }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨nvEnv, nvMem.read, nvArgs,
    ⟨Or.inl rfl, by decide, by unfold Fits nvArgs; decide, by decide, by unfold Fits configSize nvArgs; decide,
     by decide, by rw [nv_houtSz]; decide, by rw [nv_houtSz]; unfold Fits nvArgs; decide,
     by rw [nv_houtSz]; dsimp [Apart, nvArgs, configSize]; omega,
     by rw [nv_houtSz]; dsimp [Apart, nvArgs, configSize]; omega⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := nv_hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, ComputeColumnsForCustodyGroup.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => exfalso; simp [argsList, ComputeColumnsForCustodyGroup.argsList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := nv_hret_can
      stackApart := fun p hp => by
        change (p - (nvRsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : nvRsp + 8 - BitVec.ofNat 64 8 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          have plt := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬(p - 0x1000#64).toNat < 97; bv_omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp [nvArgs, configSize] at h1 h2 <;> omega
        · rintro ⟨h1, h2⟩; rw [nv_houtSz] at h2; dsimp [nvArgs] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        rw [nv_houtSz] at h2
        change ¬(p - 0x1000#64).toNat < 97
        dsimp [nvArgs] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_compute_columns_for_custody_group

namespace Lantern.X86_64.lantern_compute_columns_for_custody_group

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeColumnsForCustodyGroup.Args :=
  Lantern.Proofs.X86_64.lantern_compute_columns_for_custody_group.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeColumnsForCustodyGroup.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_compute_columns_for_custody_group.stepBound

theorem equal :
    Lantern.Reference.ComputeColumnsForCustodyGroup.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_compute_columns_for_custody_group.equal

theorem publicTrace :
    Lantern.Reference.ComputeColumnsForCustodyGroup.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_compute_columns_for_custody_group.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeColumnsForCustodyGroup.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_compute_columns_for_custody_group.nonVacuity

end Lantern.X86_64.lantern_compute_columns_for_custody_group
