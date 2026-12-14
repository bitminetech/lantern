import LanternReference.IsWithinSlotRange
import LanternModels.X86_64.lantern_is_within_slot_rangeImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_is_within_slot_range` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0) across all 8 forks (`phase0`..`gloas`),
both presets (`mainnet`, `minimal`), and all 3 supported OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_is_within_slot_range

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_within_slot_range
open Lantern.Reference
open Lantern.Reference.IsWithinSlotRange
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 262144

abbrev spec := Lantern.Reference.IsWithinSlotRange.spec
abbrev argsList := Lantern.Reference.IsWithinSlotRange.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 33

private theorem bytes0_size : bytes0.size = 127 := by decide

private abbrev i0   : Instr := ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩
private abbrev i3   : Instr := ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
private abbrev i6   : Instr := ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩
private abbrev i13  : Instr := ⟨.jcc .b 6#64, 2⟩
private abbrev i15  : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 0x10#64 }), 4⟩
private abbrev i19  : Instr := ⟨.jcc .ae 7#64, 2⟩
private abbrev i21  : Instr := ⟨.mov .q (.reg .rax) (.imm 0xffffffffffffffff#64), 7⟩
private abbrev i28  : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
private abbrev i31  : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
private abbrev i34  : Instr := ⟨.bin .add .q (.reg .rdx) (.mem { base := some .rdi, disp := 0x280#64 }), 7⟩
private abbrev i41  : Instr := ⟨.jcc .ae 7#64, 2⟩
private abbrev i43  : Instr := ⟨.mov .q (.reg .rdx) (.imm 0xffffffffffffffff#64), 7⟩
private abbrev i50  : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩
private abbrev i53  : Instr := ⟨.jcc .b 0x45#64, 2⟩
private abbrev i55  : Instr := ⟨.bin .add .q (.reg .rsi) (.reg .r9), 3⟩
private abbrev i58  : Instr := ⟨.jcc .b 0x3a#64, 2⟩
private abbrev i60  : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 1#64), 4⟩
private abbrev i64  : Instr := ⟨.jcc .b 0x34#64, 2⟩
private abbrev i66  : Instr := ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
private abbrev i69  : Instr := ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩
private abbrev i76  : Instr := ⟨.jcc .b 6#64, 2⟩
private abbrev i78  : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 0x10#64 }), 4⟩
private abbrev i82  : Instr := ⟨.jcc .ae 7#64, 2⟩
private abbrev i84  : Instr := ⟨.mov .q (.reg .rax) (.imm 0xffffffffffffffff#64), 7⟩
private abbrev i91  : Instr := ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
private abbrev i94  : Instr := ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩
private abbrev i97  : Instr := ⟨.bin .add .q (.reg .rdx) (.mem { base := some .rdi, disp := 0x280#64 }), 7⟩
private abbrev i104 : Instr := ⟨.jcc .ae 7#64, 2⟩
private abbrev i106 : Instr := ⟨.mov .q (.reg .rdx) (.imm 0xffffffffffffffff#64), 7⟩
private abbrev i113 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
private abbrev i116 : Instr := ⟨.jcc .b 6#64, 2⟩
private abbrev i118 : Instr := ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩
private abbrev i123 : Instr := ⟨.ret, 1⟩
private abbrev i124 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i126 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0   => some i0
  | 3   => some i3
  | 6   => some i6
  | 13  => some i13
  | 15  => some i15
  | 19  => some i19
  | 21  => some i21
  | 28  => some i28
  | 31  => some i31
  | 34  => some i34
  | 41  => some i41
  | 43  => some i43
  | 50  => some i50
  | 53  => some i53
  | 55  => some i55
  | 58  => some i58
  | 60  => some i60
  | 64  => some i64
  | 66  => some i66
  | 69  => some i69
  | 76  => some i76
  | 78  => some i78
  | 82  => some i82
  | 84  => some i84
  | 91  => some i91
  | 94  => some i94
  | 97  => some i97
  | 104 => some i104
  | 106 => some i106
  | 113 => some i113
  | 116 => some i116
  | 118 => some i118
  | 123 => some i123
  | 124 => some i124
  | 126 => some i126
  | _   => none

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

private theorem run_cons {fetch : Cpu → Option Instr} {s s1 f : Cpu} {i : Instr} {pc : Val}
    {tr : List (Val × Instr)} (hlive : s.ms = none) (hfetch : fetch s = some i)
    (hpc : s.rip = pc) (hstep : s1 = X86.step i s) (hrest : Run fetch s1 tr f) :
    Run fetch s ((pc, i) :: tr) f := by
  subst hpc; subst hstep; exact .step hlive hfetch hrest

/-! ## Step Lemmas -/

private theorem step_mov_reg (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s =
      (s.setReg .q dst (s.getReg .q src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_imm (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get dst = v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst) (.imm v), len⟩ s =
      (s.setReg .q dst v).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_d_one (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i118 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 1#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i118 s =
      (s.setReg .d .rax (Value.trunc .d 1#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d 1#64 = 1#64 := by decide
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, Cpu.setReg]
    simp [Value.writeView, Value.trunc, Size.mask]
  · intro g hg
    rw [Cpu.setRip_regs, Cpu.setReg]
    simp [regs_set_ne _ .rax g hg.symm]

private theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i124 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i124 s =
      let s1 := s.undefBit.2
      ((s1.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)) s.undefBit.1 s.flags)).setReg
        .d .rax (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult]
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_mul_dur (s : Cpu) (hlive : s.ms = none) :
    let a := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
    let lo := s.regs.get .rax
    let s' := X86.step ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = Value.mulOverflow .q lo a ∧
    s'.regs.get .rax = (Value.mulPair .q lo a).1 ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩ s =
      let a := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
          s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair .q pair.1 pair.2).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit, Flags.mulFlags]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx .rax (by decide)]
  · intro g hrax hrdx
    simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx g hrdx.symm, regs_set_ne _ .rax g hrax.symm]

private theorem step_add_mem (dst : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get dst
    let b := s.mem.readSize .q (s.regs.get .rdi + disp)
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some .rdi, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ a.toNat + b.toNat) ∧
    s'.regs.get dst = a + b ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some .rdi, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get .rdi + disp)
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  dsimp only
  simp only [Flags.addResult, Flags.add, Flags.addCF, uval_q, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get dst
    let b := s.regs.get src
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ a.toNat + b.toNat) ∧
    s'.regs.get dst = a + b ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s =
      let a := s.getReg .q dst
      let b := s.getReg .q src
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  dsimp only
  simp only [Flags.addResult, Flags.add, Flags.addCF, uval_q, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_ri (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get dst
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ a.toNat + v.toNat) ∧
    s'.regs.get dst = a + v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s =
      let a := s.getReg .q dst
      ((s.setFlags (Flags.add .q a v s.flags)).setReg .q dst (Flags.addResult .q a v)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  dsimp only
  simp only [Flags.addResult, Flags.add, Flags.addCF, uval_q, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_cmp_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get dst).toNat < (s.regs.get src).toNat) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg dst) (.reg src), len⟩ s =
      (s.setFlags (Flags.sub .q (s.getReg .q dst) (s.getReg .q src) s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.setFlags]
  rw [heq]
  simp only [Flags.sub, Flags.subCF, uval_q, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_b (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .b d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + d else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step ⟨.jcc .b d, 2⟩ s = s.setRip (s.rip + 2#64 + d) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq, hcf]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have heq : X86.step ⟨.jcc .b d, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf, Cpu.setRip]
    rw [heq, ite_eq_right hcf]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_ae (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = false → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .ae d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if !s.flags.cf then s.rip + 2#64 + d else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = false
  · have heq : X86.step ⟨.jcc .ae d, 2⟩ s = s.setRip (s.rip + 2#64 + d) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq, hcf]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have htrue : s.flags.cf = true := by cases h : s.flags.cf <;> simp_all
    have heq : X86.step ⟨.jcc .ae d, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, htrue, Cpu.setRip]
    rw [heq, htrue]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i123 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i123 s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ## Access Helpers -/

private theorem accessOf_i6 (s : Cpu) :
    accessOf i6 s = [⟨false, s.regs.get .rdi + 0x1a0#64, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]
private theorem accessOf_i15 (s : Cpu) :
    accessOf i15 s = [⟨false, s.regs.get .rdi + 0x10#64, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]
private theorem accessOf_i34 (s : Cpu) :
    accessOf i34 s = [⟨false, s.regs.get .rdi + 0x280#64, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]
private theorem accessOf_i69 (s : Cpu) :
    accessOf i69 s = [⟨false, s.regs.get .rdi + 0x1a0#64, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]
private theorem accessOf_i78 (s : Cpu) :
    accessOf i78 s = [⟨false, s.regs.get .rdi + 0x10#64, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]
private theorem accessOf_i97 (s : Cpu) :
    accessOf i97 s = [⟨false, s.regs.get .rdi + 0x280#64, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

private theorem dataBytes_cons_empty (e : Env) (w : Bool) (s : Cpu) (i : Instr)
    (h : accessOf i s = []) (rest : List (Cpu × Instr)) :
    dataBytes e w ((s, i) :: rest) = dataBytes e w rest := by
  simp [dataBytes, accessList, h]

private theorem dataBytes_cons_read_false (e : Env) (s : Cpu) (i : Instr) (a : Val)
    (h : accessOf i s = [⟨false, a, 8⟩]) (rest : List (Cpu × Instr)) :
    dataBytes e false ((s, i) :: rest) =
      ((DataAccess.addresses ⟨false, a, 8⟩).filter
        fun p => !(decide (stack e p)) && !(decide (code e p))) ++
      dataBytes e false rest := by
  simp [dataBytes, accessList, h, List.filter_append]

private theorem dataBytes_cons_read_true (e : Env) (s : Cpu) (i : Instr) (a : Val)
    (h : accessOf i s = [⟨false, a, 8⟩]) (rest : List (Cpu × Instr)) :
    dataBytes e true ((s, i) :: rest) = dataBytes e true rest := by
  simp [dataBytes, accessList, h]

private theorem dataBytes_nil (e : Env) (w : Bool) : dataBytes e w [] = [] := rfl

/-! ## Arithmetic & Saturation Helpers -/

private theorem mulOverflow_iff (x y : BitVec 64) :
    Value.mulOverflow .q x y = decide (2 ^ 64 ≤ x.toNat * y.toNat) := by
  unfold Value.mulOverflow Value.mulPair
  rw [uval_q, uval_q]
  have hx := x.isLt; have hy := y.isLt
  have hle : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := by omega
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hprod
  have hbv : BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) = 0#64 ↔
      (x.toNat * y.toNat) / 2 ^ 64 = 0 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] using this
    · intro h; simp [h]
  by_cases hge : 2 ^ 64 ≤ x.toNat * y.toNat
  · have hpos : 0 < (x.toNat * y.toNat) / 2 ^ 64 := Nat.div_pos hge (by decide)
    have hne : BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) ≠ 0#64 := fun h => by
      have := hbv.mp h; omega
    simp [hge, hne]
  · have hz : (x.toNat * y.toNat) / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
    simp [show ¬(2 ^ 64 ≤ x.toNat * y.toNat) from hge, hbv.mpr hz]

private theorem mulPair_fst_toNat (x y : BitVec 64) (hlt : x.toNat * y.toNat < 2 ^ 64) :
    (Value.mulPair .q x y).1 = BitVec.ofNat 64 (x.toNat * y.toNat) := by
  unfold Value.mulPair
  rw [uval_q, uval_q]
  change BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) = _
  rw [Nat.mod_eq_of_lt hlt]

private def satSlotTime (m : Lantern.Reference.Memory) (a : Args) (sVal : Nat) : Nat :=
  min (sVal * slotDurationMs m a + genesisTimeMs m a) (2 ^ 64 - 1)

private def satWithDisp (x disp : Nat) : Nat :=
  min (x + disp) (2 ^ 64 - 1)

private theorem satSlotTime_lt (m : Lantern.Reference.Memory) (a : Args) (sVal : Nat) :
    satSlotTime m a sVal < 2 ^ 64 := by
  unfold satSlotTime; omega

private theorem satWithDisp_lt (x disp : Nat) : satWithDisp x disp < 2 ^ 64 := by
  unfold satWithDisp; omega

private theorem fits_dur {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by
  unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at h
  unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS
  omega

private theorem fits_gen {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by
  unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at h
  unfold Fits STORE_GENESIS_TIME_MS
  omega

private theorem fits_disp {a : Args} (h : Fits a.store STORE_FIXED) :
    Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by
  unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at h
  unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY
  omega

/-! ## Modular Execution Traces & Simulation -/

private def slotTimeTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (off : Nat) (sVal : Nat) : List (Val × Instr) :=
  let pre := [
    (e.base + BitVec.ofNat 64 off, i3),
    (e.base + BitVec.ofNat 64 (off + 3), i6),
    (e.base + BitVec.ofNat 64 (off + 10), i13)
  ]
  if 2 ^ 64 ≤ sVal * slotDurationMs m a then
    pre ++ [(e.base + BitVec.ofNat 64 (off + 18), i21)]
  else if 2 ^ 64 ≤ sVal * slotDurationMs m a + genesisTimeMs m a then
    pre ++ [(e.base + BitVec.ofNat 64 (off + 12), i15),
            (e.base + BitVec.ofNat 64 (off + 16), i19),
            (e.base + BitVec.ofNat 64 (off + 18), i21)]
  else
    pre ++ [(e.base + BitVec.ofNat 64 (off + 12), i15),
            (e.base + BitVec.ofNat 64 (off + 16), i19)]

private def withDisp1Trace (e : Env) : List (Val × Instr) :=
  [(e.base + 28#64, i28), (e.base + 31#64, i31), (e.base + 34#64, i34), (e.base + 41#64, i41)]

private def withDisp2Trace (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (endTimeSat : Nat) : List (Val × Instr) :=
  let pre := [(e.base + 91#64, i91), (e.base + 94#64, i94),
              (e.base + 97#64, i97), (e.base + 104#64, i104)]
  if 2 ^ 64 ≤ endTimeSat + disparity m a then
    pre ++ [(e.base + 106#64, i106)]
  else
    pre

private def ret1Trace (e : Env) : List (Val × Instr) :=
  [(e.base + 118#64, i118), (e.base + 123#64, i123)]

private def ret0Trace (e : Env) : List (Val × Instr) :=
  [(e.base + 124#64, i124), (e.base + 126#64, i126)]

private def fullTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List (Val × Instr) :=
  let startTrace := [(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
    [(e.base + 50#64, i50), (e.base + 53#64, i53)]
  if a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a then
    startTrace ++ ret0Trace e
  else if 2 ^ 64 ≤ a.slot + a.slot_range then
    startTrace ++ [(e.base + 55#64, i55), (e.base + 58#64, i58)] ++ ret1Trace e
  else if 2 ^ 64 ≤ a.slot + a.slot_range + 1 then
    startTrace ++ [(e.base + 55#64, i55), (e.base + 58#64, i58),
                   (e.base + 60#64, i60), (e.base + 64#64, i64)] ++ ret1Trace e
  else
    let after := a.slot + a.slot_range + 1
    let endSat := satSlotTime m a after
    let earliestSat := satWithDisp endSat (disparity m a)
    let tail := if earliestSat < a.current_time_ms then ret0Trace e else ret1Trace e
    startTrace ++ [(e.base + 55#64, i55), (e.base + 58#64, i58),
                   (e.base + 60#64, i60), (e.base + 64#64, i64)] ++
      slotTimeTrace e m a 66 after ++ withDisp2Trace e m a endSat ++
      [(e.base + 113#64, i113), (e.base + 116#64, i116)] ++ tail

private theorem slotTime_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (off : Nat) (hoff : off = 3 ∨ off = 66) (sVal : Nat) (hsVal : sVal < 2 ^ 64)
    (s0 : Cpu)
    (hstore_fit : Fits a.store STORE_FIXED) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hlive : s0.ms = none) (hmem : s0.mem = e.cpu.mem) (hrip : s0.rip = e.base + BitVec.ofNat 64 off)
    (hdf : s0.flags.df = false) (hrdi : s0.regs.get .rdi = addr a.store)
    (hrsi : s0.regs.get .rsi = BitVec.ofNat 64 sVal)
    (hrcx : s0.regs.get .rcx = addr a.current_time_ms)
    (hr9 : s0.regs.get .r9 = addr a.slot_range)
    (hrsp : s0.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g ∈ sysvCalleeSaved, s0.regs.get g = e.cpu.regs.get g) :
    ∃ sOut, Run e.fetch s0 (slotTimeTrace e m a off sVal) sOut ∧
      sOut.ms = none ∧ sOut.mem = e.cpu.mem ∧ sOut.rip = e.base + BitVec.ofNat 64 (off + 25) ∧
      sOut.flags.df = false ∧
      sOut.regs.get .rax = BitVec.ofNat 64 (satSlotTime m a sVal) ∧
      sOut.regs.get .rdi = addr a.store ∧
      sOut.regs.get .rsi = BitVec.ofNat 64 sVal ∧
      sOut.regs.get .rcx = addr a.current_time_ms ∧
      sOut.regs.get .r9 = addr a.slot_range ∧
      sOut.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, sOut.regs.get g = e.cpu.regs.get g) := by
  obtain ⟨_, hfetch, hload_fn, _, _⟩ := id hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hdur_fit := fits_dur hstore_fit
  have hgen_fit := fits_gen hstore_fit
  have hadd_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS) :=
    addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
  have hadd_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS) :=
    addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)
  have hoff_fit_0 : off < bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hoff_fit_3 : off + 3 < bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hoff_fit_10 : off + 10 < bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hoff_fit_12 : off + 12 < bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hoff_fit_16 : off + 16 < bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hoff_fit_18 : off + 18 < bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hoff_fit_25 : off + 25 < bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hinstr_0 : instrAt off = some i3 := by rcases hoff with rfl | rfl <;> rfl
  have hinstr_3 : instrAt (off + 3) = some i6 := by rcases hoff with rfl | rfl <;> rfl
  have hinstr_10 : instrAt (off + 10) = some i13 := by rcases hoff with rfl | rfl <;> rfl
  have hinstr_12 : instrAt (off + 12) = some i15 := by rcases hoff with rfl | rfl <;> rfl
  have hinstr_16 : instrAt (off + 16) = some i19 := by rcases hoff with rfl | rfl <;> rfl
  have hinstr_18 : instrAt (off + 18) = some i21 := by rcases hoff with rfl | rfl <;> rfl
  -- Step 1: i3 (mov %rsi, %rax)
  have hf1 : e.fetch s0 = some i3 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ off i3 (hmem ▸ hload) hrip hinstr_0 (by rcases hoff with rfl | rfl <;> rw [bytes0_size] <;> decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i3 s0 := ⟨_, rfl⟩
  have hst1 := step_mov_reg .rax .rsi 3 s0 hlive; rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 (off + 3) := by
    rw [hs1_rip0, hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem_eq : s1.mem = e.cpu.mem := by rw [hs1_mem, hmem]
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 sVal := by rw [hs1_rax0, hrsi]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = BitVec.ofNat 64 sVal := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rcx : s1.regs.get .rcx = addr a.current_time_ms := by rw [hs1_regs .rcx (by decide), hrcx]
  have hs1_r9 : s1.regs.get .r9 = addr a.slot_range := by rw [hs1_regs .r9 (by decide), hr9]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide), hrsp]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1_regs g hg', hcs g hg]
  have hs1_df_f : s1.flags.df = false := by rw [hs1_df, hdf]
  -- Step 2: i6 (mulq 0x1a0(%rdi))
  have hf2 : e.fetch s1 = some i6 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ (off + 3) i6 (hs1_mem_eq ▸ hload) hs1_rip hinstr_3 (by rcases hoff with rfl | rfl <;> rw [bytes0_size] <;> decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i6 s1 := ⟨_, rfl⟩
  have hst2 := step_mul_dur s1 hs1_live; rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_cf0, hs2_rax0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 (off + 10) := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]
    rcases hoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
  have hs2_mem_eq : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem_eq]
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide) (by decide), hs1_rdi]
  have hs2_rsi : s2.regs.get .rsi = BitVec.ofNat 64 sVal := by rw [hs2_regs .rsi (by decide) (by decide), hs1_rsi]
  have hs2_rcx : s2.regs.get .rcx = addr a.current_time_ms := by rw [hs2_regs .rcx (by decide) (by decide), hs1_rcx]
  have hs2_r9 : s2.regs.get .r9 = addr a.slot_range := by rw [hs2_regs .r9 (by decide) (by decide), hs1_r9]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide) (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg2 : g ≠ .rdx := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g hg1 hg2, hs1_cs g hg]
  have hs2_df_f : s2.flags.df = false := by rw [hs2_df, hs1_df_f]
  have hmem_s1 : ∀ p, s1.mem.read p = m p := fun p => by rw [hs1_mem_eq]; exact hadm.memory p
  have hdur_read : s1.mem.readSize .q (s1.regs.get .rdi + 0x1a0#64) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs1_rdi, hadd_dur]; exact readSize_q_eq_ofNat_u64At s1.mem m _ hmem_s1 hdur_fit
  have hsVal_toNat : (BitVec.ofNat 64 sVal).toNat = sVal := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsVal]
  have hdur_toNat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
  have hs2_cf : s2.flags.cf = decide (2 ^ 64 ≤ sVal * slotDurationMs m a) := by
    rw [hs2_cf0, hs1_rax, hdur_read, mulOverflow_iff, hsVal_toNat, hdur_toNat]
  -- Step 3: i13 (jb 6#64)
  have hf3 : e.fetch s2 = some i13 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ (off + 10) i13 (hs2_mem_eq ▸ hload) hs2_rip hinstr_10 (by rcases hoff with rfl | rfl <;> rw [bytes0_size] <;> decide)
  have hcan_18 : canonical (s2.rip + 2#64 + 6#64) = true := by
    have h18 : s2.rip + 2#64 + 6#64 = e.base + BitVec.ofNat 64 (off + 18) := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]
      rcases hoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    rw [h18]; exact bytesLoaded_canonical_at hload (off + 18) hoff_fit_18
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i13 s2 := ⟨_, rfl⟩
  have hst3 := step_jcc_b 6#64 s2 hs2_live (fun _ => hcan_18); rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_regs⟩ := hst3
  have hs3_mem_eq : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem_eq]
  have hs3_load : bytesLoaded bytes0 e.base s3.mem := hs3_mem_eq ▸ hload
  have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hs3_regs, hs2_rdi]
  have hs3_rsi : s3.regs.get .rsi = BitVec.ofNat 64 sVal := by rw [hs3_regs, hs2_rsi]
  have hs3_rcx : s3.regs.get .rcx = addr a.current_time_ms := by rw [hs3_regs, hs2_rcx]
  have hs3_r9 : s3.regs.get .r9 = addr a.slot_range := by rw [hs3_regs, hs2_r9]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs3_regs, hs2_cs g hg]
  have hs3_df_f : s3.flags.df = false := by rw [hs3_df, hs2_df_f]
  have hpre_run : Run e.fetch s0
      [(e.base + BitVec.ofNat 64 off, i3), (e.base + BitVec.ofNat 64 (off + 3), i6),
       (e.base + BitVec.ofNat 64 (off + 10), i13)] s3 :=
    run_cons hlive hf1 hrip hs1_eq
      (run_cons hs1_live hf2 hs1_rip hs2_eq
        (run_cons hs2_live hf3 hs2_rip hs3_eq (.nil s3)))
  by_cases hov1 : 2 ^ 64 ≤ sVal * slotDurationMs m a
  · have hcf_t : s2.flags.cf = true := by rw [hs2_cf]; exact decide_eq_true hov1
    have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 (off + 18) := by
      rw [hs3_rip0, hcf_t, ite_eq_left rfl, hs2_rip, BitVec.add_assoc, BitVec.add_assoc]
      rcases hoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hf4 : e.fetch s3 = some i21 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ (off + 18) i21 hs3_load hs3_rip hinstr_18 (by rcases hoff with rfl | rfl <;> rw [bytes0_size] <;> decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i21 s3 := ⟨_, rfl⟩
    have hst4 := step_mov_imm .rax 0xffffffffffffffff#64 7 s3 hs3_live; rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_rax, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 (off + 25) := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]
      rcases hoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hsat : satSlotTime m a sVal = 2 ^ 64 - 1 := by unfold satSlotTime; omega
    have htr : slotTimeTrace e m a off sVal =
        [(e.base + BitVec.ofNat 64 off, i3), (e.base + BitVec.ofNat 64 (off + 3), i6),
         (e.base + BitVec.ofNat 64 (off + 10), i13)] ++
        [(e.base + BitVec.ofNat 64 (off + 18), i21)] := by
      unfold slotTimeTrace; simp [hov1]
    refine ⟨s4, ?_, hs4_live, by rw [hs4_mem, hs3_mem_eq], hs4_rip, by rw [hs4_df, hs3_df_f],
      by rw [hs4_rax, hsat], by rw [hs4_regs .rdi (by decide), hs3_rdi],
      by rw [hs4_regs .rsi (by decide), hs3_rsi], by rw [hs4_regs .rcx (by decide), hs3_rcx],
      by rw [hs4_regs .r9 (by decide), hs3_r9], by rw [hs4_regs .rsp (by decide), hs3_rsp],
      fun g hg => by
        have hg' : g ≠ .rax := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs4_regs g hg', hs3_cs g hg]⟩
    rw [htr]; exact hpre_run.append (run_cons hs3_live hf4 hs3_rip hs4_eq (.nil s4))
  · have hmul_lt : sVal * slotDurationMs m a < 2 ^ 64 := by omega
    have hcf_f : s2.flags.cf = false := by rw [hs2_cf]; exact decide_eq_false (by omega)
    have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 (off + 12) := by
      rw [hs3_rip0, hcf_f, ite_eq_right (by decide), hs2_rip, BitVec.add_assoc]
      rcases hoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (sVal * slotDurationMs m a) := by
      rw [hs3_regs, hs2_rax0, hs1_rax, hdur_read, mulPair_fst_toNat _ _ (by rw [hsVal_toNat, hdur_toNat]; exact hmul_lt),
        hsVal_toNat, hdur_toNat]
    -- Step 4: i15 (add 0x10(%rdi), %rax)
    have hf4 : e.fetch s3 = some i15 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ (off + 12) i15 hs3_load hs3_rip hinstr_12 (by rcases hoff with rfl | rfl <;> rw [bytes0_size] <;> decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i15 s3 := ⟨_, rfl⟩
    have hst4 := step_add_mem .rax 0x10#64 4 s3 hs3_live; rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_cf0, hs4_rax0, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 (off + 16) := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]
      rcases hoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
    have hs4_mem_eq : s4.mem = e.cpu.mem := by rw [hs4_mem, hs3_mem_eq]
    have hs4_load : bytesLoaded bytes0 e.base s4.mem := hs4_mem_eq ▸ hload
    have hmem_s3 : ∀ p, s3.mem.read p = m p := fun p => by rw [hs3_mem_eq]; exact hadm.memory p
    have hgen_read : s3.mem.readSize .q (s3.regs.get .rdi + 0x10#64) = BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs3_rdi, hadd_gen]; exact readSize_q_eq_ofNat_u64At s3.mem m _ hmem_s3 hgen_fit
    have hprod_toNat : (BitVec.ofNat 64 (sVal * slotDurationMs m a)).toNat = sVal * slotDurationMs m a := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt]
    have hgen_toNat : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
    have hs4_cf : s4.flags.cf = decide (2 ^ 64 ≤ sVal * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs4_cf0, hs3_rax, hgen_read, hprod_toNat, hgen_toNat]
    have hs4_rax : s4.regs.get .rax =
        BitVec.ofNat 64 (sVal * slotDurationMs m a) + BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs4_rax0, hs3_rax, hgen_read]
    have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hs4_regs .rdi (by decide), hs3_rdi]
    have hs4_rsi : s4.regs.get .rsi = BitVec.ofNat 64 sVal := by rw [hs4_regs .rsi (by decide), hs3_rsi]
    have hs4_rcx : s4.regs.get .rcx = addr a.current_time_ms := by rw [hs4_regs .rcx (by decide), hs3_rcx]
    have hs4_r9 : s4.regs.get .r9 = addr a.slot_range := by rw [hs4_regs .r9 (by decide), hs3_r9]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4_regs g hg', hs3_cs g hg]
    have hs4_df_f : s4.flags.df = false := by rw [hs4_df, hs3_df_f]
    -- Step 5: i19 (jae 7#64)
    have hf5 : e.fetch s4 = some i19 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ (off + 16) i19 hs4_load hs4_rip hinstr_16 (by rcases hoff with rfl | rfl <;> rw [bytes0_size] <;> decide)
    have hcan_25 : canonical (s4.rip + 2#64 + 7#64) = true := by
      have h25 : s4.rip + 2#64 + 7#64 = e.base + BitVec.ofNat 64 (off + 25) := by
        rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]
        rcases hoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
      rw [h25]; exact bytesLoaded_canonical_at hload (off + 25) hoff_fit_25
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i19 s4 := ⟨_, rfl⟩
    have hst5 := step_jcc_ae 7#64 s4 hs4_live (fun _ => hcan_25); rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_regs⟩ := hst5
    have hs5_mem_eq : s5.mem = e.cpu.mem := by rw [hs5_mem, hs4_mem_eq]
    have hs5_load : bytesLoaded bytes0 e.base s5.mem := hs5_mem_eq ▸ hload
    have hs5_rdi : s5.regs.get .rdi = addr a.store := by rw [hs5_regs, hs4_rdi]
    have hs5_rsi : s5.regs.get .rsi = BitVec.ofNat 64 sVal := by rw [hs5_regs, hs4_rsi]
    have hs5_rcx : s5.regs.get .rcx = addr a.current_time_ms := by rw [hs5_regs, hs4_rcx]
    have hs5_r9 : s5.regs.get .r9 = addr a.slot_range := by rw [hs5_regs, hs4_r9]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs, hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs5_regs, hs4_cs g hg]
    have hs5_df_f : s5.flags.df = false := by rw [hs5_df, hs4_df_f]
    have hmid_run : Run e.fetch s3
        [(e.base + BitVec.ofNat 64 (off + 12), i15), (e.base + BitVec.ofNat 64 (off + 16), i19)] s5 :=
      run_cons hs3_live hf4 hs3_rip hs4_eq (run_cons hs4_live hf5 hs4_rip hs5_eq (.nil s5))
    by_cases hov2 : 2 ^ 64 ≤ sVal * slotDurationMs m a + genesisTimeMs m a
    · have hcf_t : s4.flags.cf = true := by rw [hs4_cf]; exact decide_eq_true hov2
      have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 (off + 18) := by
        rw [hs5_rip0, hcf_t, show (!true) = false from rfl, ite_eq_right (by decide), hs4_rip, BitVec.add_assoc]
        rcases hoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
      have hf6 : e.fetch s5 = some i21 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ (off + 18) i21 hs5_load hs5_rip hinstr_18 (by rcases hoff with rfl | rfl <;> rw [bytes0_size] <;> decide)
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i21 s5 := ⟨_, rfl⟩
      have hst6 := step_mov_imm .rax 0xffffffffffffffff#64 7 s5 hs5_live; rw [← hs6_eq] at hst6
      obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_rax, hs6_regs⟩ := hst6
      have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 (off + 25) := by
        rw [hs6_rip0, hs5_rip, BitVec.add_assoc]
        rcases hoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
      have hsat : satSlotTime m a sVal = 2 ^ 64 - 1 := by unfold satSlotTime; omega
      have htr : slotTimeTrace e m a off sVal =
          [(e.base + BitVec.ofNat 64 off, i3), (e.base + BitVec.ofNat 64 (off + 3), i6),
           (e.base + BitVec.ofNat 64 (off + 10), i13)] ++
          [(e.base + BitVec.ofNat 64 (off + 12), i15), (e.base + BitVec.ofNat 64 (off + 16), i19)] ++
          [(e.base + BitVec.ofNat 64 (off + 18), i21)] := by
        unfold slotTimeTrace; simp [hov1, hov2]
      refine ⟨s6, ?_, hs6_live, by rw [hs6_mem, hs5_mem_eq], hs6_rip, by rw [hs6_df, hs5_df_f],
        by rw [hs6_rax, hsat], by rw [hs6_regs .rdi (by decide), hs5_rdi],
        by rw [hs6_regs .rsi (by decide), hs5_rsi], by rw [hs6_regs .rcx (by decide), hs5_rcx],
        by rw [hs6_regs .r9 (by decide), hs5_r9], by rw [hs6_regs .rsp (by decide), hs5_rsp],
        fun g hg => by
          have hg' : g ≠ .rax := by
            simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs6_regs g hg', hs5_cs g hg]⟩
      rw [htr]; exact (hpre_run.append hmid_run).append (run_cons hs5_live hf6 hs5_rip hs6_eq (.nil s6))
    · have hadd_lt : sVal * slotDurationMs m a + genesisTimeMs m a < 2 ^ 64 := by omega
      have hcf_f : s4.flags.cf = false := by rw [hs4_cf]; exact decide_eq_false (by omega)
      have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 (off + 25) := by
        rw [hs5_rip0, hcf_f, show (!false) = true from rfl, ite_eq_left rfl, hs4_rip, BitVec.add_assoc, BitVec.add_assoc]
        rcases hoff with rfl | rfl <;> exact congrArg (e.base + ·) (by decide)
      have hsat : satSlotTime m a sVal = sVal * slotDurationMs m a + genesisTimeMs m a := by
        unfold satSlotTime; omega
      have hrax_eq : s5.regs.get .rax = BitVec.ofNat 64 (satSlotTime m a sVal) := by
        rw [hs5_regs, hs4_rax, hsat]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, hprod_toNat, hgen_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hadd_lt]
      have htr : slotTimeTrace e m a off sVal =
          [(e.base + BitVec.ofNat 64 off, i3), (e.base + BitVec.ofNat 64 (off + 3), i6),
           (e.base + BitVec.ofNat 64 (off + 10), i13)] ++
          [(e.base + BitVec.ofNat 64 (off + 12), i15), (e.base + BitVec.ofNat 64 (off + 16), i19)] := by
        unfold slotTimeTrace; simp [hov1, hov2]
      refine ⟨s5, ?_, hs5_live, hs5_mem_eq, hs5_rip, hs5_df_f, hrax_eq, hs5_rdi, hs5_rsi,
        hs5_rcx, hs5_r9, hs5_rsp, hs5_cs⟩
      rw [htr]; exact hpre_run.append hmid_run

private theorem withDisp1_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s0 : Cpu)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hlive : s0.ms = none) (hmem : s0.mem = e.cpu.mem) (hrip : s0.rip = e.base + 28#64)
    (hdf : s0.flags.df = false)
    (hrax : s0.regs.get .rax = BitVec.ofNat 64 (satSlotTime m a a.slot))
    (hrdi : s0.regs.get .rdi = addr a.store) (hrsi : s0.regs.get .rsi = addr a.slot)
    (hrcx : s0.regs.get .rcx = addr a.current_time_ms) (hr9 : s0.regs.get .r9 = addr a.slot_range)
    (hrsp : s0.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g ∈ sysvCalleeSaved, s0.regs.get g = e.cpu.regs.get g) :
    ∃ sOut, Run e.fetch s0 (withDisp1Trace e) sOut ∧
      sOut.ms = none ∧ sOut.mem = e.cpu.mem ∧ sOut.rip = e.base + 50#64 ∧
      sOut.flags.df = false ∧
      sOut.regs.get .r8 = BitVec.ofNat 64 (satSlotTime m a a.slot) ∧
      sOut.regs.get .rdx = BitVec.ofNat 64 (a.current_time_ms + disparity m a) ∧
      sOut.regs.get .rdi = addr a.store ∧ sOut.regs.get .rsi = addr a.slot ∧
      sOut.regs.get .rcx = addr a.current_time_ms ∧ sOut.regs.get .r9 = addr a.slot_range ∧
      sOut.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, sOut.regs.get g = e.cpu.regs.get g) := by
  obtain ⟨_, hstore_fit, _, _, hcur_lt, _, hclk_lt⟩ := hent
  obtain ⟨_, hfetch, hload_fn, _, _⟩ := id hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hdisp_fit := fits_disp hstore_fit
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) :=
    addr_add_nat a.store 640 (by
      unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit
      omega)
  -- Step 1: i28 (mov %rax, %r8)
  have hf1 : e.fetch s0 = some i28 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 28 i28 (hmem ▸ hload) hrip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i28 s0 := ⟨_, rfl⟩
  have hst1 := step_mov_reg .r8 .rax 3 s0 hlive; rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_r80, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 31#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (28#64 + 3#64 : Val) = 31#64)
  have hs1_mem_eq : s1.mem = e.cpu.mem := by rw [hs1_mem, hmem]
  have hs1_r8 : s1.regs.get .r8 = BitVec.ofNat 64 (satSlotTime m a a.slot) := by rw [hs1_r80, hrax]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = addr a.slot := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rcx : s1.regs.get .rcx = addr a.current_time_ms := by rw [hs1_regs .rcx (by decide), hrcx]
  have hs1_r9 : s1.regs.get .r9 = addr a.slot_range := by rw [hs1_regs .r9 (by decide), hr9]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide), hrsp]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .r8 := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1_regs g hg', hcs g hg]
  -- Step 2: i31 (mov %rcx, %rdx)
  have hf2 : e.fetch s1 = some i31 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 31 i31 (hs1_mem_eq ▸ hload) hs1_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i31 s1 := ⟨_, rfl⟩
  have hst2 := step_mov_reg .rdx .rcx 3 s1 hs1_live; rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rdx0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 34#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (31#64 + 3#64 : Val) = 34#64)
  have hs2_mem_eq : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem_eq]
  have hs2_r8 : s2.regs.get .r8 = BitVec.ofNat 64 (satSlotTime m a a.slot) := by rw [hs2_regs .r8 (by decide), hs1_r8]
  have hs2_rdx : s2.regs.get .rdx = addr a.current_time_ms := by rw [hs2_rdx0, hs1_rcx]
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_rsi : s2.regs.get .rsi = addr a.slot := by rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rcx : s2.regs.get .rcx = addr a.current_time_ms := by rw [hs2_regs .rcx (by decide), hs1_rcx]
  have hs2_r9 : s2.regs.get .r9 = addr a.slot_range := by rw [hs2_regs .r9 (by decide), hs1_r9]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g hg', hs1_cs g hg]
  -- Step 3: i34 (add 0x280(%rdi), %rdx)
  have hf3 : e.fetch s2 = some i34 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 34 i34 (hs2_mem_eq ▸ hload) hs2_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i34 s2 := ⟨_, rfl⟩
  have hst3 := step_add_mem .rdx 0x280#64 7 s2 hs2_live; rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_cf0, hs3_rdx0, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 41#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (34#64 + 7#64 : Val) = 41#64)
  have hs3_mem_eq : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem_eq]
  have hmem_s2 : ∀ p, s2.mem.read p = m p := fun p => by rw [hs2_mem_eq]; exact hadm.memory p
  have hdisp_read : s2.mem.readSize .q (s2.regs.get .rdi + 0x280#64) = BitVec.ofNat 64 (disparity m a) := by
    rw [hs2_rdi, hadd_disp]; exact readSize_q_eq_ofNat_u64At s2.mem m _ hmem_s2 hdisp_fit
  have hcur_toNat : (addr a.current_time_ms).toNat = a.current_time_ms := by
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt]
  have hdisp_toNat : (BitVec.ofNat 64 (disparity m a)).toNat = disparity m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (disparity_lt m a)]
  have hs3_cf : s3.flags.cf = false := by
    rw [hs3_cf0, hs2_rdx, hdisp_read, hcur_toNat, hdisp_toNat]
    exact decide_eq_false (by omega)
  have hs3_rdx : s3.regs.get .rdx = BitVec.ofNat 64 (a.current_time_ms + disparity m a) := by
    rw [hs3_rdx0, hs2_rdx, hdisp_read, ← BitVec.ofNat_add]
  have hs3_r8 : s3.regs.get .r8 = BitVec.ofNat 64 (satSlotTime m a a.slot) := by rw [hs3_regs .r8 (by decide), hs2_r8]
  have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hs3_regs .rdi (by decide), hs2_rdi]
  have hs3_rsi : s3.regs.get .rsi = addr a.slot := by rw [hs3_regs .rsi (by decide), hs2_rsi]
  have hs3_rcx : s3.regs.get .rcx = addr a.current_time_ms := by rw [hs3_regs .rcx (by decide), hs2_rcx]
  have hs3_r9 : s3.regs.get .r9 = addr a.slot_range := by rw [hs3_regs .r9 (by decide), hs2_r9]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs .rsp (by decide), hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs3_regs g hg', hs2_cs g hg]
  -- Step 4: i41 (jae 7#64)
  have hf4 : e.fetch s3 = some i41 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 41 i41 (hs3_mem_eq ▸ hload) hs3_rip (by rfl) (by rw [bytes0_size]; decide)
  have hcan_50 : canonical (s3.rip + 2#64 + 7#64) = true := by
    have h50 : s3.rip + 2#64 + 7#64 = e.base + 50#64 := by
      rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (41#64 + (2#64 + 7#64) : Val) = 50#64)
    rw [h50]; exact bytesLoaded_canonical_at hload 50 (by rw [bytes0_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i41 s3 := ⟨_, rfl⟩
  have hst4 := step_jcc_ae 7#64 s3 hs3_live (fun _ => hcan_50); rw [← hs4_eq] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_regs⟩ := hst4
  have hs4_rip : s4.rip = e.base + 50#64 := by
    rw [hs4_rip0, hs3_cf, show (!false) = true from rfl, ite_eq_left rfl, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide : (41#64 + (2#64 + 7#64) : Val) = 50#64)
  have hs4_df_f : s4.flags.df = false := by rw [hs4_df, hs3_df, hs2_df, hs1_df, hdf]
  refine ⟨s4, ?_, hs4_live, by rw [hs4_mem, hs3_mem_eq], hs4_rip, hs4_df_f,
    by rw [hs4_regs, hs3_r8], by rw [hs4_regs, hs3_rdx],
    by rw [hs4_regs, hs3_rdi], by rw [hs4_regs, hs3_rsi],
    by rw [hs4_regs, hs3_rcx], by rw [hs4_regs, hs3_r9],
    by rw [hs4_regs, hs3_rsp], fun g hg => by rw [hs4_regs, hs3_cs g hg]⟩
  exact run_cons hlive hf1 hrip hs1_eq
    (run_cons hs1_live hf2 hs1_rip hs2_eq
      (run_cons hs2_live hf3 hs2_rip hs3_eq
        (run_cons hs3_live hf4 hs3_rip hs4_eq (.nil s4))))

private theorem withDisp2_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (endSat : Nat) (hendSat : endSat < 2 ^ 64) (s0 : Cpu)
    (hstore_fit : Fits a.store STORE_FIXED) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hlive : s0.ms = none) (hmem : s0.mem = e.cpu.mem) (hrip : s0.rip = e.base + 91#64)
    (hdf : s0.flags.df = false)
    (hrax : s0.regs.get .rax = BitVec.ofNat 64 endSat)
    (hrdi : s0.regs.get .rdi = addr a.store)
    (hrcx : s0.regs.get .rcx = addr a.current_time_ms)
    (hrsp : s0.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g ∈ sysvCalleeSaved, s0.regs.get g = e.cpu.regs.get g) :
    ∃ sOut, Run e.fetch s0 (withDisp2Trace e m a endSat) sOut ∧
      sOut.ms = none ∧ sOut.mem = e.cpu.mem ∧ sOut.rip = e.base + 113#64 ∧
      sOut.flags.df = false ∧
      sOut.regs.get .rdx = BitVec.ofNat 64 (satWithDisp endSat (disparity m a)) ∧
      sOut.regs.get .rcx = addr a.current_time_ms ∧
      sOut.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, sOut.regs.get g = e.cpu.regs.get g) := by
  obtain ⟨_, hfetch, hload_fn, _, _⟩ := id hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hdisp_fit := fits_disp hstore_fit
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) :=
    addr_add_nat a.store 640 (by
      unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit
      omega)
  -- Step 1: i91 (mov %rax, %r8)
  have hf1 : e.fetch s0 = some i91 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 91 i91 (hmem ▸ hload) hrip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i91 s0 := ⟨_, rfl⟩
  have hst1 := step_mov_reg .r8 .rax 3 s0 hlive; rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_r80, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 94#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (91#64 + 3#64 : Val) = 94#64)
  have hs1_mem_eq : s1.mem = e.cpu.mem := by rw [hs1_mem, hmem]
  have hs1_r8 : s1.regs.get .r8 = BitVec.ofNat 64 endSat := by rw [hs1_r80, hrax]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rcx : s1.regs.get .rcx = addr a.current_time_ms := by rw [hs1_regs .rcx (by decide), hrcx]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide), hrsp]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .r8 := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1_regs g hg', hcs g hg]
  -- Step 2: i94 (mov %r8, %rdx)
  have hf2 : e.fetch s1 = some i94 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 94 i94 (hs1_mem_eq ▸ hload) hs1_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i94 s1 := ⟨_, rfl⟩
  have hst2 := step_mov_reg .rdx .r8 3 s1 hs1_live; rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rdx0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 97#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (94#64 + 3#64 : Val) = 97#64)
  have hs2_mem_eq : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem_eq]
  have hs2_rdx : s2.regs.get .rdx = BitVec.ofNat 64 endSat := by rw [hs2_rdx0, hs1_r8]
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_rcx : s2.regs.get .rcx = addr a.current_time_ms := by rw [hs2_regs .rcx (by decide), hs1_rcx]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g hg', hs1_cs g hg]
  -- Step 3: i97 (add 0x280(%rdi), %rdx)
  have hf3 : e.fetch s2 = some i97 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 97 i97 (hs2_mem_eq ▸ hload) hs2_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i97 s2 := ⟨_, rfl⟩
  have hst3 := step_add_mem .rdx 0x280#64 7 s2 hs2_live; rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_cf0, hs3_rdx0, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 104#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (97#64 + 7#64 : Val) = 104#64)
  have hs3_mem_eq : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem_eq]
  have hmem_s2 : ∀ p, s2.mem.read p = m p := fun p => by rw [hs2_mem_eq]; exact hadm.memory p
  have hdisp_read : s2.mem.readSize .q (s2.regs.get .rdi + 0x280#64) = BitVec.ofNat 64 (disparity m a) := by
    rw [hs2_rdi, hadd_disp]; exact readSize_q_eq_ofNat_u64At s2.mem m _ hmem_s2 hdisp_fit
  have hend_toNat : (BitVec.ofNat 64 endSat).toNat = endSat := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hendSat]
  have hdisp_toNat : (BitVec.ofNat 64 (disparity m a)).toNat = disparity m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (disparity_lt m a)]
  have hs3_cf : s3.flags.cf = decide (2 ^ 64 ≤ endSat + disparity m a) := by
    rw [hs3_cf0, hs2_rdx, hdisp_read, hend_toNat, hdisp_toNat]
  have hs3_rdx : s3.regs.get .rdx = BitVec.ofNat 64 endSat + BitVec.ofNat 64 (disparity m a) := by
    rw [hs3_rdx0, hs2_rdx, hdisp_read]
  have hs3_rcx : s3.regs.get .rcx = addr a.current_time_ms := by rw [hs3_regs .rcx (by decide), hs2_rcx]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs .rsp (by decide), hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs3_regs g hg', hs2_cs g hg]
  have hs3_df_f : s3.flags.df = false := by rw [hs3_df, hs2_df, hs1_df, hdf]
  -- Step 4: i104 (jae 7#64)
  have hf4 : e.fetch s3 = some i104 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 104 i104 (hs3_mem_eq ▸ hload) hs3_rip (by rfl) (by rw [bytes0_size]; decide)
  have hcan_113 : canonical (s3.rip + 2#64 + 7#64) = true := by
    have h113 : s3.rip + 2#64 + 7#64 = e.base + 113#64 := by
      rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (104#64 + (2#64 + 7#64) : Val) = 113#64)
    rw [h113]; exact bytesLoaded_canonical_at hload 113 (by rw [bytes0_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i104 s3 := ⟨_, rfl⟩
  have hst4 := step_jcc_ae 7#64 s3 hs3_live (fun _ => hcan_113); rw [← hs4_eq] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_regs⟩ := hst4
  have hs4_mem_eq : s4.mem = e.cpu.mem := by rw [hs4_mem, hs3_mem_eq]
  have hs4_load : bytesLoaded bytes0 e.base s4.mem := hs4_mem_eq ▸ hload
  have hs4_rcx : s4.regs.get .rcx = addr a.current_time_ms := by rw [hs4_regs, hs3_rcx]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
  have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs4_regs, hs3_cs g hg]
  have hs4_df_f : s4.flags.df = false := by rw [hs4_df, hs3_df_f]
  have hpre_run : Run e.fetch s0
      [(e.base + 91#64, i91), (e.base + 94#64, i94),
       (e.base + 97#64, i97), (e.base + 104#64, i104)] s4 :=
    run_cons hlive hf1 hrip hs1_eq
      (run_cons hs1_live hf2 hs1_rip hs2_eq
        (run_cons hs2_live hf3 hs2_rip hs3_eq
          (run_cons hs3_live hf4 hs3_rip hs4_eq (.nil s4))))
  by_cases hov : 2 ^ 64 ≤ endSat + disparity m a
  · have hcf_t : s3.flags.cf = true := by rw [hs3_cf]; exact decide_eq_true hov
    have hs4_rip : s4.rip = e.base + 106#64 := by
      rw [hs4_rip0, hcf_t, show (!true) = false from rfl, ite_eq_right (by decide), hs3_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (104#64 + 2#64 : Val) = 106#64)
    have hf5 : e.fetch s4 = some i106 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 106 i106 hs4_load hs4_rip (by rfl) (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i106 s4 := ⟨_, rfl⟩
    have hst5 := step_mov_imm .rdx 0xffffffffffffffff#64 7 s4 hs4_live; rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_rdx, hs5_regs⟩ := hst5
    have hs5_rip : s5.rip = e.base + 113#64 := by
      rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (106#64 + 7#64 : Val) = 113#64)
    have hsat : satWithDisp endSat (disparity m a) = 2 ^ 64 - 1 := by unfold satWithDisp; omega
    have htr : withDisp2Trace e m a endSat =
        [(e.base + 91#64, i91), (e.base + 94#64, i94),
         (e.base + 97#64, i97), (e.base + 104#64, i104)] ++ [(e.base + 106#64, i106)] := by
      unfold withDisp2Trace; simp [hov]
    refine ⟨s5, ?_, hs5_live, by rw [hs5_mem, hs4_mem_eq], hs5_rip, by rw [hs5_df, hs4_df_f],
      by rw [hs5_rdx, hsat], by rw [hs5_regs .rcx (by decide), hs4_rcx],
      by rw [hs5_regs .rsp (by decide), hs4_rsp], fun g hg => by
        have hg' : g ≠ .rdx := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs5_regs g hg', hs4_cs g hg]⟩
    rw [htr]; exact hpre_run.append (run_cons hs4_live hf5 hs4_rip hs5_eq (.nil s5))
  · have hlt : endSat + disparity m a < 2 ^ 64 := by omega
    have hcf_f : s3.flags.cf = false := by rw [hs3_cf]; exact decide_eq_false (by omega)
    have hs4_rip : s4.rip = e.base + 113#64 := by
      rw [hs4_rip0, hcf_f, show (!false) = true from rfl, ite_eq_left rfl, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (104#64 + (2#64 + 7#64) : Val) = 113#64)
    have hsat : satWithDisp endSat (disparity m a) = endSat + disparity m a := by unfold satWithDisp; omega
    have hrdx_eq : s4.regs.get .rdx = BitVec.ofNat 64 (satWithDisp endSat (disparity m a)) := by
      rw [hs4_regs, hs3_rdx, hsat, ← BitVec.ofNat_add]
    have htr : withDisp2Trace e m a endSat =
        [(e.base + 91#64, i91), (e.base + 94#64, i94),
         (e.base + 97#64, i97), (e.base + 104#64, i104)] := by
      unfold withDisp2Trace; simp [hov]
    refine ⟨s4, ?_, hs4_live, hs4_mem_eq, hs4_rip, hs4_df_f, hrdx_eq, hs4_rcx, hs4_rsp, hs4_cs⟩
    rw [htr]; exact hpre_run

private theorem ret1_exec (e : Env) (s0 : Cpu) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hlive : s0.ms = none) (hmem : s0.mem = e.cpu.mem) (hrip : s0.rip = e.base + 118#64)
    (hdf : s0.flags.df = false) (hrsp : s0.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g ∈ sysvCalleeSaved, s0.regs.get g = e.cpu.regs.get g) :
    ∃ f, Run e.fetch s0 (ret1Trace e) f ∧
      (f.regs.get .rax).toNat = 1 ∧ f.mem = e.cpu.mem ∧ Returned e f := by
  obtain ⟨_, hfetch, hload_fn, _, _⟩ := id hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hf1 : e.fetch s0 = some i118 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 118 i118 (hmem ▸ hload) hrip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i118 s0 := ⟨_, rfl⟩
  have hst1 := step_mov_d_one s0 hlive; rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 123#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (118#64 + 5#64 : Val) = 123#64)
  have hs1_mem_eq : s1.mem = e.cpu.mem := by rw [hs1_mem, hmem]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide), hrsp]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1_regs g hg', hcs g hg]
  have hf2 : e.fetch s1 = some i123 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 123 i123 (hs1_mem_eq ▸ hload) hs1_rip (by rfl) (by rw [bytes0_size]; decide)
  have hcan : canonical (s1.mem.readSize .q (s1.regs.get .rsp)) = true := by
    rw [hs1_mem_eq, hs1_rsp]; exact hadm.returnCanonical
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i123 s1 := ⟨_, rfl⟩
  have hst2 := step_ret s1 hs1_live hcan; rw [← hf_eq] at hst2
  obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp, hf_regs⟩ := hst2
  refine ⟨f, ?_, ?_, by rw [hf_mem, hs1_mem_eq], ?_⟩
  · exact run_cons hlive hf1 hrip hs1_eq (run_cons hs1_live hf2 hs1_rip hf_eq (.nil f))
  · rw [hf_regs .rax (by decide), hs1_rax]; decide
  · refine ⟨by rw [hf_rip, hs1_mem_eq, hs1_rsp], by rw [hf_rsp, hs1_rsp], ?_, by rw [hf_df, hs1_df, hdf]⟩
    intro g hg
    have hg' : g ≠ .rsp := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hf_regs g hg', hs1_cs g hg]

private theorem ret0_exec (e : Env) (s0 : Cpu) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hlive : s0.ms = none) (hmem : s0.mem = e.cpu.mem) (hrip : s0.rip = e.base + 124#64)
    (hdf : s0.flags.df = false) (hrsp : s0.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g ∈ sysvCalleeSaved, s0.regs.get g = e.cpu.regs.get g) :
    ∃ f, Run e.fetch s0 (ret0Trace e) f ∧
      (f.regs.get .rax).toNat = 0 ∧ f.mem = e.cpu.mem ∧ Returned e f := by
  obtain ⟨_, hfetch, hload_fn, _, _⟩ := id hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hf1 : e.fetch s0 = some i124 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 124 i124 (hmem ▸ hload) hrip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i124 s0 := ⟨_, rfl⟩
  have hst1 := step_xor_eax s0 hlive; rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 126#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (124#64 + 2#64 : Val) = 126#64)
  have hs1_mem_eq : s1.mem = e.cpu.mem := by rw [hs1_mem, hmem]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide), hrsp]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1_regs g hg', hcs g hg]
  have hf2 : e.fetch s1 = some i126 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 126 i126 (hs1_mem_eq ▸ hload) hs1_rip (by rfl) (by rw [bytes0_size]; decide)
  have hcan : canonical (s1.mem.readSize .q (s1.regs.get .rsp)) = true := by
    rw [hs1_mem_eq, hs1_rsp]; exact hadm.returnCanonical
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i126 s1 := ⟨_, rfl⟩
  have hst2 := step_ret s1 hs1_live hcan; rw [← hf_eq] at hst2
  obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp, hf_regs⟩ := hst2
  refine ⟨f, ?_, ?_, by rw [hf_mem, hs1_mem_eq], ?_⟩
  · exact run_cons hlive hf1 hrip hs1_eq (run_cons hs1_live hf2 hs1_rip hf_eq (.nil f))
  · rw [hf_regs .rax (by decide), hs1_rax]; decide
  · refine ⟨by rw [hf_rip, hs1_mem_eq, hs1_rsp], by rw [hf_rsp, hs1_rsp], ?_, by rw [hf_df, hs1_df, hdf]⟩
    intro g hg
    have hg' : g ≠ .rsp := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hf_regs g hg', hs1_cs g hg]

private theorem full_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f, Run e.fetch e.cpu (fullTrace e m a) f ∧
      (f.regs.get .rax).toNat = expectedFlag m a ∧
      f.mem = e.cpu.mem ∧
      Returned e f := by
  obtain ⟨_, hstore_fit, hslot_lt, hrange_lt, hcur_lt, hdur_pos, hclk_lt⟩ := id hent
  obtain ⟨_, hfetch, hload_fn, hentry_off, _⟩ := id hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hrip0 : e.cpu.rip = e.base := by rw [hadm.pc, hentry_off]; exact BitVec.add_zero e.base
  have hrdi0 : e.cpu.regs.get .rdi = addr a.store := by
    simpa [argsList, IsWithinSlotRange.argsList, sysvArgRegs] using
      hadm.argValues 0 (by simp [argsList, IsWithinSlotRange.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.slot := by
    simpa [argsList, IsWithinSlotRange.argsList, sysvArgRegs] using
      hadm.argValues 1 (by simp [argsList, IsWithinSlotRange.argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.slot_range := by
    simpa [argsList, IsWithinSlotRange.argsList, sysvArgRegs] using
      hadm.argValues 2 (by simp [argsList, IsWithinSlotRange.argsList])
  have hrcx0 : e.cpu.regs.get .rcx = addr a.current_time_ms := by
    simpa [argsList, IsWithinSlotRange.argsList, sysvArgRegs] using
      hadm.argValues 3 (by simp [argsList, IsWithinSlotRange.argsList])
  -- Step 0: i0 (mov %rdx, %r9)
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0 i0 hload (by simpa using hrip0) (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst0 := step_mov_reg .r9 .rdx 3 e.cpu hadm.live; rw [← hs1_eq] at hst0
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_r90, hs1_regs⟩ := hst0
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0]
  have hs1_mem_eq : s1.mem = e.cpu.mem := hs1_mem
  have hs1_df_f : s1.flags.df = false := by rw [hs1_df, hadm.direction]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi0]
  have hs1_rsi : s1.regs.get .rsi = addr a.slot := by rw [hs1_regs .rsi (by decide), hrsi0]
  have hs1_rcx : s1.regs.get .rcx = addr a.current_time_ms := by rw [hs1_regs .rcx (by decide), hrcx0]
  have hs1_r9 : s1.regs.get .r9 = addr a.slot_range := by rw [hs1_r90, hrdx0]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide)]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .r9 := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1_regs g hg']
  -- Slot time 1
  obtain ⟨s2, hrun_st1, hs2_live, hs2_mem, hs2_rip, hs2_df, hs2_rax, hs2_rdi, hs2_rsi,
    hs2_rcx, hs2_r9, hs2_rsp, hs2_cs⟩ :=
    slotTime_exec e m a 3 (Or.inl rfl) a.slot hslot_lt s1 hstore_fit hfix hadm
      hs1_live hs1_mem_eq hs1_rip hs1_df_f hs1_rdi hs1_rsi hs1_rcx hs1_r9 hs1_rsp hs1_cs
  -- With disp 1
  obtain ⟨s3, hrun_wd1, hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_r8, hs3_rdx, hs3_rdi, hs3_rsi,
    hs3_rcx, hs3_r9, hs3_rsp, hs3_cs⟩ :=
    withDisp1_exec e m a s2 hent hfix hadm hs2_live hs2_mem
      hs2_rip hs2_df hs2_rax hs2_rdi hs2_rsi hs2_rcx hs2_r9 hs2_rsp hs2_cs
  -- Compare i50: cmp %r8, %rdx
  have hf50 : e.fetch s3 = some i50 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 50 i50 (hs3_mem ▸ hload) hs3_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i50 s3 := ⟨_, rfl⟩
  have hst50 := step_cmp_rr .rdx .r8 3 s3 hs3_live; rw [← hs4_eq] at hst50
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_cf0, hs4_regs⟩ := hst50
  have hs4_rip : s4.rip = e.base + 53#64 := by
    rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (50#64 + 3#64 : Val) = 53#64)
  have hs4_mem_eq : s4.mem = e.cpu.mem := by rw [hs4_mem, hs3_mem]
  have hs4_df_f : s4.flags.df = false := by rw [hs4_df, hs3_df]
  have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hs4_regs, hs3_rdi]
  have hs4_rsi : s4.regs.get .rsi = addr a.slot := by rw [hs4_regs, hs3_rsi]
  have hs4_rcx : s4.regs.get .rcx = addr a.current_time_ms := by rw [hs4_regs, hs3_rcx]
  have hs4_r9 : s4.regs.get .r9 = addr a.slot_range := by rw [hs4_regs, hs3_r9]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
  have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs4_regs, hs3_cs g hg]
  have hs4_cf : s4.flags.cf =
      decide (a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a) := by
    rw [hs4_cf0, hs3_rdx, hs3_r8]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (satSlotTime_lt m a a.slot)]
    unfold satSlotTime
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  -- Jump i53: jb 0x45#64
  have hf53 : e.fetch s4 = some i53 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 53 i53 (hs4_mem_eq ▸ hload) hs4_rip (by rfl) (by rw [bytes0_size]; decide)
  have hcan_124 : canonical (s4.rip + 2#64 + 0x45#64) = true := by
    have h124 : s4.rip + 2#64 + 0x45#64 = e.base + 124#64 := by
      rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (53#64 + (2#64 + 0x45#64) : Val) = 124#64)
    rw [h124]; exact bytesLoaded_canonical_at hload 124 (by rw [bytes0_size]; decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i53 s4 := ⟨_, rfl⟩
  have hst53 := step_jcc_b 0x45#64 s4 hs4_live (fun _ => hcan_124); rw [← hs5_eq] at hst53
  obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_regs⟩ := hst53
  have hs5_mem_eq : s5.mem = e.cpu.mem := by rw [hs5_mem, hs4_mem_eq]
  have hs5_df_f : s5.flags.df = false := by rw [hs5_df, hs4_df_f]
  have hs5_rdi : s5.regs.get .rdi = addr a.store := by rw [hs5_regs, hs4_rdi]
  have hs5_rsi : s5.regs.get .rsi = addr a.slot := by rw [hs5_regs, hs4_rsi]
  have hs5_rcx : s5.regs.get .rcx = addr a.current_time_ms := by rw [hs5_regs, hs4_rcx]
  have hs5_r9 : s5.regs.get .r9 = addr a.slot_range := by rw [hs5_regs, hs4_r9]
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs, hs4_rsp]
  have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs5_regs, hs4_cs g hg]
  have hstart_run : Run e.fetch e.cpu
      ([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
       [(e.base + 50#64, i50), (e.base + 53#64, i53)]) s5 :=
    (((run_cons hadm.live hf0 hrip0 hs1_eq (.nil s1)).append hrun_st1).append hrun_wd1).append
      (run_cons hs3_live hf50 hs3_rip hs4_eq (run_cons hs4_live hf53 hs4_rip hs5_eq (.nil s5)))
  by_cases hfut : a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a
  · have hcf_t : s4.flags.cf = true := by rw [hs4_cf]; exact decide_eq_true hfut
    have hs5_rip : s5.rip = e.base + 124#64 := by
      rw [hs5_rip0, hcf_t, ite_eq_left rfl, hs4_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (53#64 + (2#64 + 0x45#64) : Val) = 124#64)
    obtain ⟨f, hret_run, hrax_f, hmem_f, hret_f⟩ :=
      ret0_exec e s5 hfix hadm hs5_live hs5_mem_eq hs5_rip hs5_df_f hs5_rsp hs5_cs
    have hnat_f : isWithinSlotRangeNat m a = false := by
      unfold isWithinSlotRangeNat; rw [decide_eq_false_iff_not]; omega
    have hexp_eq : expectedFlag m a = 0 := by
      rw [expectedFlag_eq m a hslot_lt hrange_lt hcur_lt, hnat_f]; rfl
    have htr : fullTrace e m a =
        ([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
         [(e.base + 50#64, i50), (e.base + 53#64, i53)]) ++ ret0Trace e := by
      unfold fullTrace; simp [hfut]
    refine ⟨f, ?_, by rw [hrax_f, hexp_eq], hmem_f, hret_f⟩
    rw [htr]; exact hstart_run.append hret_run
  · have hcf_f : s4.flags.cf = false := by rw [hs4_cf]; exact decide_eq_false hfut
    have hs5_rip : s5.rip = e.base + 55#64 := by
      rw [hs5_rip0, hcf_f, ite_eq_right (by decide), hs4_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (53#64 + 2#64 : Val) = 55#64)
    -- Step: i55 (add %r9, %rsi)
    have hf55 : e.fetch s5 = some i55 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 55 i55 (hs5_mem_eq ▸ hload) hs5_rip (by rfl) (by rw [bytes0_size]; decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i55 s5 := ⟨_, rfl⟩
    have hst55 := step_add_rr .rsi .r9 3 s5 hs5_live; rw [← hs6_eq] at hst55
    obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_cf0, hs6_rsi0, hs6_regs⟩ := hst55
    have hs6_rip : s6.rip = e.base + 58#64 := by
      rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (55#64 + 3#64 : Val) = 58#64)
    have hs6_mem_eq : s6.mem = e.cpu.mem := by rw [hs6_mem, hs5_mem_eq]
    have hs6_df_f : s6.flags.df = false := by rw [hs6_df, hs5_df_f]
    have hs6_rdi : s6.regs.get .rdi = addr a.store := by rw [hs6_regs .rdi (by decide), hs5_rdi]
    have hs6_rcx : s6.regs.get .rcx = addr a.current_time_ms := by rw [hs6_regs .rcx (by decide), hs5_rcx]
    have hs6_r9 : s6.regs.get .r9 = addr a.slot_range := by rw [hs6_regs .r9 (by decide), hs5_r9]
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs .rsp (by decide), hs5_rsp]
    have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rsi := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs6_regs g hg', hs5_cs g hg]
    have hs6_cf : s6.flags.cf = decide (2 ^ 64 ≤ a.slot + a.slot_range) := by
      rw [hs6_cf0, hs5_rsi, hs5_r9]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrange_lt]
    have hs6_rsi : s6.regs.get .rsi = BitVec.ofNat 64 (a.slot + a.slot_range) := by
      rw [hs6_rsi0, hs5_rsi, hs5_r9, ← BitVec.ofNat_add]
    -- Step: i58 (jb 0x3a#64)
    have hf58 : e.fetch s6 = some i58 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 58 i58 (hs6_mem_eq ▸ hload) hs6_rip (by rfl) (by rw [bytes0_size]; decide)
    have hcan_118 : canonical (s6.rip + 2#64 + 0x3a#64) = true := by
      have h118 : s6.rip + 2#64 + 0x3a#64 = e.base + 118#64 := by
        rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (58#64 + (2#64 + 0x3a#64) : Val) = 118#64)
      rw [h118]; exact bytesLoaded_canonical_at hload 118 (by rw [bytes0_size]; decide)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i58 s6 := ⟨_, rfl⟩
    have hst58 := step_jcc_b 0x3a#64 s6 hs6_live (fun _ => hcan_118); rw [← hs7_eq] at hst58
    obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df, hs7_regs⟩ := hst58
    have hs7_mem_eq : s7.mem = e.cpu.mem := by rw [hs7_mem, hs6_mem_eq]
    have hs7_df_f : s7.flags.df = false := by rw [hs7_df, hs6_df_f]
    have hs7_rdi : s7.regs.get .rdi = addr a.store := by rw [hs7_regs, hs6_rdi]
    have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 (a.slot + a.slot_range) := by rw [hs7_regs, hs6_rsi]
    have hs7_rcx : s7.regs.get .rcx = addr a.current_time_ms := by rw [hs7_regs, hs6_rcx]
    have hs7_r9 : s7.regs.get .r9 = addr a.slot_range := by rw [hs7_regs, hs6_r9]
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_regs, hs6_rsp]
    have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs7_regs, hs6_cs g hg]
    have hadd_sr_run : Run e.fetch s5 [(e.base + 55#64, i55), (e.base + 58#64, i58)] s7 :=
      run_cons hs5_live hf55 hs5_rip hs6_eq (run_cons hs6_live hf58 hs6_rip hs7_eq (.nil s7))
    by_cases hov_sr : 2 ^ 64 ≤ a.slot + a.slot_range
    · have hcf_t : s6.flags.cf = true := by rw [hs6_cf]; exact decide_eq_true hov_sr
      have hs7_rip : s7.rip = e.base + 118#64 := by
        rw [hs7_rip0, hcf_t, ite_eq_left rfl, hs6_rip, BitVec.add_assoc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide : (58#64 + (2#64 + 0x3a#64) : Val) = 118#64)
      obtain ⟨f, hret_run, hrax_f, hmem_f, hret_f⟩ :=
        ret1_exec e s7 hfix hadm hs7_live hs7_mem_eq hs7_rip hs7_df_f hs7_rsp hs7_cs
      have hge_end : a.current_time_ms ≤
          (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a + disparity m a := by
        have h1 : 2 ^ 64 ≤ a.slot + a.slot_range + 1 := by omega
        have h2 : (a.slot + a.slot_range + 1) * 1 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a :=
          Nat.mul_le_mul_left _ hdur_pos
        omega
      have hnat_t : isWithinSlotRangeNat m a = true := by
        unfold isWithinSlotRangeNat; rw [decide_eq_true_iff]; omega
      have hexp_eq : expectedFlag m a = 1 := by
        rw [expectedFlag_eq m a hslot_lt hrange_lt hcur_lt, hnat_t]; rfl
      have htr : fullTrace e m a =
          ([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
           [(e.base + 50#64, i50), (e.base + 53#64, i53)]) ++
          [(e.base + 55#64, i55), (e.base + 58#64, i58)] ++ ret1Trace e := by
        unfold fullTrace; simp [hfut, hov_sr]
      refine ⟨f, ?_, by rw [hrax_f, hexp_eq], hmem_f, hret_f⟩
      rw [htr]; exact (hstart_run.append hadd_sr_run).append hret_run
    · have hsr_lt : a.slot + a.slot_range < 2 ^ 64 := by omega
      have hcf_f : s6.flags.cf = false := by rw [hs6_cf]; exact decide_eq_false hov_sr
      have hs7_rip : s7.rip = e.base + 60#64 := by
        rw [hs7_rip0, hcf_f, ite_eq_right (by decide), hs6_rip, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide : (58#64 + 2#64 : Val) = 60#64)
      -- Step: i60 (add $1, %rsi)
      have hf60 : e.fetch s7 = some i60 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 60 i60 (hs7_mem_eq ▸ hload) hs7_rip (by rfl) (by rw [bytes0_size]; decide)
      obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = X86.step i60 s7 := ⟨_, rfl⟩
      have hst60 := step_add_ri .rsi 1#64 4 s7 hs7_live; rw [← hs8_eq] at hst60
      obtain ⟨hs8_live, hs8_mem, hs8_rip0, hs8_df, hs8_cf0, hs8_rsi0, hs8_regs⟩ := hst60
      have hs8_rip : s8.rip = e.base + 64#64 := by
        rw [hs8_rip0, hs7_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (60#64 + 4#64 : Val) = 64#64)
      have hs8_mem_eq : s8.mem = e.cpu.mem := by rw [hs8_mem, hs7_mem_eq]
      have hs8_df_f : s8.flags.df = false := by rw [hs8_df, hs7_df_f]
      have hs8_rdi : s8.regs.get .rdi = addr a.store := by rw [hs8_regs .rdi (by decide), hs7_rdi]
      have hs8_rcx : s8.regs.get .rcx = addr a.current_time_ms := by rw [hs8_regs .rcx (by decide), hs7_rcx]
      have hs8_r9 : s8.regs.get .r9 = addr a.slot_range := by rw [hs8_regs .r9 (by decide), hs7_r9]
      have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_regs .rsp (by decide), hs7_rsp]
      have hs8_cs : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := fun g hg => by
        have hg' : g ≠ .rsi := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs8_regs g hg', hs7_cs g hg]
      have hs8_cf : s8.flags.cf = decide (2 ^ 64 ≤ a.slot + a.slot_range + 1) := by
        rw [hs8_cf0, hs7_rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsr_lt, show (1#64 : Val).toNat = 1 from rfl]
      have hs8_rsi : s8.regs.get .rsi = BitVec.ofNat 64 (a.slot + a.slot_range + 1) := by
        rw [hs8_rsi0, hs7_rsi, ← BitVec.ofNat_add]
      -- Step: i64 (jb 0x34#64)
      have hf64 : e.fetch s8 = some i64 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 64 i64 (hs8_mem_eq ▸ hload) hs8_rip (by rfl) (by rw [bytes0_size]; decide)
      have hcan_118b : canonical (s8.rip + 2#64 + 0x34#64) = true := by
        have h118 : s8.rip + 2#64 + 0x34#64 = e.base + 118#64 := by
          rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (64#64 + (2#64 + 0x34#64) : Val) = 118#64)
        rw [h118]; exact bytesLoaded_canonical_at hload 118 (by rw [bytes0_size]; decide)
      obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = X86.step i64 s8 := ⟨_, rfl⟩
      have hst64 := step_jcc_b 0x34#64 s8 hs8_live (fun _ => hcan_118b); rw [← hs9_eq] at hst64
      obtain ⟨hs9_live, hs9_mem, hs9_rip0, hs9_df, hs9_regs⟩ := hst64
      have hs9_mem_eq : s9.mem = e.cpu.mem := by rw [hs9_mem, hs8_mem_eq]
      have hs9_df_f : s9.flags.df = false := by rw [hs9_df, hs8_df_f]
      have hs9_rdi : s9.regs.get .rdi = addr a.store := by rw [hs9_regs, hs8_rdi]
      have hs9_rsi : s9.regs.get .rsi = BitVec.ofNat 64 (a.slot + a.slot_range + 1) := by rw [hs9_regs, hs8_rsi]
      have hs9_rcx : s9.regs.get .rcx = addr a.current_time_ms := by rw [hs9_regs, hs8_rcx]
      have hs9_r9 : s9.regs.get .r9 = addr a.slot_range := by rw [hs9_regs, hs8_r9]
      have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_regs, hs8_rsp]
      have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs9_regs, hs8_cs g hg]
      have hadd1_run : Run e.fetch s7 [(e.base + 60#64, i60), (e.base + 64#64, i64)] s9 :=
        run_cons hs7_live hf60 hs7_rip hs8_eq (run_cons hs8_live hf64 hs8_rip hs9_eq (.nil s9))
      by_cases hov_after : 2 ^ 64 ≤ a.slot + a.slot_range + 1
      · have hcf_t : s8.flags.cf = true := by rw [hs8_cf]; exact decide_eq_true hov_after
        have hs9_rip : s9.rip = e.base + 118#64 := by
          rw [hs9_rip0, hcf_t, ite_eq_left rfl, hs8_rip, BitVec.add_assoc, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide : (64#64 + (2#64 + 0x34#64) : Val) = 118#64)
        obtain ⟨f, hret_run, hrax_f, hmem_f, hret_f⟩ :=
          ret1_exec e s9 hfix hadm hs9_live hs9_mem_eq hs9_rip hs9_df_f hs9_rsp hs9_cs
        have hge_end : a.current_time_ms ≤
            (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a + disparity m a := by
          have h2 : (a.slot + a.slot_range + 1) * 1 ≤ (a.slot + a.slot_range + 1) * slotDurationMs m a :=
            Nat.mul_le_mul_left _ hdur_pos
          omega
        have hnat_t : isWithinSlotRangeNat m a = true := by
          unfold isWithinSlotRangeNat; rw [decide_eq_true_iff]; omega
        have hexp_eq : expectedFlag m a = 1 := by
          rw [expectedFlag_eq m a hslot_lt hrange_lt hcur_lt, hnat_t]; rfl
        have htr : fullTrace e m a =
            ([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
             [(e.base + 50#64, i50), (e.base + 53#64, i53)]) ++
            [(e.base + 55#64, i55), (e.base + 58#64, i58)] ++
            [(e.base + 60#64, i60), (e.base + 64#64, i64)] ++ ret1Trace e := by
          unfold fullTrace; simp [hfut, hov_sr, hov_after]
        refine ⟨f, ?_, by rw [hrax_f, hexp_eq], hmem_f, hret_f⟩
        rw [htr]; exact ((hstart_run.append hadd_sr_run).append hadd1_run).append hret_run
      · have hafter_lt : a.slot + a.slot_range + 1 < 2 ^ 64 := by omega
        have hcf_f : s8.flags.cf = false := by rw [hs8_cf]; exact decide_eq_false hov_after
        have hs9_rip : s9.rip = e.base + 66#64 := by
          rw [hs9_rip0, hcf_f, ite_eq_right (by decide), hs8_rip, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide : (64#64 + 2#64 : Val) = 66#64)
        -- Slot time 2
        obtain ⟨s10, hrun_st2, hs10_live, hs10_mem, hs10_rip, hs10_df, hs10_rax, hs10_rdi, _,
          hs10_rcx, _, hs10_rsp, hs10_cs⟩ :=
          slotTime_exec e m a 66 (Or.inr rfl) (a.slot + a.slot_range + 1) hafter_lt s9
            hstore_fit hfix hadm hs9_live hs9_mem_eq hs9_rip hs9_df_f hs9_rdi hs9_rsi hs9_rcx hs9_r9 hs9_rsp hs9_cs
        -- With disp 2
        obtain ⟨s11, hrun_wd2, hs11_live, hs11_mem, hs11_rip, hs11_df, hs11_rdx, hs11_rcx,
          hs11_rsp, hs11_cs⟩ :=
          withDisp2_exec e m a (satSlotTime m a (a.slot + a.slot_range + 1)) (satSlotTime_lt m a _)
            s10 hstore_fit hfix hadm hs10_live hs10_mem hs10_rip hs10_df
            hs10_rax hs10_rdi hs10_rcx hs10_rsp hs10_cs
        -- Compare i113: cmp %rcx, %rdx
        have hf113 : e.fetch s11 = some i113 := by
          rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 113 i113 (hs11_mem ▸ hload) hs11_rip (by rfl) (by rw [bytes0_size]; decide)
        obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = X86.step i113 s11 := ⟨_, rfl⟩
        have hst113 := step_cmp_rr .rdx .rcx 3 s11 hs11_live; rw [← hs12_eq] at hst113
        obtain ⟨hs12_live, hs12_mem, hs12_rip0, hs12_df, hs12_cf0, hs12_regs⟩ := hst113
        have hs12_rip : s12.rip = e.base + 116#64 := by
          rw [hs12_rip0, hs11_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (113#64 + 3#64 : Val) = 116#64)
        have hs12_mem_eq : s12.mem = e.cpu.mem := by rw [hs12_mem, hs11_mem]
        have hs12_df_f : s12.flags.df = false := by rw [hs12_df, hs11_df]
        have hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs12_regs, hs11_rsp]
        have hs12_cs : ∀ g ∈ sysvCalleeSaved, s12.regs.get g = e.cpu.regs.get g := fun g hg => by
          rw [hs12_regs, hs11_cs g hg]
        have hs12_cf : s12.flags.cf =
            decide (satWithDisp (satSlotTime m a (a.slot + a.slot_range + 1)) (disparity m a) < a.current_time_ms) := by
          rw [hs12_cf0, hs11_rdx, hs11_rcx]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (satWithDisp_lt _ _)]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt]
        -- Jump i116: jb 6#64
        have hf116 : e.fetch s12 = some i116 := by
          rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 116 i116 (hs12_mem_eq ▸ hload) hs12_rip (by rfl) (by rw [bytes0_size]; decide)
        have hcan_124b : canonical (s12.rip + 2#64 + 6#64) = true := by
          have h124 : s12.rip + 2#64 + 6#64 = e.base + 124#64 := by
            rw [hs12_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (116#64 + (2#64 + 6#64) : Val) = 124#64)
          rw [h124]; exact bytesLoaded_canonical_at hload 124 (by rw [bytes0_size]; decide)
        obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = X86.step i116 s12 := ⟨_, rfl⟩
        have hst116 := step_jcc_b 6#64 s12 hs12_live (fun _ => hcan_124b); rw [← hs13_eq] at hst116
        obtain ⟨hs13_live, hs13_mem, hs13_rip0, hs13_df, hs13_regs⟩ := hst116
        have hs13_mem_eq : s13.mem = e.cpu.mem := by rw [hs13_mem, hs12_mem_eq]
        have hs13_df_f : s13.flags.df = false := by rw [hs13_df, hs12_df_f]
        have hs13_rsp : s13.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs13_regs, hs12_rsp]
        have hs13_cs : ∀ g ∈ sysvCalleeSaved, s13.regs.get g = e.cpu.regs.get g := fun g hg => by
          rw [hs13_regs, hs12_cs g hg]
        have hmid_all : Run e.fetch s9
            (slotTimeTrace e m a 66 (a.slot + a.slot_range + 1) ++
             withDisp2Trace e m a (satSlotTime m a (a.slot + a.slot_range + 1)) ++
             [(e.base + 113#64, i113), (e.base + 116#64, i116)]) s13 :=
          (hrun_st2.append hrun_wd2).append
            (run_cons hs11_live hf113 hs11_rip hs12_eq (run_cons hs12_live hf116 hs12_rip hs13_eq (.nil s13)))
        have hs13_base : Run e.fetch e.cpu
            ([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
             [(e.base + 50#64, i50), (e.base + 53#64, i53)] ++
             [(e.base + 55#64, i55), (e.base + 58#64, i58)] ++
             [(e.base + 60#64, i60), (e.base + 64#64, i64)] ++
             slotTimeTrace e m a 66 (a.slot + a.slot_range + 1) ++
             withDisp2Trace e m a (satSlotTime m a (a.slot + a.slot_range + 1)) ++
             [(e.base + 113#64, i113), (e.base + 116#64, i116)]) s13 := by
          simpa [List.append_assoc] using
            (((hstart_run.append hadd_sr_run).append hadd1_run).append hmid_all)
        by_cases hpast : satWithDisp (satSlotTime m a (a.slot + a.slot_range + 1)) (disparity m a) < a.current_time_ms
        · have hcf_t : s12.flags.cf = true := by rw [hs12_cf]; exact decide_eq_true hpast
          have hs13_rip : s13.rip = e.base + 124#64 := by
            rw [hs13_rip0, hcf_t, ite_eq_left rfl, hs12_rip, BitVec.add_assoc, BitVec.add_assoc]
            exact congrArg (e.base + ·) (by decide : (116#64 + (2#64 + 6#64) : Val) = 124#64)
          obtain ⟨f, hret_run, hrax_f, hmem_f, hret_f⟩ :=
            ret0_exec e s13 hfix hadm hs13_live hs13_mem_eq hs13_rip hs13_df_f hs13_rsp hs13_cs
          have hlt_end : (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a + disparity m a < a.current_time_ms := by
            unfold satWithDisp satSlotTime at hpast; omega
          have hnat_f : isWithinSlotRangeNat m a = false := by
            unfold isWithinSlotRangeNat; rw [decide_eq_false_iff_not]; omega
          have hexp_eq : expectedFlag m a = 0 := by
            rw [expectedFlag_eq m a hslot_lt hrange_lt hcur_lt, hnat_f]; rfl
          have htr : fullTrace e m a =
              ([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
               [(e.base + 50#64, i50), (e.base + 53#64, i53)] ++
               [(e.base + 55#64, i55), (e.base + 58#64, i58)] ++
               [(e.base + 60#64, i60), (e.base + 64#64, i64)] ++
               slotTimeTrace e m a 66 (a.slot + a.slot_range + 1) ++
               withDisp2Trace e m a (satSlotTime m a (a.slot + a.slot_range + 1)) ++
               [(e.base + 113#64, i113), (e.base + 116#64, i116)]) ++ ret0Trace e := by
            unfold fullTrace; simp [hfut, hov_sr, hov_after, hpast]
          refine ⟨f, ?_, by rw [hrax_f, hexp_eq], hmem_f, hret_f⟩
          rw [htr]; exact hs13_base.append hret_run
        · have hcf_f : s12.flags.cf = false := by rw [hs12_cf]; exact decide_eq_false hpast
          have hs13_rip : s13.rip = e.base + 118#64 := by
            rw [hs13_rip0, hcf_f, ite_eq_right (by decide), hs12_rip, BitVec.add_assoc]
            exact congrArg (e.base + ·) (by decide : (116#64 + 2#64 : Val) = 118#64)
          obtain ⟨f, hret_run, hrax_f, hmem_f, hret_f⟩ :=
            ret1_exec e s13 hfix hadm hs13_live hs13_mem_eq hs13_rip hs13_df_f hs13_rsp hs13_cs
          have hge_end : a.current_time_ms ≤
              (a.slot + a.slot_range + 1) * slotDurationMs m a + genesisTimeMs m a + disparity m a := by
            unfold satWithDisp satSlotTime at hpast; omega
          have hnat_t : isWithinSlotRangeNat m a = true := by
            unfold isWithinSlotRangeNat; rw [decide_eq_true_iff]; omega
          have hexp_eq : expectedFlag m a = 1 := by
            rw [expectedFlag_eq m a hslot_lt hrange_lt hcur_lt, hnat_t]; rfl
          have htr : fullTrace e m a =
              ([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
               [(e.base + 50#64, i50), (e.base + 53#64, i53)] ++
               [(e.base + 55#64, i55), (e.base + 58#64, i58)] ++
               [(e.base + 60#64, i60), (e.base + 64#64, i64)] ++
               slotTimeTrace e m a 66 (a.slot + a.slot_range + 1) ++
               withDisp2Trace e m a (satSlotTime m a (a.slot + a.slot_range + 1)) ++
               [(e.base + 113#64, i113), (e.base + 116#64, i116)]) ++ ret1Trace e := by
            unfold fullTrace; simp [hfut, hov_sr, hov_after, hpast]
          refine ⟨f, ?_, by rw [hrax_f, hexp_eq], hmem_f, hret_f⟩
          rw [htr]; exact hs13_base.append hret_run

private theorem slotTimeTrace_no_close (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (off sVal : Nat) :
    ∀ x ∈ slotTimeTrace e m a off sVal, isReturn x.2 = false ∧ isCall x.2 = false := by
  intro x hx
  unfold slotTimeTrace at hx
  by_cases h1 : 2 ^ 64 ≤ sVal * slotDurationMs m a
  · simp only [h1, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | rfl <;> exact ⟨rfl, rfl⟩
  · by_cases h2 : 2 ^ 64 ≤ sVal * slotDurationMs m a + genesisTimeMs m a
    · simp only [h1, h2, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩
    · simp only [h1, h2, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl) | (rfl | rfl) <;> exact ⟨rfl, rfl⟩

private theorem withDisp1Trace_no_close (e : Env) :
    ∀ x ∈ withDisp1Trace e, isReturn x.2 = false ∧ isCall x.2 = false := by
  intro x hx
  simp only [withDisp1Trace, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem withDisp2Trace_no_close (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (endSat : Nat) :
    ∀ x ∈ withDisp2Trace e m a endSat, isReturn x.2 = false ∧ isCall x.2 = false := by
  intro x hx
  unfold withDisp2Trace at hx
  by_cases h1 : 2 ^ 64 ≤ endSat + disparity m a
  · simp only [h1, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | rfl <;> exact ⟨rfl, rfl⟩
  · simp only [h1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem slotTimeTrace_length_le (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (off sVal : Nat) :
    (slotTimeTrace e m a off sVal).length ≤ 6 := by
  unfold slotTimeTrace
  by_cases h1 : 2 ^ 64 ≤ sVal * slotDurationMs m a
  · simp [h1]
  · by_cases h2 : 2 ^ 64 ≤ sVal * slotDurationMs m a + genesisTimeMs m a <;> simp [h1, h2]

private theorem withDisp1Trace_length (e : Env) :
    (withDisp1Trace e).length = 4 := by
  rfl

private theorem withDisp2Trace_length_le (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (endSat : Nat) :
    (withDisp2Trace e m a endSat).length ≤ 5 := by
  unfold withDisp2Trace
  by_cases h1 : 2 ^ 64 ≤ endSat + disparity m a <;> simp [h1]

private theorem fullTrace_length_le (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (fullTrace e m a).length ≤ 33 := by
  have h1 := slotTimeTrace_length_le e m a 3 a.slot
  have h2 := withDisp1Trace_length e
  have h3 := slotTimeTrace_length_le e m a 66 (a.slot + a.slot_range + 1)
  have h4 := withDisp2Trace_length_le e m a (satSlotTime m a (a.slot + a.slot_range + 1))
  unfold fullTrace ret1Trace ret0Trace
  by_cases hfut : a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a
  · simp only [hfut, ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at *; omega
  · by_cases hsr : 2 ^ 64 ≤ a.slot + a.slot_range
    · simp only [hfut, hsr, ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at *; omega
    · by_cases ha : 2 ^ 64 ≤ a.slot + a.slot_range + 1
      · simp only [hfut, hsr, ha, ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at *; omega
      · dsimp only
        by_cases hp : satWithDisp (satSlotTime m a (a.slot + a.slot_range + 1)) (disparity m a) < a.current_time_ms
        · simp only [hfut, hsr, ha, hp, ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at *; omega
        · simp only [hfut, hsr, ha, hp, ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at *; omega

/-! ## Trace Observations (`reads`, `writes`, `calls`, `stack`) -/

private def nonRetList : List Instr :=
  [i0, i3, i6, i13, i15, i19, i21, i28, i31, i34, i41, i43, i50, i53,
   i55, i58, i60, i64, i66, i69, i76, i78, i82, i84, i91, i94, i97, i104, i106,
   i113, i116, i118, i124]

private def nonRetAccess (a : Args) (i : Instr) : List DataAccess :=
  if i = i6 ∨ i = i69 then [⟨false, addr a.store + 0x1a0#64, 8⟩]
  else if i = i15 ∨ i = i78 then [⟨false, addr a.store + 0x10#64, 8⟩]
  else if i = i34 ∨ i = i97 then [⟨false, addr a.store + 0x280#64, 8⟩]
  else []

private theorem accessOf_nonRet_eq (a : Args) (s : Cpu) (i : Instr)
    (hrdi : s.regs.get .rdi = addr a.store)
    (hmem : i ∈ nonRetList) :
    accessOf i s = nonRetAccess a i := by
  simp only [nonRetList, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, nonRetAccess, hrdi]

private theorem pres_jcc (cc : Cc) (disp : Val) (s : Cpu) (hlive : s.ms = none) :
    (X86.step ⟨.jcc cc disp, 2⟩ s).regs.get .rdi = s.regs.get .rdi ∧
    (X86.step ⟨.jcc cc disp, 2⟩ s).regs.get .rsp = s.regs.get .rsp := by
  have hns : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hns, Op.lockIllegal]
  split
  · simp [Cpu.setRipChecked, Cpu.halt, hlive]
    split <;> exact ⟨rfl, rfl⟩
  · simp [Cpu.setRip]

private theorem step_preserves_rdi_rsp (s : Cpu) (i : Instr)
    (hmem : i ∈ nonRetList) :
    (X86.step i s).regs.get .rdi = s.regs.get .rdi ∧
    (X86.step i s).regs.get .rsp = s.regs.get .rsp := by
  by_cases hstop : s.stopped = true
  · simp [X86.step, hstop]
  · have hlive : s.ms = none := by cases hm : s.ms <;> simp_all [Cpu.stopped]
    have hns : s.stopped = false := by simp [Cpu.stopped, hlive]
    simp only [nonRetList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · have h := (step_mov_reg .r9 .rdx 3 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_mov_reg .rax .rsi 3 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_mul_dur s hlive).2.2.2.2.2.2; exact ⟨h .rdi (by decide) (by decide), h .rsp (by decide) (by decide)⟩
    · exact pres_jcc _ _ s hlive
    · have h := (step_add_mem .rax 0x10#64 4 s hlive).2.2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · exact pres_jcc _ _ s hlive
    · have h := (step_mov_imm .rax 0xffffffffffffffff#64 7 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_mov_reg .r8 .rax 3 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_mov_reg .rdx .rcx 3 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_add_mem .rdx 0x280#64 7 s hlive).2.2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · exact pres_jcc _ _ s hlive
    · have h := (step_mov_imm .rdx 0xffffffffffffffff#64 7 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_cmp_rr .rdx .r8 3 s hlive).2.2.2.2.2; exact ⟨by rw [h], by rw [h]⟩
    · exact pres_jcc _ _ s hlive
    · have h := (step_add_rr .rsi .r9 3 s hlive).2.2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · exact pres_jcc _ _ s hlive
    · have h := (step_add_ri .rsi 1#64 4 s hlive).2.2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · exact pres_jcc _ _ s hlive
    · have h := (step_mov_reg .rax .rsi 3 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_mul_dur s hlive).2.2.2.2.2.2; exact ⟨h .rdi (by decide) (by decide), h .rsp (by decide) (by decide)⟩
    · exact pres_jcc _ _ s hlive
    · have h := (step_add_mem .rax 0x10#64 4 s hlive).2.2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · exact pres_jcc _ _ s hlive
    · have h := (step_mov_imm .rax 0xffffffffffffffff#64 7 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_mov_reg .r8 .rax 3 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_mov_reg .rdx .r8 3 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_add_mem .rdx 0x280#64 7 s hlive).2.2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · exact pres_jcc _ _ s hlive
    · have h := (step_mov_imm .rdx 0xffffffffffffffff#64 7 s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_cmp_rr .rdx .rcx 3 s hlive).2.2.2.2.2; exact ⟨by rw [h], by rw [h]⟩
    · exact pres_jcc _ _ s hlive
    · have h := (step_mov_d_one s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩
    · have h := (step_xor_eax s hlive).2.2.2.2.2; exact ⟨h .rdi (by decide), h .rsp (by decide)⟩

private theorem observe_nonRet_props (e : Env) (a : Args) (is : List Instr) (s0 : Cpu)
    (hrdi : s0.regs.get .rdi = addr a.store)
    (hrsp : s0.regs.get .rsp = e.cpu.regs.get .rsp)
    (hmem : ∀ i ∈ is, i ∈ nonRetList) :
    let obs := observe s0 is
    (accessList obs).filter (·.write == false) = is.flatMap (nonRetAccess a) ∧
    dataBytes e true obs = [] ∧
    calls e obs = [] ∧
    (∀ x ∈ obs, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8) ∧
    (List.foldl (fun s i => X86.step i s) s0 is).regs.get .rsp = e.cpu.regs.get .rsp := by
  induction is generalizing s0 with
  | nil =>
    simp [observe, accessList, dataBytes, calls]
    exact hrsp
  | cons i rest ih =>
    have hi := hmem i (List.mem_cons_self ..)
    have hrest := fun j hj => hmem j (List.mem_cons_of_mem _ hj)
    have hpres := step_preserves_rdi_rsp s0 i hi
    have hacc := accessOf_nonRet_eq a s0 i hrdi hi
    simp only [nonRetList, List.mem_cons, List.not_mem_nil, or_false] at hi
    have hnotcall : isCall i = false := by
      rcases hi with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> rfl
    have hwrite_empty : (nonRetAccess a i).filter (fun d => d.write == true) = [] := by
      rcases hi with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp [nonRetAccess]
    have hread_all : (nonRetAccess a i).filter (fun d => d.write == false) = nonRetAccess a i := by
      rcases hi with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;> simp [nonRetAccess]
    obtain ⟨ih_acc, ih_w, ih_c, ih_stk, ih_end⟩ :=
      ih (X86.step i s0) (by rw [hpres.1, hrdi]) (by rw [hpres.2, hrsp]) hrest
    refine ⟨?_, ?_, ?_, ?_, ih_end⟩
    · simp only [observe, accessList, List.flatMap_cons, List.filter_append, hacc, hread_all]
      exact congrArg (nonRetAccess a i ++ ·) ih_acc
    · simp only [observe, dataBytes, accessList, List.flatMap_cons, List.filter_append, hacc,
        hwrite_empty, List.nil_append]
      exact ih_w
    · simp only [observe, calls, List.filterMap_cons, callName_none_of_not_call e s0 i hnotcall]
      exact ih_c
    · intro x hx
      simp only [observe, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hrsp]; bv_omega
      · exact ih_stk x hx

private theorem fullTrace_split_ret (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    ∃ pre r, fullTrace e m a = pre ++ [r] ∧
      (r.2 = i123 ∨ r.2 = i126) ∧
      (∀ i ∈ pre.map Prod.snd, i ∈ nonRetList) := by
  have hst_mem : ∀ off sVal, ∀ i ∈ (slotTimeTrace e m a off sVal).map Prod.snd, i ∈ nonRetList := by
    intro off sVal i hi
    unfold slotTimeTrace at hi
    by_cases h1 : 2 ^ 64 ≤ sVal * slotDurationMs m a
    · simp only [h1, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with (rfl | rfl | rfl) | rfl <;> simp [nonRetList]
    · by_cases h2 : 2 ^ 64 ≤ sVal * slotDurationMs m a + genesisTimeMs m a
      · simp only [h1, h2, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp [nonRetList]
      · simp only [h1, h2, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (rfl | rfl | rfl) | (rfl | rfl) <;> simp [nonRetList]
  have hwd1_mem : ∀ i ∈ (withDisp1Trace e).map Prod.snd, i ∈ nonRetList := by
    intro i hi; simp [withDisp1Trace] at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [nonRetList]
  have hwd2_mem : ∀ endSat, ∀ i ∈ (withDisp2Trace e m a endSat).map Prod.snd, i ∈ nonRetList := by
    intro endSat i hi
    unfold withDisp2Trace at hi
    by_cases h1 : 2 ^ 64 ≤ endSat + disparity m a
    · simp only [h1, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with (rfl | rfl | rfl | rfl) | rfl <;> simp [nonRetList]
    · simp only [h1, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [nonRetList]
  unfold fullTrace
  by_cases hfut : a.current_time_ms + disparity m a < a.slot * slotDurationMs m a + genesisTimeMs m a
  · refine ⟨([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
        [(e.base + 50#64, i50), (e.base + 53#64, i53)]) ++ [(e.base + 124#64, i124)],
        (e.base + 126#64, i126), by simp [hfut, ret0Trace, List.append_assoc], Or.inr rfl, ?_⟩
    intro i hi
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (((rfl | hi1) | hi2) | (rfl | rfl)) | rfl
    · simp [nonRetList]
    · exact hst_mem 3 a.slot i hi1
    · exact hwd1_mem i hi2
    · simp [nonRetList]
    · simp [nonRetList]
    · simp [nonRetList]
  · by_cases hsr : 2 ^ 64 ≤ a.slot + a.slot_range
    · refine ⟨([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
          [(e.base + 50#64, i50), (e.base + 53#64, i53)]) ++
          [(e.base + 55#64, i55), (e.base + 58#64, i58)] ++ [(e.base + 118#64, i118)],
          (e.base + 123#64, i123), by simp [hfut, hsr, ret1Trace, List.append_assoc], Or.inl rfl, ?_⟩
      intro i hi
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with ((((rfl | hi1) | hi2) | (rfl | rfl)) | (rfl | rfl)) | rfl
      · simp [nonRetList]
      · exact hst_mem 3 a.slot i hi1
      · exact hwd1_mem i hi2
      · simp [nonRetList]
      · simp [nonRetList]
      · simp [nonRetList]
      · simp [nonRetList]
      · simp [nonRetList]
    · by_cases ha : 2 ^ 64 ≤ a.slot + a.slot_range + 1
      · refine ⟨([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
            [(e.base + 50#64, i50), (e.base + 53#64, i53)]) ++
            [(e.base + 55#64, i55), (e.base + 58#64, i58),
             (e.base + 60#64, i60), (e.base + 64#64, i64)] ++ [(e.base + 118#64, i118)],
            (e.base + 123#64, i123), by simp [hfut, hsr, ha, ret1Trace, List.append_assoc], Or.inl rfl, ?_⟩
        intro i hi
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with ((((rfl | hi1) | hi2) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)) | rfl
        · simp [nonRetList]
        · exact hst_mem 3 a.slot i hi1
        · exact hwd1_mem i hi2
        · simp [nonRetList]
        · simp [nonRetList]
        · simp [nonRetList]
        · simp [nonRetList]
        · simp [nonRetList]
        · simp [nonRetList]
        · simp [nonRetList]
      · by_cases hp : satWithDisp (satSlotTime m a (a.slot + a.slot_range + 1)) (disparity m a) < a.current_time_ms
        · refine ⟨([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
              [(e.base + 50#64, i50), (e.base + 53#64, i53)]) ++
              [(e.base + 55#64, i55), (e.base + 58#64, i58),
               (e.base + 60#64, i60), (e.base + 64#64, i64)] ++
              slotTimeTrace e m a 66 (a.slot + a.slot_range + 1) ++
              withDisp2Trace e m a (satSlotTime m a (a.slot + a.slot_range + 1)) ++
              [(e.base + 113#64, i113), (e.base + 116#64, i116)] ++ [(e.base + 124#64, i124)],
              (e.base + 126#64, i126), by simp [hfut, hsr, ha, hp, ret0Trace, List.append_assoc], Or.inr rfl, ?_⟩
          intro i hi
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (((((((rfl | hi1) | hi2) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)) | hi3) | hi4) | (rfl | rfl)) | rfl
          · simp [nonRetList]
          · exact hst_mem 3 a.slot i hi1
          · exact hwd1_mem i hi2
          · simp [nonRetList]
          · simp [nonRetList]
          · simp [nonRetList]
          · simp [nonRetList]
          · simp [nonRetList]
          · simp [nonRetList]
          · exact hst_mem 66 _ i hi3
          · exact hwd2_mem _ i hi4
          · simp [nonRetList]
          · simp [nonRetList]
          · simp [nonRetList]
        · refine ⟨([(e.base, i0)] ++ slotTimeTrace e m a 3 a.slot ++ withDisp1Trace e ++
              [(e.base + 50#64, i50), (e.base + 53#64, i53)]) ++
              [(e.base + 55#64, i55), (e.base + 58#64, i58),
               (e.base + 60#64, i60), (e.base + 64#64, i64)] ++
              slotTimeTrace e m a 66 (a.slot + a.slot_range + 1) ++
              withDisp2Trace e m a (satSlotTime m a (a.slot + a.slot_range + 1)) ++
              [(e.base + 113#64, i113), (e.base + 116#64, i116)] ++ [(e.base + 118#64, i118)],
              (e.base + 123#64, i123), by simp [hfut, hsr, ha, hp, ret1Trace, List.append_assoc], Or.inl rfl, ?_⟩
          intro i hi
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (((((((rfl | hi1) | hi2) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)) | hi3) | hi4) | (rfl | rfl)) | rfl
          · simp [nonRetList]
          · exact hst_mem 3 a.slot i hi1
          · exact hwd1_mem i hi2
          · simp [nonRetList]
          · simp [nonRetList]
          · simp [nonRetList]
          · simp [nonRetList]
          · simp [nonRetList]
          · simp [nonRetList]
          · exact hst_mem 66 _ i hi3
          · exact hwd2_mem _ i hi4
          · simp [nonRetList]
          · simp [nonRetList]
          · simp [nonRetList]

private theorem fullTrace_closes (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    closes 0 (fullTrace e m a) = true := by
  obtain ⟨pre, r, hsplit, hr_ret, hpre_mem⟩ := fullTrace_split_ret e m a
  rw [hsplit]
  refine closes_append_ret (fun p hp => ?_) (by rcases hr_ret with h | h <;> rw [h] <;> rfl)
  have hp_mem : p.2 ∈ nonRetList := hpre_mem p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  simp only [nonRetList, List.mem_cons, List.not_mem_nil, or_false] at hp_mem
  rcases hp_mem with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩

private theorem addr_nonRet_readable (m : Lantern.Reference.Memory) (a : Args)
    (hstore : Fits a.store STORE_FIXED) (i : Instr) (p : Val)
    (hp : p ∈ ((nonRetAccess a i).flatMap DataAccess.addresses)) :
    spec.readable m a p := by
  have hdur_fit := fits_dur hstore
  have hgen_fit := fits_gen hstore
  have hdisp_fit := fits_disp hstore
  have hadd_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS) :=
    addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
  have hadd_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS) :=
    addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) :=
    addr_add_nat a.store 640 (by
      unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit; omega)
  unfold nonRetAccess at hp
  split at hp
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hadd_dur,
      DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hnat := addr_add_nat (a.store + STORE_SLOT_DURATION_MS) j (by
      unfold Fits at hdur_fit; unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit ⊢; omega)
    change Within a.store STORE_FIXED (addr (a.store + STORE_SLOT_DURATION_MS) + BitVec.ofNat 64 j)
    unfold Within
    rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      unfold Fits at hdur_fit; unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit ⊢; omega)]
    unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE at *
    omega
  · split at hp
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hadd_gen,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      have hnat := addr_add_nat (a.store + STORE_GENESIS_TIME_MS) j (by
        unfold Fits at hgen_fit; unfold STORE_GENESIS_TIME_MS at hgen_fit ⊢; omega)
      change Within a.store STORE_FIXED (addr (a.store + STORE_GENESIS_TIME_MS) + BitVec.ofNat 64 j)
      unfold Within
      rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        unfold Fits at hgen_fit; unfold STORE_GENESIS_TIME_MS at hgen_fit ⊢; omega)]
      unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE at *
      omega
    · split at hp
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hadd_disp,
          DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have hnat := addr_add_nat (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) j (by
          unfold Fits at hdisp_fit; unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit ⊢; omega)
        change Within a.store STORE_FIXED (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j)
        unfold Within
        rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          unfold Fits at hdisp_fit; unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit ⊢; omega)]
        unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED CONFIG_SIZE at *
        omega
      · simp at hp

private theorem obs_properties (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    let tr := fullTrace e m a
    let obs := observe e.cpu (tr.map Prod.snd)
    (∀ p ∈ dataBytes e false obs, spec.readable m a p) ∧
    dataBytes e false obs =
      ((((fullTrace e m a).map Prod.snd).flatMap (nonRetAccess a)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
    dataBytes e true obs = [] ∧
    calls e obs = [] ∧
    stackUse e obs ≤ spec.stackBound .x86_64 m a := by
  have hstore_fit : Fits a.store STORE_FIXED := hent.2.1
  obtain ⟨pre, r, hsplit, hr_ret, hpre_mem⟩ := fullTrace_split_ret e m a
  have hrdi0 : e.cpu.regs.get .rdi = addr a.store := by
    simpa [argsList, IsWithinSlotRange.argsList, sysvArgRegs] using
      hadm.argValues 0 (by simp [argsList, IsWithinSlotRange.argsList])
  have hbound_eq : e.bound = 8 := by rw [hbound]; rfl
  obtain ⟨hpre_acc, hpre_w, hpre_c, hpre_stk, hpre_end⟩ :=
    observe_nonRet_props e a (pre.map Prod.snd) e.cpu hrdi0 rfl hpre_mem
  have hret_op : r.2.op = .ret := by rcases hr_ret with h | h <;> rw [h] <;> rfl
  have hret_filt := ret_accesses_filtered e (List.foldl (fun s i => X86.step i s) e.cpu (pre.map Prod.snd))
    r.2 hret_op (by rw [hbound_eq]; decide) (by rw [hbound_eq]; have := hadm.stackFits.2; omega) hpre_end
  have hret_nonret : nonRetAccess a r.2 = [] := by
    rcases hr_ret with h | h <;> rw [h] <;> rfl
  have hret_notcall : isCall r.2 = false := by
    rcases hr_ret with h | h <;> rw [h] <;> rfl
  have hobs_split : observe e.cpu ((fullTrace e m a).map Prod.snd) =
      observe e.cpu (pre.map Prod.snd) ++
      [(List.foldl (fun s i => X86.step i s) e.cpu (pre.map Prod.snd), r.2)] := by
    rw [hsplit, List.map_append, observe_append]
    rfl
  have hreads_eq : dataBytes e false (observe e.cpu ((fullTrace e m a).map Prod.snd)) =
      ((((fullTrace e m a).map Prod.snd).flatMap (nonRetAccess a)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    rw [hobs_split, dataBytes_append]
    have hr1 : dataBytes e false [(List.foldl (fun s i => X86.step i s) e.cpu (pre.map Prod.snd), r.2)] = [] := by
      simpa [dataBytes, accessList] using hret_filt.1
    rw [hr1, List.append_nil]
    rw [hsplit, List.map_append, List.map_cons, List.map_nil, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, hret_nonret, List.append_nil, List.append_nil]
    dsimp only [dataBytes]
    rw [hpre_acc, List.flatMap_assoc]
  refine ⟨?_, hreads_eq, ?_, ?_, ?_⟩
  · intro p hp
    rw [hreads_eq, List.mem_filter] at hp
    obtain ⟨d, hd, hp'⟩ := List.mem_flatMap.mp hp.1
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hd
    exact addr_nonRet_readable m a hstore_fit i p (List.mem_flatMap.mpr ⟨d, hi, hp'⟩)
  · rw [hobs_split, dataBytes_append, hpre_w]
    simpa [dataBytes, accessList] using hret_filt.2
  · rw [hobs_split, calls_append, hpre_c]
    exact calls_eq_nil_of_no_call e _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [hx]; exact hret_notcall)
  · rw [hobs_split]
    change stackUse e _ ≤ 8
    rw [stackUse_eq_of_const e _ 8 _ (by simp)]
    · exact Nat.le_refl 8
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl
      · exact hpre_stk x hx
      · rw [hpre_end]; bv_omega

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f := by
  obtain ⟨f, hrun, hrax, hfmem, hret⟩ := full_exec e m a hent hfix hadm
  have hcl := fullTrace_closes e m a
  have hobs := obs_properties e m a hent hfix hadm hbound
  refine ⟨f, fullTrace e m a, hrun, hcl, ?_, hret⟩
  refine
    { result := ⟨fun p => by dsimp only [project]; change f.mem.read p = m p; rw [hfmem]; exact hadm.memory p,
        by dsimp only [project]; exact hrax⟩
      writes := fun p hp => by dsimp only [project] at hp; rw [hobs.2.2.1] at hp; cases hp
      reads := fun p hp => Or.inl (hobs.1 p (by dsimp only [project] at hp; exact hp))
      unchanged := fun p _ _ _ => by dsimp only [project]; change f.mem.read p = m p; rw [hfmem]; exact hadm.memory p
      rollback := fun _ p hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by dsimp only [project] at hc; rw [hobs.2.2.2.1] at hc; cases hc
      stack := by dsimp only [project]; exact hobs.2.2.2.2
      steps := by dsimp only [project]; exact fullTrace_length_le e m a
      effects := by dsimp only [project]; rfl }

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem fullTrace_eq_of_agree (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (h1 : e₁.base = e₂.base)
    (hdur : slotDurationMs m₁ a = slotDurationMs m₂ a)
    (hgen : genesisTimeMs m₁ a = genesisTimeMs m₂ a)
    (hdisp : disparity m₁ a = disparity m₂ a) :
    fullTrace e₁ m₁ a = fullTrace e₂ m₂ a := by
  unfold fullTrace slotTimeTrace withDisp1Trace withDisp2Trace ret1Trace ret0Trace
    satSlotTime satWithDisp
  rw [h1, hdur, hgen, hdisp]

private theorem nonStackCodeFilter_eq (e₁ e₂ : Env)
    (hb : e₁.base = e₂.base) (ht : e₁.textSize = e₂.textSize)
    (hbd : e₁.bound = e₂.bound) (hrsp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp) :
    (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
    (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
  funext p
  have hs : stack e₁ p ↔ stack e₂ p := by simp [stack, stackLow, hrsp, hbd]
  have hc : code e₁ p ↔ code e₂ p := by simp [code, hb, ht]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact and_congr (not_congr hs) (not_congr hc)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub hnonsec hex1 hex2
  obtain ⟨tr₁, hr₁, hc₁, hproj1⟩ := hex1
  obtain ⟨tr₂, hr₂, hc₂, hproj2⟩ := hex2
  obtain ⟨f1', hrun1, _, _, _⟩ := full_exec e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f2', hrun2, _, _, _⟩ := full_exec e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 (fullTrace_closes e₁ m₁ a) hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 (fullTrace_closes e₂ m₂ a) hr₂ hc₂
  have hobs1 := obs_properties e₁ m₁ a hent1 hfix1 hadm1 hb1
  have hobs2 := obs_properties e₂ m₂ a hent2 hfix2 hadm2 hb2
  have u64_eq : ∀ off, off + 8 ≤ STORE_FIXED →
      (∀ p, spec.readable m₁ a p → m₁ p = m₂ p) →
      u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
    intro off hoff hagree
    have hstep : ∀ w k, k + w ≤ 8 → readLE m₁ (a.store + off + k) w = readLE m₂ (a.store + off + k) w := by
      intro w
      induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro k hk
        unfold readLE byteAt
        have hp : spec.readable m₁ a (addr (a.store + off + k)) := by
          change Within a.store STORE_FIXED (addr (a.store + off + k))
          unfold Within addr
          have hfit := hent1.2.1
          unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hfit
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hoff; omega)]
          unfold STORE_FIXED STORE_CONFIG CONFIG_SIZE at hoff ⊢; omega
        have hb : m₁ (addr (a.store + off + k)) = m₂ (addr (a.store + off + k)) := hagree _ hp
        have htail := ih (k + 1) (by omega)
        rw [show a.store + off + (k + 1) = a.store + off + k + 1 by omega] at htail
        rw [hb, htail]
    exact hstep 8 0 (by omega)
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p :=
    fun p hp => hnonsec p hp (by simp [spec, IsWithinSlotRange.spec])
  have hdur_eq : slotDurationMs m₁ a = slotDurationMs m₂ a :=
    u64_eq STORE_SLOT_DURATION_MS
      (by unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE; omega)
      hagree
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64_eq STORE_GENESIS_TIME_MS
      (by unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega)
      hagree
  have hdisp_eq : disparity m₁ a = disparity m₂ a :=
    u64_eq STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY
      (by unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED CONFIG_SIZE; omega)
      hagree
  have htr_eq := fullTrace_eq_of_agree e₁ e₂ m₁ m₂ a hpub.1 hdur_eq hgen_eq hdisp_eq
  have hfilt_eq := nonStackCodeFilter_eq e₁ e₂ hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1
  rw [hproj1, hproj2]
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hobs1.2.1, hobs2.2.1, htr_eq, hfilt_eq]
  · rw [hobs1.2.2.1, hobs2.2.2.1]
  · rw [hobs1.2.2.2.1, hobs2.2.2.2.1]
  · rw [htr_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 10, 2, 200000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let codeMem : Mem := mkCodeMem base bytes0
  let mem : Mem := codeMem.write (addr (a.store + STORE_SLOT_DURATION_MS)) 1#8
  let regs : Regs :=
    ((((((({} : Regs).set .rsp rsp).set .rdi (addr a.store)).set .rsi (addr a.slot)).set .rdx
      (addr a.slot_range)).set .rcx (addr a.current_time_ms)))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.readable mem.read a p
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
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
  have hcode_load : bytesLoaded bytes0 base codeMem :=
    mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hload : bytesLoaded bytes0 base mem := by
    refine ⟨hcode_load.1, fun k => ?_⟩
    have hk := hcode_load.2 k
    refine ⟨hk.1, ?_⟩
    have hne : base + BitVec.ofNat 64 k.val ≠ addr (a.store + STORE_SLOT_DURATION_MS) := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      have hk_lt : k.val < 127 := by simpa [bytes0_size] using k.isLt
      have hb0 : base.toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      simp only [a, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    dsimp only [mem]
    rw [Mem.read_write_ne _ _ _ _ hne]
    exact hk.2
  have hcode_zero : ∀ p : Val, 0x20000 ≤ p.toNat → p.toNat < 0x20000 + STORE_FIXED →
      codeMem.read p = 0#8 := by
    intro p hp1 hp2
    have hnone : ((List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat)).find?
        (fun q => q.1 == p) = none := by
      rw [List.find?_eq_none]
      intro q hq heq
      simp only [List.mem_map] at hq
      obtain ⟨i, _, rfl⟩ := hq
      have hq' : base + BitVec.ofNat 64 i.val = p := beq_iff_eq.mp heq
      have hi_lt : i.val < 127 := by simpa [bytes0_size] using i.isLt
      have h1 := congrArg BitVec.toNat hq'
      have hb0 : base.toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    dsimp only [codeMem, mkCodeMem, Mem.read]
    rw [hnone]; rfl
  have hdur_nz : 0 < slotDurationMs mem.read a := by
    unfold slotDurationMs u64At readLE byteAt
    have h0 : mem.read (addr (a.store + STORE_SLOT_DURATION_MS)) = 1#8 := by
      dsimp only [mem]; exact Mem.read_write_same _ _ _
    have hpos : 0 < (⟨mem.read (addr (a.store + STORE_SLOT_DURATION_MS))⟩ : UInt8).toNat := by
      rw [h0]; decide
    omega
  have hdisp_zero : disparity mem.read a = 0 := by
    unfold disparity u64At
    have hbyte : ∀ k < 8, (byteAt mem.read (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)).toNat = 0 := by
      intro k hk
      change (mem.read (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k))).toNat = 0
      have hne : addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) ≠
          addr (a.store + STORE_SLOT_DURATION_MS) := by
        intro heq
        have h1 := congrArg BitVec.toNat heq
        simp only [a, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_SLOT_DURATION_MS, STORE_CONFIG,
          CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, CONFIG_SLOT_DURATION_MS] at h1
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
        omega
      dsimp only [mem]
      rw [Mem.read_write_ne _ _ _ _ hne]
      rw [hcode_zero]
      · rfl
      · rw [BitVec.toNat_ofNat]; simp only [a, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG,
          CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY]; omega
      · rw [BitVec.toNat_ofNat]; simp only [a, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_CONFIG,
          CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_FIXED, CONFIG_SIZE]; omega
    have hstep : ∀ w k, k + w ≤ 8 →
        readLE mem.read (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) w = 0 := by
      intro w
      induction w with
      | zero => intro k _; rfl
      | succ w ih =>
        intro k hk
        unfold readLE
        rw [hbyte k (by omega)]
        have htail := ih (k + 1) (by omega)
        rw [← Nat.add_assoc] at htail
        rw [htail]
    exact hstep 8 0 (by omega)
  have hclk_lt : a.current_time_ms + disparity mem.read a < 2 ^ 64 - 1 := by
    rw [hdisp_zero]; simp only [a]; omega
  refine ⟨e, mem.read, a, ⟨by decide, by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide,
    by decide, by decide, by decide, hdur_nz, hclk_lt⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, IsWithinSlotRange.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | n + 4 => simp [argsList, IsWithinSlotRange.argsList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        change (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : rsp + 8 - BitVec.ofNat 64 8 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by have plt := p.isLt; omega
        refine ⟨?_, ?_, False.elim⟩
        · change ¬(p - 0x1000#64).toNat < 127; bv_omega
        · rintro ⟨h1, h2⟩; dsimp only [a, STORE_FIXED, STORE_CONFIG, CONFIG_SIZE] at h1 h2; omega
      dataApart := fun _ h => False.elim h
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), hp⟩
      readPerm := fun p hp => Or.inr (Or.inr hp)
      writePerm := fun _ h => False.elim h }

end Lantern.X86_64.lantern_is_within_slot_range
