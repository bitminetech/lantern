import LanternReference.ChunkBound
import LanternModels.X86_64.lantern_chunk_boundImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_chunk_bound` on x86-64 (`x86-64-v1`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_chunk_bound

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_chunk_bound
open Lantern.Reference
open Lantern.Reference.ChunkBound
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

abbrev Args := Lantern.Reference.ChunkBound.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10

def instrAt : Nat → Option Instr
  | 0  => some ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
  | 3  => some ⟨.shift .shr .q (.reg .rcx) (.imm8 16), 4⟩
  | 7  => some ⟨.bin .test .d (.reg .rax) (.imm 0xffff#64), 5⟩
  | 12 => some ⟨.jcc .e 3#64, 2⟩
  | 14 => some ⟨.un .inc .q (.reg .rcx), 3⟩
  | 17 => some ⟨.bin .add .q (.reg .rax) (.imm 25#64), 4⟩
  | 21 => some ⟨.jcc .b 7#64, 2⟩
  | 23 => some ⟨.shift .shl .q (.reg .rcx) (.imm8 3), 4⟩
  | 27 => some ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
  | 30 => some ⟨.ret, 1⟩
  | _  => none

def fixEnv (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.valid = True

def machine : Lantern.Contract.Machine Args where
  Env := Contract.Env
  Final := Cpu
  admissible e m a :=
    fixEnv e ∧
    Contract.Admissible [] (spec.readable m a) (spec.writable m a) e m ∧
    e.bound = spec.stackBound .x86_64 m a ∧
    e.cpu.regs.get .rax = a.toBitVec
  stack := Contract.stack
  exec := Contract.Exec
  returned e f :=
    Contract.Returned e f ∧
    f.flags.cf = decide (2 ^ 64 ≤ boundNat (e.cpu.regs.get .rax).toNat)
  samePublic e e' :=
    Contract.SamePublic e e' ∧ e.cpu.regs.get .rax = e'.cpu.regs.get .rax

private theorem trunc_d_and_ffff (x : Val) :
    Value.trunc .d (Value.trunc .d x &&& Value.trunc .d 0xffff#64) = x &&& 0xffff#64 := by
  apply BitVec.eq_of_toNat_eq
  unfold Value.trunc Size.mask
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_and, Nat.testBit_and]
  have h1 : ∀ k, (BitVec.toNat (4294967295 : Val)).testBit k = decide (k < 32) := by
    intro k
    change Nat.testBit (2 ^ 32 - 1) k = decide (k < 32)
    rw [Nat.testBit_two_pow_sub_one]
  have h2 : ∀ k, (0xffff#64 : Val).toNat.testBit k = decide (k < 16) := by
    intro k
    change Nat.testBit (2 ^ 16 - 1) k = decide (k < 16)
    rw [Nat.testBit_two_pow_sub_one]
  rw [h1, h2]
  cases (BitVec.toNat x).testBit i <;>
    by_cases hi16 : i < 16 <;>
    by_cases hi32 : i < 32 <;>
    simp [hi16, hi32] <;> omega

private theorem trunc_d_self_ffff (x : Val) :
    Value.trunc .d (x &&& 0xffff#64) = x &&& 0xffff#64 := by
  apply BitVec.eq_of_toNat_eq
  unfold Value.trunc Size.mask
  simp only [BitVec.toNat_and]
  change (x.toNat &&& (2 ^ 16 - 1)) &&& (2 ^ 32 - 1) = x.toNat &&& (2 ^ 16 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem ceil_bitvec_eq (x : BitVec 64) :
    ((x >>> 16) + if (x &&& 0xffff#64) == 0#64 then 0#64 else 1#64).toNat =
      (x.toNat + 65535) / 65536 := by
  have h1 : (x >>> 16).toNat = x.toNat / 65536 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (x &&& 0xffff#64).toNat = x.toNat % 65536 := by
    rw [BitVec.toNat_and]
    change x.toNat &&& (2 ^ 16 - 1) = x.toNat % 65536
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have hceil := ceil65536_eq x.toNat
  by_cases hz : x.toNat % 65536 = 0
  · have hbe : ((x &&& 0xffff#64) == 0#64) = true := by
      rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [h2, hz]
    rw [hbe]
    simp only [↓reduceIte, BitVec.add_zero, h1, hceil, hz, Nat.add_zero]
  · have hbe : ((x &&& 0xffff#64) == 0#64) = false := by
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp [h2] at this
      exact hz this
    rw [hbe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : x.toNat / 65536 < 2 ^ 48 := by
      have := x.isLt; omega
    have hsum : (x >>> 16).toNat + (1#64 : BitVec 64).toNat < 2 ^ 64 := by
      rw [h1]; change x.toNat / 65536 + 1 < 2 ^ 64; omega
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum, h1, hceil]
    simp [hz]

private def i0 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private def i3 : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 16), 4⟩
private def i7 : Instr := ⟨.bin .test .d (.reg .rax) (.imm 0xffff#64), 5⟩
private def i12 : Instr := ⟨.jcc .e 3#64, 2⟩
private def i14 : Instr := ⟨.un .inc .q (.reg .rcx), 3⟩
private def i17 : Instr := ⟨.bin .add .q (.reg .rax) (.imm 25#64), 4⟩
private def i21 : Instr := ⟨.jcc .b 7#64, 2⟩
private def i23 : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 3), 4⟩
private def i27 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
private def i30 : Instr := ⟨.ret, 1⟩

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.regs.get .rax ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s = (s.setReg .q .rcx (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i3 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.regs.get .rcx >>> 16 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i3 s =
      let s1 := s.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.shiftFlags .shr .q (s.getReg .q .rcx)
        ((Value.trunc .q (s.getReg .q .rcx)) >>> 16) 16
        s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags)).setReg
        .q .rcx ((Value.trunc .q (s.getReg .q .rcx)) >>> 16)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i7 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = ((s.regs.get .rax &&& 0xffff#64) == 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i7 s =
      let res := Value.trunc .d (s.getReg .d .rax &&& Value.trunc .d 0xffff#64)
      (s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i7, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  have hgetd : s.getReg .d .rax = Value.trunc .d (s.regs.get .rax) := rfl
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.logic, Flags.fromResult, Value.isZero,
    hgetd, trunc_d_and_ffff, trunc_d_self_ffff]
  rfl

private theorem step_i12_taken (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = true)
    (hcan : canonical (s.rip + 2#64 + 3#64) = true) :
    let s' := X86.step i12 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 3#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i12 s = { s with rip := s.rip + 2#64 + 3#64 } := by
    simp [X86.step, hstop, i12, Op.lockIllegal, Cc.eval, hzf, Cpu.setRipChecked, hcan]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i12_fall (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = false) :
    let s' := X86.step i12 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i12 s = s.setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i12, Op.lockIllegal, Cc.eval, hzf]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i14 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i14 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.regs.get .rcx + 1#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i14 s =
      ((s.setFlags (Flags.inc .q (s.getReg .q .rcx) s.flags)).setReg .q .rcx
        (Flags.addResult .q (s.getReg .q .rcx) 1)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i14, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
    simp only [Flags.addResult, getReg_q, trunc_q]
    rfl
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i17 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .rax).toNat + 25) ∧
    s'.regs.get .rax = s.regs.get .rax + 25#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i17 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rax) 25#64 s.flags)).setReg .q .rax
        (Flags.addResult .q (s.getReg .q .rax) 25#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i17, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [Cpu.setRip_flags, Cpu.setReg, Cpu.setFlags_flags, Flags.add, Flags.addCF,
      getReg_q, uval_q]
    rfl
  · rw [Cpu.setRip_regs, setReg_q_same]
    simp only [Flags.addResult, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i21_taken (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = true)
    (hcan : canonical (s.rip + 2#64 + 7#64) = true) :
    let s' := X86.step i21 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 7#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = true ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i21 s = { s with rip := s.rip + 2#64 + 7#64 } := by
    simp [X86.step, hstop, i21, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, hcf, fun _ => rfl⟩

private theorem step_i21_fall (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = false) :
    let s' := X86.step i21 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i21 s = s.setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i21, Op.lockIllegal, Cc.eval, hcf]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i23 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.regs.get .rcx <<< 3 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i23 s =
      let s1 := s.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.shiftFlags .shl .q (s.getReg .q .rcx)
        (Value.trunc .q (s.getReg .q .rcx <<< 3)) 3
        s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags)).setReg
        .q .rcx (Value.trunc .q (s.getReg .q .rcx <<< 3))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i23, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, trunc_q, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i27 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i27 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .rax).toNat + (s.regs.get .rcx).toNat) ∧
    s'.regs.get .rax = s.regs.get .rax + s.regs.get .rcx ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i27 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rax) (s.getReg .q .rcx) s.flags)).setReg .q .rax
        (Flags.addResult .q (s.getReg .q .rax) (s.getReg .q .rcx))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i27, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [Cpu.setRip_flags, Cpu.setReg, Cpu.setFlags_flags, Flags.add, Flags.addCF,
      getReg_q, uval_q]
    rfl
  · rw [Cpu.setRip_regs, setReg_q_same]
    simp only [Flags.addResult, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i30 (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i30 s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.cf = s.flags.cf ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i30 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i30, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
  · exact setReg_q_same s .rsp (s.regs.get .rsp + 8#64)
  intro g hg; exact setReg_q_ne _ _ _ _ hg

private theorem eval_chunk_bound (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e)
    (hadm : Contract.Admissible [] (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hrax : e.cpu.regs.get .rax = a.toBitVec) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      (∀ p ∈ trace, isCall p.2 = false) ∧
      Contract.project e f trace =
        { status := (f.regs.get .rax).toNat
          after := f.mem.read
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 8
          steps := trace.length } ∧
      trace.length =
        (if (a.toBitVec &&& 0xffff#64) == 0#64 then 0 else 1) +
        (if 2 ^ 64 ≤ a.toNat + 25 then 7 else 9) ∧
      (∀ p, f.mem.read p = m p) ∧
      (boundNat a.toNat < 2 ^ 64 → (f.regs.get .rax).toNat = boundNat a.toNat) ∧
      (2 ^ 64 ≤ boundNat a.toNat → (f.regs.get .rax).toNat < 2 ^ 64) ∧
      Contract.Returned e f ∧
      f.flags.cf = decide (2 ^ 64 ≤ boundNat (e.cpu.regs.get .rax).toNat) := by
  rcases hfix with ⟨htext, hentry, hfetch, hloaded, _⟩
  have hload := hadm.loaded
  rw [hloaded] at hload
  have hlive := hadm.live
  have hrip0 := hadm.pc
  have hmem := hadm.memory
  have hdf := hadm.direction
  have hretcan := hadm.returnCanonical
  have ha_nat : a.toBitVec.toNat = a.toNat := by simp
  have hrip0' : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hrip0
  have hcan17 : canonical (e.base + BitVec.ofNat 64 17) = true :=
    (hload.2 ⟨17, by decide⟩).1
  have hcan30 : canonical (e.base + BitVec.ofNat 64 30) = true :=
    (hload.2 ⟨30, by decide⟩).1
  obtain ⟨s0, hs0_eq⟩ : ∃ s0, s0 = e.cpu := ⟨_, rfl⟩
  have hs0_live : s0.ms = none := by rw [hs0_eq]; exact hlive
  have hs0_rip : s0.rip = e.base + BitVec.ofNat 64 0 := by rw [hs0_eq]; exact hrip0'
  have hs0_df : s0.flags.df = false := by rw [hs0_eq]; exact hdf
  have hs0_rax : s0.regs.get .rax = a.toBitVec := by rw [hs0_eq]; exact hrax
  have hf0 : e.fetch s0 = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s0 0 i0 (by rw [hs0_eq]; exact hload) hs0_rip rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rcx, hs1_keep⟩ := step_i0 s0 hs0_live
  rw [← hs1_eq] at hs1_live hs1_mem hs1_rip0 hs1_df hs1_rcx hs1_keep
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 3 := by rw [hs1_rip0, hs0_rip, BitVec.add_assoc]; rfl
  rw [hs0_rax] at hs1_rcx
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3
      (by rw [hs1_mem, hs0_eq]; exact hload) hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rcx, hs2_keep⟩ := step_i3 s1 hs1_live
  rw [← hs2_eq] at hs2_live hs2_mem hs2_rip0 hs2_df hs2_rcx hs2_keep
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 7 := by rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; rfl
  rw [hs1_rcx] at hs2_rcx
  have hf7 : e.fetch s2 = some i7 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 7 i7
      (by rw [hs2_mem, hs1_mem, hs0_eq]; exact hload) hs2_rip rfl (by decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_zf, hs3_keep⟩ := step_i7 s2 hs2_live
  rw [← hs3_eq] at hs3_live hs3_mem hs3_rip0 hs3_df hs3_zf hs3_keep
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 12 := by rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; rfl
  have hs3_rax : s3.regs.get .rax = a.toBitVec := by
    rw [hs3_keep .rax, hs2_keep .rax (by decide), hs1_keep .rax (by decide), hs0_rax]
  have hs3_rcx : s3.regs.get .rcx = a.toBitVec >>> 16 := by
    rw [hs3_keep .rcx, hs2_rcx]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs3_keep .rsp, hs2_keep .rsp (by decide), hs1_keep .rsp (by decide), hs0_eq]
  have hs3_saved : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hg1 : g ≠ .rcx := fun h => by subst h; simp [sysvCalleeSaved] at hg
    rw [hs3_keep g, hs2_keep g hg1, hs1_keep g hg1, hs0_eq]
  rw [hs2_keep .rax (by decide), hs1_keep .rax (by decide), hs0_rax] at hs3_zf
  have hf12 : e.fetch s3 = some i12 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 12 i12
      (by rw [hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact hload) hs3_rip rfl (by decide)
  let ceilVec : BitVec 64 :=
    (a.toBitVec >>> 16) + if (a.toBitVec &&& 0xffff#64) == 0#64 then 0#64 else 1#64
  have hceilVec : ceilVec.toNat = (a.toNat + 65535) / 65536 := by
    have := ceil_bitvec_eq a.toBitVec
    simpa [ceilVec, ha_nat] using this
  have hbranch1 :
      ∃ s17 tr1,
        Run e.fetch s3 tr1 s17 ∧
        tr1.length = 1 + (if (a.toBitVec &&& 0xffff#64) == 0#64 then 0 else 1) ∧
        (∀ p ∈ tr1, isCall p.2 = false ∧ isReturn p.2 = false) ∧
        (∀ x ∈ accessList (observe s3 (tr1.map Prod.snd)), x.addresses = []) ∧
        (∀ x ∈ observe s3 (tr1.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        s17.ms = none ∧
        s17.mem = e.cpu.mem ∧
        s17.rip = e.base + BitVec.ofNat 64 17 ∧
        s17.flags.df = false ∧
        s17.regs.get .rcx = ceilVec ∧
        s17.regs.get .rax = a.toBitVec ∧
        s17.regs.get .rsp = e.cpu.regs.get .rsp ∧
        (∀ g ∈ sysvCalleeSaved, s17.regs.get g = e.cpu.regs.get g) := by
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i12 s3 := ⟨_, rfl⟩
    by_cases hz : ((a.toBitVec &&& 0xffff#64) == 0#64) = true
    · have hzf : s3.flags.zf = true := by rw [hs3_zf, hz]
      have hcan' : canonical (s3.rip + 2#64 + 3#64) = true := by
        have : s3.rip + 2#64 + 3#64 = e.base + BitVec.ofNat 64 17 := by rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [this]; exact hcan17
      obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_keep⟩ := step_i12_taken s3 hs3_live hzf hcan'
      rw [← hs4_eq] at hs4_live hs4_mem hs4_rip0 hs4_df hs4_keep
      refine ⟨s4, [(s3.rip, i12)], .step hs3_live hf12 (by rw [← hs4_eq]; exact .nil _),
        ?_, ?_, ?_, ?_, hs4_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hz]
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨rfl, rfl⟩
      · intro x hx
        simp only [observe, List.map_cons, List.map_nil, accessList, accessOf, dataAccesses, i12,
          List.flatMap_cons, List.flatMap_nil, Option.getD_some, List.append_nil, List.not_mem_nil] at hx
      · intro x hx
        simp only [observe, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact hs3_rsp
      · rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]
      · rw [hs4_rip0, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      · rw [hs4_df, hs3_df, hs2_df, hs1_df, hs0_df]
      · rw [hs4_keep .rcx, hs3_rcx]; simp [ceilVec, hz]
      · rw [hs4_keep .rax, hs3_rax]
      · rw [hs4_keep .rsp, hs3_rsp]
      · intro g hg; rw [hs4_keep g, hs3_saved g hg]
    · have hzf_f : ((a.toBitVec &&& 0xffff#64) == 0#64) = false := Bool.eq_false_iff.mpr hz
      have hzf : s3.flags.zf = false := by rw [hs3_zf, hzf_f]
      obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_keep⟩ := step_i12_fall s3 hs3_live hzf
      rw [← hs4_eq] at hs4_live hs4_mem hs4_rip0 hs4_df hs4_keep
      have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 14 := by rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; rfl
      have hf14 : e.fetch s4 = some i14 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 14 i14
          (by rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]; exact hload) hs4_rip rfl (by decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i14 s4 := ⟨_, rfl⟩
      obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_rcx, hs5_keep⟩ := step_i14 s4 hs4_live
      rw [← hs5_eq] at hs5_live hs5_mem hs5_rip0 hs5_df hs5_rcx hs5_keep
      refine ⟨s5, [(s3.rip, i12), (s4.rip, i14)],
        .step hs3_live hf12 (by rw [← hs4_eq]; exact .step hs4_live hf14 (by rw [← hs5_eq]; exact .nil _)),
        ?_, ?_, ?_, ?_, hs5_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hzf_f]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · intro x hx
        simp only [observe, List.map_cons, List.map_nil, accessList, accessOf, dataAccesses,
          operandAccess, i12, i14, List.flatMap_cons, List.flatMap_nil, Option.getD_some,
          List.append_nil, List.not_mem_nil] at hx
      · intro x hx
        simp only [observe, List.map_cons, List.map_nil, ← hs4_eq, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hs3_rsp
        · rw [hs4_keep .rsp, hs3_rsp]
      · rw [hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs0_eq]
      · rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; rfl
      · rw [hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hs0_df]
      · rw [hs5_rcx, hs4_keep .rcx, hs3_rcx]; simp [ceilVec, hzf_f]
      · rw [hs5_keep .rax (by decide), hs4_keep .rax, hs3_rax]
      · rw [hs5_keep .rsp (by decide), hs4_keep .rsp, hs3_rsp]
      · intro g hg
        have hg1 : g ≠ .rcx := fun h => by subst h; simp [sysvCalleeSaved] at hg
        rw [hs5_keep g hg1, hs4_keep g, hs3_saved g hg]
  rcases hbranch1 with ⟨s17, tr1, hrun1, hlen1, hcall1, hacc1, hrsp1, h17_live, h17_mem, h17_rip,
    h17_df, h17_rcx, h17_rax, h17_rsp, h17_saved⟩
  have hf17 : e.fetch s17 = some i17 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s17 17 i17
      (by rw [h17_mem]; exact hload) h17_rip rfl (by decide)
  obtain ⟨s18, hs18_eq⟩ : ∃ s18, s18 = X86.step i17 s17 := ⟨_, rfl⟩
  obtain ⟨hs18_live, hs18_mem, hs18_rip0, hs18_df, hs18_cf, hs18_rax, hs18_keep⟩ := step_i17 s17 h17_live
  rw [← hs18_eq] at hs18_live hs18_mem hs18_rip0 hs18_df hs18_cf hs18_rax hs18_keep
  have hs18_rip : s18.rip = e.base + BitVec.ofNat 64 21 := by rw [hs18_rip0, h17_rip, BitVec.add_assoc]; rfl
  rw [h17_rax] at hs18_cf hs18_rax
  rw [ha_nat] at hs18_cf
  have hf21 : e.fetch s18 = some i21 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s18 21 i21
      (by rw [hs18_mem, h17_mem]; exact hload) hs18_rip rfl (by decide)
  have hshl : (ceilVec <<< 3).toNat = 8 * ((a.toNat + 65535) / 65536) := by
    have hlt : ceilVec.toNat ≤ 2 ^ 48 := by
      rw [hceilVec]; have := a.toBitVec.isLt; omega
    rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega), hceilVec]
    omega
  have hbranch2 :
      ∃ s30 tr2,
        Run e.fetch s18 tr2 s30 ∧
        tr2.length = (if 2 ^ 64 ≤ a.toNat + 25 then 1 else 3) ∧
        (∀ p ∈ tr2, isCall p.2 = false ∧ isReturn p.2 = false) ∧
        (∀ x ∈ accessList (observe s18 (tr2.map Prod.snd)), x.addresses = []) ∧
        (∀ x ∈ observe s18 (tr2.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        s30.ms = none ∧
        s30.mem = e.cpu.mem ∧
        s30.rip = e.base + BitVec.ofNat 64 30 ∧
        s30.flags.df = false ∧
        s30.flags.cf = decide (2 ^ 64 ≤ boundNat a.toNat) ∧
        (boundNat a.toNat < 2 ^ 64 → (s30.regs.get .rax).toNat = boundNat a.toNat) ∧
        s30.regs.get .rsp = e.cpu.regs.get .rsp ∧
        (∀ g ∈ sysvCalleeSaved, s30.regs.get g = e.cpu.regs.get g) := by
    obtain ⟨s19, hs19_eq⟩ : ∃ s19, s19 = X86.step i21 s18 := ⟨_, rfl⟩
    by_cases hov1 : 2 ^ 64 ≤ a.toNat + 25
    · have hcf : s18.flags.cf = true := by simp [hs18_cf, hov1]
      have hcan' : canonical (s18.rip + 2#64 + 7#64) = true := by
        have : s18.rip + 2#64 + 7#64 = e.base + BitVec.ofNat 64 30 := by rw [hs18_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
        rw [this]; exact hcan30
      obtain ⟨hs19_live, hs19_mem, hs19_rip0, hs19_df, hs19_cf, hs19_keep⟩ :=
        step_i21_taken s18 hs18_live hcf hcan'
      rw [← hs19_eq] at hs19_live hs19_mem hs19_rip0 hs19_df hs19_cf hs19_keep
      have hbn : 2 ^ 64 ≤ boundNat a.toNat := by unfold boundNat; omega
      refine ⟨s19, [(s18.rip, i21)], .step hs18_live hf21 (by rw [← hs19_eq]; exact .nil _),
        ?_, ?_, ?_, ?_, hs19_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hov1]
      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨rfl, rfl⟩
      · intro x hx
        simp only [observe, List.map_cons, List.map_nil, accessList, accessOf, dataAccesses, i21,
          List.flatMap_cons, List.flatMap_nil, Option.getD_some, List.append_nil, List.not_mem_nil] at hx
      · intro x hx
        simp only [observe, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; rw [hs18_keep .rsp (by decide), h17_rsp]
      · rw [hs19_mem, hs18_mem, h17_mem]
      · rw [hs19_rip0, hs18_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      · rw [hs19_df, hs18_df, h17_df]
      · rw [hs19_cf]; simp [hbn]
      · intro hlt; omega
      · rw [hs19_keep .rsp, hs18_keep .rsp (by decide), h17_rsp]
      · intro g hg
        have hg1 : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
        rw [hs19_keep g, hs18_keep g hg1, h17_saved g hg]
    · have hcf : s18.flags.cf = false := by simp [hs18_cf, hov1]
      obtain ⟨hs19_live, hs19_mem, hs19_rip0, hs19_df, hs19_keep⟩ :=
        step_i21_fall s18 hs18_live hcf
      rw [← hs19_eq] at hs19_live hs19_mem hs19_rip0 hs19_df hs19_keep
      have hs19_rip : s19.rip = e.base + BitVec.ofNat 64 23 := by rw [hs19_rip0, hs18_rip, BitVec.add_assoc]; rfl
      have hf23 : e.fetch s19 = some i23 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s19 23 i23
          (by rw [hs19_mem, hs18_mem, h17_mem]; exact hload) hs19_rip rfl (by decide)
      obtain ⟨s20, hs20_eq⟩ : ∃ s20, s20 = X86.step i23 s19 := ⟨_, rfl⟩
      obtain ⟨hs20_live, hs20_mem, hs20_rip0, hs20_df, hs20_rcx, hs20_keep⟩ :=
        step_i23 s19 hs19_live
      rw [← hs20_eq] at hs20_live hs20_mem hs20_rip0 hs20_df hs20_rcx hs20_keep
      have hs20_rip : s20.rip = e.base + BitVec.ofNat 64 27 := by rw [hs20_rip0, hs19_rip, BitVec.add_assoc]; rfl
      have hf27 : e.fetch s20 = some i27 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s20 27 i27
          (by rw [hs20_mem, hs19_mem, hs18_mem, h17_mem]; exact hload) hs20_rip rfl (by decide)
      obtain ⟨s21, hs21_eq⟩ : ∃ s21, s21 = X86.step i27 s20 := ⟨_, rfl⟩
      obtain ⟨hs21_live, hs21_mem, hs21_rip0, hs21_df, hs21_cf, hs21_rax, hs21_keep⟩ :=
        step_i27 s20 hs20_live
      rw [← hs21_eq] at hs21_live hs21_mem hs21_rip0 hs21_df hs21_cf hs21_rax hs21_keep
      have hs20_rcx_val : s20.regs.get .rcx = ceilVec <<< 3 := by
        rw [hs20_rcx, hs19_keep .rcx, hs18_keep .rcx (by decide), h17_rcx]
      have hs20_rax_val : s20.regs.get .rax = a.toBitVec + 25#64 := by
        rw [hs20_keep .rax (by decide), hs19_keep .rax, hs18_rax]
      have hsum25 : (a.toBitVec + 25#64).toNat = a.toNat + 25 := by
        rw [BitVec.toNat_add, ha_nat]
        change (a.toNat + 25) % 2 ^ 64 = a.toNat + 25
        exact Nat.mod_eq_of_lt (by omega)
      have hbn_eq : a.toNat + 25 + 8 * ((a.toNat + 65535) / 65536) = boundNat a.toNat := by
        unfold boundNat; omega
      refine ⟨s21, [(s18.rip, i21), (s19.rip, i23), (s20.rip, i27)],
        .step hs18_live hf21 (by rw [← hs19_eq]; exact (.step hs19_live hf23
          (by rw [← hs20_eq]; exact (.step hs20_live hf27 (by rw [← hs21_eq]; exact .nil _))))),
        ?_, ?_, ?_, ?_, hs21_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hov1]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      · intro x hx
        simp only [observe, List.map_cons, List.map_nil, accessList, accessOf,
          dataAccesses, operandAccess, i21, i23, i27, List.flatMap_cons, List.flatMap_nil,
          Option.getD_some, List.append_nil, List.not_mem_nil] at hx
      · intro x hx
        simp only [observe, List.map_cons, List.map_nil, ← hs19_eq, ← hs20_eq, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [hs18_keep .rsp (by decide), h17_rsp]
        · rw [hs19_keep .rsp, hs18_keep .rsp (by decide), h17_rsp]
        · rw [hs20_keep .rsp (by decide), hs19_keep .rsp, hs18_keep .rsp (by decide), h17_rsp]
      · rw [hs21_mem, hs20_mem, hs19_mem, hs18_mem, h17_mem]
      · rw [hs21_rip0, hs20_rip, BitVec.add_assoc]; rfl
      · rw [hs21_df, hs20_df, hs19_df, hs18_df, h17_df]
      · rw [hs21_cf, hs20_rax_val, hs20_rcx_val, hsum25, hshl, hbn_eq]
      · intro hlt
        rw [hs21_rax, hs20_rax_val, hs20_rcx_val, BitVec.toNat_add, hsum25, hshl, hbn_eq,
          Nat.mod_eq_of_lt hlt]
      · rw [hs21_keep .rsp (by decide), hs20_keep .rsp (by decide), hs19_keep .rsp,
          hs18_keep .rsp (by decide), h17_rsp]
      · intro g hg
        have hg1 : g ≠ .rax := fun h => by subst h; simp [sysvCalleeSaved] at hg
        have hg2 : g ≠ .rcx := fun h => by subst h; simp [sysvCalleeSaved] at hg
        rw [hs21_keep g hg1, hs20_keep g hg2, hs19_keep g, hs18_keep g hg1, h17_saved g hg]
  rcases hbranch2 with ⟨s30, tr2, hrun2, hlen2, hcall2, hacc2, hrsp2, h30_live, h30_mem, h30_rip,
    h30_df, h30_cf, h30_rax, h30_rsp, h30_saved⟩
  have hf30 : e.fetch s30 = some i30 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s30 30 i30
      (by rw [h30_mem]; exact hload) h30_rip rfl (by decide)
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i30 s30 := ⟨_, rfl⟩
  have hretcan' : canonical (s30.mem.readSize .q (s30.regs.get .rsp)) = true := by
    rw [h30_mem, h30_rsp]; exact hretcan
  obtain ⟨hf_mem, hf_rip, hf_rsp, hf_df, hf_cf, hf_keep⟩ := step_i30 s30 h30_live hretcan'
  rw [← hf_eq] at hf_mem hf_rip hf_rsp hf_df hf_cf hf_keep
  let fullTrace := [(s0.rip, i0), (s1.rip, i3), (s2.rip, i7)] ++ tr1 ++ [(s17.rip, i17)] ++ tr2 ++ [(s30.rip, i30)]
  have h23 : Run e.fetch s2 [(s2.rip, i7)] s3 :=
    .step hs2_live hf7 (by rw [← hs3_eq]; exact .nil _)
  have h13 : Run e.fetch s1 [(s1.rip, i3), (s2.rip, i7)] s3 :=
    .step hs1_live hf3 (by rw [← hs2_eq]; exact h23)
  have h03 : Run e.fetch s0 [(s0.rip, i0), (s1.rip, i3), (s2.rip, i7)] s3 :=
    .step hs0_live hf0 (by rw [← hs1_eq]; exact h13)
  have h17_18 : Run e.fetch s17 [(s17.rip, i17)] s18 :=
    .step h17_live hf17 (by rw [← hs18_eq]; exact .nil _)
  have h30_f : Run e.fetch s30 [(s30.rip, i30)] f :=
    .step h30_live hf30 (by rw [← hf_eq]; exact .nil _)
  have hfullRun : Run e.fetch e.cpu fullTrace f := by
    rw [← hs0_eq]
    exact (((h03.append hrun1).append h17_18).append hrun2).append h30_f
  have hcloses : closes 0 fullTrace = true := by
    have hpre : ∀ p ∈ [(s0.rip, i0), (s1.rip, i3), (s2.rip, i7)] ++ tr1 ++ [(s17.rip, i17)] ++ tr2,
        isCall p.2 = false ∧ isReturn p.2 = false := by
      intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((rfl | rfl | rfl) | h1) | rfl) | h2
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact hcall1 p h1
      · exact ⟨rfl, rfl⟩
      · exact hcall2 p h2
    simpa [fullTrace, List.append_assoc] using closes_append_ret hpre (i := i30) rfl
  have hnocall : ∀ p ∈ fullTrace, isCall p.2 = false := by
    intro p hp
    simp only [fullTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((((rfl | rfl | rfl) | h1) | rfl) | h2) | rfl
    · rfl
    · rfl
    · rfl
    · exact (hcall1 p h1).1
    · rfl
    · exact (hcall2 p h2).1
    · rfl
  have hf_obs_split : observe e.cpu (fullTrace.map Prod.snd) =
      observe s0 [i0, i3, i7] ++
      observe s3 (tr1.map Prod.snd) ++
      observe s17 [i17] ++
      observe s18 (tr2.map Prod.snd) ++
      observe s30 [i30] := by
    have h012 : ([i0, i3, i7] : List Instr).foldl (fun st i => X86.step i st) s0 = s3 := by
      simp [List.foldl_cons, ← hs1_eq, ← hs2_eq, ← hs3_eq]
    have h17s : ([i17] : List Instr).foldl (fun st i => X86.step i st) s17 = s18 := by
      simp [List.foldl_cons, ← hs18_eq]
    simp only [fullTrace, List.map_append, List.map_cons, List.map_nil, ← hs0_eq,
      observe_append, List.foldl_append, h012, run_foldl_eq hrun1, h17s, run_foldl_eq hrun2]
  have hdata : ∀ b : Bool,
      Contract.dataBytes e b (observe e.cpu (fullTrace.map Prod.snd)) = [] := by
    intro b
    rw [hf_obs_split]
    simp only [dataBytes_append, List.append_eq_nil_iff]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [Contract.dataBytes, observe, accessList, accessOf, dataAccesses, operandAccess, i0, i3, i7]
    · exact dataBytes_eq_nil_of_no_access e b _ hacc1
    · simp [Contract.dataBytes, observe, accessList, accessOf, dataAccesses, operandAccess, i17]
    · exact dataBytes_eq_nil_of_no_access e b _ hacc2
    · have hret := ret_accesses_filtered e s30 i30 rfl
        (by rw [hbound]; exact Nat.le_refl 8)
        (by rw [hbound]; exact show (8 : Nat) < 2 ^ 64 by decide) h30_rsp
      unfold Contract.dataBytes
      simp only [observe, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases b
      · exact hret.1
      · exact hret.2
  have hcalls : Contract.calls e (observe e.cpu (fullTrace.map Prod.snd)) = [] := by
    refine calls_eq_nil_of_no_call e _ ?_
    intro x hx
    rw [hf_obs_split] at hx
    simp only [List.mem_append] at hx
    rcases hx with ((((hx0 | hx1) | hx2) | hx3) | hx4)
    · simp only [observe, i0, i3, i7, List.mem_cons, List.not_mem_nil, or_false] at hx0
      rcases hx0 with rfl | rfl | rfl <;> rfl
    · have hc := observe_mem_snd hx1
      rw [List.mem_map] at hc
      rcases hc with ⟨⟨_, ins⟩, hins, heq_ins⟩
      rw [← heq_ins]; exact (hcall1 _ hins).1
    · simp only [observe, i17, List.mem_cons, List.not_mem_nil, or_false] at hx2
      subst hx2; rfl
    · have hc := observe_mem_snd hx3
      rw [List.mem_map] at hc
      rcases hc with ⟨⟨_, ins⟩, hins, heq_ins⟩
      rw [← heq_ins]; exact (hcall2 _ hins).1
    · simp only [observe, i30, List.mem_cons, List.not_mem_nil, or_false] at hx4
      subst hx4; rfl
  have hstack : Contract.stackUse e (observe e.cpu (fullTrace.map Prod.snd)) = 8 := by
    refine stackUse_eq_of_const e _ 8 ?_ (by rw [hf_obs_split]; simp [observe])
    intro x hx
    have hxrsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hf_obs_split] at hx
      simp only [List.mem_append] at hx
      rcases hx with ((((hx0 | hx1) | hx2) | hx3) | hx4)
      · simp only [observe, List.mem_cons, List.not_mem_nil, or_false] at hx0
        rcases hx0 with rfl | rfl | rfl
        · rw [hs0_eq]
        · rw [← hs1_eq, hs1_keep .rsp (by decide), hs0_eq]
        · rw [← hs1_eq, ← hs2_eq, hs2_keep .rsp (by decide), hs1_keep .rsp (by decide), hs0_eq]
      · exact hrsp1 x hx1
      · simp only [observe, List.mem_cons, List.not_mem_nil, or_false] at hx2
        subst hx2; exact h17_rsp
      · exact hrsp2 x hx3
      · simp only [observe, List.mem_cons, List.not_mem_nil, or_false] at hx4
        subst hx4; exact h30_rsp
    rw [hxrsp]
    have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [this]; decide
  have hproj : Contract.project e f fullTrace =
      { status := (f.regs.get .rax).toNat
        after := f.mem.read
        reads := []
        writes := []
        calls := []
        effects := []
        stack := 8
        steps := fullTrace.length } := by
    unfold Contract.project
    dsimp only
    rw [hdata false, hdata true, hcalls, hstack]
  refine ⟨f, fullTrace, hfullRun, hcloses, hnocall, hproj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [fullTrace, List.length_append, List.length_cons, List.length_nil, hlen1, hlen2]
    by_cases h1 : (a.toBitVec &&& 0xffff#64 == 0#64) = true <;>
      by_cases h2 : 2 ^ 64 ≤ a.toNat + 25 <;>
      simp [h1, h2] <;> omega
  · intro p; rw [hf_mem, h30_mem]; exact hmem p
  · intro hlt; rw [hf_keep .rax (by decide)]; exact h30_rax hlt
  · intro _; exact (f.regs.get .rax).isLt
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_rip, h30_mem, h30_rsp]
    · rw [hf_rsp, h30_rsp]; rfl
    · intro g hg
      have hg1 : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [hf_keep g hg1, h30_saved g hg]
    · rw [hf_df, h30_df]
  · rw [hf_cf, h30_cf, hrax, ha_nat]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a _ ⟨hfix, hadm, hbound, hrax⟩
  obtain ⟨f, trace, hrun, hcloses, _hnocall, hproj, hlen, hmem, hlt, hge, hret, hcf⟩ :=
    eval_chunk_bound e m a hfix hadm hbound hrax
  have hsteps : trace.length ≤ stepBound m a := by
    rw [hlen]; unfold stepBound
    split <;> split <;> omega
  refine ⟨⟨f, Contract.project e f trace, ⟨trace, hrun, hcloses, rfl⟩⟩, ?_⟩
  rintro f' run ⟨trace', hrun', hcloses', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcloses hrun' hcloses'
  rw [hproj]
  refine ⟨?_, ⟨hret, hcf⟩⟩
  refine
    { result := ⟨hmem, hlt, hge⟩
      writes := fun p hp => by simp at hp
      reads := fun p hp => by simp at hp
      unchanged := fun p _ _ _ => hmem p
      rollback := fun _ p hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by simp at hc
      stack := by rw [spec]; exact Nat.le_refl 8
      steps := hsteps
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ _ _ ⟨hfix1, hadm1, hb1, hrax1⟩ ⟨hfix2, hadm2, hb2, hrax2⟩
    _ _ hex1 hex2
  obtain ⟨f1', tr1, hrun1, hclo1, _hnc1, hproj1, hlen1, _, _, _, _, _⟩ :=
    eval_chunk_bound e₁ m₁ a hfix1 hadm1 hb1 hrax1
  obtain ⟨f2', tr2, hrun2, hclo2, _hnc2, hproj2, hlen2, _, _, _, _, _⟩ :=
    eval_chunk_bound e₂ m₂ a hfix2 hadm2 hb2 hrax2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hclo1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hclo2 hr2' hc2'
  rw [hproj1, hproj2]
  exact ⟨rfl, rfl, rfl, rfl, hlen1.trans hlen2.symm⟩

private theorem bytes0_mem_read_all :
    ∀ k : Fin bytes0.size,
      let base : Val := 0x1000#64
      let mem : Mem :=
        { bytes := (List.finRange bytes0.size).map fun i =>
            (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
      canonical (base + BitVec.ofNat 64 k.val) = true ∧
      mem.read (base + BitVec.ofNat 64 k.val) = BitVec.ofNat 8 bytes0[k.val].toNat := by
  decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := (0 : UInt64)
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem :=
    { bytes := (List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
  let cpu : Cpu :=
    { regs := (({} : Regs).set .rsp rsp).set .rax (0#64)
      rip := base
      flags := {}
      mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Contract.Env :=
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
  refine ⟨e, mem.read, a, trivial, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, by decide⟩
  refine
    { valid := trivial
      loaded := ⟨by decide, bytes0_mem_read_all⟩
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun _ h => by simp at h
      argValues := fun i hi => by simp at hi
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        have hp' : (p - (0x10008#64 + 8 - BitVec.ofNat 64 8)).toNat < 8 := by
          simpa [Contract.stack, Contract.stackLow, e, cpu, rsp] using hp
        refine ⟨?_, fun h => h, fun h => h⟩
        change ¬(p - 0x1000#64).toNat < 31
        bv_omega
      dataApart := fun _ h => False.elim h
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr hp, hp⟩
      readPerm := fun _ h => False.elim h
      writePerm := fun _ h => False.elim h }

end Lantern.Proofs.X86_64.lantern_chunk_bound

namespace Lantern.X86_64.lantern_chunk_bound

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ChunkBound.Args :=
  Lantern.Proofs.X86_64.lantern_chunk_bound.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ChunkBound.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_chunk_bound.stepBound

theorem equal : Lantern.Reference.ChunkBound.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_chunk_bound.equal

theorem publicTrace : Lantern.Reference.ChunkBound.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_chunk_bound.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ChunkBound.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_chunk_bound.nonVacuity

end Lantern.X86_64.lantern_chunk_bound
