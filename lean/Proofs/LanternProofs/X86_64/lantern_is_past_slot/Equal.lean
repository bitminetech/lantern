import LanternReference.IsPastSlot
import LanternModels.X86_64.lantern_is_past_slotImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_is_past_slot` on x86-64 (`x86-64-v1`, System V AMD64
psABI 1.0) across `fulu` and `gloas` and both presets (`mainnet`, `minimal`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_is_past_slot

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_past_slot
open Lantern.Reference
open Lantern.Reference.IsPastSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsPastSlot.spec
abbrev argsList := Lantern.Reference.IsPastSlot.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 16

private theorem bytes0_size : bytes0.size = 59 := by decide

private abbrev i0  : Instr := ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩
private abbrev i3  : Instr := ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
private abbrev i6  : Instr := ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩
private abbrev i13 : Instr := ⟨.jcc .b 6#64, 2⟩
private abbrev i15 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 0x10#64 }), 4⟩
private abbrev i19 : Instr := ⟨.jcc .ae 7#64, 2⟩
private abbrev i21 : Instr := ⟨.mov .q (.reg .rax) (.imm 0xffffffffffffffff#64), 7⟩
private abbrev i28 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private abbrev i31 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
private abbrev i34 : Instr := ⟨.bin .add .q (.reg .rdx) (.mem { base := some .rdi, disp := 0x280#64 }), 7⟩
private abbrev i41 : Instr := ⟨.jcc .ae 7#64, 2⟩
private abbrev i43 : Instr := ⟨.mov .q (.reg .rdx) (.imm 0xffffffffffffffff#64), 7⟩
private abbrev i50 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i52 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩
private abbrev i55 : Instr := ⟨.setcc .a (.reg .rax), 3⟩
private abbrev i58 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 6  => some i6
  | 13 => some i13
  | 15 => some i15
  | 19 => some i19
  | 21 => some i21
  | 28 => some i28
  | 31 => some i31
  | 34 => some i34
  | 41 => some i41
  | 43 => some i43
  | 50 => some i50
  | 52 => some i52
  | 55 => some i55
  | 58 => some i58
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

private theorem step_i6 (s : Cpu) (hlive : s.ms = none) :
    let a := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
    let lo := s.regs.get .rax
    let s' := X86.step i6 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = Value.mulOverflow .q lo a ∧
    s'.regs.get .rax = (Value.mulPair .q lo a).1 ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step i6 s =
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
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step ⟨.jcc .ae d, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf, Cpu.setRip]
    rw [heq, hcf]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hcf_f : s.flags.cf = false := by cases h : s.flags.cf <;> simp_all
    have heq : X86.step ⟨.jcc .ae d, 2⟩ s = s.setRip (s.rip + 2#64 + d) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf_f, Cpu.setRipChecked, hcan hcf_f, Cpu.setRip]
    rw [heq, hcf_f]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i50 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i50 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i50 s =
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

private theorem step_i52 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i52 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags = Flags.sub .q (s.regs.get .r8) (s.regs.get .rdx) s.flags ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i52 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .r8) (s.getReg .q .rdx) s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.setFlags]
  rw [heq, getReg_q, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem cc_a_sub_q (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, trunc_q, Flags.subCF, uval_q]
  have hiz : Value.isZero .q (x - y) = decide (x = y) := by
    unfold Value.isZero
    rw [trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; bv_omega
    · intro h; rw [h, BitVec.sub_self]; rfl
  change (!decide (x.toNat < y.toNat) && !Value.isZero .q (x - y)) = decide (y.toNat < x.toNat)
  rw [hiz]
  by_cases hlt : y.toNat < x.toNat
  · have h1 : ¬(x.toNat < y.toNat) := by omega
    have h2 : x ≠ y := fun heq => by rw [heq] at hlt; omega
    simp [hlt, h1, h2]
  · simp only [hlt, decide_false]
    by_cases hlt2 : x.toNat < y.toNat
    · simp [hlt2]
    · have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
      simp [hxy]

private theorem step_i55 (s : Cpu) (hlive : s.ms = none) (hrax : s.regs.get .rax = 0#64) :
    let s' := X86.step i55 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (if Cc.eval .a s.flags then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i55 s =
      (s.setReg .b .rax (if Cc.eval .a s.flags then 1 else 0)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Cpu.setRip_regs, Cpu.setReg, regs_set_same, hrax]
    cases Cc.eval .a s.flags <;> decide
  · intro g hg
    simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i58 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i58 s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ## Access Helpers -/

private theorem accessOf_no_mem_i0 (s : Cpu) : accessOf i0 s = [] := rfl
private theorem accessOf_no_mem_i3 (s : Cpu) : accessOf i3 s = [] := rfl
private theorem accessOf_no_mem_i13 (s : Cpu) : accessOf i13 s = [] := rfl
private theorem accessOf_no_mem_i19 (s : Cpu) : accessOf i19 s = [] := rfl
private theorem accessOf_no_mem_i21 (s : Cpu) : accessOf i21 s = [] := rfl
private theorem accessOf_no_mem_i28 (s : Cpu) : accessOf i28 s = [] := rfl
private theorem accessOf_no_mem_i31 (s : Cpu) : accessOf i31 s = [] := rfl
private theorem accessOf_no_mem_i41 (s : Cpu) : accessOf i41 s = [] := rfl
private theorem accessOf_no_mem_i43 (s : Cpu) : accessOf i43 s = [] := rfl
private theorem accessOf_no_mem_i50 (s : Cpu) : accessOf i50 s = [] := rfl
private theorem accessOf_no_mem_i52 (s : Cpu) : accessOf i52 s = [] := rfl
private theorem accessOf_no_mem_i55 (s : Cpu) : accessOf i55 s = [] := rfl

private theorem accessOf_i6 (s : Cpu) :
    accessOf i6 s = [⟨false, s.regs.get .rdi + 0x1a0#64, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]
private theorem accessOf_i15 (s : Cpu) :
    accessOf i15 s = [⟨false, s.regs.get .rdi + 0x10#64, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]
private theorem accessOf_i34 (s : Cpu) :
    accessOf i34 s = [⟨false, s.regs.get .rdi + 0x280#64, 8⟩] := by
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

private def startSat (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  min (genesisTimeMs m a + a.slot * slotDurationMs m a) (2 ^ 64 - 1)

private def latestSat (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  min (startSat m a + disparity m a) (2 ^ 64 - 1)

private theorem startSat_lt (m : Lantern.Reference.Memory) (a : Args) :
    startSat m a < 2 ^ 64 := by
  unfold startSat; omega

private theorem latestSat_lt (m : Lantern.Reference.Memory) (a : Args) :
    latestSat m a < 2 ^ 64 := by
  unfold latestSat; omega

private theorem latestSat_lt_iff_isPastNat (m : Lantern.Reference.Memory) (a : Args)
    (hcur : a.current_time_ms < 2 ^ 64) :
    decide (latestSat m a < a.current_time_ms) = isPastNat m a := by
  unfold latestSat startSat isPastNat
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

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

private def slotTimeTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List (Val × Instr) :=
  let pre := [(e.base, i0), (e.base + 3#64, i3), (e.base + 6#64, i6), (e.base + 13#64, i13)]
  if 2 ^ 64 ≤ a.slot * slotDurationMs m a then
    pre ++ [(e.base + 21#64, i21)]
  else if 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a then
    pre ++ [(e.base + 15#64, i15), (e.base + 19#64, i19), (e.base + 21#64, i21)]
  else
    pre ++ [(e.base + 15#64, i15), (e.base + 19#64, i19)]

private def dispTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List (Val × Instr) :=
  let pre := [(e.base + 28#64, i28), (e.base + 31#64, i31), (e.base + 34#64, i34), (e.base + 41#64, i41)]
  if 2 ^ 64 ≤ startSat m a + disparity m a then
    pre ++ [(e.base + 43#64, i43)]
  else
    pre

private def tailTrace (e : Env) : List (Val × Instr) :=
  [(e.base + 50#64, i50), (e.base + 52#64, i52), (e.base + 55#64, i55), (e.base + 58#64, i58)]

private def fullTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List (Val × Instr) :=
  slotTimeTrace e m a ++ dispTrace e m a ++ tailTrace e

private theorem dispTrace_snd_pos {e m a} (h : 2 ^ 64 ≤ startSat m a + disparity m a) :
    (dispTrace e m a).map Prod.snd = [i28, i31, i34, i41, i43] := by
  simp [dispTrace, h]

private theorem dispTrace_snd_neg {e m a} (h : ¬ 2 ^ 64 ≤ startSat m a + disparity m a) :
    (dispTrace e m a).map Prod.snd = [i28, i31, i34, i41] := by
  simp [dispTrace, h]

private theorem slotTimeTrace_snd_ov1 {e m a} (h : 2 ^ 64 ≤ a.slot * slotDurationMs m a) :
    (slotTimeTrace e m a).map Prod.snd = [i0, i3, i6, i13, i21] := by
  simp [slotTimeTrace, h]

private theorem slotTimeTrace_snd_ov2 {e m a} (h1 : ¬ 2 ^ 64 ≤ a.slot * slotDurationMs m a)
    (h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a) :
    (slotTimeTrace e m a).map Prod.snd = [i0, i3, i6, i13, i15, i19, i21] := by
  simp [slotTimeTrace, h1, h2]

private theorem slotTimeTrace_snd_noov {e m a} (h1 : ¬ 2 ^ 64 ≤ a.slot * slotDurationMs m a)
    (h2 : ¬ 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a) :
    (slotTimeTrace e m a).map Prod.snd = [i0, i3, i6, i13, i15, i19] := by
  simp [slotTimeTrace, h1, h2]

private theorem observe_cons {s s' : Cpu} {i : Instr} (h : s' = X86.step i s) (rest : List Instr) :
    observe s (i :: rest) = (s, i) :: observe s' rest := by
  subst h; rfl

private theorem observe_nil (s : Cpu) : observe s [] = [] := rfl

private theorem slotTime_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ s1c, Run e.fetch e.cpu (slotTimeTrace e m a) s1c ∧
      s1c.ms = none ∧ s1c.mem = e.cpu.mem ∧ s1c.rip = e.base + 28#64 ∧
      s1c.flags.df = false ∧
      s1c.regs.get .rax = BitVec.ofNat 64 (startSat m a) ∧
      s1c.regs.get .rdi = addr a.store ∧
      s1c.regs.get .r8 = addr a.current_time_ms ∧
      s1c.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s1c.regs.get g = e.cpu.regs.get g) := by
  obtain ⟨_, hstore_fit, hslot_lt, _⟩ := hent
  obtain ⟨_, hfetch, hload_fn, hrip_off, _⟩ := hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hrip0 : e.cpu.rip = e.base := by rw [hadm.pc, hrip_off]; simp
  have hrdi : e.cpu.regs.get .rdi = addr a.store := by
    simpa [argsList, IsPastSlot.argsList, sysvArgRegs] using
      hadm.argValues 0 (by simp [argsList, IsPastSlot.argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.slot := by
    simpa [argsList, IsPastSlot.argsList, sysvArgRegs] using
      hadm.argValues 1 (by simp [argsList, IsPastSlot.argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.current_time_ms := by
    simpa [argsList, IsPastSlot.argsList, sysvArgRegs] using
      hadm.argValues 2 (by simp [argsList, IsPastSlot.argsList])
  have hdur_fit := fits_dur hstore_fit
  have hgen_fit := fits_gen hstore_fit
  have hadd_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS) :=
    addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
  have hadd_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS) :=
    addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)
  -- Step 0: i0
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 0 i0 hload (by simpa using hrip0) (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_mov_reg .r8 .rdx 3 e.cpu hadm.live; rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_r8_0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0]
  have hs1_r8 : s1.regs.get .r8 = addr a.current_time_ms := by rw [hs1_r8_0, hrdx]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = addr a.slot := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg =>
    hs1_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  -- Step 1: i3
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 3 i3 (hs1_mem ▸ hload) hs1_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have hst2 := step_mov_reg .rax .rsi 3 s1 hs1_live; rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rax0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 6#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (3#64 + 3#64 : Val) = 6#64)
  have hs2_rax : s2.regs.get .rax = addr a.slot := by rw [hs2_rax0, hs1_rsi]
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_r8 : s2.regs.get .r8 = addr a.current_time_ms := by rw [hs2_regs .r8 (by decide), hs1_r8]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have h1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g h1, hs1_cs g hg]
  -- Step 2: i6
  have hf6 : e.fetch s2 = some i6 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 6 i6 (by rw [hs2_mem, hs1_mem]; exact hload) hs2_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i6 s2 := ⟨_, rfl⟩
  have hst3 := step_i6 s2 hs2_live; rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_cf0, hs3_rax0, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 13#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (6#64 + 7#64 : Val) = 13#64)
  have hmem_s2 : ∀ p, s2.mem.read p = m p := by
    intro p; rw [hs2_mem, hs1_mem]; exact hadm.memory p
  have hdur_read : s2.mem.readSize .q (s2.regs.get .rdi + 0x1a0#64) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hs2_rdi, hadd_dur]; exact readSize_q_eq_ofNat_u64At s2.mem m _ hmem_s2 hdur_fit
  have hslot_toNat : (addr a.slot).toNat = a.slot := by
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt]
  have hdur_toNat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
  have hs3_cf : s3.flags.cf = decide (2 ^ 64 ≤ a.slot * slotDurationMs m a) := by
    rw [hs3_cf0, hs2_rax, hdur_read, mulOverflow_iff, hslot_toNat, hdur_toNat]
  have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hs3_regs .rdi (by decide) (by decide), hs2_rdi]
  have hs3_r8 : s3.regs.get .r8 = addr a.current_time_ms := by rw [hs3_regs .r8 (by decide) (by decide), hs2_r8]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs .rsp (by decide) (by decide), hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    have h1 : g ≠ .rax := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : g ≠ .rdx := by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs3_regs g h1 h2, hs2_cs g hg]
  have hs3_mem_eq : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem, hs1_mem]
  have hs3_load : bytesLoaded bytes0 e.base s3.mem := hs3_mem_eq ▸ hload
  have hs3_df_false : s3.flags.df = false := by rw [hs3_df, hs2_df, hs1_df, hadm.direction]
  -- Step 3: i13
  have hf13 : e.fetch s3 = some i13 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 13 i13 hs3_load hs3_rip (by rfl) (by rw [bytes0_size]; decide)
  have hcan21 : canonical (s3.rip + 2#64 + 6#64) = true := by
    have h21 : s3.rip + 2#64 + 6#64 = e.base + 21#64 := by
      rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (13#64 + (2#64 + 6#64) : Val) = 21#64)
    rw [h21]; exact bytesLoaded_canonical_at hload 21 (by rw [bytes0_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i13 s3 := ⟨_, rfl⟩
  have hst4 := step_jcc_b 6#64 s3 hs3_live (fun _ => hcan21); rw [← hs4_eq] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_regs⟩ := hst4
  have hs4_mem_eq : s4.mem = e.cpu.mem := by rw [hs4_mem, hs3_mem_eq]
  have hs4_load : bytesLoaded bytes0 e.base s4.mem := hs4_mem_eq ▸ hload
  have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hs4_regs, hs3_rdi]
  have hs4_r8 : s4.regs.get .r8 = addr a.current_time_ms := by rw [hs4_regs, hs3_r8]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
  have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs4_regs, hs3_cs g hg]
  have hs4_df_false : s4.flags.df = false := by rw [hs4_df, hs3_df_false]
  have hpre_run : Run e.fetch e.cpu
      [(e.base, i0), (e.base + 3#64, i3), (e.base + 6#64, i6), (e.base + 13#64, i13)] s4 :=
    run_cons hadm.live hf0 hrip0 hs1_eq
      (run_cons hs1_live hf3 hs1_rip hs2_eq
        (run_cons hs2_live hf6 hs2_rip hs3_eq
          (run_cons hs3_live hf13 hs3_rip hs4_eq (.nil s4))))
  by_cases hov1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a
  · have hcf_t : s3.flags.cf = true := by rw [hs3_cf]; exact decide_eq_true hov1
    have hs4_rip : s4.rip = e.base + 21#64 := by
      rw [hs4_rip0, hcf_t, ite_eq_left rfl, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (13#64 + (2#64 + 6#64) : Val) = 21#64)
    have hf21 : e.fetch s4 = some i21 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 21 i21 hs4_load hs4_rip (by rfl) (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i21 s4 := ⟨_, rfl⟩
    have hst5 := step_mov_imm .rax 0xffffffffffffffff#64 7 s4 hs4_live; rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_rax, hs5_regs⟩ := hst5
    have hs5_rip : s5.rip = e.base + 28#64 := by
      rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (21#64 + 7#64 : Val) = 28#64)
    have hstart : startSat m a = 2 ^ 64 - 1 := by unfold startSat; omega
    have hrax_eq : s5.regs.get .rax = BitVec.ofNat 64 (startSat m a) := by
      rw [hs5_rax, hstart]
    have htr : slotTimeTrace e m a =
        [(e.base, i0), (e.base + 3#64, i3), (e.base + 6#64, i6), (e.base + 13#64, i13)] ++
        [(e.base + 21#64, i21)] := by
      unfold slotTimeTrace; simp [hov1]
    have htail_run : Run e.fetch s4 [(e.base + 21#64, i21)] s5 :=
      run_cons hs4_live hf21 hs4_rip hs5_eq (.nil s5)
    refine ⟨s5, ?_, hs5_live, by rw [hs5_mem, hs4_mem_eq], hs5_rip, by rw [hs5_df, hs4_df_false],
      hrax_eq, by rw [hs5_regs .rdi (by decide), hs4_rdi], by rw [hs5_regs .r8 (by decide), hs4_r8],
      by rw [hs5_regs .rsp (by decide), hs4_rsp], fun g hg => by
        have hg' : g ≠ .rax := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs5_regs g hg', hs4_cs g hg]⟩
    rw [htr]; exact hpre_run.append htail_run
  · have hmul_lt : a.slot * slotDurationMs m a < 2 ^ 64 := by omega
    have hcf_f : s3.flags.cf = false := by rw [hs3_cf]; exact decide_eq_false (by omega)
    have hs4_rip : s4.rip = e.base + 15#64 := by
      rw [hs4_rip0, hcf_f, ite_eq_right (by decide), hs3_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (13#64 + 2#64 : Val) = 15#64)
    have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (a.slot * slotDurationMs m a) := by
      rw [hs4_regs, hs3_rax0, hs2_rax, hdur_read, mulPair_fst_toNat _ _ (by rw [hslot_toNat, hdur_toNat]; exact hmul_lt),
        hslot_toNat, hdur_toNat]
    have hf15 : e.fetch s4 = some i15 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 15 i15 hs4_load hs4_rip (by rfl) (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i15 s4 := ⟨_, rfl⟩
    have hst5 := step_add_mem .rax 0x10#64 4 s4 hs4_live; rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_cf0, hs5_rax0, hs5_regs⟩ := hst5
    have hs5_rip : s5.rip = e.base + 19#64 := by
      rw [hs5_rip0, hs4_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (15#64 + 4#64 : Val) = 19#64)
    have hmem_s4 : ∀ p, s4.mem.read p = m p := fun p => by rw [hs4_mem_eq]; exact hadm.memory p
    have hgen_read : s4.mem.readSize .q (s4.regs.get .rdi + 0x10#64) = BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs4_rdi, hadd_gen]; exact readSize_q_eq_ofNat_u64At s4.mem m _ hmem_s4 hgen_fit
    have hprod_toNat : (BitVec.ofNat 64 (a.slot * slotDurationMs m a)).toNat = a.slot * slotDurationMs m a := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt]
    have hgen_toNat : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
    have hs5_cf : s5.flags.cf = decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs5_cf0, hs4_rax, hgen_read, hprod_toNat, hgen_toNat]
    have hs5_rax : s5.regs.get .rax =
        BitVec.ofNat 64 (a.slot * slotDurationMs m a) + BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs5_rax0, hs4_rax, hgen_read]
    have hs5_mem_eq : s5.mem = e.cpu.mem := by rw [hs5_mem, hs4_mem_eq]
    have hs5_load : bytesLoaded bytes0 e.base s5.mem := hs5_mem_eq ▸ hload
    have hs5_rdi : s5.regs.get .rdi = addr a.store := by rw [hs5_regs .rdi (by decide), hs4_rdi]
    have hs5_r8 : s5.regs.get .r8 = addr a.current_time_ms := by rw [hs5_regs .r8 (by decide), hs4_r8]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide), hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5_regs g hg', hs4_cs g hg]
    have hs5_df_false : s5.flags.df = false := by rw [hs5_df, hs4_df_false]
    -- Step 5: i19
    have hf19 : e.fetch s5 = some i19 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 19 i19 hs5_load hs5_rip (by rfl) (by rw [bytes0_size]; decide)
    have hcan28 : canonical (s5.rip + 2#64 + 7#64) = true := by
      have h28 : s5.rip + 2#64 + 7#64 = e.base + 28#64 := by
        rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide : (19#64 + (2#64 + 7#64) : Val) = 28#64)
      rw [h28]; exact bytesLoaded_canonical_at hload 28 (by rw [bytes0_size]; decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i19 s5 := ⟨_, rfl⟩
    have hst6 := step_jcc_ae 7#64 s5 hs5_live (fun _ => hcan28); rw [← hs6_eq] at hst6
    obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_regs⟩ := hst6
    have hs6_mem_eq : s6.mem = e.cpu.mem := by rw [hs6_mem, hs5_mem_eq]
    have hs6_load : bytesLoaded bytes0 e.base s6.mem := hs6_mem_eq ▸ hload
    have hs6_rdi : s6.regs.get .rdi = addr a.store := by rw [hs6_regs, hs5_rdi]
    have hs6_r8 : s6.regs.get .r8 = addr a.current_time_ms := by rw [hs6_regs, hs5_r8]
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs, hs5_rsp]
    have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs6_regs, hs5_cs g hg]
    have hs6_df_false : s6.flags.df = false := by rw [hs6_df, hs5_df_false]
    have hmid_run : Run e.fetch s4 [(e.base + 15#64, i15), (e.base + 19#64, i19)] s6 :=
      run_cons hs4_live hf15 hs4_rip hs5_eq (run_cons hs5_live hf19 hs5_rip hs6_eq (.nil s6))
    by_cases hov2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a
    · have hcf_t : s5.flags.cf = true := by rw [hs5_cf]; exact decide_eq_true hov2
      have hs6_rip : s6.rip = e.base + 21#64 := by
        rw [hs6_rip0, hcf_t, show (!true) = false from rfl, ite_eq_right (by decide), hs5_rip, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide : (19#64 + 2#64 : Val) = 21#64)
      have hf21 : e.fetch s6 = some i21 := by
        rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 21 i21 hs6_load hs6_rip (by rfl) (by rw [bytes0_size]; decide)
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i21 s6 := ⟨_, rfl⟩
      have hst7 := step_mov_imm .rax 0xffffffffffffffff#64 7 s6 hs6_live; rw [← hs7_eq] at hst7
      obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df, hs7_rax, hs7_regs⟩ := hst7
      have hs7_rip : s7.rip = e.base + 28#64 := by
        rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (21#64 + 7#64 : Val) = 28#64)
      have hstart : startSat m a = 2 ^ 64 - 1 := by unfold startSat; omega
      have hrax_eq : s7.regs.get .rax = BitVec.ofNat 64 (startSat m a) := by
        rw [hs7_rax, hstart]
      have htr : slotTimeTrace e m a =
          [(e.base, i0), (e.base + 3#64, i3), (e.base + 6#64, i6), (e.base + 13#64, i13)] ++
          ([(e.base + 15#64, i15), (e.base + 19#64, i19)] ++ [(e.base + 21#64, i21)]) := by
        unfold slotTimeTrace; simp [hov1, hov2]
      have htail_run : Run e.fetch s6 [(e.base + 21#64, i21)] s7 :=
        run_cons hs6_live hf21 hs6_rip hs7_eq (.nil s7)
      refine ⟨s7, ?_, hs7_live, by rw [hs7_mem, hs6_mem_eq], hs7_rip, by rw [hs7_df, hs6_df_false],
        hrax_eq, by rw [hs7_regs .rdi (by decide), hs6_rdi], by rw [hs7_regs .r8 (by decide), hs6_r8],
        by rw [hs7_regs .rsp (by decide), hs6_rsp], fun g hg => by
          have hg' : g ≠ .rax := by
            simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs7_regs g hg', hs6_cs g hg]⟩
      rw [htr]; exact hpre_run.append (hmid_run.append htail_run)
    · have hadd1_lt : genesisTimeMs m a + a.slot * slotDurationMs m a < 2 ^ 64 := by omega
      have hcf_f : s5.flags.cf = false := by rw [hs5_cf]; exact decide_eq_false (by omega)
      have hs6_rip : s6.rip = e.base + 28#64 := by
        rw [hs6_rip0, hcf_f, show (!false) = true from rfl, ite_eq_left rfl, hs5_rip, BitVec.add_assoc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide : (19#64 + (2#64 + 7#64) : Val) = 28#64)
      have hstart : startSat m a = genesisTimeMs m a + a.slot * slotDurationMs m a := by
        unfold startSat; omega
      have hrax_eq : s6.regs.get .rax = BitVec.ofNat 64 (startSat m a) := by
        rw [hs6_regs, hs5_rax, hstart]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hprod_toNat, hgen_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hadd1_lt]
        omega
      have htr : slotTimeTrace e m a =
          [(e.base, i0), (e.base + 3#64, i3), (e.base + 6#64, i6), (e.base + 13#64, i13)] ++
          [(e.base + 15#64, i15), (e.base + 19#64, i19)] := by
        unfold slotTimeTrace; simp [hov1, hov2]
      refine ⟨s6, ?_, hs6_live, hs6_mem_eq, hs6_rip, hs6_df_false, hrax_eq, hs6_rdi, hs6_r8,
        hs6_rsp, hs6_cs⟩
      rw [htr]; exact hpre_run.append hmid_run

private theorem disp_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s1c : Cpu)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hlive : s1c.ms = none) (hmem : s1c.mem = e.cpu.mem) (hrip : s1c.rip = e.base + 28#64)
    (hdf : s1c.flags.df = false) (hrax : s1c.regs.get .rax = BitVec.ofNat 64 (startSat m a))
    (hrdi : s1c.regs.get .rdi = addr a.store) (hr8 : s1c.regs.get .r8 = addr a.current_time_ms)
    (hrsp : s1c.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g ∈ sysvCalleeSaved, s1c.regs.get g = e.cpu.regs.get g) :
    ∃ s32, Run e.fetch s1c (dispTrace e m a) s32 ∧
      s32.ms = none ∧ s32.mem = e.cpu.mem ∧ s32.rip = e.base + 50#64 ∧
      s32.flags.df = false ∧
      s32.regs.get .rdx = BitVec.ofNat 64 (latestSat m a) ∧
      s32.regs.get .r8 = addr a.current_time_ms ∧
      s32.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s32.regs.get g = e.cpu.regs.get g) := by
  obtain ⟨_, hstore_fit, _, _⟩ := hent
  obtain ⟨_, hfetch, hload_fn, _, _⟩ := hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hdisp_fit := fits_disp hstore_fit
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) :=
    addr_add_nat a.store 640 (by
      unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit
      omega)
  -- Step 0: i28
  have hf28 : e.fetch s1c = some i28 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 28 i28 (hmem ▸ hload) hrip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i28 s1c := ⟨_, rfl⟩
  have hst1 := step_mov_reg .rcx .rax 3 s1c hlive; rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rcx0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 31#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (28#64 + 3#64 : Val) = 31#64)
  have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 (startSat m a) := by rw [hs1_rcx0, hrax]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_r8 : s1.regs.get .r8 = addr a.current_time_ms := by rw [hs1_regs .r8 (by decide), hr8]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide), hrsp]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rcx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1_regs g hg', hcs g hg]
  have hs1_mem_eq : s1.mem = e.cpu.mem := by rw [hs1_mem, hmem]
  -- Step 1: i31
  have hf31 : e.fetch s1 = some i31 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 31 i31 (hs1_mem_eq ▸ hload) hs1_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i31 s1 := ⟨_, rfl⟩
  have hst2 := step_mov_reg .rdx .rcx 3 s1 hs1_live; rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rdx0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 34#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (31#64 + 3#64 : Val) = 34#64)
  have hs2_rdx : s2.regs.get .rdx = BitVec.ofNat 64 (startSat m a) := by rw [hs2_rdx0, hs1_rcx]
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_r8 : s2.regs.get .r8 = addr a.current_time_ms := by rw [hs2_regs .r8 (by decide), hs1_r8]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g hg', hs1_cs g hg]
  have hs2_mem_eq : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem_eq]
  -- Step 2: i34
  have hf34 : e.fetch s2 = some i34 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 34 i34 (hs2_mem_eq ▸ hload) hs2_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i34 s2 := ⟨_, rfl⟩
  have hst3 := step_add_mem .rdx 0x280#64 7 s2 hs2_live; rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_cf0, hs3_rdx0, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 41#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (34#64 + 7#64 : Val) = 41#64)
  have hmem_s2 : ∀ p, s2.mem.read p = m p := fun p => by rw [hs2_mem_eq]; exact hadm.memory p
  have hdisp_read : s2.mem.readSize .q (s2.regs.get .rdi + 0x280#64) = BitVec.ofNat 64 (disparity m a) := by
    rw [hs2_rdi, hadd_disp]; exact readSize_q_eq_ofNat_u64At s2.mem m _ hmem_s2 hdisp_fit
  have hstart_toNat : (BitVec.ofNat 64 (startSat m a)).toNat = startSat m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (startSat_lt m a)]
  have hdisp_toNat : (BitVec.ofNat 64 (disparity m a)).toNat = disparity m a := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (disparity_lt m a)]
  have hs3_cf : s3.flags.cf = decide (2 ^ 64 ≤ startSat m a + disparity m a) := by
    rw [hs3_cf0, hs2_rdx, hdisp_read, hstart_toNat, hdisp_toNat]
  have hs3_rdx : s3.regs.get .rdx = BitVec.ofNat 64 (startSat m a) + BitVec.ofNat 64 (disparity m a) := by
    rw [hs3_rdx0, hs2_rdx, hdisp_read]
  have hs3_r8 : s3.regs.get .r8 = addr a.current_time_ms := by rw [hs3_regs .r8 (by decide), hs2_r8]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs .rsp (by decide), hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs3_regs g hg', hs2_cs g hg]
  have hs3_mem_eq : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem_eq]
  have hs3_df_false : s3.flags.df = false := by rw [hs3_df, hs2_df, hs1_df, hdf]
  -- Step 3: i41
  have hf41 : e.fetch s3 = some i41 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 41 i41 (hs3_mem_eq ▸ hload) hs3_rip (by rfl) (by rw [bytes0_size]; decide)
  have hcan50 : canonical (s3.rip + 2#64 + 7#64) = true := by
    have h50 : s3.rip + 2#64 + 7#64 = e.base + 50#64 := by
      rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (41#64 + (2#64 + 7#64) : Val) = 50#64)
    rw [h50]; exact bytesLoaded_canonical_at hload 50 (by rw [bytes0_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i41 s3 := ⟨_, rfl⟩
  have hst4 := step_jcc_ae 7#64 s3 hs3_live (fun _ => hcan50); rw [← hs4_eq] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_regs⟩ := hst4
  have hs4_mem_eq : s4.mem = e.cpu.mem := by rw [hs4_mem, hs3_mem_eq]
  have hs4_r8 : s4.regs.get .r8 = addr a.current_time_ms := by rw [hs4_regs, hs3_r8]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
  have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs4_regs, hs3_cs g hg]
  have hs4_df_false : s4.flags.df = false := by rw [hs4_df, hs3_df_false]
  have hpre_run : Run e.fetch s1c
      [(e.base + 28#64, i28), (e.base + 31#64, i31), (e.base + 34#64, i34), (e.base + 41#64, i41)] s4 :=
    run_cons hlive hf28 hrip hs1_eq
      (run_cons hs1_live hf31 hs1_rip hs2_eq
        (run_cons hs2_live hf34 hs2_rip hs3_eq
          (run_cons hs3_live hf41 hs3_rip hs4_eq (.nil s4))))
  by_cases hov3 : 2 ^ 64 ≤ startSat m a + disparity m a
  · have hcf_t : s3.flags.cf = true := by rw [hs3_cf]; exact decide_eq_true hov3
    have hs4_rip : s4.rip = e.base + 43#64 := by
      rw [hs4_rip0, hcf_t, show (!true) = false from rfl, ite_eq_right (by decide), hs3_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (41#64 + 2#64 : Val) = 43#64)
    have hf43 : e.fetch s4 = some i43 := by
      rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 43 i43 (hs4_mem_eq ▸ hload) hs4_rip (by rfl) (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i43 s4 := ⟨_, rfl⟩
    have hst5 := step_mov_imm .rdx 0xffffffffffffffff#64 7 s4 hs4_live; rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_rdx, hs5_regs⟩ := hst5
    have hs5_rip : s5.rip = e.base + 50#64 := by
      rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (43#64 + 7#64 : Val) = 50#64)
    have hlat : latestSat m a = 2 ^ 64 - 1 := by unfold latestSat; omega
    have hrdx_eq : s5.regs.get .rdx = BitVec.ofNat 64 (latestSat m a) := by
      rw [hs5_rdx, hlat]
    have htr : dispTrace e m a =
        [(e.base + 28#64, i28), (e.base + 31#64, i31), (e.base + 34#64, i34), (e.base + 41#64, i41)] ++
        [(e.base + 43#64, i43)] := by
      unfold dispTrace; simp [hov3]
    have htail_run : Run e.fetch s4 [(e.base + 43#64, i43)] s5 :=
      run_cons hs4_live hf43 hs4_rip hs5_eq (.nil s5)
    refine ⟨s5, ?_, hs5_live, by rw [hs5_mem, hs4_mem_eq], hs5_rip, by rw [hs5_df, hs4_df_false],
      hrdx_eq, by rw [hs5_regs .r8 (by decide), hs4_r8],
      by rw [hs5_regs .rsp (by decide), hs4_rsp], fun g hg => by
        have hg' : g ≠ .rdx := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs5_regs g hg', hs4_cs g hg]⟩
    rw [htr]; exact hpre_run.append htail_run
  · have hlat_lt : startSat m a + disparity m a < 2 ^ 64 := by omega
    have hcf_f : s3.flags.cf = false := by rw [hs3_cf]; exact decide_eq_false (by omega)
    have hs4_rip : s4.rip = e.base + 50#64 := by
      rw [hs4_rip0, hcf_f, show (!false) = true from rfl, ite_eq_left rfl, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (41#64 + (2#64 + 7#64) : Val) = 50#64)
    have hlat : latestSat m a = startSat m a + disparity m a := by unfold latestSat; omega
    have hrdx_eq : s4.regs.get .rdx = BitVec.ofNat 64 (latestSat m a) := by
      rw [hs4_regs, hs3_rdx, hlat, ← BitVec.ofNat_add]
    have htr : dispTrace e m a =
        [(e.base + 28#64, i28), (e.base + 31#64, i31), (e.base + 34#64, i34), (e.base + 41#64, i41)] := by
      unfold dispTrace; simp [hov3]
    refine ⟨s4, ?_, hs4_live, hs4_mem_eq, hs4_rip, hs4_df_false, hrdx_eq, hs4_r8, hs4_rsp, hs4_cs⟩
    rw [htr]; exact hpre_run

private theorem tail_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s32 : Cpu)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hlive : s32.ms = none) (hmem : s32.mem = e.cpu.mem) (hrip : s32.rip = e.base + 50#64)
    (hdf : s32.flags.df = false) (hrdx : s32.regs.get .rdx = BitVec.ofNat 64 (latestSat m a))
    (hr8 : s32.regs.get .r8 = addr a.current_time_ms)
    (hrsp : s32.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g ∈ sysvCalleeSaved, s32.regs.get g = e.cpu.regs.get g) :
    ∃ f, Run e.fetch s32 (tailTrace e) f ∧
      (f.regs.get .rax).toNat = expectedFlag m a ∧
      f.mem = e.cpu.mem ∧
      Returned e f := by
  obtain ⟨_, _, hslot_lt, hcur_lt⟩ := hent
  obtain ⟨_, hfetch, hload_fn, _, _⟩ := hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  -- Step 0: i50
  have hf50 : e.fetch s32 = some i50 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 50 i50 (hmem ▸ hload) hrip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i50 s32 := ⟨_, rfl⟩
  have hst1 := step_i50 s32 hlive; rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 52#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (50#64 + 2#64 : Val) = 52#64)
  have hs1_rdx : s1.regs.get .rdx = BitVec.ofNat 64 (latestSat m a) := by rw [hs1_regs .rdx (by decide), hrdx]
  have hs1_r8 : s1.regs.get .r8 = addr a.current_time_ms := by rw [hs1_regs .r8 (by decide), hr8]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide), hrsp]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1_regs g hg', hcs g hg]
  have hs1_mem_eq : s1.mem = e.cpu.mem := by rw [hs1_mem, hmem]
  -- Step 1: i52
  have hf52 : e.fetch s1 = some i52 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 52 i52 (hs1_mem_eq ▸ hload) hs1_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i52 s1 := ⟨_, rfl⟩
  have hst2 := step_i52 s1 hs1_live; rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_flags, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 55#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (52#64 + 3#64 : Val) = 55#64)
  have hs2_rax : s2.regs.get .rax = 0#64 := by rw [hs2_regs, hs1_rax]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs, hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs2_regs, hs1_cs g hg]
  have hs2_mem_eq : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem_eq]
  have hs2_df : s2.flags.df = false := by
    rw [hs2_flags]; simp [Flags.sub, Flags.fromResult, hs1_df, hdf]
  have hs2_cca : Cc.eval .a s2.flags = isPastNat m a := by
    rw [hs2_flags, hs1_r8, hs1_rdx, cc_a_sub_q]
    have hlat_toNat : (BitVec.ofNat 64 (latestSat m a)).toNat = latestSat m a := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (latestSat_lt m a)]
    have hcur_toNat : (addr a.current_time_ms).toNat = a.current_time_ms := by
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt]
    rw [hlat_toNat, hcur_toNat, latestSat_lt_iff_isPastNat m a hcur_lt]
  -- Step 2: i55
  have hf55 : e.fetch s2 = some i55 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 55 i55 (hs2_mem_eq ▸ hload) hs2_rip (by rfl) (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i55 s2 := ⟨_, rfl⟩
  have hst3 := step_i55 s2 hs2_live hs2_rax; rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_rax0, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 58#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide : (55#64 + 3#64 : Val) = 58#64)
  have hs3_mem_eq : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem_eq]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs .rsp (by decide), hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs3_regs g hg', hs2_cs g hg]
  -- Step 3: i58
  have hf58 : e.fetch s3 = some i58 := by
    rw [hfetch]; exact fetchAt_of_loaded _ _ _ _ 58 i58 (hs3_mem_eq ▸ hload) hs3_rip (by rfl) (by rw [bytes0_size]; decide)
  have hs3_can : canonical (s3.mem.readSize .q (s3.regs.get .rsp)) = true := by
    rw [hs3_mem_eq, hs3_rsp]; exact hadm.returnCanonical
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i58 s3 := ⟨_, rfl⟩
  have hst4 := step_ret s3 hs3_live hs3_can; rw [← hf_eq] at hst4
  obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp, hf_regs⟩ := hst4
  refine ⟨f, ?_, ?_, by rw [hf_mem, hs3_mem_eq], ?_⟩
  · exact run_cons hlive hf50 hrip hs1_eq
      (run_cons hs1_live hf52 hs1_rip hs2_eq
        (run_cons hs2_live hf55 hs2_rip hs3_eq
          (run_cons hs3_live hf58 hs3_rip hf_eq (.nil f))))
  · rw [hf_regs .rax (by decide), hs3_rax0, hs2_cca, expectedFlag_eq m a hslot_lt hcur_lt]
    cases isPastNat m a <;> decide
  · refine ⟨by rw [hf_rip, hs3_mem_eq, hs3_rsp], by rw [hf_rsp, hs3_rsp], ?_, by rw [hf_df, hs3_df, hs2_df]⟩
    intro g hg
    have hg' : g ≠ .rsp := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hf_regs g hg', hs3_cs g hg]

private theorem fullTrace_closes (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    closes 0 (fullTrace e m a) = true := by
  unfold fullTrace slotTimeTrace dispTrace tailTrace
  by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;>
    by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a <;>
    by_cases h3 : 2 ^ 64 ≤ startSat m a + disparity m a <;>
    simp [h1, h2, h3, closes, isReturn, isCall]

private theorem fullTrace_length_le (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (fullTrace e m a).length ≤ 16 := by
  unfold fullTrace slotTimeTrace dispTrace tailTrace
  by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a <;>
    by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a <;>
    by_cases h3 : 2 ^ 64 ≤ startSat m a + disparity m a <;>
    simp [h1, h2, h3]

private theorem rsp_diff_eight (r : Val) : (r + 8 - r).toNat = 8 := by bv_omega

private theorem ite_true_branch {α : Type _} (c : Prop) [Decidable c] (a b : α) (hc : c) :
    (if c then a else b) = a := by simp [hc]

private theorem ite_false_branch {α : Type _} (c : Prop) [Decidable c] (a b : α) (hc : ¬c) :
    (if c then a else b) = b := by simp [hc]

private theorem obs_properties (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    let tr := fullTrace e m a
    let obs := observe e.cpu (tr.map Prod.snd)
    (∀ p ∈ dataBytes e false obs, spec.readable m a p) ∧
    dataBytes e false obs =
      ((DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩ ++
        (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
         else DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩) ++
        DataAccess.addresses ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
    dataBytes e true obs = [] ∧
    calls e obs = [] ∧
    stackUse e obs ≤ spec.stackBound .x86_64 m a := by
  have hstore_fit : Fits a.store STORE_FIXED := hent.2.1
  obtain ⟨s1c, hrun1, hs1c_live, hs1c_mem, hs1c_rip, hs1c_df, hs1c_rax, hs1c_rdi, hs1c_r8, hs1c_rsp, hs1c_cs⟩ :=
    slotTime_exec e m a hent hfix hadm
  obtain ⟨s32, hrun2, hs32_live, hs32_mem, hs32_rip, hs32_df, hs32_rdx, hs32_r8, hs32_rsp, hs32_cs⟩ :=
    disp_exec e m a s1c hent hfix hadm hs1c_live hs1c_mem hs1c_rip hs1c_df hs1c_rax hs1c_rdi hs1c_r8 hs1c_rsp hs1c_cs
  obtain ⟨_, _, _, _, _⟩ :=
    tail_exec e m a s32 hent hfix hadm hs32_live hs32_mem hs32_rip hs32_df hs32_rdx hs32_r8 hs32_rsp hs32_cs
  have hdur_fit := fits_dur hstore_fit
  have hgen_fit := fits_gen hstore_fit
  have hdisp_fit := fits_disp hstore_fit
  have hrdi : e.cpu.regs.get .rdi = addr a.store := by
    simpa [argsList, IsPastSlot.argsList, sysvArgRegs] using
      hadm.argValues 0 (by simp [argsList, IsPastSlot.argsList])
  have hadd_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS) :=
    addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
  have hadd_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS) :=
    addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) :=
    addr_add_nat a.store 640 (by
      unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY at hdisp_fit
      omega)
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := hfix.2.2.1 ▸ hadm.loaded
  have hcpu_rip : e.cpu.rip = e.base := by rw [hadm.pc, hfix.2.2.2.1]; exact BitVec.add_zero e.base
  have hbound_eq : e.bound = 8 := by rw [hbound]; rfl
  have hobs12 : observe e.cpu ((slotTimeTrace e m a ++ dispTrace e m a ++ tailTrace e).map Prod.snd) =
      observe e.cpu ((slotTimeTrace e m a).map Prod.snd) ++
      observe s1c ((dispTrace e m a).map Prod.snd) ++
      observe s32 ((tailTrace e).map Prod.snd) := by
    simp only [List.map_append]
    rw [observe_append, List.foldl_append, run_foldl_eq hrun1, run_foldl_eq hrun2, observe_append, run_foldl_eq hrun1]
  have htail_props :
      dataBytes e false (observe s32 ((tailTrace e).map Prod.snd)) = [] ∧
      dataBytes e true (observe s32 ((tailTrace e).map Prod.snd)) = [] ∧
      calls e (observe s32 ((tailTrace e).map Prod.snd)) = [] ∧
      (∀ x ∈ observe s32 ((tailTrace e).map Prod.snd),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8) := by
    obtain ⟨t1, ht1_eq⟩ : ∃ t1, t1 = X86.step i50 s32 := ⟨_, rfl⟩
    have ht1 := step_i50 s32 hs32_live; rw [← ht1_eq] at ht1
    obtain ⟨t2, ht2_eq⟩ : ∃ t2, t2 = X86.step i52 t1 := ⟨_, rfl⟩
    have ht2 := step_i52 t1 ht1.1; rw [← ht2_eq] at ht2
    obtain ⟨t3, ht3_eq⟩ : ∃ t3, t3 = X86.step i55 t2 := ⟨_, rfl⟩
    have ht3 := step_i55 t2 ht2.1 (by rw [ht2.2.2.2.2, ht1.2.2.2.2.1]); rw [← ht3_eq] at ht3
    have htail_ret_filt := ret_accesses_filtered e t3 i58 rfl
      (by rw [hbound_eq]; decide)
      (by rw [hbound_eq]; have := hadm.stackFits.2; omega)
      (by rw [ht3.2.2.2.2.2 .rsp (by decide), ht2.2.2.2.2, ht1.2.2.2.2.2 .rsp (by decide), hs32_rsp])
    have hobs_tail : observe s32 ((tailTrace e).map Prod.snd) =
        [(s32, i50), (t1, i52), (t2, i55), (t3, i58)] := by
      simp only [tailTrace, List.map_cons, List.map_nil]
      rw [observe_cons ht1_eq, observe_cons ht2_eq, observe_cons ht3_eq, observe_cons rfl, observe_nil]
    rw [hobs_tail]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i50 _),
          dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i52 _),
          dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i55 _)]
      exact htail_ret_filt.1
    · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i50 _),
          dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i52 _),
          dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i55 _)]
      exact htail_ret_filt.2
    · exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> rfl)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hs32_rsp]; exact rsp_diff_eight _
      · rw [ht1.2.2.2.2.2 .rsp (by decide), hs32_rsp]; exact rsp_diff_eight _
      · rw [ht2.2.2.2.2, ht1.2.2.2.2.2 .rsp (by decide), hs32_rsp]; exact rsp_diff_eight _
      · rw [ht3.2.2.2.2.2 .rsp (by decide), ht2.2.2.2.2, ht1.2.2.2.2.2 .rsp (by decide), hs32_rsp]; exact rsp_diff_eight _
  have hdisp_props :
      dataBytes e false (observe s1c ((dispTrace e m a).map Prod.snd)) =
        ((DataAccess.addresses ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      dataBytes e true (observe s1c ((dispTrace e m a).map Prod.snd)) = [] ∧
      calls e (observe s1c ((dispTrace e m a).map Prod.snd)) = [] ∧
      (∀ x ∈ observe s1c ((dispTrace e m a).map Prod.snd),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8) := by
    obtain ⟨d1, hd1_eq⟩ : ∃ d1, d1 = X86.step i28 s1c := ⟨_, rfl⟩
    have hd1 := step_mov_reg .rcx .rax 3 s1c hs1c_live; rw [← hd1_eq] at hd1
    have hd1_rsp : d1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hd1.2.2.2.2.2 .rsp (by decide), hs1c_rsp]
    obtain ⟨d2, hd2_eq⟩ : ∃ d2, d2 = X86.step i31 d1 := ⟨_, rfl⟩
    have hd2 := step_mov_reg .rdx .rcx 3 d1 hd1.1; rw [← hd2_eq] at hd2
    have hd2_rdi : d2.regs.get .rdi = addr a.store := by
      rw [hd2.2.2.2.2.2 .rdi (by decide), hd1.2.2.2.2.2 .rdi (by decide), hs1c_rdi]
    have hd2_rsp : d2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hd2.2.2.2.2.2 .rsp (by decide), hd1_rsp]
    obtain ⟨d3, hd3_eq⟩ : ∃ d3, d3 = X86.step i34 d2 := ⟨_, rfl⟩
    have hd3 := step_add_mem .rdx 0x280#64 7 d2 hd2.1; rw [← hd3_eq] at hd3
    have hd3_rsp : d3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hd3.2.2.2.2.2.2 .rsp (by decide), hd2_rsp]
    have hd3_rip : d3.rip = e.base + 41#64 := by
      rw [hd3.2.2.1, hd2.2.2.1, hd1.2.2.1, hs1c_rip, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (28#64 + (3#64 + (3#64 + 7#64)) : Val) = 41#64)
    have hcan50 : canonical (d3.rip + 2#64 + 7#64) = true := by
      have h50 : d3.rip + 2#64 + 7#64 = e.base + 50#64 := by
        rw [hd3_rip, BitVec.add_assoc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide : (41#64 + (2#64 + 7#64) : Val) = 50#64)
      rw [h50]; exact bytesLoaded_canonical_at hload 50 (by rw [bytes0_size]; decide)
    obtain ⟨d4, hd4_eq⟩ : ∃ d4, d4 = X86.step i41 d3 := ⟨_, rfl⟩
    have hd4 := step_jcc_ae 7#64 d3 hd3.1 (fun _ => hcan50); rw [← hd4_eq] at hd4
    have hd4_rsp : d4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hd4.2.2.2.2, hd3_rsp]
    by_cases h3 : 2 ^ 64 ≤ startSat m a + disparity m a
    · have hobs_d : observe s1c ((dispTrace e m a).map Prod.snd) =
          [(s1c, i28), (d1, i31), (d2, i34), (d3, i41), (d4, i43)] := by
        rw [dispTrace_snd_pos h3, observe_cons hd1_eq, observe_cons hd2_eq,
          observe_cons hd3_eq, observe_cons hd4_eq, observe_cons rfl, observe_nil]
      rw [hobs_d]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i28 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i31 _),
            dataBytes_cons_read_false _ _ _ _ (accessOf_i34 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i41 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i43 _),
            dataBytes_nil, List.append_nil, hd2_rdi, hadd_disp]
      · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i28 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i31 _),
            dataBytes_cons_read_true _ _ _ _ (accessOf_i34 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i41 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i43 _),
            dataBytes_nil]
      · exact calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl)
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · rw [hs1c_rsp]; exact rsp_diff_eight _
        · rw [hd1_rsp]; exact rsp_diff_eight _
        · rw [hd2_rsp]; exact rsp_diff_eight _
        · rw [hd3_rsp]; exact rsp_diff_eight _
        · rw [hd4_rsp]; exact rsp_diff_eight _
    · have hobs_d : observe s1c ((dispTrace e m a).map Prod.snd) =
          [(s1c, i28), (d1, i31), (d2, i34), (d3, i41)] := by
        rw [dispTrace_snd_neg h3, observe_cons hd1_eq, observe_cons hd2_eq,
          observe_cons hd3_eq, observe_cons rfl, observe_nil]
      rw [hobs_d]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i28 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i31 _),
            dataBytes_cons_read_false _ _ _ _ (accessOf_i34 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i41 _),
            dataBytes_nil, List.append_nil, hd2_rdi, hadd_disp]
      · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i28 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i31 _),
            dataBytes_cons_read_true _ _ _ _ (accessOf_i34 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i41 _),
            dataBytes_nil]
      · exact calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> rfl)
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [hs1c_rsp]; exact rsp_diff_eight _
        · rw [hd1_rsp]; exact rsp_diff_eight _
        · rw [hd2_rsp]; exact rsp_diff_eight _
        · rw [hd3_rsp]; exact rsp_diff_eight _
  have hslot_props :
      dataBytes e false (observe e.cpu ((slotTimeTrace e m a).map Prod.snd)) =
        ((DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩ ++
          if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
          else DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩).filter
            fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      dataBytes e true (observe e.cpu ((slotTimeTrace e m a).map Prod.snd)) = [] ∧
      calls e (observe e.cpu ((slotTimeTrace e m a).map Prod.snd)) = [] ∧
      (∀ x ∈ observe e.cpu ((slotTimeTrace e m a).map Prod.snd),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8) := by
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
    have hst1 := step_mov_reg .r8 .rdx 3 e.cpu hadm.live; rw [← hs1_eq] at hst1
    have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hst1.2.2.2.2.2 .rsp (by decide)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i3 s1 := ⟨_, rfl⟩
    have hst2 := step_mov_reg .rax .rsi 3 s1 hst1.1; rw [← hs2_eq] at hst2
    have hs2_rdi : s2.regs.get .rdi = addr a.store := by
      rw [hst2.2.2.2.2.2 .rdi (by decide), hst1.2.2.2.2.2 .rdi (by decide), hrdi]
    have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hst2.2.2.2.2.2 .rsp (by decide), hs1_rsp]
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i6 s2 := ⟨_, rfl⟩
    have hst3 := step_i6 s2 hst2.1; rw [← hs3_eq] at hst3
    have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hst3.2.2.2.2.2.2 .rdi (by decide) (by decide), hs2_rdi]
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hst3.2.2.2.2.2.2 .rsp (by decide) (by decide), hs2_rsp]
    have hs3_rip : s3.rip = e.base + 13#64 := by
      rw [hst3.2.2.1, hst2.2.2.1, hst1.2.2.1, hcpu_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide : (3#64 + (3#64 + 7#64) : Val) = 13#64)
    have hcan21 : canonical (s3.rip + 2#64 + 6#64) = true := by
      have h21 : s3.rip + 2#64 + 6#64 = e.base + 21#64 := by
        rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide : (13#64 + (2#64 + 6#64) : Val) = 21#64)
      rw [h21]; exact bytesLoaded_canonical_at hload 21 (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i13 s3 := ⟨_, rfl⟩
    have hst4 := step_jcc_b 6#64 s3 hst3.1 (fun _ => hcan21); rw [← hs4_eq] at hst4
    have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hst4.2.2.2.2, hs3_rdi]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hst4.2.2.2.2, hs3_rsp]
    by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m a
    · have hobs_s : observe e.cpu ((slotTimeTrace e m a).map Prod.snd) =
          [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i13), (s4, i21)] := by
        rw [slotTimeTrace_snd_ov1 h1, observe_cons hs1_eq, observe_cons hs2_eq,
          observe_cons hs3_eq, observe_cons hs4_eq, observe_cons rfl, observe_nil]
      rw [hobs_s]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i0 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i3 _),
            dataBytes_cons_read_false _ _ _ _ (accessOf_i6 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i13 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i21 _),
            dataBytes_nil, List.append_nil, (ite_true_branch _ _ _ h1), List.append_nil, hs2_rdi, hadd_dur]
      · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i0 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i3 _),
            dataBytes_cons_read_true _ _ _ _ (accessOf_i6 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i13 _),
            dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i21 _),
            dataBytes_nil]
      · exact calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl)
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact rsp_diff_eight _
        · rw [hs1_rsp]; exact rsp_diff_eight _
        · rw [hs2_rsp]; exact rsp_diff_eight _
        · rw [hs3_rsp]; exact rsp_diff_eight _
        · rw [hs4_rsp]; exact rsp_diff_eight _
    · obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i15 s4 := ⟨_, rfl⟩
      have hst5 := step_add_mem .rax 0x10#64 4 s4 hst4.1; rw [← hs5_eq] at hst5
      have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hst5.2.2.2.2.2.2 .rsp (by decide), hs4_rsp]
      have hs4_rip_nf : s4.rip = e.base + 15#64 := by
        have hcf_f : s3.flags.cf = false := by
          have hmem_s2 : ∀ p, s2.mem.read p = m p := by
            intro p; rw [hst2.2.1, hst1.2.1]; exact hadm.memory p
          have hdur_read : s2.mem.readSize .q (s2.regs.get .rdi + 0x1a0#64) = BitVec.ofNat 64 (slotDurationMs m a) := by
            rw [hs2_rdi, hadd_dur]; exact readSize_q_eq_ofNat_u64At _ m _ hmem_s2 (fits_dur hstore_fit)
          have hs2_rax : s2.regs.get .rax = addr a.slot := by
            rw [hst2.2.2.2.2.1, hst1.2.2.2.2.2 .rsi (by decide)]
            simpa [argsList, IsPastSlot.argsList, sysvArgRegs] using
              hadm.argValues 1 (by simp [argsList, IsPastSlot.argsList])
          have hslot_toNat : (addr a.slot).toNat = a.slot := by
            simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hent.2.2.1]
          have hdur_toNat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
          rw [hst3.2.2.2.2.1, hs2_rax, hdur_read, mulOverflow_iff, hslot_toNat, hdur_toNat]
          exact decide_eq_false h1
        rw [hst4.2.2.1, hcf_f, ite_eq_right (by decide), hs3_rip, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide : (13#64 + 2#64 : Val) = 15#64)
      have hcan28 : canonical (s5.rip + 2#64 + 7#64) = true := by
        have h28 : s5.rip + 2#64 + 7#64 = e.base + 28#64 := by
          rw [hst5.2.2.1, hs4_rip_nf, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide : (15#64 + (4#64 + (2#64 + 7#64)) : Val) = 28#64)
        rw [h28]; exact bytesLoaded_canonical_at hload 28 (by rw [bytes0_size]; decide)
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i19 s5 := ⟨_, rfl⟩
      have hst6 := step_jcc_ae 7#64 s5 hst5.1 (fun _ => hcan28); rw [← hs6_eq] at hst6
      have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hst6.2.2.2.2, hs5_rsp]
      by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a
      · have hobs_s : observe e.cpu ((slotTimeTrace e m a).map Prod.snd) =
            [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i13), (s4, i15), (s5, i19), (s6, i21)] := by
          rw [slotTimeTrace_snd_ov2 h1 h2, observe_cons hs1_eq, observe_cons hs2_eq,
            observe_cons hs3_eq, observe_cons hs4_eq, observe_cons hs5_eq,
            observe_cons hs6_eq, observe_cons rfl, observe_nil]
        rw [hobs_s]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i0 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i3 _),
              dataBytes_cons_read_false _ _ _ _ (accessOf_i6 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i13 _),
              dataBytes_cons_read_false _ _ _ _ (accessOf_i15 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i19 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i21 _),
              dataBytes_nil, List.append_nil, (ite_false_branch _ _ _ h1), List.filter_append, hs2_rdi, hs4_rdi, hadd_dur, hadd_gen]
        · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i0 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i3 _),
              dataBytes_cons_read_true _ _ _ _ (accessOf_i6 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i13 _),
              dataBytes_cons_read_true _ _ _ _ (accessOf_i15 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i19 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i21 _),
              dataBytes_nil]
        · exact calls_eq_nil_of_no_call e _ (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact rsp_diff_eight _
          · rw [hs1_rsp]; exact rsp_diff_eight _
          · rw [hs2_rsp]; exact rsp_diff_eight _
          · rw [hs3_rsp]; exact rsp_diff_eight _
          · rw [hs4_rsp]; exact rsp_diff_eight _
          · rw [hs5_rsp]; exact rsp_diff_eight _
          · rw [hs6_rsp]; exact rsp_diff_eight _
      · have hobs_s : observe e.cpu ((slotTimeTrace e m a).map Prod.snd) =
            [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i13), (s4, i15), (s5, i19)] := by
          rw [slotTimeTrace_snd_noov h1 h2, observe_cons hs1_eq, observe_cons hs2_eq,
            observe_cons hs3_eq, observe_cons hs4_eq, observe_cons hs5_eq,
            observe_cons rfl, observe_nil]
        rw [hobs_s]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i0 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i3 _),
              dataBytes_cons_read_false _ _ _ _ (accessOf_i6 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i13 _),
              dataBytes_cons_read_false _ _ _ _ (accessOf_i15 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i19 _),
              dataBytes_nil, List.append_nil, (ite_false_branch _ _ _ h1), List.filter_append, hs2_rdi, hs4_rdi, hadd_dur, hadd_gen]
        · rw [dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i0 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i3 _),
              dataBytes_cons_read_true _ _ _ _ (accessOf_i6 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i13 _),
              dataBytes_cons_read_true _ _ _ _ (accessOf_i15 _),
              dataBytes_cons_empty _ _ _ _ (accessOf_no_mem_i19 _),
              dataBytes_nil]
        · exact calls_eq_nil_of_no_call e _ (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact rsp_diff_eight _
          · rw [hs1_rsp]; exact rsp_diff_eight _
          · rw [hs2_rsp]; exact rsp_diff_eight _
          · rw [hs3_rsp]; exact rsp_diff_eight _
          · rw [hs4_rsp]; exact rsp_diff_eight _
          · rw [hs5_rsp]; exact rsp_diff_eight _
  dsimp only
  unfold fullTrace
  rw [hobs12]
  have hdb_f : dataBytes e false
      (observe e.cpu ((slotTimeTrace e m a).map Prod.snd) ++
       observe s1c ((dispTrace e m a).map Prod.snd) ++
       observe s32 ((tailTrace e).map Prod.snd)) =
      ((DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩ ++
        (if 2 ^ 64 ≤ a.slot * slotDurationMs m a then []
         else DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩) ++
        DataAccess.addresses ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    rw [dataBytes_append, dataBytes_append, hslot_props.1, hdisp_props.1, htail_props.1,
      List.append_nil, ← List.filter_append]
  have hreadable : ∀ p ∈ dataBytes e false
      (observe e.cpu ((slotTimeTrace e m a).map Prod.snd) ++
       observe s1c ((dispTrace e m a).map Prod.snd) ++
       observe s32 ((tailTrace e).map Prod.snd)), spec.readable m a p := by
    intro p hp
    rw [hdb_f] at hp
    have hp' := (List.mem_filter.mp hp).1
    simp only [List.mem_append, DataAccess.addresses, List.mem_map, List.mem_range] at hp'
    rcases hp' with (⟨j, hj, rfl⟩ | hgen) | ⟨j, hj, rfl⟩
    · have h_w : Within (a.store + STORE_SLOT_DURATION_MS) 8 (addr (a.store + STORE_SLOT_DURATION_MS) + BitVec.ofNat 64 j) :=
        within_of_add hdur_fit hj
      change Within a.store STORE_FIXED (addr (a.store + STORE_SLOT_DURATION_MS) + BitVec.ofNat 64 j)
      simp only [Within, STORE_FIXED, STORE_SLOT_DURATION_MS, STORE_CONFIG,
        CONFIG_SLOT_DURATION_MS, CONFIG_SIZE] at h_w ⊢
      omega
    · split at hgen
      · simp at hgen
      · simp only [List.mem_map, List.mem_range] at hgen
        rcases hgen with ⟨j, hj, rfl⟩
        have h_w : Within (a.store + STORE_GENESIS_TIME_MS) 8 (addr (a.store + STORE_GENESIS_TIME_MS) + BitVec.ofNat 64 j) :=
          within_of_add hgen_fit hj
        change Within a.store STORE_FIXED (addr (a.store + STORE_GENESIS_TIME_MS) + BitVec.ofNat 64 j)
        simp only [Within, STORE_FIXED, STORE_GENESIS_TIME_MS, STORE_CONFIG, CONFIG_SIZE] at h_w ⊢
        omega
    · have h_w : Within (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8
          (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j) :=
        within_of_add hdisp_fit hj
      change Within a.store STORE_FIXED (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) + BitVec.ofNat 64 j)
      simp only [Within, STORE_FIXED, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY,
        STORE_CONFIG, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, CONFIG_SIZE] at h_w ⊢
      omega
  refine ⟨hreadable, hdb_f, ?_, ?_, ?_⟩
  · rw [dataBytes_append, dataBytes_append, hslot_props.2.1, hdisp_props.2.1, htail_props.2.1]; rfl
  · rw [calls_append, calls_append, hslot_props.2.2.1, hdisp_props.2.2.1, htail_props.2.2.1]; rfl
  · change stackUse e _ ≤ 8
    refine stackUse_le_of_all e _ 8 fun x hx => ?_
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact Nat.le_of_eq (hslot_props.2.2.2 x hx)
    · exact Nat.le_of_eq (hdisp_props.2.2.2 x hx)
    · exact Nat.le_of_eq (htail_props.2.2.2 x hx)

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f := by
  obtain ⟨s1c, hrun1, hs1c_live, hs1c_mem, hs1c_rip, hs1c_df, hs1c_rax, hs1c_rdi, hs1c_r8, hs1c_rsp, hs1c_cs⟩ :=
    slotTime_exec e m a hent hfix hadm
  obtain ⟨s32, hrun2, hs32_live, hs32_mem, hs32_rip, hs32_df, hs32_rdx, hs32_r8, hs32_rsp, hs32_cs⟩ :=
    disp_exec e m a s1c hent hfix hadm hs1c_live hs1c_mem hs1c_rip hs1c_df hs1c_rax hs1c_rdi hs1c_r8 hs1c_rsp hs1c_cs
  obtain ⟨f, hrun3, hf_rax, hf_mem, hf_ret⟩ :=
    tail_exec e m a s32 hent hfix hadm hs32_live hs32_mem hs32_rip hs32_df hs32_rdx hs32_r8 hs32_rsp hs32_cs
  have hobs := obs_properties e m a hent hfix hadm hbound
  refine ⟨f, fullTrace e m a, (hrun1.append hrun2).append hrun3, fullTrace_closes e m a, ?_, hf_ret⟩
  refine
    { result := ⟨fun p => by dsimp only [project]; rw [hf_mem, hadm.memory], by dsimp only [project]; exact hf_rax⟩
      writes := fun p hp => by dsimp only [project] at hp; rw [hobs.2.2.1] at hp; cases hp
      reads := fun p hp => Or.inl (hobs.1 p (by dsimp only [project] at hp; exact hp))
      unchanged := fun p _ _ _ => by dsimp only [project]; rw [hf_mem, hadm.memory]
      rollback := fun _ p hp => False.elim hp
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

private theorem u64At_eq_of_readable_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    {off : Nat} (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hstep : ∀ w k, k + w ≤ 8 → readLE m₁ (a.store + off + k) w = readLE m₂ (a.store + off + k) w := by
    intro w
    induction w with
    | zero => intro k _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      have hwithin : spec.readable m₁ a (addr (a.store + off + k)) := by
        change Within a.store STORE_FIXED (addr (a.store + off + k))
        unfold Within
        unfold Fits at hfit
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.store + off + k < 2 ^ 64)]
        omega
      have hb := hagree _ hwithin
      have htail := ih (k + 1) (by omega)
      rw [show a.store + off + (k + 1) = a.store + off + k + 1 by omega] at htail
      rw [hb, htail]
  exact hstep 8 0 (by omega)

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
  obtain ⟨tr1, hrun1, hcl1, hproj1⟩ := hex1
  obtain ⟨tr2, hrun2, hcl2, hproj2⟩ := hex2
  obtain ⟨s1c_1, hr1_1, l1, m1', r1', df1, rax1, rdi1, r8_1, rsp1, cs1⟩ := slotTime_exec e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨s32_1, hr1_2, l1', m1'', r1'', df1', rdx1, r8_1', rsp1', cs1'⟩ :=
    disp_exec e₁ m₁ a s1c_1 hent1 hfix1 hadm1 l1 m1' r1' df1 rax1 rdi1 r8_1 rsp1 cs1
  obtain ⟨f1', hr1_3, _, _, _⟩ :=
    tail_exec e₁ m₁ a s32_1 hent1 hfix1 hadm1 l1' m1'' r1'' df1' rdx1 r8_1' rsp1' cs1'
  obtain ⟨s1c_2, hr2_1, l2, m2', r2', df2, rax2, rdi2, r8_2, rsp2, cs2⟩ := slotTime_exec e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨s32_2, hr2_2, l2', m2'', r2'', df2', rdx2, r8_2', rsp2', cs2'⟩ :=
    disp_exec e₂ m₂ a s1c_2 hent2 hfix2 hadm2 l2 m2' r2' df2 rax2 rdi2 r8_2 rsp2 cs2
  obtain ⟨f2', hr2_3, _, _, _⟩ :=
    tail_exec e₂ m₂ a s32_2 hent2 hfix2 hadm2 l2' m2'' r2'' df2' rdx2 r8_2' rsp2' cs2'
  obtain ⟨rfl, rfl⟩ := closes_unique ((hr1_1.append hr1_2).append hr1_3) (fullTrace_closes e₁ m₁ a) hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique ((hr2_1.append hr2_2).append hr2_3) (fullTrace_closes e₂ m₂ a) hrun2 hcl2
  have hobs1 := obs_properties e₁ m₁ a hent1 hfix1 hadm1 hb1
  have hobs2 := obs_properties e₂ m₂ a hent2 hfix2 hadm2 hb2
  unfold fullTrace at hobs1 hobs2
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p :=
    fun p hp => hnonsec p hp (by simp [spec, IsPastSlot.spec])
  have hdur_eq : slotDurationMs m₁ a = slotDurationMs m₂ a :=
    u64At_eq_of_readable_eq hagree (by unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE; omega) hent1.2.1
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_eq_of_readable_eq hagree (by unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega) hent1.2.1
  have hdisp_eq : disparity m₁ a = disparity m₂ a :=
    u64At_eq_of_readable_eq hagree (by unfold STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_FIXED CONFIG_SIZE; omega) hent1.2.1
  have hstart_eq : startSat m₁ a = startSat m₂ a := by unfold startSat; rw [hgen_eq, hdur_eq]
  have hfilt_eq := nonStackCodeFilter_eq e₁ e₂ hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1
  rw [hproj1, hproj2]
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hobs1.2.1, hobs2.2.1, hdur_eq, hfilt_eq]
  · rw [hobs1.2.2.1, hobs2.2.2.1]
  · rw [hobs1.2.2.2.1, hobs2.2.2.2.1]
  · simp only [List.length_append, slotTimeTrace, dispTrace, tailTrace,
      hdur_eq, hgen_eq, hstart_eq, hdisp_eq]
    by_cases h1 : 2 ^ 64 ≤ a.slot * slotDurationMs m₂ a <;>
      by_cases h2 : 2 ^ 64 ≤ a.slot * slotDurationMs m₂ a + genesisTimeMs m₂ a <;>
      by_cases h3 : 2 ^ 64 ≤ startSat m₂ a + disparity m₂ a <;>
      simp [h1, h2, h3]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 10, 200000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    ((((({} : Regs).set .rsp rsp).set .rdi (addr a.store)).set .rsi (addr a.slot)).set .rdx (addr a.current_time_ms))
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
  have hload : bytesLoaded bytes0 base mem := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  refine ⟨e, mem.read, a, ⟨by decide, by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide, by decide, by decide⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, IsPastSlot.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList, IsPastSlot.argsList] at hi; omega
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
        · change ¬(p - 0x1000#64).toNat < 59; bv_omega
        · rintro ⟨h1, h2⟩; dsimp only [a, STORE_FIXED, STORE_CONFIG, CONFIG_SIZE] at h1 h2; omega
      dataApart := fun _ h => False.elim h
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), hp⟩
      readPerm := fun p hp => Or.inr (Or.inr hp)
      writePerm := fun _ h => False.elim h }

end Lantern.X86_64.lantern_is_past_slot
