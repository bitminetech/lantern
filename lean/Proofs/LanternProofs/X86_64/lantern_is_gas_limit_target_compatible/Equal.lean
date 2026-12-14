import LanternReference.IsGasLimitTargetCompatible
import LanternModels.X86_64.lantern_is_gas_limit_target_compatibleImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_is_gas_limit_target_compatible` on x86-64 (`x86-64-v1`,
System V AMD64 psABI 1.0) across `gloas` (`mainnet`, `minimal`), covering all 7 guarantee
groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_is_gas_limit_target_compatible

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_gas_limit_target_compatible
open Lantern.Reference
open Lantern.Reference.IsGasLimitTargetCompatible
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev Args := Lantern.Reference.IsGasLimitTargetCompatible.Args
abbrev spec := Lantern.Reference.IsGasLimitTargetCompatible.spec
abbrev argsList := Lantern.Reference.IsGasLimitTargetCompatible.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 19

private theorem bytes0_size : bytes0.size = 67 := by decide

private abbrev i0  : Instr := ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
private abbrev i3  : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 10#8), 4⟩
private abbrev i7  : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1#64), 4⟩
private abbrev i11 : Instr := ⟨.bin .adc .q (.reg .rcx) (.imm 0#64), 4⟩
private abbrev i15 : Instr := ⟨.mov .q (.reg .r8) (.reg .rdi), 3⟩
private abbrev i18 : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .rcx), 3⟩
private abbrev i21 : Instr := ⟨.mov .q (.reg .r9) (.reg .rdi), 3⟩
private abbrev i24 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩
private abbrev i27 : Instr := ⟨.jcc .b 32#64, 2⟩
private abbrev i29 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩
private abbrev i32 : Instr := ⟨.jcc .b 10#64, 2⟩
private abbrev i34 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .r9), 3⟩
private abbrev i37 : Instr := ⟨.jcc .a 10#64, 2⟩
private abbrev i39 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .rdx), 3⟩
private abbrev i42 : Instr := ⟨.jmp (.rel 8#64), 2⟩
private abbrev i44 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), 3⟩
private abbrev i47 : Instr := ⟨.jmp (.rel 3#64), 2⟩
private abbrev i49 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩
private abbrev i52 : Instr := ⟨.setcc .e (.reg .rdx), 3⟩
private abbrev i55 : Instr := ⟨.movx .zero .d .b .rdx (.reg .rdx), 3⟩
private abbrev i58 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i60 : Instr := ⟨.ret, 1⟩
private abbrev i61 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private abbrev i66 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 7  => some i7
  | 11 => some i11
  | 15 => some i15
  | 18 => some i18
  | 21 => some i21
  | 24 => some i24
  | 27 => some i27
  | 29 => some i29
  | 32 => some i32
  | 34 => some i34
  | 37 => some i37
  | 39 => some i39
  | 42 => some i42
  | 44 => some i44
  | 47 => some i47
  | 49 => some i49
  | 52 => some i52
  | 55 => some i55
  | 58 => some i58
  | 60 => some i60
  | 61 => some i61
  | 66 => some i66
  | _  => none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible e m a :=
    fixEnv e ∧
    Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m ∧
    e.bound = spec.stackBound .x86_64 m a
  stack := Lantern.Proofs.X86_64.Contract.stack
  exec := Exec
  returned e f :=
    Returned e f ∧
    okFlagMatches (e.cpu.regs.get .rdi) (e.cpu.regs.get .rsi) (e.cpu.regs.get .rdx)
      (f.regs.get .rdx)
  samePublic := SamePublic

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

private theorem step_shr10 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = (s.regs.get .rcx) >>> 10 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcnt : Flags.shiftCount .q (10#8 : BitVec 8) = 10 := by decide
  have heq : X86.step i3 s =
      ((let (cfU, s1) := s.undefBit
        let (ofU, s2) := s1.undefBit
        let (afU, s3) := s2.undefBit
        s3.setFlags (Flags.shiftFlags .shr .q (s.getReg .q .rcx)
          ((Value.trunc .q (s.getReg .q .rcx)) >>> 10) 10 cfU ofU afU s3.flags)).setReg
          .q .rcx ((Value.trunc .q (s.getReg .q .rcx)) >>> 10)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, hcnt]
  rw [heq, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Cpu.setFlags, Cpu.undefBit]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rcx g hg.symm, Cpu.setFlags, Cpu.undefBit]

private theorem step_sub_imm1 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags = Flags.sub .q (s.regs.get .rcx) 1#64 s.flags ∧
    s'.regs.get .rcx = s.regs.get .rcx - 1#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i7 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rcx) (Value.trunc .q 1#64) s.flags)).setReg
        .q .rcx (Flags.subResult .q (s.getReg .q .rcx) (Value.trunc .q 1#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.subResult]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_adc_imm0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = s.regs.get .rcx + (if s.flags.cf then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i11 s =
      ((s.setFlags (Flags.adc .q (s.getReg .q .rcx) (Value.trunc .q 0#64) s.flags.cf s.flags)).setReg
        .q .rcx (Flags.adcResult .q (s.getReg .q .rcx) (Value.trunc .q 0#64) s.flags.cf)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Cpu.setRip_regs, setReg_q_same, Flags.adcResult, trunc_q]
    cases s.flags.cf <;> simp [Flags.carryVal, BitVec.add_zero]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_sub_reg (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .sub .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst - s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .sub .q (.reg dst) (.reg src), len⟩ s =
      ((s.setFlags (Flags.sub .q (s.getReg .q dst) (s.getReg .q src) s.flags)).setReg
        .q dst (Flags.subResult .q (s.getReg .q dst) (s.getReg .q src))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq, getReg_q, getReg_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.subResult]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_add_reg (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags ∧
    s'.regs.get dst = s.regs.get dst + s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q dst) (s.getReg .q src) s.flags)).setReg
        .q dst (Flags.addResult .q (s.getReg .q dst) (s.getReg .q src))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq, getReg_q, getReg_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.addResult]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_cmp_q (r1 r2 : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.reg r1) (.reg r2), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = Flags.sub .q (s.regs.get r1) (s.regs.get r2) s.flags ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg r1) (.reg r2), len⟩ s =
      (s.setFlags (Flags.sub .q (s.getReg .q r1) (s.getReg .q r2) s.flags)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.setFlags]
  rw [heq, getReg_q, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : c.eval s.flags = true → canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags = s.flags ∧ s'.regs = s.regs ∧
    s'.rip = (if c.eval s.flags then s.rip + BitVec.ofNat 64 len + d else s.rip + BitVec.ofNat 64 len) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hc : c.eval s.flags = true
  · have hcan' := hcan hc
    have heq : X86.step ⟨.jcc c d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len + d) := by
      simp [X86.step, hstop, Op.lockIllegal, hc, Cpu.setRipChecked, hcan', Cpu.setRip]
    rw [heq]
    exact ⟨hlive, rfl, rfl, rfl, by simp [hc, Cpu.setRip]⟩
  · have heq : X86.step ⟨.jcc c d, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, hstop, Op.lockIllegal, hc, Cpu.setRip]
    rw [heq]
    exact ⟨hlive, rfl, rfl, rfl, by simp [hc, Cpu.setRip]⟩

private theorem step_jmp (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jmp (.rel d), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags = s.flags ∧ s'.regs = s.regs ∧
    s'.rip = s.rip + BitVec.ofNat 64 len + d := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.jmp (.rel d), len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len + d) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.setRipChecked, hcan, Cpu.setRip]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_sete_dl (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i52 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    (s'.regs.get .rdx &&& 0xff#64) = (if s.flags.zf then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i52 s =
      (s.setReg .b .rdx (if Cc.eval .e s.flags then 1 else 0)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Cpu.setRip_regs, Cpu.setReg, regs_set_same, Value.writeView, Value.trunc, Size.mask, Cc.eval]
    have hmask1 : (1#64 &&& 255#64 : Val) = 1#64 := by decide
    by_cases hzf : s.flags.zf = true <;>
      simp [hzf, BitVec.and_or_distrib_right, BitVec.and_assoc, hmask1]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rdx g hg.symm]

private theorem step_movzbl_dl_edx (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i55 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = (s.regs.get .rdx &&& 0xff#64) ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hzext : Value.zext .b (s.getReg .b .rdx) = s.regs.get .rdx &&& 0xff#64 := by
    unfold Value.zext Cpu.getReg Value.trunc Size.mask
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    change (((s.regs.get .rdx).toNat &&& (2 ^ 8 - 1)) &&& (2 ^ 8 - 1)) = (s.regs.get .rdx).toNat &&& (2 ^ 8 - 1)
    simp only [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have htrunc_d : Value.trunc .d (s.regs.get .rdx &&& 0xff#64) = s.regs.get .rdx &&& 0xff#64 := by
    unfold Value.trunc Size.mask
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    change ((s.regs.get .rdx).toNat &&& (2 ^ 8 - 1)) &&& (2 ^ 32 - 1) = (s.regs.get .rdx).toNat &&& (2 ^ 8 - 1)
    simp only [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have heq : X86.step i55 s =
      (s.setReg .d .rdx (s.regs.get .rdx &&& 0xff#64)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, hzext]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, htrunc_d]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rdx g hg.symm]

private theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i58 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i58 s =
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

private theorem step_mov_eax4 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i61 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htrunc : Value.trunc .d 4#64 = 4#64 := by decide
  have heq : X86.step i61 s = (s.setReg .d .rax 4#64).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, htrunc]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, htrunc]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (i : Instr) (hi : i = i60 ∨ i = i66) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hret_op : i.op = .ret := by rcases hi with rfl | rfl <;> rfl
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hret_op, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ## Arithmetic & Flag Lemmas -/

private theorem adc_step_eq (p : Val) (f : Flags) :
    (p >>> 10) - 1#64 + (if (Flags.sub .q (p >>> 10) 1#64 f).cf then 1#64 else 0#64) =
      BitVec.ofNat 64 (maxStep p.toNat) := by
  have hshr : (p >>> 10).toNat = p.toNat / 1024 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hcf : (Flags.sub .q (p >>> 10) 1#64 f).cf = decide (p.toNat / 1024 = 0) := by
    simp [Flags.sub, Flags.subCF, uval_q, hshr]
  rw [hcf]
  apply BitVec.eq_of_toNat_eq
  unfold maxStep
  by_cases hz : p.toNat / 1024 = 0
  · have hq : p >>> 10 = 0#64 := BitVec.eq_of_toNat_eq (by simp [hshr, hz])
    rw [hq, hz]
    decide
  · have hge1 : 1 ≤ p.toNat / 1024 := Nat.pos_of_ne_zero hz
    have hlt : p.toNat / 1024 < 2 ^ 64 := by have := p.isLt; omega
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa [hshr] using hge1))]
    rw [hshr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]

private theorem add_cf_eq (p c : Val) (f : Flags) :
    (Flags.add .q p c f).cf = decide (2 ^ 64 ≤ p.toNat + c.toNat) := by
  simp [Flags.add, Flags.addCF, uval_q]

private theorem cc_b_sub_q (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, uval_q]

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

private theorem zf_sub_q (x y : Val) (f : Flags) :
    (Flags.sub .q x y f).zf = decide (x = y) := by
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, trunc_q]
  unfold Value.isZero
  rw [trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; bv_omega
  · intro h; rw [h, BitVec.sub_self]; rfl

private theorem bv_eq_iff_toNat (x : Val) {n : Nat} (hn : n < 2 ^ 64) :
    decide (x = BitVec.ofNat 64 n) = (x.toNat == n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-! ## Execution Simulation -/

private theorem no_access_dataBytes (e : Env) (b : Bool) (l : List (Cpu × Instr))
    (h : ∀ x ∈ l, x.2 = i0 ∨ x.2 = i3 ∨ x.2 = i7 ∨ x.2 = i11 ∨ x.2 = i15 ∨ x.2 = i18 ∨
      x.2 = i21 ∨ x.2 = i24 ∨ x.2 = i27 ∨ x.2 = i29 ∨ x.2 = i32 ∨ x.2 = i34 ∨ x.2 = i37 ∨
      x.2 = i39 ∨ x.2 = i42 ∨ x.2 = i44 ∨ x.2 = i47 ∨ x.2 = i49 ∨ x.2 = i52 ∨ x.2 = i55 ∨
      x.2 = i58 ∨ x.2 = i61) :
    dataBytes e b l = [] := by
  apply dataBytes_eq_nil_of_no_access
  intro a ha
  simp only [accessList, List.mem_flatMap] at ha
  rcases ha with ⟨x, hx, hacc⟩
  rcases h x hx with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    (rw [h1] at hacc; unfold accessOf dataAccesses at hacc; simp [operandAccess] at hacc)

private theorem rsp_eq_stack8 (e : Env) (s : Cpu) (h : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat = 8 := by
  rw [h, BitVec.add_comm, BitVec.add_sub_cancel]; rfl

private theorem no_call_calls (e : Env) (l : List (Cpu × Instr))
    (h : ∀ x ∈ l, x.2 = i0 ∨ x.2 = i3 ∨ x.2 = i7 ∨ x.2 = i11 ∨ x.2 = i15 ∨ x.2 = i18 ∨
      x.2 = i21 ∨ x.2 = i24 ∨ x.2 = i27 ∨ x.2 = i29 ∨ x.2 = i32 ∨ x.2 = i34 ∨ x.2 = i37 ∨
      x.2 = i39 ∨ x.2 = i42 ∨ x.2 = i44 ∨ x.2 = i47 ∨ x.2 = i49 ∨ x.2 = i52 ∨ x.2 = i55 ∨
      x.2 = i58 ∨ x.2 = i60 ∨ x.2 = i61 ∨ x.2 = i66) :
    calls e l = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  rcases h x hx with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    simp [h1, isCall]

private theorem tail_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : HasImage e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 8)
    (s : Cpu) (hlive : s.ms = none) (hmem : s.mem = e.cpu.mem) (hrip : s.rip = e.base + 52#64)
    (hdf : s.flags.df = e.cpu.flags.df)
    (hzf : s.flags.zf = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hcs : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) :
    ∃ (f : Cpu) (tr : List (Val × Instr)),
      Run e.fetch s tr f ∧
      (∀ pre, (∀ p ∈ pre, isCall p.2 = false ∧ isReturn p.2 = false) → closes 0 (pre ++ tr) = true) ∧
      tr.length = 4 ∧
      (∀ b, dataBytes e b (observe s (tr.map Prod.snd)) = []) ∧
      calls e (observe s (tr.map Prod.snd)) = [] ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      f.mem = e.cpu.mem ∧
      f.regs.get .rax = 0#64 ∧
      f.regs.get .rdx = (if expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat then 1#64 else 0#64) ∧
      f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
      f.flags.df = e.cpu.flags.df ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) := by
  have ⟨htext, hfetch, hload, hent, _⟩ := himg
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := hload ▸ hadm.loaded
  have hbound_lt : e.bound < 2 ^ 64 := by rw [hbound]; decide
  have hbound_ge : 8 ≤ e.bound := by rw [hbound]; exact Nat.le_refl _
  -- Step 52: sete dl
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i52 s := ⟨_, rfl⟩
  have h52 := step_sete_dl s hlive; rw [← hs1_eq] at h52
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rdx, hs1_other⟩ := h52
  have hs1_rip : s1.rip = e.base + 55#64 := by
    rw [hs1_rip0, hrip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  -- Step 55: movzbl dl, edx
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i55 s1 := ⟨_, rfl⟩
  have h55 := step_movzbl_dl_edx s1 hs1_live; rw [← hs2_eq] at h55
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rdx, hs2_other⟩ := h55
  have hs2_rip : s2.rip = e.base + 58#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  -- Step 58: xor eax, eax
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i58 s2 := ⟨_, rfl⟩
  have h58 := step_xor_eax s2 hs2_live; rw [← hs3_eq] at h58
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_rax, hs3_other⟩ := h58
  have hs3_rip : s3.rip = e.base + 60#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  -- Step 60: ret
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i60 s3 := ⟨_, rfl⟩
  have hs3_mem_eq : s3.mem = e.cpu.mem := hs3_mem.trans (hs2_mem.trans (hs1_mem.trans hmem))
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp :=
    (hs3_other .rsp (by decide)).trans ((hs2_other .rsp (by decide)).trans
      ((hs1_other .rsp (by decide)).trans hrsp))
  have hs3_can : canonical (s3.mem.readSize .q (s3.regs.get .rsp)) = true := by
    rw [hs3_mem_eq, hs3_rsp]; exact hadm.returnCanonical
  have h60 := step_ret i60 (Or.inl rfl) s3 hs3_live hs3_can; rw [← hs4_eq] at h60
  obtain ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_rsp, hs4_other⟩ := h60
  let tr : List (Val × Instr) := [(s.rip, i52), (s1.rip, i55), (s2.rip, i58), (s3.rip, i60)]
  have hrun : Run e.fetch s tr s4 := by
    rw [hfetch]
    exact run_cons hlive (fetchAt_of_loaded _ _ _ _ 52 i52 (hmem ▸ hload0) hrip rfl (by decide) (by decide)) rfl hs1_eq <|
      run_cons hs1_live (fetchAt_of_loaded _ _ _ _ 55 i55 ((hs1_mem.trans hmem) ▸ hload0) hs1_rip rfl (by decide) (by decide)) rfl hs2_eq <|
      run_cons hs2_live (fetchAt_of_loaded _ _ _ _ 58 i58 ((hs2_mem.trans (hs1_mem.trans hmem)) ▸ hload0) hs2_rip rfl (by decide) (by decide)) rfl hs3_eq <|
      run_cons hs3_live (fetchAt_of_loaded _ _ _ _ 60 i60 (hs3_mem_eq ▸ hload0) hs3_rip rfl (by decide) (by decide)) rfl hs4_eq (.nil s4)
  have hobs : observe s (tr.map Prod.snd) = [(s, i52), (s1, i55), (s2, i58), (s3, i60)] := by
    simp only [tr, observe, List.map, ← hs1_eq, ← hs2_eq, ← hs3_eq]
  have hdata : ∀ b, dataBytes e b (observe s (tr.map Prod.snd)) = [] := by
    intro b
    rw [hobs, show [(s, i52), (s1, i55), (s2, i58), (s3, i60)] = [(s, i52), (s1, i55), (s2, i58)] ++ [(s3, i60)] from rfl,
      dataBytes_append]
    have hpre : dataBytes e b [(s, i52), (s1, i55), (s2, i58)] = [] := by
      apply no_access_dataBytes
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    have hret_f := ret_accesses_filtered e s3 i60 rfl hbound_ge hbound_lt hs3_rsp
    have hret_data : dataBytes e b [(s3, i60)] = [] := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases b
      · exact hret_f.1
      · exact hret_f.2
    rw [hpre, hret_data, List.append_nil]
  have hcalls : calls e (observe s (tr.map Prod.snd)) = [] := by
    rw [hobs]; apply no_call_calls
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have hrsp_all : ∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hobs]; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hrsp
    · exact (hs1_other .rsp (by decide)).trans hrsp
    · exact (hs2_other .rsp (by decide)).trans ((hs1_other .rsp (by decide)).trans hrsp)
    · exact hs3_rsp
  refine ⟨s4, tr, hrun, ?_, rfl, hdata, hcalls, hrsp_all, hs4_mem.trans hs3_mem_eq, ?_, ?_, ?_, by rw [hs4_rsp, hs3_rsp], ?_, ?_⟩
  · intro pre hpre
    rw [show pre ++ tr = (pre ++ [(s.rip, i52), (s1.rip, i55), (s2.rip, i58)]) ++ [(s3.rip, i60)] from by
      simp [tr, List.append_assoc]]
    apply closes_append_ret _ (by simp [isReturn])
    intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl | rfl
    · exact hpre p hp
    · simp [isCall, isReturn]
    · simp [isCall, isReturn]
    · simp [isCall, isReturn]
  · exact (hs4_other .rax (by decide)).trans hs3_rax
  · rw [hs4_other .rdx (by decide), hs3_other .rdx (by decide), hs2_rdx, hs1_rdx, hzf]
  · rw [hs4_rip, hs3_mem_eq, hs3_rsp]
  · exact hs4_df.trans (hs3_df.trans (hs2_df.trans (hs1_df.trans hdf)))
  · intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hne_rsp : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rax : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rdx : g ≠ .rdx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs4_other g hne_rsp, hs3_other g hne_rax, hs2_other g hne_rdx, hs1_other g hne_rdx]
    exact hcs g (by simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false]; exact hg)

private def savedRegs : List GPR := .rsp :: sysvCalleeSaved

private noncomputable def traceLen (a : Args) : Nat :=
  if 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat then 11
  else if a.targetGasLimit.toNat < minGasLimit a.parentGasLimit.toNat then 17
  else if maxGasLimit a.parentGasLimit.toNat < a.targetGasLimit.toNat then 18
  else 19

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : HasImage e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 8) :
    ∃ (f : Cpu) (tr : List (Val × Instr)),
      Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      Lantern.Proofs.X86_64.Contract.project e f tr =
        { status := if maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 then Status.OK else Status.INVALID_OVERFLOW
          after := m
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 8
          steps := traceLen a } ∧
      tr.length ≤ stepBound m a ∧
      Returned e f ∧
      okFlagMatches (e.cpu.regs.get .rdi) (e.cpu.regs.get .rsi) (e.cpu.regs.get .rdx)
        (f.regs.get .rdx) := by
  have ⟨htext, hfetch, hload, hent, _⟩ := himg
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := hload ▸ hadm.loaded
  have hmem_eq : e.cpu.mem.read = m := funext hadm.memory
  have hbound_lt : e.bound < 2 ^ 64 := by rw [hbound]; decide
  have hbound_ge : 8 ≤ e.bound := by rw [hbound]; exact Nat.le_refl _
  have hrdi : e.cpu.regs.get .rdi = a.parentGasLimit.toBitVec := by
    have h : e.cpu.regs.get .rdi = BitVec.ofNat 64 a.parentGasLimit.toNat :=
      hadm.argValues 0 (by change _ < 3; omega)
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt : a.parentGasLimit.toNat < 2 ^ 64 := a.parentGasLimit.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
  have hrsi : e.cpu.regs.get .rsi = a.gasLimit.toBitVec := by
    have h : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.gasLimit.toNat :=
      hadm.argValues 1 (by change _ < 3; omega)
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt : a.gasLimit.toNat < 2 ^ 64 := a.gasLimit.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
  have hrdx : e.cpu.regs.get .rdx = a.targetGasLimit.toBitVec := by
    have h : e.cpu.regs.get .rdx = BitVec.ofNat 64 a.targetGasLimit.toNat :=
      hadm.argValues 2 (by change _ < 3; omega)
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt : a.targetGasLimit.toNat < 2 ^ 64 := a.targetGasLimit.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; rfl
  have hpc0 : e.cpu.rip = e.base + 0#64 := by rw [hadm.pc, hent]

  -- Steps 0..8
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have h0 := step_mov_reg .rcx .rdi 3 e.cpu hadm.live; rw [← hs1_eq] at h0
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rcx, hs1_other⟩ := h0
  have hs1_rip : s1.rip = e.base + 3#64 := by
    rw [hs1_rip0, hpc0, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have h1 := step_shr10 s1 hs1_live; rw [← hs2_eq] at h1
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_rcx, hs2_other⟩ := h1
  have hs2_rip : s2.rip = e.base + 7#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
  have h2 := step_sub_imm1 s2 hs2_live; rw [← hs3_eq] at h2
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_fl, hs3_rcx, hs3_other⟩ := h2
  have hs3_rip : s3.rip = e.base + 11#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i11 s3 := ⟨_, rfl⟩
  have h3 := step_adc_imm0 s3 hs3_live; rw [← hs4_eq] at h3
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_rcx, hs4_other⟩ := h3
  have hs4_rip : s4.rip = e.base + 15#64 := by
    rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  have hs4_rdi : s4.regs.get .rdi = e.cpu.regs.get .rdi :=
    (hs4_other .rdi (by decide)).trans ((hs3_other .rdi (by decide)).trans
      ((hs2_other .rdi (by decide)).trans (hs1_other .rdi (by decide))))
  have hs4_rsi : s4.regs.get .rsi = e.cpu.regs.get .rsi :=
    (hs4_other .rsi (by decide)).trans ((hs3_other .rsi (by decide)).trans
      ((hs2_other .rsi (by decide)).trans (hs1_other .rsi (by decide))))
  have hs4_rdx : s4.regs.get .rdx = e.cpu.regs.get .rdx :=
    (hs4_other .rdx (by decide)).trans ((hs3_other .rdx (by decide)).trans
      ((hs2_other .rdx (by decide)).trans (hs1_other .rdx (by decide))))
  have hs4_rcx_val : s4.regs.get .rcx = BitVec.ofNat 64 (maxStep (e.cpu.regs.get .rdi).toNat) := by
    rw [hs4_rcx, hs3_fl, hs3_rcx, hs2_rcx, hs1_rcx]
    exact adc_step_eq (e.cpu.regs.get .rdi) s2.flags
  have hs4_pres : ∀ g ∈ savedRegs, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hne : g ≠ .rcx := by simp [savedRegs, sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hs4_other g hne).trans ((hs3_other g hne).trans ((hs2_other g hne).trans (hs1_other g hne)))

  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i15 s4 := ⟨_, rfl⟩
  have h4 := step_mov_reg .r8 .rdi 3 s4 hs4_live; rw [← hs5_eq] at h4
  obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_r8, hs5_other⟩ := h4
  have hs5_rip : s5.rip = e.base + 18#64 := by
    rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i18 s5 := ⟨_, rfl⟩
  have h5 := step_sub_reg .r8 .rcx 3 s5 hs5_live; rw [← hs6_eq] at h5
  obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_r8, hs6_other⟩ := h5
  have hs6_rip : s6.rip = e.base + 21#64 := by
    rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i21 s6 := ⟨_, rfl⟩
  have h6 := step_mov_reg .r9 .rdi 3 s6 hs6_live; rw [← hs7_eq] at h6
  obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df, hs7_r9, hs7_other⟩ := h6
  have hs7_rip : s7.rip = e.base + 24#64 := by
    rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = X86.step i24 s7 := ⟨_, rfl⟩
  have h7 := step_add_reg .r9 .rcx 3 s7 hs7_live; rw [← hs8_eq] at h7
  obtain ⟨hs8_live, hs8_mem, hs8_rip0, hs8_fl, hs8_r9, hs8_other⟩ := h7
  have hs8_rip : s8.rip = e.base + 27#64 := by
    rw [hs8_rip0, hs7_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

  have hs8_rsi : s8.regs.get .rsi = e.cpu.regs.get .rsi :=
    (hs8_other .rsi (by decide)).trans ((hs7_other .rsi (by decide)).trans
      ((hs6_other .rsi (by decide)).trans ((hs5_other .rsi (by decide)).trans hs4_rsi)))
  have hs8_rdx : s8.regs.get .rdx = e.cpu.regs.get .rdx :=
    (hs8_other .rdx (by decide)).trans ((hs7_other .rdx (by decide)).trans
      ((hs6_other .rdx (by decide)).trans ((hs5_other .rdx (by decide)).trans hs4_rdx)))
  have hs8_r8_val : s8.regs.get .r8 =
      e.cpu.regs.get .rdi - BitVec.ofNat 64 (maxStep (e.cpu.regs.get .rdi).toNat) := by
    rw [hs8_other .r8 (by decide), hs7_other .r8 (by decide), hs6_r8, hs5_r8,
      hs5_other .rcx (by decide), hs4_rdi, hs4_rcx_val]
  have hs8_r9_src : s7.regs.get .r9 = e.cpu.regs.get .rdi := by
    rw [hs7_r9, hs6_other .rdi (by decide), hs5_other .rdi (by decide), hs4_rdi]
  have hs8_rcx_src : s7.regs.get .rcx = BitVec.ofNat 64 (maxStep (e.cpu.regs.get .rdi).toNat) := by
    rw [hs7_other .rcx (by decide), hs6_other .rcx (by decide), hs5_other .rcx (by decide), hs4_rcx_val]
  have hs8_r9_val : s8.regs.get .r9 =
      e.cpu.regs.get .rdi + BitVec.ofNat 64 (maxStep (e.cpu.regs.get .rdi).toNat) := by
    rw [hs8_r9, hs8_r9_src, hs8_rcx_src]
  have hs8_cf : s8.flags.cf = decide (2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat) := by
    rw [hs8_fl, add_cf_eq, hs8_r9_src, hs8_rcx_src, hrdi]
    have hstep_lt : maxStep a.parentGasLimit.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (maxStep_le a.parentGasLimit.toNat) a.parentGasLimit.toBitVec.isLt
    have hr1 : a.parentGasLimit.toBitVec.toNat = a.parentGasLimit.toNat := rfl
    have hr2 : (BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat)).toNat = maxStep a.parentGasLimit.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep_lt]
    rw [hr1, hr2]; rfl
  have hs8_df : s8.flags.df = e.cpu.flags.df :=
    (by rw [hs8_fl]; rfl : s8.flags.df = s7.flags.df).trans
      (hs7_df.trans (hs6_df.trans (hs5_df.trans (by
        have h3df : s3.flags.df = s2.flags.df := by rw [hs3_fl]; rfl
        exact hs4_df.trans (h3df.trans (hs2_df.trans hs1_df))))))
  have hs8_pres : ∀ g ∈ savedRegs, s8.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hne8 : g ≠ .r8 := by simp [savedRegs, sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne9 : g ≠ .r9 := by simp [savedRegs, sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hs8_other g hne9).trans ((hs7_other g hne9).trans
      ((hs6_other g hne8).trans ((hs5_other g hne8).trans (hs4_pres g hg))))
  have hs8_mem : s8.mem = e.cpu.mem :=
    hs8_mem.trans (hs7_mem.trans (hs6_mem.trans (hs5_mem.trans
      (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans hs1_mem))))))

  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = X86.step i27 s8 := ⟨_, rfl⟩
  have hcan61 : canonical (s8.rip + BitVec.ofNat 64 2 + 32#64) = true := by
    rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]
    rw [show (27#64 + (BitVec.ofNat 64 2 + 32#64) : Val) = 61#64 by decide]
    exact bytesLoaded_canonical_at hload0 61 (by decide)
  have h8 := step_jcc .b 32#64 2 s8 hs8_live (fun _ => hcan61)
  rw [← hs9_eq] at h8
  obtain ⟨hs9_live, hs9_mem, hs9_fl, hs9_regs, hs9_rip0⟩ := h8

  have hs9_mem_eq : s9.mem = e.cpu.mem := hs9_mem.trans hs8_mem
  have hs9_df : s9.flags.df = e.cpu.flags.df := by rw [hs9_fl]; exact hs8_df
  have hs9_pres : ∀ g ∈ savedRegs, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs9_regs]; exact hs8_pres g hg

  let trPre : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i7), (s3.rip, i11),
     (s4.rip, i15), (s5.rip, i18), (s6.rip, i21), (s7.rip, i24), (s8.rip, i27)]

  have hpre_run : Run e.fetch e.cpu trPre s9 := by
    rw [hfetch]
    exact run_cons hadm.live (fetchAt_of_loaded _ _ _ _ 0 i0 hload0 hpc0 rfl (by decide) (by decide)) rfl hs1_eq <|
      run_cons hs1_live (fetchAt_of_loaded _ _ _ _ 3 i3 (hs1_mem ▸ hload0) hs1_rip rfl (by decide) (by decide)) rfl hs2_eq <|
      run_cons hs2_live (fetchAt_of_loaded _ _ _ _ 7 i7 ((hs2_mem.trans hs1_mem) ▸ hload0) hs2_rip rfl (by decide) (by decide)) rfl hs3_eq <|
      run_cons hs3_live (fetchAt_of_loaded _ _ _ _ 11 i11 ((hs3_mem.trans (hs2_mem.trans hs1_mem)) ▸ hload0) hs3_rip rfl (by decide) (by decide)) rfl hs4_eq <|
      run_cons hs4_live (fetchAt_of_loaded _ _ _ _ 15 i15 ((hs4_mem.trans (hs3_mem.trans (hs2_mem.trans hs1_mem))) ▸ hload0) hs4_rip rfl (by decide) (by decide)) rfl hs5_eq <|
      run_cons hs5_live (fetchAt_of_loaded _ _ _ _ 18 i18 ((hs5_mem.trans (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans hs1_mem)))) ▸ hload0) hs5_rip rfl (by decide) (by decide)) rfl hs6_eq <|
      run_cons hs6_live (fetchAt_of_loaded _ _ _ _ 21 i21 ((hs6_mem.trans (hs5_mem.trans (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans hs1_mem))))) ▸ hload0) hs6_rip rfl (by decide) (by decide)) rfl hs7_eq <|
      run_cons hs7_live (fetchAt_of_loaded _ _ _ _ 24 i24 ((hs7_mem.trans (hs6_mem.trans (hs5_mem.trans (hs4_mem.trans (hs3_mem.trans (hs2_mem.trans hs1_mem)))))) ▸ hload0) hs7_rip rfl (by decide) (by decide)) rfl hs8_eq <|
      run_cons hs8_live (fetchAt_of_loaded _ _ _ _ 27 i27 (hs8_mem ▸ hload0) hs8_rip rfl (by decide) (by decide)) rfl hs9_eq (.nil s9)

  have hpre_obs : observe e.cpu (trPre.map Prod.snd) =
      [(e.cpu, i0), (s1, i3), (s2, i7), (s3, i11),
       (s4, i15), (s5, i18), (s6, i21), (s7, i24), (s8, i27)] := by
    simp only [trPre, observe, List.map, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq,
      ← hs6_eq, ← hs7_eq, ← hs8_eq]

  have hpre_data : ∀ b, dataBytes e b (observe e.cpu (trPre.map Prod.snd)) = [] := by
    intro b; rw [hpre_obs]
    apply no_access_dataBytes
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

  have hpre_calls : calls e (observe e.cpu (trPre.map Prod.snd)) = [] := by
    rw [hpre_obs]
    apply no_call_calls
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

  have hpre_rsp : ∀ x ∈ observe e.cpu (trPre.map Prod.snd),
      x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hpre_obs]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hs1_other .rsp (by decide)
    · exact (hs2_other .rsp (by decide)).trans (hs1_other .rsp (by decide))
    · exact (hs3_other .rsp (by decide)).trans ((hs2_other .rsp (by decide)).trans (hs1_other .rsp (by decide)))
    · exact hs4_pres .rsp (by simp [savedRegs])
    · exact (hs5_other .rsp (by decide)).trans (hs4_pres .rsp (by simp [savedRegs]))
    · exact (hs6_other .rsp (by decide)).trans ((hs5_other .rsp (by decide)).trans (hs4_pres .rsp (by simp [savedRegs])))
    · exact (hs7_other .rsp (by decide)).trans ((hs6_other .rsp (by decide)).trans ((hs5_other .rsp (by decide)).trans (hs4_pres .rsp (by simp [savedRegs]))))
    · exact hs8_pres .rsp (by simp [savedRegs])

  by_cases hov : 2 ^ 64 ≤ maxGasLimit a.parentGasLimit.toNat
  · -- Overflow branch
    have hnot : ¬(maxGasLimit a.parentGasLimit.toNat < 2 ^ 64) := by omega
    have hcc : Cc.eval .b s8.flags = true := by simp [Cc.eval, hs8_cf, hov]
    have hs9_rip : s9.rip = e.base + 61#64 := by
      rw [hs9_rip0, hcc]; simp only [↓reduceIte, hs8_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = X86.step i61 s9 := ⟨_, rfl⟩
    have h9 := step_mov_eax4 s9 hs9_live; rw [← hs10_eq] at h9
    obtain ⟨hs10_live, hs10_mem, hs10_rip0, hs10_df, hs10_rax, hs10_other⟩ := h9
    have hs10_rip : s10.rip = e.base + 66#64 := by
      rw [hs10_rip0, hs9_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = X86.step i66 s10 := ⟨_, rfl⟩
    have hs10_mem_eq : s10.mem = e.cpu.mem := hs10_mem.trans hs9_mem_eq
    have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp :=
      (hs10_other .rsp (by decide)).trans (hs9_pres .rsp (by simp [savedRegs]))
    have hs10_can : canonical (s10.mem.readSize .q (s10.regs.get .rsp)) = true := by
      rw [hs10_mem_eq, hs10_rsp]; exact hadm.returnCanonical
    have h10 := step_ret i66 (Or.inr rfl) s10 hs10_live hs10_can
    rw [← hs11_eq] at h10
    obtain ⟨hs11_live, hs11_mem, hs11_rip, hs11_df, hs11_rsp, hs11_other⟩ := h10
    let trTail : List (Val × Instr) := [(s9.rip, i61), (s10.rip, i66)]
    have htail_run : Run e.fetch s9 trTail s11 := by
      rw [hfetch]
      exact run_cons hs9_live (fetchAt_of_loaded _ _ _ _ 61 i61 (hs9_mem_eq ▸ hload0) hs9_rip rfl (by decide) (by decide)) rfl hs10_eq <|
        run_cons hs10_live (fetchAt_of_loaded _ _ _ _ 66 i66 (hs10_mem_eq ▸ hload0) hs10_rip rfl (by decide) (by decide)) rfl hs11_eq (.nil s11)
    let tr := trPre ++ trTail
    have hfull_run := hpre_run.append htail_run
    have hs9_eq_obs : observe s9 (trTail.map Prod.snd) = [(s9, i61), (s10, i66)] := by
      simp only [trTail, observe, List.map, ← hs10_eq]
    have hobs_split : observe e.cpu (tr.map Prod.snd) =
        observe e.cpu (trPre.map Prod.snd) ++ observe s9 (trTail.map Prod.snd) := by
      rw [show tr.map Prod.snd = trPre.map Prod.snd ++ trTail.map Prod.snd from List.map_append]
      rw [observe_append, run_foldl_eq hpre_run]
    have hdata : ∀ b, dataBytes e b (observe e.cpu (tr.map Prod.snd)) = [] := by
      intro b
      have hret_f := ret_accesses_filtered e s10 i66 rfl hbound_ge hbound_lt hs10_rsp
      have hret_data : dataBytes e b [(s10, i66)] = [] := by
        unfold dataBytes accessList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        cases b
        · exact hret_f.1
        · exact hret_f.2
      rw [hobs_split, dataBytes_append, hpre_data b, hs9_eq_obs,
        show [(s9, i61), (s10, i66)] = [(s9, i61)] ++ [(s10, i66)] from rfl,
        dataBytes_append, no_access_dataBytes e b [(s9, i61)]
          (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; simp),
        hret_data]
      rfl
    have hcalls : calls e (observe e.cpu (tr.map Prod.snd)) = [] := by
      rw [hobs_split, calls_append, hpre_calls, hs9_eq_obs,
        no_call_calls e [(s9, i61), (s10, i66)]
          (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp)]
      rfl
    have hstk : stackUse e (observe e.cpu (tr.map Prod.snd)) = 8 := by
      apply stackUse_eq_of_const
      · rw [hobs_split]
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact rsp_eq_stack8 e _ (hpre_rsp x h1)
        · rw [hs9_eq_obs] at h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · exact rsp_eq_stack8 e _ (hs9_pres .rsp (by simp [savedRegs]))
          · exact rsp_eq_stack8 e _ hs10_rsp
      · intro he; have := congrArg List.length he; simp [hobs_split, hpre_obs] at this
    have hclose_ov : closes 0 tr = true := by
      rw [show tr = (trPre ++ [(s9.rip, i61)]) ++ [(s10.rip, i66)] from by simp [tr, trTail, List.append_assoc]]
      apply closes_append_ret _ (by simp [isReturn])
      intro p hp
      simp only [trPre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
        simp [isCall, isReturn]
    refine ⟨s11, tr, hfull_run, hclose_ov, ?_, by simp [stepBound, tr, trPre, trTail], ?_, ?_⟩
    · unfold Lantern.Proofs.X86_64.Contract.project; dsimp only
      rw [hdata false, hdata true, hcalls, hstk, hs11_mem, hs10_mem_eq, hmem_eq,
        hs11_other .rax (by decide), hs10_rax]
      simp [hnot, Status.INVALID_OVERFLOW, traceLen, hov, tr, trPre, trTail]
    · refine ⟨by rw [hs11_rip, hs10_mem_eq, hs10_rsp], by rw [hs11_rsp, hs10_rsp], ?_, ?_⟩
      · intro g hg
        have hg' := hg
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg'
        have hne_rsp : g ≠ .rsp := by rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rax : g ≠ .rax := by rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs11_other g hne_rsp, hs10_other g hne_rax, hs9_pres g (List.mem_cons_of_mem _ hg)]
      · rw [hs11_df, hs10_df, hs9_df, hadm.direction]
    · apply okFlagMatches_of_overflow
      simpa [hrdi] using hov

  · -- Non-overflow path
    have hlt : maxGasLimit a.parentGasLimit.toNat < 2 ^ 64 := by omega
    have hcc : Cc.eval .b s8.flags = false := by simp [Cc.eval, hs8_cf, hlt]
    have hs9_rip : s9.rip = e.base + 29#64 := by
      rw [hs9_rip0, hcc]; simp only [Bool.false_eq_true, ↓reduceIte, hs8_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hpn : a.parentGasLimit.toBitVec.toNat = a.parentGasLimit.toNat := rfl
    have hplt : a.parentGasLimit.toNat < 2 ^ 64 := a.parentGasLimit.toBitVec.isLt
    have hstep_le := maxStep_le a.parentGasLimit.toNat
    have hstep_lt : maxStep a.parentGasLimit.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hstep_le hplt
    have hstep_lt' : maxStep a.parentGasLimit.toBitVec.toNat < 2 ^ 64 := by simpa [hpn] using hstep_lt
    have hmin_lt : minGasLimit a.parentGasLimit.toNat < 2 ^ 64 := by
      unfold minGasLimit; omega
    have hr8_nat : (s8.regs.get .r8).toNat = minGasLimit a.parentGasLimit.toNat := by
      rw [hs8_r8_val, hrdi]
      have hle : BitVec.ofNat 64 (maxStep a.parentGasLimit.toNat) ≤ a.parentGasLimit.toBitVec := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep_lt, hpn]; exact hstep_le
      have hle' : BitVec.ofNat 64 (maxStep a.parentGasLimit.toBitVec.toNat) ≤ a.parentGasLimit.toBitVec := by
        simpa [hpn] using hle
      rw [BitVec.toNat_sub_of_le hle', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hstep_lt', hpn]; rfl
    have hr9_nat : (s8.regs.get .r9).toNat = maxGasLimit a.parentGasLimit.toNat := by
      rw [hs8_r9_val, hrdi, BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [hpn]
      rw [Nat.mod_eq_of_lt hstep_lt, Nat.mod_eq_of_lt (by simpa [maxGasLimit] using hlt)]; rfl
    have hr8_eq : s8.regs.get .r8 = BitVec.ofNat 64 (minGasLimit a.parentGasLimit.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [hr8_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin_lt])
    have hr9_eq : s8.regs.get .r9 = BitVec.ofNat 64 (maxGasLimit a.parentGasLimit.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [hr9_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])

    -- Step 9: cmp rdx, r8 (at 29 -> 32)
    obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = X86.step i29 s9 := ⟨_, rfl⟩
    have h9 := step_cmp_q .rdx .r8 3 s9 hs9_live; rw [← hs10_eq] at h9
    obtain ⟨hs10_live, hs10_mem, hs10_rip0, hs10_fl, hs10_regs⟩ := h9
    have hs10_rip : s10.rip = e.base + 32#64 := by
      rw [hs10_rip0, hs9_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs10_mem_eq : s10.mem = e.cpu.mem := hs10_mem.trans hs9_mem_eq
    have hs10_df : s10.flags.df = e.cpu.flags.df := by rw [hs10_fl]; exact hs9_df
    have hs10_pres : ∀ g ∈ savedRegs, s10.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs10_regs]; exact hs9_pres g hg
    -- Step 10: jb +10 (at 32 -> 44 or 34)
    obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = X86.step i32 s10 := ⟨_, rfl⟩
    have hcan44 : canonical (s10.rip + BitVec.ofNat 64 2 + 10#64) = true := by
      rw [hs10_rip]; simp only [BitVec.add_assoc]
      rw [show (32#64 + (BitVec.ofNat 64 2 + 10#64) : Val) = 44#64 by decide]
      exact bytesLoaded_canonical_at hload0 44 (by decide)
    have h10 := step_jcc .b 10#64 2 s10 hs10_live (fun _ => hcan44); rw [← hs11_eq] at h10
    obtain ⟨hs11_live, hs11_mem, hs11_fl, hs11_regs, hs11_rip0⟩ := h10
    have hs11_mem_eq : s11.mem = e.cpu.mem := hs11_mem.trans hs10_mem_eq
    have hs11_df : s11.flags.df = e.cpu.flags.df := by rw [hs11_fl]; exact hs10_df
    have hs11_pres : ∀ g ∈ savedRegs, s11.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs11_regs]; exact hs10_pres g hg

    let trMid1 : List (Val × Instr) := [(s9.rip, i29), (s10.rip, i32)]
    have hmid_run : Run e.fetch s9 trMid1 s11 := by
      rw [hfetch]
      exact run_cons hs9_live (fetchAt_of_loaded _ _ _ _ 29 i29 (hs9_mem_eq ▸ hload0) hs9_rip rfl (by decide) (by decide)) rfl hs10_eq <|
        run_cons hs10_live (fetchAt_of_loaded _ _ _ _ 32 i32 (hs10_mem_eq ▸ hload0) hs10_rip rfl (by decide) (by decide)) rfl hs11_eq (.nil s11)

    by_cases hlow : a.targetGasLimit.toNat < minGasLimit a.parentGasLimit.toNat
    · -- Branch target < min: jumps to 44
      have hcc_low : Cc.eval .b s10.flags = true := by
        rw [hs10_fl, cc_b_sub_q, hs9_regs, hs8_rdx, hrdx, hr8_nat]
        exact decide_eq_true hlow
      have hs11_rip : s11.rip = e.base + 44#64 := by
        rw [hs11_rip0, hcc_low]; simp only [↓reduceIte, hs10_rip, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      -- Step 11: cmp rsi, r8 (at 44 -> 47)
      obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = X86.step i44 s11 := ⟨_, rfl⟩
      have h11 := step_cmp_q .rsi .r8 3 s11 hs11_live; rw [← hs12_eq] at h11
      obtain ⟨hs12_live, hs12_mem, hs12_rip0, hs12_fl, hs12_regs⟩ := h11
      have hs12_rip : s12.rip = e.base + 47#64 := by
        rw [hs12_rip0, hs11_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      -- Step 12: jmp +3 (at 47 -> 52)
      obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = X86.step i47 s12 := ⟨_, rfl⟩
      have hcan52 : canonical (s12.rip + BitVec.ofNat 64 2 + 3#64) = true := by
        rw [hs12_rip]; simp only [BitVec.add_assoc]
        rw [show (47#64 + (BitVec.ofNat 64 2 + 3#64) : Val) = 52#64 by decide]
        exact bytesLoaded_canonical_at hload0 52 (by decide)
      have h12 := step_jmp 3#64 2 s12 hs12_live hcan52; rw [← hs13_eq] at h12
      obtain ⟨hs13_live, hs13_mem, hs13_fl, hs13_regs, hs13_rip0⟩ := h12
      have hs13_rip : s13.rip = e.base + 52#64 := by
        rw [hs13_rip0, hs12_rip]; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs13_mem_eq : s13.mem = e.cpu.mem := hs13_mem.trans (hs12_mem.trans hs11_mem_eq)
      have hs13_df : s13.flags.df = e.cpu.flags.df := by rw [hs13_fl, hs12_fl]; exact hs11_df
      have hs13_pres : ∀ g ∈ savedRegs, s13.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs13_regs, hs12_regs]; exact hs11_pres g hg
      have hs13_zf : s13.flags.zf = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
        rw [hs13_fl, hs12_fl, zf_sub_q, hs11_regs, hs10_regs, hs9_regs, hs8_rsi, hrsi, hr8_eq]
        unfold expectedFlagNat
        simp only [hlow, ↓reduceIte]
        exact bv_eq_iff_toNat _ hmin_lt
      obtain ⟨f, trTail, htail_run, htail_cl, htail_len, htail_data, htail_calls, htail_rsp,
          hf_mem, hf_rax, hf_rdx, hf_rip, hf_rsp, hf_df, hf_pres⟩ :=
        tail_exec e m a himg hadm hbound s13 hs13_live hs13_mem_eq hs13_rip hs13_df hs13_zf
          (hs13_pres .rsp (by simp [savedRegs])) fun g hg => hs13_pres g (List.mem_cons_of_mem _ hg)
      let trMid2 : List (Val × Instr) := [(s11.rip, i44), (s12.rip, i47)]
      have hmid2_run : Run e.fetch s11 trMid2 s13 := by
        rw [hfetch]
        exact run_cons hs11_live (fetchAt_of_loaded _ _ _ _ 44 i44 (hs11_mem_eq ▸ hload0) hs11_rip rfl (by decide) (by decide)) rfl hs12_eq <|
          run_cons hs12_live (fetchAt_of_loaded _ _ _ _ 47 i47 ((hs12_mem.trans hs11_mem_eq) ▸ hload0) hs12_rip rfl (by decide) (by decide)) rfl hs13_eq (.nil s13)
      have hpre_mid_run := (hpre_run.append hmid_run).append hmid2_run
      let tr := (trPre ++ trMid1 ++ trMid2) ++ trTail
      have hfull_run := hpre_mid_run.append htail_run
      have hmid1_obs : observe s9 (trMid1.map Prod.snd) = [(s9, i29), (s10, i32)] := by
        simp only [trMid1, observe, List.map, ← hs10_eq]
      have hmid2_obs : observe s11 (trMid2.map Prod.snd) = [(s11, i44), (s12, i47)] := by
        simp only [trMid2, observe, List.map, ← hs12_eq]
      have hobs_split : observe e.cpu (tr.map Prod.snd) =
          observe e.cpu (trPre.map Prod.snd) ++ observe s9 (trMid1.map Prod.snd) ++
          observe s11 (trMid2.map Prod.snd) ++ observe s13 (trTail.map Prod.snd) := by
        have hpm := run_foldl_eq hpre_mid_run
        have hp1 := run_foldl_eq (hpre_run.append hmid_run)
        have hp0 := run_foldl_eq hpre_run
        simp only [List.map_append] at hpm hp1
        rw [show tr.map Prod.snd =
            ((trPre.map Prod.snd ++ trMid1.map Prod.snd) ++ trMid2.map Prod.snd) ++ trTail.map Prod.snd from by
          simp [tr, List.map_append]]
        rw [observe_append, hpm, observe_append, hp1, observe_append, hp0]
      have hclose : closes 0 tr = true := by
        apply htail_cl
        intro p hp
        simp only [trPre, trMid1, trMid2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
          simp [isCall, isReturn]
      have hlen : tr.length = traceLen a := by
        simp [tr, trPre, trMid1, trMid2, htail_len, traceLen, hov, hlow]
      have hdata : ∀ b, dataBytes e b (observe e.cpu (tr.map Prod.snd)) = [] := by
        intro b
        rw [hobs_split, dataBytes_append, dataBytes_append, dataBytes_append,
          hpre_data b, hmid1_obs, hmid2_obs,
          no_access_dataBytes e b [(s9, i29), (s10, i32)]
            (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
          no_access_dataBytes e b [(s11, i44), (s12, i47)]
            (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
          htail_data b]
        rfl
      have hcalls : calls e (observe e.cpu (tr.map Prod.snd)) = [] := by
        rw [hobs_split, calls_append, calls_append, calls_append,
          hpre_calls, hmid1_obs, hmid2_obs,
          no_call_calls e [(s9, i29), (s10, i32)]
            (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
          no_call_calls e [(s11, i44), (s12, i47)]
            (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
          htail_calls]
        rfl
      have hstk : stackUse e (observe e.cpu (tr.map Prod.snd)) = 8 := by
        apply stackUse_eq_of_const
        · rw [hobs_split]
          intro x hx
          rcases List.mem_append.mp hx with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact rsp_eq_stack8 e _ (hpre_rsp x h1)
              · rw [hmid1_obs] at h2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact rsp_eq_stack8 e _ (hs9_pres .rsp (by simp [savedRegs]))
                · exact rsp_eq_stack8 e _ (hs10_pres .rsp (by simp [savedRegs]))
            · rw [hmid2_obs] at h3
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl | rfl
              · exact rsp_eq_stack8 e _ (hs11_pres .rsp (by simp [savedRegs]))
              · exact rsp_eq_stack8 e _ (by rw [hs12_regs]; exact hs11_pres .rsp (by simp [savedRegs]))
          · exact rsp_eq_stack8 e _ (htail_rsp x h4)
        · intro he; have := congrArg List.length he; simp [hobs_split, hpre_obs] at this
      refine ⟨f, tr, hfull_run, hclose, ?_, ?_, ⟨hf_rip, hf_rsp, hf_pres, ?_⟩, ?_⟩
      · unfold Lantern.Proofs.X86_64.Contract.project; dsimp only
        rw [hdata false, hdata true, hcalls, hstk, hf_mem, hmem_eq, hf_rax, hlen]
        simp [hlt, Status.OK]
      · rw [hlen]; unfold traceLen stepBound; simp [hov, hlow]
      · rw [hf_df, hadm.direction]
      · apply okFlagMatches_of_ok
        · simpa [hrdi] using hlt
        · simpa [hrdi, hrsi, hrdx] using hf_rdx

    · -- Target >= min: falls through to 34
      have hcc_low : Cc.eval .b s10.flags = false := by
        rw [hs10_fl, cc_b_sub_q, hs9_regs, hs8_rdx, hrdx, hr8_nat]
        exact decide_eq_false hlow
      have hs11_rip : s11.rip = e.base + 34#64 := by
        rw [hs11_rip0, hcc_low]; simp only [Bool.false_eq_true, ↓reduceIte, hs10_rip, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      -- Step 11: cmp rdx, r9 (at 34 -> 37)
      obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = X86.step i34 s11 := ⟨_, rfl⟩
      have h11 := step_cmp_q .rdx .r9 3 s11 hs11_live; rw [← hs12_eq] at h11
      obtain ⟨hs12_live, hs12_mem, hs12_rip0, hs12_fl, hs12_regs⟩ := h11
      have hs12_rip : s12.rip = e.base + 37#64 := by
        rw [hs12_rip0, hs11_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs12_mem_eq : s12.mem = e.cpu.mem := hs12_mem.trans hs11_mem_eq
      have hs12_df : s12.flags.df = e.cpu.flags.df := by rw [hs12_fl]; exact hs11_df
      have hs12_pres : ∀ g ∈ savedRegs, s12.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs12_regs]; exact hs11_pres g hg
      -- Step 12: ja +10 (at 37 -> 49 or 39)
      obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = X86.step i37 s12 := ⟨_, rfl⟩
      have hcan49 : canonical (s12.rip + BitVec.ofNat 64 2 + 10#64) = true := by
        rw [hs12_rip]; simp only [BitVec.add_assoc]
        rw [show (37#64 + (BitVec.ofNat 64 2 + 10#64) : Val) = 49#64 by decide]
        exact bytesLoaded_canonical_at hload0 49 (by decide)
      have h12 := step_jcc .a 10#64 2 s12 hs12_live (fun _ => hcan49); rw [← hs13_eq] at h12
      obtain ⟨hs13_live, hs13_mem, hs13_fl, hs13_regs, hs13_rip0⟩ := h12
      have hs13_mem_eq : s13.mem = e.cpu.mem := hs13_mem.trans hs12_mem_eq
      have hs13_df : s13.flags.df = e.cpu.flags.df := by rw [hs13_fl]; exact hs12_df
      have hs13_pres : ∀ g ∈ savedRegs, s13.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs13_regs]; exact hs12_pres g hg
      let trMid2 : List (Val × Instr) := [(s11.rip, i34), (s12.rip, i37)]
      have hmid2_run : Run e.fetch s11 trMid2 s13 := by
        rw [hfetch]
        exact run_cons hs11_live (fetchAt_of_loaded _ _ _ _ 34 i34 (hs11_mem_eq ▸ hload0) hs11_rip rfl (by decide) (by decide)) rfl hs12_eq <|
          run_cons hs12_live (fetchAt_of_loaded _ _ _ _ 37 i37 (hs12_mem_eq ▸ hload0) hs12_rip rfl (by decide) (by decide)) rfl hs13_eq (.nil s13)

      by_cases hhigh : maxGasLimit a.parentGasLimit.toNat < a.targetGasLimit.toNat
      · -- Target > max: jumps to 49
        have hcc_high : Cc.eval .a s12.flags = true := by
          rw [hs12_fl, cc_a_sub_q, hs11_regs, hs10_regs, hs9_regs, hs8_rdx, hrdx, hr9_nat]
          exact decide_eq_true hhigh
        have hs13_rip : s13.rip = e.base + 49#64 := by
          rw [hs13_rip0, hcc_high]; simp only [↓reduceIte, hs12_rip, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide)
        -- Step 13: cmp rsi, r9 (at 49 -> 52)
        obtain ⟨s14, hs14_eq⟩ : ∃ s14, s14 = X86.step i49 s13 := ⟨_, rfl⟩
        have h13 := step_cmp_q .rsi .r9 3 s13 hs13_live; rw [← hs14_eq] at h13
        obtain ⟨hs14_live, hs14_mem, hs14_rip0, hs14_fl, hs14_regs⟩ := h13
        have hs14_rip : s14.rip = e.base + 52#64 := by
          rw [hs14_rip0, hs13_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs14_mem_eq : s14.mem = e.cpu.mem := hs14_mem.trans hs13_mem_eq
        have hs14_df : s14.flags.df = e.cpu.flags.df := by rw [hs14_fl]; exact hs13_df
        have hs14_pres : ∀ g ∈ savedRegs, s14.regs.get g = e.cpu.regs.get g := fun g hg => by
          rw [hs14_regs]; exact hs13_pres g hg
        have hs14_zf : s14.flags.zf = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
          rw [hs14_fl, zf_sub_q, hs13_regs, hs12_regs, hs11_regs, hs10_regs, hs9_regs, hs8_rsi, hrsi, hr9_eq]
          unfold expectedFlagNat
          simp only [hlow, hhigh, ↓reduceIte]
          exact bv_eq_iff_toNat _ hlt
        obtain ⟨f, trTail, htail_run, htail_cl, htail_len, htail_data, htail_calls, htail_rsp,
            hf_mem, hf_rax, hf_rdx, hf_rip, hf_rsp, hf_df, hf_pres⟩ :=
          tail_exec e m a himg hadm hbound s14 hs14_live hs14_mem_eq hs14_rip hs14_df hs14_zf
            (hs14_pres .rsp (by simp [savedRegs])) fun g hg => hs14_pres g (List.mem_cons_of_mem _ hg)
        let trMid3 : List (Val × Instr) := [(s13.rip, i49)]
        have hmid3_run : Run e.fetch s13 trMid3 s14 := by
          rw [hfetch]
          exact run_cons hs13_live (fetchAt_of_loaded _ _ _ _ 49 i49 (hs13_mem_eq ▸ hload0) hs13_rip rfl (by decide) (by decide)) rfl hs14_eq (.nil s14)
        have hpre_mid_run := ((hpre_run.append hmid_run).append hmid2_run).append hmid3_run
        let tr := (trPre ++ trMid1 ++ trMid2 ++ trMid3) ++ trTail
        have hfull_run := hpre_mid_run.append htail_run
        have hmid1_obs : observe s9 (trMid1.map Prod.snd) = [(s9, i29), (s10, i32)] := by
          simp only [trMid1, observe, List.map, ← hs10_eq]
        have hmid2_obs : observe s11 (trMid2.map Prod.snd) = [(s11, i34), (s12, i37)] := by
          simp only [trMid2, observe, List.map, ← hs12_eq]
        have hmid3_obs : observe s13 (trMid3.map Prod.snd) = [(s13, i49)] := rfl
        have hobs_split : observe e.cpu (tr.map Prod.snd) =
            observe e.cpu (trPre.map Prod.snd) ++ observe s9 (trMid1.map Prod.snd) ++
            observe s11 (trMid2.map Prod.snd) ++ observe s13 (trMid3.map Prod.snd) ++
            observe s14 (trTail.map Prod.snd) := by
          have hpm := run_foldl_eq hpre_mid_run
          have hp2 := run_foldl_eq ((hpre_run.append hmid_run).append hmid2_run)
          have hp1 := run_foldl_eq (hpre_run.append hmid_run)
          have hp0 := run_foldl_eq hpre_run
          simp only [List.map_append] at hpm hp2 hp1
          rw [show tr.map Prod.snd =
              (((trPre.map Prod.snd ++ trMid1.map Prod.snd) ++ trMid2.map Prod.snd) ++
                trMid3.map Prod.snd) ++ trTail.map Prod.snd from by
            simp [tr, List.map_append]]
          rw [observe_append, hpm, observe_append, hp2, observe_append, hp1, observe_append, hp0]
        have hclose : closes 0 tr = true := by
          apply htail_cl
          intro p hp
          simp only [trPre, trMid1, trMid2, trMid3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | rfl <;>
            simp [isCall, isReturn]
        have hlen : tr.length = traceLen a := by
          simp [tr, trPre, trMid1, trMid2, trMid3, htail_len, traceLen, hov, hlow, hhigh]
        have hdata : ∀ b, dataBytes e b (observe e.cpu (tr.map Prod.snd)) = [] := by
          intro b
          rw [hobs_split, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
            hpre_data b, hmid1_obs, hmid2_obs, hmid3_obs,
            no_access_dataBytes e b [(s9, i29), (s10, i32)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
            no_access_dataBytes e b [(s11, i34), (s12, i37)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
            no_access_dataBytes e b [(s13, i49)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; simp),
            htail_data b]
          rfl
        have hcalls : calls e (observe e.cpu (tr.map Prod.snd)) = [] := by
          rw [hobs_split, calls_append, calls_append, calls_append, calls_append,
            hpre_calls, hmid1_obs, hmid2_obs, hmid3_obs,
            no_call_calls e [(s9, i29), (s10, i32)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
            no_call_calls e [(s11, i34), (s12, i37)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
            no_call_calls e [(s13, i49)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; simp),
            htail_calls]
          rfl
        have hstk : stackUse e (observe e.cpu (tr.map Prod.snd)) = 8 := by
          apply stackUse_eq_of_const
          · rw [hobs_split]
            intro x hx
            rcases List.mem_append.mp hx with h1234 | h5
            · rcases List.mem_append.mp h1234 with h123 | h4
              · rcases List.mem_append.mp h123 with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · exact rsp_eq_stack8 e _ (hpre_rsp x h1)
                  · rw [hmid1_obs] at h2
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                    rcases h2 with rfl | rfl
                    · exact rsp_eq_stack8 e _ (hs9_pres .rsp (by simp [savedRegs]))
                    · exact rsp_eq_stack8 e _ (hs10_pres .rsp (by simp [savedRegs]))
                · rw [hmid2_obs] at h3
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
                  rcases h3 with rfl | rfl
                  · exact rsp_eq_stack8 e _ (hs11_pres .rsp (by simp [savedRegs]))
                  · exact rsp_eq_stack8 e _ (hs12_pres .rsp (by simp [savedRegs]))
              · rw [hmid3_obs] at h4
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
                subst h4; exact rsp_eq_stack8 e _ (hs13_pres .rsp (by simp [savedRegs]))
            · exact rsp_eq_stack8 e _ (htail_rsp x h5)
          · intro he; have := congrArg List.length he; simp [hobs_split, hpre_obs] at this
        refine ⟨f, tr, hfull_run, hclose, ?_, ?_, ⟨hf_rip, hf_rsp, hf_pres, ?_⟩, ?_⟩
        · unfold Lantern.Proofs.X86_64.Contract.project; dsimp only
          rw [hdata false, hdata true, hcalls, hstk, hf_mem, hmem_eq, hf_rax, hlen]
          simp [hlt, Status.OK]
        · rw [hlen]; unfold traceLen stepBound; simp [hov, hlow, hhigh]
        · rw [hf_df, hadm.direction]
        · apply okFlagMatches_of_ok
          · simpa [hrdi] using hlt
          · simpa [hrdi, hrsi, hrdx] using hf_rdx

      · -- Target in [min, max]: falls through to 39
        have hcc_high : Cc.eval .a s12.flags = false := by
          rw [hs12_fl, cc_a_sub_q, hs11_regs, hs10_regs, hs9_regs, hs8_rdx, hrdx, hr9_nat]
          exact decide_eq_false hhigh
        have hs13_rip : s13.rip = e.base + 39#64 := by
          rw [hs13_rip0, hcc_high]; simp only [Bool.false_eq_true, ↓reduceIte, hs12_rip, BitVec.add_assoc]
          exact congrArg (e.base + ·) (by decide)
        -- Step 13: cmp rsi, rdx (at 39 -> 42)
        obtain ⟨s14, hs14_eq⟩ : ∃ s14, s14 = X86.step i39 s13 := ⟨_, rfl⟩
        have h13 := step_cmp_q .rsi .rdx 3 s13 hs13_live; rw [← hs14_eq] at h13
        obtain ⟨hs14_live, hs14_mem, hs14_rip0, hs14_fl, hs14_regs⟩ := h13
        have hs14_rip : s14.rip = e.base + 42#64 := by
          rw [hs14_rip0, hs13_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        -- Step 14: jmp +8 (at 42 -> 52)
        obtain ⟨s15, hs15_eq⟩ : ∃ s15, s15 = X86.step i42 s14 := ⟨_, rfl⟩
        have hcan52 : canonical (s14.rip + BitVec.ofNat 64 2 + 8#64) = true := by
          rw [hs14_rip]; simp only [BitVec.add_assoc]
          rw [show (42#64 + (BitVec.ofNat 64 2 + 8#64) : Val) = 52#64 by decide]
          exact bytesLoaded_canonical_at hload0 52 (by decide)
        have h14 := step_jmp 8#64 2 s14 hs14_live hcan52; rw [← hs15_eq] at h14
        obtain ⟨hs15_live, hs15_mem, hs15_fl, hs15_regs, hs15_rip0⟩ := h14
        have hs15_rip : s15.rip = e.base + 52#64 := by
          rw [hs15_rip0, hs14_rip]; simp only [BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hs15_mem_eq : s15.mem = e.cpu.mem := hs15_mem.trans (hs14_mem.trans hs13_mem_eq)
        have hs15_df : s15.flags.df = e.cpu.flags.df := by rw [hs15_fl, hs14_fl]; exact hs13_df
        have hs15_pres : ∀ g ∈ savedRegs, s15.regs.get g = e.cpu.regs.get g := fun g hg => by
          rw [hs15_regs, hs14_regs]; exact hs13_pres g hg
        have hs15_zf : s15.flags.zf = expectedFlagNat a.parentGasLimit.toNat a.gasLimit.toNat a.targetGasLimit.toNat := by
          rw [hs15_fl, hs14_fl, zf_sub_q, hs13_regs, hs12_regs, hs11_regs, hs10_regs, hs9_regs,
            hs8_rsi, hs8_rdx, hrsi, hrdx]
          unfold expectedFlagNat
          simp only [hlow, hhigh, ↓reduceIte]
          rw [show a.targetGasLimit.toBitVec = BitVec.ofNat 64 a.targetGasLimit.toNat from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt a.targetGasLimit.toBitVec.isLt).symm)]
          exact bv_eq_iff_toNat _ a.targetGasLimit.toBitVec.isLt
        obtain ⟨f, trTail, htail_run, htail_cl, htail_len, htail_data, htail_calls, htail_rsp,
            hf_mem, hf_rax, hf_rdx, hf_rip, hf_rsp, hf_df, hf_pres⟩ :=
          tail_exec e m a himg hadm hbound s15 hs15_live hs15_mem_eq hs15_rip hs15_df hs15_zf
            (hs15_pres .rsp (by simp [savedRegs])) fun g hg => hs15_pres g (List.mem_cons_of_mem _ hg)
        let trMid3 : List (Val × Instr) := [(s13.rip, i39), (s14.rip, i42)]
        have hmid3_run : Run e.fetch s13 trMid3 s15 := by
          rw [hfetch]
          exact run_cons hs13_live (fetchAt_of_loaded _ _ _ _ 39 i39 (hs13_mem_eq ▸ hload0) hs13_rip rfl (by decide) (by decide)) rfl hs14_eq <|
            run_cons hs14_live (fetchAt_of_loaded _ _ _ _ 42 i42 ((hs14_mem.trans hs13_mem_eq) ▸ hload0) hs14_rip rfl (by decide) (by decide)) rfl hs15_eq (.nil s15)
        have hpre_mid_run := ((hpre_run.append hmid_run).append hmid2_run).append hmid3_run
        let tr := (trPre ++ trMid1 ++ trMid2 ++ trMid3) ++ trTail
        have hfull_run := hpre_mid_run.append htail_run
        have hmid1_obs : observe s9 (trMid1.map Prod.snd) = [(s9, i29), (s10, i32)] := by
          simp only [trMid1, observe, List.map, ← hs10_eq]
        have hmid2_obs : observe s11 (trMid2.map Prod.snd) = [(s11, i34), (s12, i37)] := by
          simp only [trMid2, observe, List.map, ← hs12_eq]
        have hmid3_obs : observe s13 (trMid3.map Prod.snd) = [(s13, i39), (s14, i42)] := by
          simp only [trMid3, observe, List.map, ← hs14_eq]
        have hobs_split : observe e.cpu (tr.map Prod.snd) =
            observe e.cpu (trPre.map Prod.snd) ++ observe s9 (trMid1.map Prod.snd) ++
            observe s11 (trMid2.map Prod.snd) ++ observe s13 (trMid3.map Prod.snd) ++
            observe s15 (trTail.map Prod.snd) := by
          have hpm := run_foldl_eq hpre_mid_run
          have hp2 := run_foldl_eq ((hpre_run.append hmid_run).append hmid2_run)
          have hp1 := run_foldl_eq (hpre_run.append hmid_run)
          have hp0 := run_foldl_eq hpre_run
          simp only [List.map_append] at hpm hp2 hp1
          rw [show tr.map Prod.snd =
              (((trPre.map Prod.snd ++ trMid1.map Prod.snd) ++ trMid2.map Prod.snd) ++
                trMid3.map Prod.snd) ++ trTail.map Prod.snd from by
            simp [tr, List.map_append]]
          rw [observe_append, hpm, observe_append, hp2, observe_append, hp1, observe_append, hp0]
        have hclose : closes 0 tr = true := by
          apply htail_cl
          intro p hp
          simp only [trPre, trMid1, trMid2, trMid3, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | (rfl | rfl) <;>
            simp [isCall, isReturn]
        have hlen : tr.length = traceLen a := by
          simp [tr, trPre, trMid1, trMid2, trMid3, htail_len, traceLen, hov, hlow, hhigh]
        have hdata : ∀ b, dataBytes e b (observe e.cpu (tr.map Prod.snd)) = [] := by
          intro b
          rw [hobs_split, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
            hpre_data b, hmid1_obs, hmid2_obs, hmid3_obs,
            no_access_dataBytes e b [(s9, i29), (s10, i32)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
            no_access_dataBytes e b [(s11, i34), (s12, i37)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
            no_access_dataBytes e b [(s13, i39), (s14, i42)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
            htail_data b]
          rfl
        have hcalls : calls e (observe e.cpu (tr.map Prod.snd)) = [] := by
          rw [hobs_split, calls_append, calls_append, calls_append, calls_append,
            hpre_calls, hmid1_obs, hmid2_obs, hmid3_obs,
            no_call_calls e [(s9, i29), (s10, i32)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
            no_call_calls e [(s11, i34), (s12, i37)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
            no_call_calls e [(s13, i39), (s14, i42)]
              (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp),
            htail_calls]
          rfl
        have hstk : stackUse e (observe e.cpu (tr.map Prod.snd)) = 8 := by
          apply stackUse_eq_of_const
          · rw [hobs_split]
            intro x hx
            rcases List.mem_append.mp hx with h1234 | h5
            · rcases List.mem_append.mp h1234 with h123 | h4
              · rcases List.mem_append.mp h123 with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · exact rsp_eq_stack8 e _ (hpre_rsp x h1)
                  · rw [hmid1_obs] at h2
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                    rcases h2 with rfl | rfl
                    · exact rsp_eq_stack8 e _ (hs9_pres .rsp (by simp [savedRegs]))
                    · exact rsp_eq_stack8 e _ (hs10_pres .rsp (by simp [savedRegs]))
                · rw [hmid2_obs] at h3
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
                  rcases h3 with rfl | rfl
                  · exact rsp_eq_stack8 e _ (hs11_pres .rsp (by simp [savedRegs]))
                  · exact rsp_eq_stack8 e _ (hs12_pres .rsp (by simp [savedRegs]))
              · rw [hmid3_obs] at h4
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
                rcases h4 with rfl | rfl
                · exact rsp_eq_stack8 e _ (hs13_pres .rsp (by simp [savedRegs]))
                · exact rsp_eq_stack8 e _ (by rw [hs14_regs]; exact hs13_pres .rsp (by simp [savedRegs]))
            · exact rsp_eq_stack8 e _ (htail_rsp x h5)
          · intro he; have := congrArg List.length he; simp [hobs_split, hpre_obs] at this
        refine ⟨f, tr, hfull_run, hclose, ?_, ?_, ⟨hf_rip, hf_rsp, hf_pres, ?_⟩, ?_⟩
        · unfold Lantern.Proofs.X86_64.Contract.project; dsimp only
          rw [hdata false, hdata true, hcalls, hstk, hf_mem, hmem_eq, hf_rax, hlen]
          simp [hlt, Status.OK]
        · rw [hlen]; unfold traceLen stepBound; simp [hov, hlow, hhigh]
        · rw [hf_df, hadm.direction]
        · apply okFlagMatches_of_ok
          · simpa [hrdi] using hlt
          · simpa [hrdi, hrsi, hrdx] using hf_rdx

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a _ ⟨hfix, hadm, hbound⟩
  obtain ⟨f, tr, hrun, hcl, hproj, hlen, hret, hflag⟩ := eval_fn e m a hfix hadm hbound
  refine ⟨⟨f, Lantern.Proofs.X86_64.Contract.project e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj'⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj', hproj]
  refine ⟨?_, hret, hflag⟩
  refine
    { result := ?_
      writes := fun _ hp => by cases hp
      reads := fun _ hp => by cases hp
      unchanged := fun _ _ _ _ => rfl
      rollback := fun _ _ hp => False.elim hp
      noFailedEffects := fun _ => rfl
      calls := fun _ hc => by cases hc
      stack := by dsimp only [spec, IsGasLimitTargetCompatible.spec, stackBound]; decide
      steps := by dsimp only; unfold traceLen stepBound; split; decide; split; decide; split <;> decide
      effects := rfl }
  dsimp only [spec, IsGasLimitTargetCompatible.spec]
  by_cases hlt : maxGasLimit a.parentGasLimit.toNat < 2 ^ 64
  · rw [result_ok hlt]; simp [hlt]
  · rw [result_overflow (by omega)]; simp [hlt]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ _ _ ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ _ _ hex1 hex2
  obtain ⟨tr1, hr1, hc1, hp1⟩ := hex1
  obtain ⟨tr2, hr2, hc2, hp2⟩ := hex2
  obtain ⟨f1', tr1', hrun1, hcl1, hproj1, _⟩ := eval_fn e₁ m₁ a hfix1 hadm1 hb1
  obtain ⟨f2', tr2', hrun2, hcl2, hproj2, _⟩ := eval_fn e₂ m₂ a hfix2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2 hc2
  rw [hp1, hp2, hproj1, hproj2]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨10000000, 10000000, 10000000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    ((((({} : Regs).set .rsp rsp).set .rdi a.parentGasLimit.toBitVec).set .rsi
      a.gasLimit.toBitVec).set .rdx a.targetGasLimit.toBitVec)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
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
  refine ⟨e, mem.read, a, trivial, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        dsimp only [argsList, IsGasLimitTargetCompatible.argsList] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        have hi' : i < 3 := by simpa [argsList, IsGasLimitTargetCompatible.argsList] using hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => omega
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        change (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : rsp + 8 - BitVec.ofNat 64 8 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by have plt := p.isLt; omega
        refine ⟨?_, False.elim, False.elim⟩
        change ¬(p - 0x1000#64).toNat < 67; bv_omega
      dataApart := fun _ h => False.elim h
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr hp, hp⟩
      readPerm := fun _ h => False.elim h
      writePerm := fun _ h => False.elim h }

end Lantern.X86_64.lantern_is_gas_limit_target_compatible
