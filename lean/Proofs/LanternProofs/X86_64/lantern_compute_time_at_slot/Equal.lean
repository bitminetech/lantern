import LanternReference.ComputeTimeAtSlot
import LanternModels.X86_64.lantern_compute_time_at_slotImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_compute_time_at_slot` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0) across all 8 forks (`phase0`..`gloas`),
both presets (`mainnet`, `minimal`), and all 3 supported OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_compute_time_at_slot

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_time_at_slot
open Lantern.Reference
open Lantern.Reference.ComputeTimeAtSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeTimeAtSlot.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 19

private theorem bytes0_size : bytes0.size = 64 := by decide

private abbrev i0  : Instr := ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩
private abbrev i3  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private abbrev i6  : Instr := ⟨.mov .d (.reg .r9) (.imm 1000#64), 6⟩
private abbrev i12 : Instr := ⟨.muldiv .mul .q (.reg .r9), 3⟩
private abbrev i15 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
private abbrev i18 : Instr := ⟨.jcc .e 7#64, 2⟩
private abbrev i20 : Instr := ⟨.mov .q (.reg .rax) (.imm 0xffffffffffffffff#64), 7⟩
private abbrev i27 : Instr := ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩
private abbrev i30 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
private abbrev i33 : Instr := ⟨.muldiv .mul .q (.mem { base := some .r8, disp := 0x78#64 }), 4⟩
private abbrev i37 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
private abbrev i40 : Instr := ⟨.jcc .ne 16#64, 2⟩
private abbrev i42 : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩
private abbrev i45 : Instr := ⟨.jcc .b 11#64, 2⟩
private abbrev i47 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private abbrev i49 : Instr := ⟨.muldiv .div .q (.reg .r9), 3⟩
private abbrev i52 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax), 3⟩
private abbrev i55 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i57 : Instr := ⟨.ret, 1⟩
private abbrev i58 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private abbrev i63 : Instr := ⟨.ret, 1⟩

def instrAt (off : Nat) : Option Instr :=
  match off with
  | 0  => some i0
  | 3  => some i3
  | 6  => some i6
  | 12 => some i12
  | 15 => some i15
  | 18 => some i18
  | 20 => some i20
  | 27 => some i27
  | 30 => some i30
  | 33 => some i33
  | 37 => some i37
  | 40 => some i40
  | 42 => some i42
  | 45 => some i45
  | 47 => some i47
  | 49 => some i49
  | 52 => some i52
  | 55 => some i55
  | 57 => some i57
  | 58 => some i58
  | 63 => some i63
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

private inductive Path where
  | ok
  | ovMul
  | ovAdd
  deriving DecidableEq

private def pathOf (m : Lantern.Reference.Memory) (a : Args) : Path :=
  if slotVal m a * slotDurationMs m a < 2 ^ 64 then
    if genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64 then
      .ok
    else
      .ovAdd
  else
    .ovMul

private def runTrace (e : Env) (sat : Bool) (path : Path) : List (Val × Instr) :=
  let p1 := [(e.base, i0), (e.base + 3#64, i3), (e.base + 6#64, i6),
    (e.base + 12#64, i12), (e.base + 15#64, i15), (e.base + 18#64, i18)] ++
    (if sat then [(e.base + 20#64, i20)] else [])
  let p2 := [(e.base + 27#64, i27), (e.base + 30#64, i30), (e.base + 33#64, i33),
    (e.base + 37#64, i37), (e.base + 40#64, i40)]
  let p3 := match path with
    | .ovMul => [(e.base + 58#64, i58), (e.base + 63#64, i63)]
    | .ovAdd => [(e.base + 42#64, i42), (e.base + 45#64, i45),
        (e.base + 58#64, i58), (e.base + 63#64, i63)]
    | .ok => [(e.base + 42#64, i42), (e.base + 45#64, i45), (e.base + 47#64, i47),
        (e.base + 49#64, i49), (e.base + 52#64, i52), (e.base + 55#64, i55), (e.base + 57#64, i57)]
  p1 ++ p2 ++ p3

private def expectedReads (e : Env) (a : Args) : List Lantern.Reference.Address :=
  ((DataAccess.addresses ⟨false, addr a.genesisTime, 8⟩ ++
    DataAccess.addresses ⟨false, addr a.slot, 8⟩ ++
    DataAccess.addresses ⟨false, addr (a.config + CONFIG_SLOT_DURATION_MS), 8⟩).filter
    fun p => !(decide (stack e p)) && !(decide (code e p)))

private def expectedWrites (e : Env) (a : Args) (path : Path) : List Lantern.Reference.Address :=
  if path = .ok then
    (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
      fun p => !(decide (stack e p)) && !(decide (code e p))
  else
    []

/-! ## Step Lemmas -/

private theorem run_cons {fetch : Cpu → Option Instr} {s s1 f : Cpu} {i : Instr} {pc : Val}
    {tr : List (Val × Instr)} (hlive : s.ms = none) (hfetch : fetch s = some i)
    (hpc : s.rip = pc) (hstep : s1 = X86.step i s) (hrest : Run fetch s1 tr f) :
    Run fetch s ((pc, i) :: tr) f := by
  subst hpc; subst hstep; exact .step hlive hfetch hrest

private theorem step_mov_q_reg (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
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

private theorem step_mov_q_mem0 (dst base : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.mem { base := some base }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get dst = s.mem.readSize .q (s.regs.get base) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst) (.mem { base := some base }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get base))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_d_imm (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get dst = Value.trunc .d v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .d (.reg dst) (.imm v), len⟩ s =
      (s.setReg .d dst (Value.trunc .d v)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Regs.get_set_same]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ dst g hg.symm]

private theorem step_mov_q_imm (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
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

private theorem step_mul_reg (src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get src
    let lo := s.regs.get .rax
    let s' := X86.step ⟨.muldiv .mul .q (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (Value.mulPair .q lo a).1 ∧
    s'.regs.get .rdx = (Value.mulPair .q lo a).2 ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.muldiv .mul .q (.reg src), len⟩ s =
      let a := s.regs.get src
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
          s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair .q pair.1 pair.2).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit, Flags.mulFlags]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx .rax (by decide)]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit]
  · intro g hrax hrdx
    simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx g hrdx.symm, regs_set_ne _ .rax g hrax.symm]

private theorem step_mul_mem (base : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.mem.readSize .q (s.regs.get base + disp)
    let lo := s.regs.get .rax
    let s' := X86.step ⟨.muldiv .mul .q (.mem { base := some base, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (Value.mulPair .q lo a).1 ∧
    s'.regs.get .rdx = (Value.mulPair .q lo a).2 ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.muldiv .mul .q (.mem { base := some base, disp := disp }), len⟩ s =
      let a := s.mem.readSize .q (s.regs.get base + disp)
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
          s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair .q pair.1 pair.2).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit, Flags.mulFlags]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx .rax (by decide)]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit]
  · intro g hrax hrdx
    simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx g hrdx.symm, regs_set_ne _ .rax g hrax.symm]

private theorem step_test_rdx (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i15 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.zf = (s.regs.get .rdx == 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i15 s =
      let res := Value.trunc .q (s.getReg .q .rdx &&& s.getReg .q .rdx)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.logic, Flags.fromResult,
    Value.isZero, getReg_q, trunc_q, BitVec.and_self]
  rfl

private theorem step_jcc_e (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.zf = true → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .e d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.zf then s.rip + 2#64 + d else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = true
  · have heq : X86.step ⟨.jcc .e d, 2⟩ s = s.setRip (s.rip + 2#64 + d) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hzf, Cpu.setRipChecked, hcan hzf, Cpu.setRip]
    rw [heq, hzf]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have heq : X86.step ⟨.jcc .e d, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hzf, Cpu.setRip]
    rw [heq, ite_eq_right hzf]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_ne (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.zf = false → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .ne d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if !s.flags.zf then s.rip + 2#64 + d else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = true
  · have heq : X86.step ⟨.jcc .ne d, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hzf, Cpu.setRip]
    rw [heq, hzf]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hzf_f : s.flags.zf = false := by cases h : s.flags.zf <;> simp_all
    have heq : X86.step ⟨.jcc .ne d, 2⟩ s = s.setRip (s.rip + 2#64 + d) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hzf_f, Cpu.setRipChecked, hcan hzf_f, Cpu.setRip]
    rw [heq, hzf_f]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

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

private theorem step_add_reg (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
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

private theorem step_xor_d_self (dst : GPR) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg dst) (.reg dst), 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get dst = 0#64 ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg dst) (.reg dst), 2⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d dst ^^^ s.getReg .d dst))
        s.undefBit.1 s.flags)).setReg .d dst
        (Value.trunc .d (s.getReg .d dst ^^^ s.getReg .d dst))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d dst ^^^ s.getReg .d dst) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ dst g hg.symm]

private theorem step_div_r9 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hr9 : s.regs.get .r9 ≠ 0#64) :
    let d := s.regs.get .r9
    let s' := X86.step i49 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / d.toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have hcnz : (s.regs.get .r9).toNat ≠ 0 := by
    intro h0; apply hr9; exact BitVec.eq_of_toNat_eq (by simpa using h0)
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .r9)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .r9).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .r9).toNat)) := by
    rw [hhi]
    change Value.divPairU .q 0#64 (s.getReg .q .rax) (s.getReg .q .r9) = _
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .r9).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .r9).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i49 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .r9)) with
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
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, regs_set_ne _ .rdx .rax (by decide)]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem step_store_rcx (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i52 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rcx) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i52 s =
      (s.writeMem .q (s.regs.get .rcx) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, ?_, rfl, rfl, fun _ => rfl⟩
  simp [Cpu.writeMem, getReg_q]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, 1⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem mem_writeSize_preserves_loaded (base : Val) (mem : Mem) (a : Nat) (v : Val)
    (ha : Fits a 8) (hloaded : bytesLoaded bytes0 base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bytes0.size)) :
    bytesLoaded bytes0 base (mem.writeSize .q (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged mem a v ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    have hk : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [bytes0_size]; decide)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    exact k.isLt

/-! ## Arithmetic Helpers -/

private theorem mulPair_hi_zero_iff (x y : BitVec 64) :
    ((Value.mulPair .q x y).2 == 0#64) = decide (x.toNat * y.toNat < 2 ^ 64) := by
  unfold Value.mulPair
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
  by_cases hlt : x.toNat * y.toNat < 2 ^ 64
  · have hz : (x.toNat * y.toNat) / 2 ^ 64 = 0 := Nat.div_eq_of_lt hlt
    simp [hlt, hbv.mpr hz]
  · have hpos : 0 < (x.toNat * y.toNat) / 2 ^ 64 := Nat.div_pos (by omega) (by decide)
    have hne : BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) ≠ 0#64 := fun h => by
      have := hbv.mp h; omega
    simp [hlt, hne]

private theorem mulPair_fst_toNat (x y : BitVec 64) (hlt : x.toNat * y.toNat < 2 ^ 64) :
    (Value.mulPair .q x y).1 = BitVec.ofNat 64 (x.toNat * y.toNat) := by
  unfold Value.mulPair
  rw [uval_q, uval_q]
  change BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) = _
  rw [Nat.mod_eq_of_lt hlt]

/-! ## Execution & Observation Proofs -/

private theorem exec_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m) :
    let sat := decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)
    ∃ s_1b l_pre,
      (∀ f tr1, Run e.fetch s_1b tr1 f → Run e.fetch e.cpu
        ([(e.cpu.rip, i0), (e.base + 3#64, i3), (e.base + 6#64, i6),
          (e.base + 12#64, i12), (e.base + 15#64, i15), (e.base + 18#64, i18)] ++
         (if sat then [(e.base + 20#64, i20)] else []) ++ tr1) f) ∧
      (∀ tr1, observe e.cpu
        ([i0, i3, i6, i12, i15, i18] ++ (if sat then [i20] else []) ++ tr1) =
        l_pre ++ observe s_1b tr1) ∧
      accessList l_pre = [⟨false, addr a.genesisTime, 8⟩] ∧
      calls e l_pre = [] ∧
      (∀ x ∈ l_pre, x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      s_1b.ms = none ∧
      s_1b.mem = e.cpu.mem ∧
      s_1b.rip = e.base + 27#64 ∧
      s_1b.flags.df = e.cpu.flags.df ∧
      s_1b.regs.get .rax = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) ∧
      s_1b.regs.get .r8 = addr a.config ∧
      s_1b.regs.get .r9 = 1000#64 ∧
      s_1b.regs.get .rsi = addr a.slot ∧
      s_1b.regs.get .rcx = addr a.out ∧
      s_1b.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, s_1b.regs.get g = e.cpu.regs.get g) := by
  have hg_fit := hent.2.1
  obtain ⟨htext, hfetch, hload_eq, hentry, _⟩ := hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_eq]; exact hadm.loaded
  have hlive := hadm.live
  have hrdi : e.cpu.regs.get .rdi = addr a.genesisTime := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.slot := hadm.argValues 1 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.config := hadm.argValues 2 (by simp [argsList])
  have hrcx : e.cpu.regs.get .rcx = addr a.out := hadm.argValues 3 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [hentry] using hadm.pc
  have hrip0' : e.cpu.rip = e.base + 0#64 := by simpa using hrip0
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hg_read : e.cpu.mem.readSize .q (addr a.genesisTime) = BitVec.ofNat 64 (genesisTimeVal m a) :=
    readSize_q_eq_ofNat_u64At e.cpu.mem m a.genesisTime hmem0 hg_fit
  have hg_nat : (BitVec.ofNat 64 (genesisTimeVal m a)).toNat = genesisTimeVal m a := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (ComputeTimeAtSlot.u64At_lt m a.genesisTime)
  -- Step 0: mov r8, rdx
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 0 i0 hload hrip0' (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_mov_q_reg .r8 .rdx 3 e.cpu hlive
  dsimp only [i0] at hs1_eq
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_r8, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0]
  have hs1_load : bytesLoaded bytes0 e.base s1.mem := hs1_mem ▸ hload
  have hs1_rdi : s1.regs.get .rdi = addr a.genesisTime := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = addr a.slot := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rcx : s1.regs.get .rcx = addr a.out := by rw [hs1_regs .rcx (by decide), hrcx]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide)]
  have hs1_r8' : s1.regs.get .r8 = addr a.config := by rw [hs1_r8, hrdx]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hne : g ≠ .r8 := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hs1_regs g hne
  -- Step 3: mov rax, [rdi]
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 3 i3 hs1_load hs1_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have hst2 := step_mov_q_mem0 .rax .rdi 3 s1 hs1_live
  dsimp only [i3] at hs2_eq
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem0, hs2_rip0, hs2_df, hs2_rax0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 6#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_load : bytesLoaded bytes0 e.base s2.mem := hs2_mem ▸ hload
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs2_rax0, hs1_mem, hs1_rdi, hg_read]
  have hs2_r8 : s2.regs.get .r8 = addr a.config := by rw [hs2_regs .r8 (by decide), hs1_r8']
  have hs2_rsi : s2.regs.get .rsi = addr a.slot := by rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rcx : s2.regs.get .rcx = addr a.out := by rw [hs2_regs .rcx (by decide), hs1_rcx]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hne : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g hne, hs1_cs g hg]
  -- Step 6: mov r9d, 1000
  have hf6 : e.fetch s2 = some i6 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 6 i6 hs2_load hs2_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i6 s2 := ⟨_, rfl⟩
  have hst3 := step_mov_d_imm .r9 1000#64 6 s2 hs2_live
  dsimp only [i6] at hs3_eq
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem0, hs3_rip0, hs3_df, hs3_r9_0, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 12#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_load : bytesLoaded bytes0 e.base s3.mem := hs3_mem ▸ hload
  have hs3_r9 : s3.regs.get .r9 = 1000#64 := by rw [hs3_r9_0]; decide
  have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (genesisTimeVal m a) := by
    rw [hs3_regs .rax (by decide), hs2_rax]
  have hs3_r8 : s3.regs.get .r8 = addr a.config := by rw [hs3_regs .r8 (by decide), hs2_r8]
  have hs3_rsi : s3.regs.get .rsi = addr a.slot := by rw [hs3_regs .rsi (by decide), hs2_rsi]
  have hs3_rcx : s3.regs.get .rcx = addr a.out := by rw [hs3_regs .rcx (by decide), hs2_rcx]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs .rsp (by decide), hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hne : g ≠ .r9 := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs3_regs g hne, hs2_cs g hg]
  -- Step 12: mul r9
  have hf12 : e.fetch s3 = some i12 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 12 i12 hs3_load hs3_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i12 s3 := ⟨_, rfl⟩
  have hst4 := step_mul_reg .r9 3 s3 hs3_live
  dsimp only [i12] at hs4_eq
  rw [← hs4_eq] at hst4
  obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df, hs4_rax0, hs4_rdx0, hs4_regs⟩ := hst4
  have hs4_rip : s4.rip = e.base + 15#64 := by
    rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_load : bytesLoaded bytes0 e.base s4.mem := hs4_mem ▸ hload
  have hs4_r8 : s4.regs.get .r8 = addr a.config := by rw [hs4_regs .r8 (by decide) (by decide), hs3_r8]
  have hs4_r9 : s4.regs.get .r9 = 1000#64 := by rw [hs4_regs .r9 (by decide) (by decide), hs3_r9]
  have hs4_rsi : s4.regs.get .rsi = addr a.slot := by rw [hs4_regs .rsi (by decide) (by decide), hs3_rsi]
  have hs4_rcx : s4.regs.get .rcx = addr a.out := by rw [hs4_regs .rcx (by decide) (by decide), hs3_rcx]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide) (by decide), hs3_rsp]
  have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
    have h1 : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs4_regs g h1 h2, hs3_cs g hg]
  -- Step 15: test rdx, rdx
  have hf15 : e.fetch s4 = some i15 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 15 i15 hs4_load hs4_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i15 s4 := ⟨_, rfl⟩
  have hst5 := step_test_rdx s4 hs4_live
  rw [← hs5_eq] at hst5
  obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_df, hs5_zf0, hs5_regs⟩ := hst5
  have hs5_rip : s5.rip = e.base + 18#64 := by
    rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem0, hs4_mem]
  have hs5_load : bytesLoaded bytes0 e.base s5.mem := hs5_mem ▸ hload
  have hs5_zf : s5.flags.zf = decide (genesisTimeVal m a * 1000 < 2 ^ 64) := by
    rw [hs5_zf0, hs4_rdx0, hs3_rax, hs3_r9, mulPair_hi_zero_iff, hg_nat]
    rfl
  have hs5_rax : s5.regs.get .rax = s4.regs.get .rax := by rw [hs5_regs]
  have hs5_r8 : s5.regs.get .r8 = addr a.config := by rw [hs5_regs, hs4_r8]
  have hs5_r9 : s5.regs.get .r9 = 1000#64 := by rw [hs5_regs, hs4_r9]
  have hs5_rsi : s5.regs.get .rsi = addr a.slot := by rw [hs5_regs, hs4_rsi]
  have hs5_rcx : s5.regs.get .rcx = addr a.out := by rw [hs5_regs, hs4_rcx]
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs, hs4_rsp]
  have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs5_regs, hs4_cs g hg]
  -- Step 18: jz +7
  have hf18 : e.fetch s5 = some i18 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 18 i18 hs5_load hs5_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  have hcan27 : canonical (s5.rip + 2#64 + 7#64) = true := by
    have h27 : s5.rip + 2#64 + 7#64 = e.base + BitVec.ofNat 64 27 := by
      rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h27]
    exact bytesLoaded_canonical_at hload 27 (by rw [bytes0_size]; decide)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i18 s5 := ⟨_, rfl⟩
  have hst6 := step_jcc_e 7#64 s5 hs5_live (fun _ => hcan27)
  dsimp only [i18] at hs6_eq
  rw [← hs6_eq] at hst6
  obtain ⟨hs6_live, hs6_mem0, hs6_rip0, hs6_df, hs6_regs⟩ := hst6
  have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_mem0, hs5_mem]
  have hs6_load : bytesLoaded bytes0 e.base s6.mem := hs6_mem ▸ hload
  have hs6_r8 : s6.regs.get .r8 = addr a.config := by rw [hs6_regs, hs5_r8]
  have hs6_r9 : s6.regs.get .r9 = 1000#64 := by rw [hs6_regs, hs5_r9]
  have hs6_rsi : s6.regs.get .rsi = addr a.slot := by rw [hs6_regs, hs5_rsi]
  have hs6_rcx : s6.regs.get .rcx = addr a.out := by rw [hs6_regs, hs5_rcx]
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs, hs5_rsp]
  have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs6_regs, hs5_cs g hg]
  have hacc0 : accessOf i0 e.cpu = [] := by simp [accessOf, dataAccesses, operandAccess]
  have hacc3 : accessOf i3 s1 = [⟨false, addr a.genesisTime, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs1_rdi]
  have hacc6 : accessOf i6 s2 = [] := by simp [accessOf, dataAccesses, operandAccess]
  have hacc12 : accessOf i12 s3 = [] := by simp [accessOf, dataAccesses, operandAccess]
  have hacc15 : accessOf i15 s4 = [] := by simp [accessOf, dataAccesses, operandAccess]
  have hacc18 : accessOf i18 s5 = [] := by simp [accessOf, dataAccesses]
  by_cases hc : genesisTimeVal m a * 1000 < 2 ^ 64
  · have hsat : decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) = false := decide_eq_false (by omega)
    have hzf_t : s5.flags.zf = true := by rw [hs5_zf]; exact decide_eq_true hc
    have hs6_rip : s6.rip = e.base + 27#64 := by
      rw [hs6_rip0, hzf_t, ite_eq_left rfl, hs5_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hgms_val : genesisTimeMsVal (genesisTimeVal m a) = genesisTimeVal m a * 1000 := by
      unfold genesisTimeMsVal; exact ite_eq_left hc
    have hmul_fst : (Value.mulPair .q (BitVec.ofNat 64 (genesisTimeVal m a)) 1000#64).1 =
        BitVec.ofNat 64 (genesisTimeVal m a * 1000) := by
      have h1000 : (1000#64 : Val).toNat = 1000 := rfl
      rw [mulPair_fst_toNat _ _ (by rw [hg_nat, h1000]; exact hc), hg_nat, h1000]
    have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
      rw [hs6_regs, hs5_rax, hs4_rax0, hs3_rax, hs3_r9, hmul_fst, hgms_val]
    refine ⟨s6, [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i12), (s4, i15), (s5, i18)],
      fun f tr1 hrun => ?_, fun tr1 => ?_, ?_, ?_, ?_, hs6_live, hs6_mem, hs6_rip,
      by rw [hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df], hs6_rax, hs6_r8, hs6_r9,
      hs6_rsi, hs6_rcx, hs6_rsp, hs6_cs⟩
    · simp only [hsat, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact run_cons hlive hf0 rfl hs1_eq
        (run_cons hs1_live hf3 hs1_rip hs2_eq
          (run_cons hs2_live hf6 hs2_rip hs3_eq
            (run_cons hs3_live hf12 hs3_rip hs4_eq
              (run_cons hs4_live hf15 hs4_rip hs5_eq
                (run_cons hs5_live hf18 hs5_rip hs6_eq hrun)))))
    · simp only [hsat, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        List.cons_append, List.nil_append, observe]
      rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq, ← hs6_eq]
    · simp [accessList, hacc0, hacc3, hacc6, hacc12, hacc15, hacc18]
    · apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact hs1_rsp
      · exact hs2_rsp
      · exact hs3_rsp
      · exact hs4_rsp
      · exact hs5_rsp
  · have hsat : decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) = true := decide_eq_true (by omega)
    have hzf_f : s5.flags.zf = false := by rw [hs5_zf]; exact decide_eq_false hc
    have hs6_rip : s6.rip = e.base + 20#64 := by
      rw [hs6_rip0, hzf_f, ite_eq_right (by decide), hs5_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hf20 : e.fetch s6 = some i20 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 20 i20 hs6_load hs6_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i20 s6 := ⟨_, rfl⟩
    have hst7 := step_mov_q_imm .rax 0xffffffffffffffff#64 7 s6 hs6_live
    dsimp only [i20] at hs7_eq
    rw [← hs7_eq] at hst7
    obtain ⟨hs7_live, hs7_mem0, hs7_rip0, hs7_df, hs7_rax0, hs7_regs⟩ := hst7
    have hs7_rip : s7.rip = e.base + 27#64 := by
      rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_mem0, hs6_mem]
    have hgms_val : genesisTimeMsVal (genesisTimeVal m a) = 2 ^ 64 - 1 := by
      unfold genesisTimeMsVal; exact ite_eq_right hc
    have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
      rw [hs7_rax0, hgms_val]
    have hs7_r8 : s7.regs.get .r8 = addr a.config := by rw [hs7_regs .r8 (by decide), hs6_r8]
    have hs7_r9 : s7.regs.get .r9 = 1000#64 := by rw [hs7_regs .r9 (by decide), hs6_r9]
    have hs7_rsi : s7.regs.get .rsi = addr a.slot := by rw [hs7_regs .rsi (by decide), hs6_rsi]
    have hs7_rcx : s7.regs.get .rcx = addr a.out := by rw [hs7_regs .rcx (by decide), hs6_rcx]
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_regs .rsp (by decide), hs6_rsp]
    have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hne : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs7_regs g hne, hs6_cs g hg]
    have hacc20 : accessOf i20 s6 = [] := by simp [accessOf, dataAccesses, operandAccess]
    refine ⟨s7, [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i12), (s4, i15), (s5, i18), (s6, i20)],
      fun f tr1 hrun => ?_, fun tr1 => ?_, ?_, ?_, ?_, hs7_live, hs7_mem, hs7_rip,
      by rw [hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df], hs7_rax, hs7_r8, hs7_r9,
      hs7_rsi, hs7_rcx, hs7_rsp, hs7_cs⟩
    · simp only [hsat, ↓reduceIte, List.cons_append, List.nil_append]
      exact run_cons hlive hf0 rfl hs1_eq
        (run_cons hs1_live hf3 hs1_rip hs2_eq
          (run_cons hs2_live hf6 hs2_rip hs3_eq
            (run_cons hs3_live hf12 hs3_rip hs4_eq
              (run_cons hs4_live hf15 hs4_rip hs5_eq
                (run_cons hs5_live hf18 hs5_rip hs6_eq
                  (run_cons hs6_live hf20 hs6_rip hs7_eq hrun))))))
    · simp only [hsat, ↓reduceIte, List.cons_append, List.nil_append, observe]
      rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq, ← hs6_eq, ← hs7_eq]
    · simp [accessList, hacc0, hacc3, hacc6, hacc12, hacc15, hacc18, hacc20]
    · apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact hs1_rsp
      · exact hs2_rsp
      · exact hs3_rsp
      · exact hs4_rsp
      · exact hs5_rsp
      · exact hs6_rsp

set_option maxHeartbeats 2000000 in
private theorem eval_fn_full (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    let sat := decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)
    let path := pathOf m a
    ∃ f, Run e.fetch e.cpu (runTrace e sat path) f ∧
      closes 0 (runTrace e sat path) = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f (runTrace e sat path)) ∧
      Returned e f ∧
      (project e f (runTrace e sat path)).reads = expectedReads e a ∧
      (project e f (runTrace e sat path)).writes = expectedWrites e a path ∧
      (project e f (runTrace e sat path)).calls = [] ∧
      (project e f (runTrace e sat path)).effects = [] ∧
      (project e f (runTrace e sat path)).steps = (runTrace e sat path).length := by
  have hg_fit := hent.2.1
  have hs_fit := hent.2.2.2.1
  have hcfg_fit := hent.2.2.2.2.2.1
  have hout_fit := hent.2.2.2.2.2.2.2.1
  have htext := hfix.1
  have hfetch := hfix.2.1
  have hload_eq := hfix.2.2.1
  have hentry := hfix.2.2.2.1
  have hlive := hadm.live
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_eq]; exact hadm.loaded
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hdf : e.cpu.flags.df = false := hadm.direction
  have hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true := hadm.returnCanonical
  have hs_read : e.cpu.mem.readSize .q (addr a.slot) = BitVec.ofNat 64 (slotVal m a) :=
    readSize_q_eq_ofNat_u64At e.cpu.mem m a.slot hmem0 hs_fit
  have hs_nat : (BitVec.ofNat 64 (slotVal m a)).toNat = slotVal m a := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (ComputeTimeAtSlot.u64At_lt m a.slot)
  have hdur_fit : Fits (a.config + CONFIG_SLOT_DURATION_MS) 8 := by
    unfold Fits CONFIG_SIZE at hcfg_fit; unfold Fits CONFIG_SLOT_DURATION_MS; omega
  have hdur_add : addr a.config + 0x78#64 = addr (a.config + CONFIG_SLOT_DURATION_MS) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : a.config < 2 ^ 64 := by unfold Fits CONFIG_SIZE at hcfg_fit; omega
    have h2 : a.config + 120 < 2 ^ 64 := by unfold Fits CONFIG_SIZE at hcfg_fit; omega
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
      CONFIG_SLOT_DURATION_MS]
  have hdur_read : e.cpu.mem.readSize .q (addr (a.config + CONFIG_SLOT_DURATION_MS)) =
      BitVec.ofNat 64 (slotDurationMs m a) :=
    readSize_q_eq_ofNat_u64At e.cpu.mem m (a.config + CONFIG_SLOT_DURATION_MS) hmem0 hdur_fit
  have hdur_nat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (ComputeTimeAtSlot.u64At_lt m (a.config + CONFIG_SLOT_DURATION_MS))
  have hgms_nat : (BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a))).toNat =
      genesisTimeMsVal (genesisTimeVal m a) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (genesisTimeMsVal_lt _)]
  have hrip0 : e.cpu.rip = e.base := by simpa [hentry] using hadm.pc
  obtain ⟨s_1b, l_pre, hpre, hobs_pre, hpre_reads, hpre_calls, hpre_rsp, hs1b_live, hs1b_mem,
    hs1b_rip, hs1b_df, hs1b_rax, hs1b_r8, hs1b_r9, hs1b_rsi, hs1b_rcx, hs1b_rsp, hs1b_cs⟩ :=
    exec_prefix e m a hent hfix hadm
  have hs1b_load : bytesLoaded bytes0 e.base s_1b.mem := hs1b_mem ▸ hload
  -- Step 27: mov r10, rax
  have hf27 : e.fetch s_1b = some i27 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 27 i27 hs1b_load hs1b_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i27 s_1b := ⟨_, rfl⟩
  have hst8 := step_mov_q_reg .r10 .rax 3 s_1b hs1b_live
  dsimp only [i27] at hs8_eq
  rw [← hs8_eq] at hst8
  obtain ⟨hs8_live, hs8_mem0, hs8_rip0, hs8_df, hs8_r10_0, hs8_regs⟩ := hst8
  have hs8_rip : s8.rip = e.base + 30#64 := by
    rw [hs8_rip0, hs1b_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_mem0, hs1b_mem]
  have hs8_load : bytesLoaded bytes0 e.base s8.mem := hs8_mem ▸ hload
  have hs8_r10 : s8.regs.get .r10 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs8_r10_0, hs1b_rax]
  have hs8_r8 : s8.regs.get .r8 = addr a.config := by rw [hs8_regs .r8 (by decide), hs1b_r8]
  have hs8_r9 : s8.regs.get .r9 = 1000#64 := by rw [hs8_regs .r9 (by decide), hs1b_r9]
  have hs8_rsi : s8.regs.get .rsi = addr a.slot := by rw [hs8_regs .rsi (by decide), hs1b_rsi]
  have hs8_rcx : s8.regs.get .rcx = addr a.out := by rw [hs8_regs .rcx (by decide), hs1b_rcx]
  have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_regs .rsp (by decide), hs1b_rsp]
  have hs8_cs : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hne : g ≠ .r10 := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs8_regs g hne, hs1b_cs g hg]
  -- Step 30: mov rax, [rsi]
  have hf30 : e.fetch s8 = some i30 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 30 i30 hs8_load hs8_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step i30 s8 := ⟨_, rfl⟩
  have hst9 := step_mov_q_mem0 .rax .rsi 3 s8 hs8_live
  dsimp only [i30] at hs9_eq
  rw [← hs9_eq] at hst9
  obtain ⟨hs9_live, hs9_mem0, hs9_rip0, hs9_df, hs9_rax0, hs9_regs⟩ := hst9
  have hs9_rip : s9.rip = e.base + 33#64 := by
    rw [hs9_rip0, hs8_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_mem0, hs8_mem]
  have hs9_load : bytesLoaded bytes0 e.base s9.mem := hs9_mem ▸ hload
  have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (slotVal m a) := by
    rw [hs9_rax0, hs8_mem, hs8_rsi, hs_read]
  have hs9_r8 : s9.regs.get .r8 = addr a.config := by rw [hs9_regs .r8 (by decide), hs8_r8]
  have hs9_r9 : s9.regs.get .r9 = 1000#64 := by rw [hs9_regs .r9 (by decide), hs8_r9]
  have hs9_r10 : s9.regs.get .r10 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs9_regs .r10 (by decide), hs8_r10]
  have hs9_rcx : s9.regs.get .rcx = addr a.out := by rw [hs9_regs .rcx (by decide), hs8_rcx]
  have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_regs .rsp (by decide), hs8_rsp]
  have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hne : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs9_regs g hne, hs8_cs g hg]
  -- Step 33: mulq 0x78(r8)
  have hf33 : e.fetch s9 = some i33 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 33 i33 hs9_load hs9_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Cpu, s10 = X86.step i33 s9 := ⟨_, rfl⟩
  have hst10 := step_mul_mem .r8 0x78#64 4 s9 hs9_live
  dsimp only [i33] at hs10_eq
  rw [← hs10_eq] at hst10
  obtain ⟨hs10_live, hs10_mem0, hs10_rip0, hs10_df, hs10_rax0, hs10_rdx0, hs10_regs⟩ := hst10
  have hs10_rip : s10.rip = e.base + 37#64 := by
    rw [hs10_rip0, hs9_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_mem0, hs9_mem]
  have hs10_load : bytesLoaded bytes0 e.base s10.mem := hs10_mem ▸ hload
  have hs10_r9 : s10.regs.get .r9 = 1000#64 := by rw [hs10_regs .r9 (by decide) (by decide), hs9_r9]
  have hs10_r10 : s10.regs.get .r10 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs10_regs .r10 (by decide) (by decide), hs9_r10]
  have hs10_rcx : s10.regs.get .rcx = addr a.out := by rw [hs10_regs .rcx (by decide) (by decide), hs9_rcx]
  have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs10_regs .rsp (by decide) (by decide), hs9_rsp]
  have hs10_cs : ∀ g ∈ sysvCalleeSaved, s10.regs.get g = e.cpu.regs.get g := fun g hg => by
    have h1 : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs10_regs g h1 h2, hs9_cs g hg]
  -- Step 37: test rdx, rdx
  have hf37 : e.fetch s10 = some i37 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 37 i37 hs10_load hs10_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Cpu, s11 = X86.step i15 s10 := ⟨_, rfl⟩
  have hst11 := step_test_rdx s10 hs10_live
  rw [← hs11_eq] at hst11
  obtain ⟨hs11_live, hs11_mem0, hs11_rip0, hs11_df, hs11_zf0, hs11_regs⟩ := hst11
  have hs11_rip : s11.rip = e.base + 40#64 := by
    rw [hs11_rip0, hs10_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11_mem0, hs10_mem]
  have hs11_load : bytesLoaded bytes0 e.base s11.mem := hs11_mem ▸ hload
  have hs11_zf : s11.flags.zf = decide (slotVal m a * slotDurationMs m a < 2 ^ 64) := by
    rw [hs11_zf0, hs10_rdx0, hs9_mem, hs9_r8, hdur_add, hdur_read, hs9_rax,
      mulPair_hi_zero_iff, hs_nat, hdur_nat]
  have hs11_rax : s11.regs.get .rax = s10.regs.get .rax := by rw [hs11_regs]
  have hs11_r9 : s11.regs.get .r9 = 1000#64 := by rw [hs11_regs, hs10_r9]
  have hs11_r10 : s11.regs.get .r10 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs11_regs, hs10_r10]
  have hs11_rcx : s11.regs.get .rcx = addr a.out := by rw [hs11_regs, hs10_rcx]
  have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs11_regs, hs10_rsp]
  have hs11_cs : ∀ g ∈ sysvCalleeSaved, s11.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs11_regs, hs10_cs g hg]
  -- Step 40: jnz +16
  have hf40 : e.fetch s11 = some i40 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 40 i40 hs11_load hs11_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  have hcan58 : canonical (s11.rip + 2#64 + 16#64) = true := by
    have h58 : s11.rip + 2#64 + 16#64 = e.base + BitVec.ofNat 64 58 := by
      rw [hs11_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h58]
    exact bytesLoaded_canonical_at hload 58 (by rw [bytes0_size]; decide)
  obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Cpu, s12 = X86.step i40 s11 := ⟨_, rfl⟩
  have hst12 := step_jcc_ne 16#64 s11 hs11_live (fun _ => hcan58)
  dsimp only [i40] at hs12_eq
  rw [← hs12_eq] at hst12
  obtain ⟨hs12_live, hs12_mem0, hs12_rip0, hs12_df, hs12_regs⟩ := hst12
  have hs12_mem : s12.mem = e.cpu.mem := by rw [hs12_mem0, hs11_mem]
  have hs12_load : bytesLoaded bytes0 e.base s12.mem := hs12_mem ▸ hload
  have hs12_r9 : s12.regs.get .r9 = 1000#64 := by rw [hs12_regs, hs11_r9]
  have hs12_r10 : s12.regs.get .r10 = BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
    rw [hs12_regs, hs11_r10]
  have hs12_rcx : s12.regs.get .rcx = addr a.out := by rw [hs12_regs, hs11_rcx]
  have hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs12_regs, hs11_rsp]
  have hs12_cs : ∀ g ∈ sysvCalleeSaved, s12.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs12_regs, hs11_cs g hg]
  have hacc27 : accessOf i27 s_1b = [] := by simp [accessOf, dataAccesses, operandAccess]
  have hacc30 : accessOf i30 s8 = [⟨false, addr a.slot, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs8_rsi]
  have hacc33 : accessOf i33 s9 = [⟨false, addr (a.config + CONFIG_SLOT_DURATION_MS), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs9_r8, hdur_add]
  have hacc37 : accessOf i37 s10 = [] := by simp [accessOf, dataAccesses, operandAccess]
  have hacc40 : accessOf i40 s11 = [] := by simp [accessOf, dataAccesses]
  have hin_reads : ∀ p ∈ expectedReads e a, spec.readable m a p := by
    intro p hp
    unfold expectedReads at hp
    rw [List.mem_filter, List.mem_append, List.mem_append] at hp
    rcases hp.1 with (hp1 | hp2) | hp3
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
      rcases hp1 with ⟨j, hj, rfl⟩
      exact Or.inl (within_of_add hg_fit hj)
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp2
      rcases hp2 with ⟨j, hj, rfl⟩
      exact Or.inr (Or.inl (within_of_add hs_fit hj))
    · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp3
      rcases hp3 with ⟨j, hj, rfl⟩
      rw [addr_add_nat _ j (by unfold Fits at hdur_fit; omega)]
      dsimp only [spec, ComputeTimeAtSlot.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdur_fit; omega)]
      unfold Fits CONFIG_SIZE at hcfg_fit
      unfold CONFIG_SLOT_DURATION_MS CONFIG_SIZE
      right; right; omega
  have hin_writes : ∀ p ∈ expectedWrites e a .ok, spec.writable m a p := by
    intro p hp
    unfold expectedWrites at hp
    simp only [↓reduceIte, List.mem_filter] at hp
    have hp1 := hp.1
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp1
    rcases hp1 with ⟨j, hj, rfl⟩
    exact within_of_add hout_fit hj
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hsb : spec.stackBound .x86_64 m a = 8 := rfl
  have hpre_w : ((accessList l_pre).filter (·.write == true)) = [] := by
    rw [hpre_reads]; rfl
  by_cases hmul : slotVal m a * slotDurationMs m a < 2 ^ 64
  · have hzf_t : s11.flags.zf = true := by rw [hs11_zf]; exact decide_eq_true hmul
    have hs12_rip : s12.rip = e.base + 42#64 := by
      rw [hs12_rip0, hzf_t]; simp [hs11_rip, BitVec.add_assoc]
    have hs12_rax : s12.regs.get .rax = BitVec.ofNat 64 (slotVal m a * slotDurationMs m a) := by
      rw [hs12_regs, hs11_rax, hs10_rax0, hs9_mem, hs9_r8, hdur_add, hdur_read, hs9_rax,
        mulPair_fst_toNat _ _ (by rw [hs_nat, hdur_nat]; exact hmul), hs_nat, hdur_nat]
    have hprod_nat : (BitVec.ofNat 64 (slotVal m a * slotDurationMs m a)).toNat =
        slotVal m a * slotDurationMs m a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul]
    -- Step 42: add rax, r10
    have hf42 : e.fetch s12 = some i42 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 42 i42 hs12_load hs12_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    obtain ⟨s13, hs13_eq⟩ : ∃ s13 : Cpu, s13 = X86.step i42 s12 := ⟨_, rfl⟩
    have hst13 := step_add_reg .rax .r10 3 s12 hs12_live
    dsimp only [i42] at hs13_eq
    rw [← hs13_eq] at hst13
    obtain ⟨hs13_live, hs13_mem0, hs13_rip0, hs13_df, hs13_cf0, hs13_rax0, hs13_regs⟩ := hst13
    have hs13_rip : s13.rip = e.base + 45#64 := by
      rw [hs13_rip0, hs12_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs13_mem : s13.mem = e.cpu.mem := by rw [hs13_mem0, hs12_mem]
    have hs13_load : bytesLoaded bytes0 e.base s13.mem := hs13_mem ▸ hload
    have hs13_cf : s13.flags.cf =
        decide (2 ^ 64 ≤ slotVal m a * slotDurationMs m a + genesisTimeMsVal (genesisTimeVal m a)) := by
      rw [hs13_cf0, hs12_rax, hs12_r10, hprod_nat, hgms_nat]
    have hs13_rax : s13.regs.get .rax =
        BitVec.ofNat 64 (slotVal m a * slotDurationMs m a) +
        BitVec.ofNat 64 (genesisTimeMsVal (genesisTimeVal m a)) := by
      rw [hs13_rax0, hs12_rax, hs12_r10]
    have hs13_r9 : s13.regs.get .r9 = 1000#64 := by rw [hs13_regs .r9 (by decide), hs12_r9]
    have hs13_rcx : s13.regs.get .rcx = addr a.out := by rw [hs13_regs .rcx (by decide), hs12_rcx]
    have hs13_rsp : s13.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs13_regs .rsp (by decide), hs12_rsp]
    have hs13_cs : ∀ g ∈ sysvCalleeSaved, s13.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hne : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs13_regs g hne, hs12_cs g hg]
    -- Step 45: jc +11
    have hf45 : e.fetch s13 = some i45 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 45 i45 hs13_load hs13_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    have hcan58' : canonical (s13.rip + 2#64 + 11#64) = true := by
      have h58 : s13.rip + 2#64 + 11#64 = e.base + BitVec.ofNat 64 58 := by
        rw [hs13_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      rw [h58]
      exact bytesLoaded_canonical_at hload 58 (by rw [bytes0_size]; decide)
    obtain ⟨s14, hs14_eq⟩ : ∃ s14 : Cpu, s14 = X86.step i45 s13 := ⟨_, rfl⟩
    have hst14 := step_jcc_b 11#64 s13 hs13_live (fun _ => hcan58')
    dsimp only [i45] at hs14_eq
    rw [← hs14_eq] at hst14
    obtain ⟨hs14_live, hs14_mem0, hs14_rip0, hs14_df, hs14_regs⟩ := hst14
    have hs14_mem : s14.mem = e.cpu.mem := by rw [hs14_mem0, hs13_mem]
    have hs14_load : bytesLoaded bytes0 e.base s14.mem := hs14_mem ▸ hload
    have hs14_rax : s14.regs.get .rax = s13.regs.get .rax := by rw [hs14_regs]
    have hs14_r9 : s14.regs.get .r9 = 1000#64 := by rw [hs14_regs, hs13_r9]
    have hs14_rcx : s14.regs.get .rcx = addr a.out := by rw [hs14_regs, hs13_rcx]
    have hs14_rsp : s14.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs14_regs, hs13_rsp]
    have hs14_cs : ∀ g ∈ sysvCalleeSaved, s14.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs14_regs, hs13_cs g hg]
    have hacc42 : accessOf i42 s12 = [] := by simp [accessOf, dataAccesses, operandAccess]
    have hacc45 : accessOf i45 s13 = [] := by simp [accessOf, dataAccesses]
    by_cases hadd : genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a < 2 ^ 64
    · have hpath_eq : pathOf m a = .ok := by unfold pathOf; rw [ite_eq_left hmul, ite_eq_left hadd]
      have hcf_f : s13.flags.cf = false := by rw [hs13_cf]; exact decide_eq_false (by omega)
      have hs14_rip : s14.rip = e.base + 47#64 := by
        rw [hs14_rip0, hcf_f, ite_eq_right (by decide), hs13_rip, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      -- Step 47: xor edx, edx
      have hf47 : e.fetch s14 = some i47 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ _ _ 47 i47 hs14_load hs14_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
      obtain ⟨s15, hs15_eq⟩ : ∃ s15 : Cpu, s15 = X86.step i47 s14 := ⟨_, rfl⟩
      have hst15 := step_xor_d_self .rdx s14 hs14_live
      dsimp only [i47] at hs15_eq
      rw [← hs15_eq] at hst15
      obtain ⟨hs15_live, hs15_mem0, hs15_rip0, hs15_df, hs15_rdx, hs15_regs⟩ := hst15
      have hs15_rip : s15.rip = e.base + 49#64 := by
        rw [hs15_rip0, hs14_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs15_mem : s15.mem = e.cpu.mem := by rw [hs15_mem0, hs14_mem]
      have hs15_load : bytesLoaded bytes0 e.base s15.mem := hs15_mem ▸ hload
      have hs15_rax : s15.regs.get .rax = s13.regs.get .rax := by rw [hs15_regs .rax (by decide), hs14_rax]
      have hs15_r9 : s15.regs.get .r9 = 1000#64 := by rw [hs15_regs .r9 (by decide), hs14_r9]
      have hs15_rcx : s15.regs.get .rcx = addr a.out := by rw [hs15_regs .rcx (by decide), hs14_rcx]
      have hs15_rsp : s15.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs15_regs .rsp (by decide), hs14_rsp]
      have hs15_cs : ∀ g ∈ sysvCalleeSaved, s15.regs.get g = e.cpu.regs.get g := fun g hg => by
        have hne : g ≠ .rdx := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs15_regs g hne, hs14_cs g hg]
      -- Step 49: div r9
      have hf49 : e.fetch s15 = some i49 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ _ _ 49 i49 hs15_load hs15_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
      have hs15_r9_nz : s15.regs.get .r9 ≠ 0#64 := by rw [hs15_r9]; decide
      obtain ⟨s16, hs16_eq⟩ : ∃ s16 : Cpu, s16 = X86.step i49 s15 := ⟨_, rfl⟩
      have hst16 := step_div_r9 s15 hs15_live hs15_rdx hs15_r9_nz
      rw [← hs16_eq] at hst16
      obtain ⟨hs16_live, hs16_mem0, hs16_rip0, hs16_df, hs16_rax0, hs16_regs⟩ := hst16
      have hs16_rip : s16.rip = e.base + 52#64 := by
        rw [hs16_rip0, hs15_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs16_mem : s16.mem = e.cpu.mem := by rw [hs16_mem0, hs15_mem]
      have hs16_load : bytesLoaded bytes0 e.base s16.mem := hs16_mem ▸ hload
      have hsum_nat : (s13.regs.get .rax).toNat =
          genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a := by
        rw [hs13_rax, BitVec.toNat_add, hprod_nat, hgms_nat,
          Nat.mod_eq_of_lt (by omega : slotVal m a * slotDurationMs m a + genesisTimeMsVal (genesisTimeVal m a) < 2 ^ 64)]
        omega
      have hs16_rax : s16.regs.get .rax =
          BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000) := by
        rw [hs16_rax0, hs15_rax, hs15_r9, hsum_nat]; rfl
      have hs16_rcx : s16.regs.get .rcx = addr a.out := by
        rw [hs16_regs .rcx (by decide) (by decide), hs15_rcx]
      have hs16_rsp : s16.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs16_regs .rsp (by decide) (by decide), hs15_rsp]
      have hs16_cs : ∀ g ∈ sysvCalleeSaved, s16.regs.get g = e.cpu.regs.get g := fun g hg => by
        have h1 : g ≠ .rax := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h2 : g ≠ .rdx := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs16_regs g h1 h2, hs15_cs g hg]
      -- Step 52: mov [rcx], rax
      have hf52 : e.fetch s16 = some i52 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ _ _ 52 i52 hs16_load hs16_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
      obtain ⟨s17, hs17_eq⟩ : ∃ s17 : Cpu, s17 = X86.step i52 s16 := ⟨_, rfl⟩
      have hst17 := step_store_rcx s16 hs16_live
      rw [← hs17_eq] at hst17
      obtain ⟨hs17_live, hs17_mem0, hs17_rip0, hs17_df, hs17_regs⟩ := hst17
      have hs17_rip : s17.rip = e.base + 55#64 := by
        rw [hs17_rip0, hs16_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs17_mem : s17.mem =
          e.cpu.mem.writeSize .q (addr a.out)
            (BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000)) := by
        rw [hs17_mem0, hs16_mem, hs16_rcx, hs16_rax]
      have hapart_code : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < bytes0.size) := by
        intro q hq hc
        exact hadm.dataApart q hq (by change (q - e.base).toNat < e.textSize; rw [htext]; exact hc)
      have hs17_load : bytesLoaded bytes0 e.base s17.mem := by
        rw [hs17_mem]
        exact mem_writeSize_preserves_loaded e.base e.cpu.mem a.out _ hout_fit hload hapart_code
      have hs17_rsp : s17.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs17_regs, hs16_rsp]
      have hs17_cs : ∀ g ∈ sysvCalleeSaved, s17.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs17_regs, hs16_cs g hg]
      -- Step 55: xor eax, eax
      have hf55 : e.fetch s17 = some i55 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ _ _ 55 i55 hs17_load hs17_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
      obtain ⟨s18, hs18_eq⟩ : ∃ s18 : Cpu, s18 = X86.step i55 s17 := ⟨_, rfl⟩
      have hst18 := step_xor_d_self .rax s17 hs17_live
      dsimp only [i55] at hs18_eq
      rw [← hs18_eq] at hst18
      obtain ⟨hs18_live, hs18_mem0, hs18_rip0, hs18_df, hs18_rax, hs18_regs⟩ := hst18
      have hs18_rip : s18.rip = e.base + 57#64 := by
        rw [hs18_rip0, hs17_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs18_mem : s18.mem = s17.mem := hs18_mem0
      have hs18_load : bytesLoaded bytes0 e.base s18.mem := hs18_mem ▸ hs17_load
      have hs18_rsp : s18.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs18_regs .rsp (by decide), hs17_rsp]
      have hs18_cs : ∀ g ∈ sysvCalleeSaved, s18.regs.get g = e.cpu.regs.get g := fun g hg => by
        have hne : g ≠ .rax := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs18_regs g hne, hs17_cs g hg]
      -- Step 57: ret
      have hf57 : e.fetch s18 = some i57 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ _ _ 57 i57 hs18_load hs18_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
      have hret_mem : s18.mem.readSize .q (s18.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hs18_rsp, hs18_mem, hs17_mem]
        have hnw : ∀ j, j < 8 → ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro j hj hw
          have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
            unfold stack stackLow
            rw [hbound]
            change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
            rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp),
              BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
            exact hj
          exact (hadm.stackApart _ hst).2.2 hw
        unfold Mem.readSize Size.bytes
        have hfn : ∀ (k : Nat) (p : Val), (∀ j, j < k → ¬Within a.out 8 (p + BitVec.ofNat 64 j)) →
            (e.cpu.mem.writeSize .q (addr a.out)
              (BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000))).readN p k =
            e.cpu.mem.readN p k := by
          intro k
          induction k with
          | zero => intro p _; rfl
          | succ k ih =>
            intro p hp
            unfold Mem.readN
            have h0 : ¬Within a.out 8 p := by simpa using hp 0 (by omega)
            have hread0 := writeSize_q_unchanged e.cpu.mem a.out
              (BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000))
              hout_fit p h0
            have hk : ∀ j, j < k → ¬Within a.out 8 ((p + 1) + BitVec.ofNat 64 j) := by
              intro j hj
              have := hp (j + 1) (by omega)
              have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
              rwa [← heq]
            rw [hread0, ih (p + 1) hk]
        exact hfn 8 (e.cpu.regs.get .rsp) hnw
      have hs18_can : canonical (s18.mem.readSize .q (s18.regs.get .rsp)) = true := by
        rw [hret_mem]; exact hretcan
      obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i57 s18 := ⟨_, rfl⟩
      have hstf := step_ret s18 hs18_live hs18_can
      dsimp only [i57] at hf_eq
      rw [← hf_eq] at hstf
      obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
      have htr_tail :=
        run_cons hs1b_live hf27 hs1b_rip hs8_eq
          (run_cons hs8_live hf30 hs8_rip hs9_eq
            (run_cons hs9_live hf33 hs9_rip hs10_eq
              (run_cons hs10_live hf37 hs10_rip hs11_eq
                (run_cons hs11_live hf40 hs11_rip hs12_eq
                  (run_cons hs12_live hf42 hs12_rip hs13_eq
                    (run_cons hs13_live hf45 hs13_rip hs14_eq
                      (run_cons hs14_live hf47 hs14_rip hs15_eq
                        (run_cons hs15_live hf49 hs15_rip hs16_eq
                          (run_cons hs16_live hf52 hs16_rip hs17_eq
                            (run_cons hs17_live hf55 hs17_rip hs18_eq
                              (run_cons hs18_live hf57 hs18_rip hf_eq (.nil f))))))))))))
      have hrun := hpre f _ htr_tail
      have htr_shape :
          ([(e.cpu.rip, i0), (e.base + 3#64, i3), (e.base + 6#64, i6),
            (e.base + 12#64, i12), (e.base + 15#64, i15), (e.base + 18#64, i18)] ++
           (if decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) then [(e.base + 20#64, i20)] else []) ++
           [(e.base + 27#64, i27), (e.base + 30#64, i30), (e.base + 33#64, i33),
            (e.base + 37#64, i37), (e.base + 40#64, i40), (e.base + 42#64, i42),
            (e.base + 45#64, i45), (e.base + 47#64, i47), (e.base + 49#64, i49),
            (e.base + 52#64, i52), (e.base + 55#64, i55), (e.base + 57#64, i57)]) =
          runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a) := by
        rw [hrip0, hpath_eq]; unfold runTrace
        cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;> rfl
      have htr_snd : (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a)).map Prod.snd =
          [i0, i3, i6, i12, i15, i18] ++
          (if decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) then [i20] else []) ++
          [i27, i30, i33, i37, i40, i42, i45, i47, i49, i52, i55, i57] := by
        rw [hpath_eq]
        cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;> rfl
      have hacc47 : accessOf i47 s14 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have hacc49 : accessOf i49 s15 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have hacc52 : accessOf i52 s16 = [⟨true, addr a.out, 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs16_rcx]
      have hacc55 : accessOf i55 s17 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have hacc57 : accessOf i57 s18 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        simp [accessOf, dataAccesses, hs18_rsp]
      have hret_filt := ret_accesses_filtered e s18 i57 rfl (by rw [hbound, hsb]; decide)
        (by rw [hbound, hsb]; decide) hs18_rsp
      have hobs_tail : observe s_1b [i27, i30, i33, i37, i40, i42, i45, i47, i49, i52, i55, i57] =
          [(s_1b, i27), (s8, i30), (s9, i33), (s10, i37), (s11, i40), (s12, i42),
           (s13, i45), (s14, i47), (s15, i49), (s16, i52), (s17, i55), (s18, i57)] := by
        simp only [observe, hs8_eq, hs9_eq, hs10_eq, hs11_eq, hs12_eq, hs13_eq,
          hs14_eq, hs15_eq, hs16_eq, hs17_eq, hs18_eq]
      have hreads_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).reads =
          expectedReads e a := by
        dsimp only [project]
        rw [htr_snd, hobs_pre, hobs_tail]
        have hsp := hret_filt.1
        rw [hacc57] at hsp
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
        unfold dataBytes accessList expectedReads
        unfold accessList at hpre_reads
        rw [List.flatMap_append, hpre_reads]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hacc27, hacc30, hacc33, hacc37, hacc40, hacc42, hacc45, hacc47, hacc49, hacc52, hacc55, hacc57]
        simp [hsp, List.filter_append, List.append_assoc]
      have hwrites_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).writes =
          expectedWrites e a (pathOf m a) := by
        dsimp only [project]
        rw [htr_snd, hobs_pre, hobs_tail]
        unfold dataBytes expectedWrites accessList
        unfold accessList at hpre_w
        rw [hpath_eq, ite_eq_left rfl, List.flatMap_append, List.filter_append, hpre_w, List.nil_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hacc27, hacc30, hacc33, hacc37, hacc40, hacc42, hacc45, hacc47, hacc49, hacc52, hacc55, hacc57]
        simp
      have hcalls_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).calls = [] := by
        dsimp only [project]
        rw [htr_snd, hobs_pre, hobs_tail, calls_append, hpre_calls, List.nil_append]
        apply calls_eq_nil_of_no_call
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hstack_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).stack ≤
          spec.stackBound .x86_64 m a := by
        dsimp only [project]
        rw [htr_snd, hobs_pre, hobs_tail, hsb]
        apply stackUse_le_of_all
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx1 | hx2
        · rw [hpre_rsp x hx1, h8]; decide
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          rcases hx2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only <;>
            (first | rw [hs1b_rsp, h8] | rw [hs8_rsp, h8] | rw [hs9_rsp, h8] |
              rw [hs10_rsp, h8] | rw [hs11_rsp, h8] | rw [hs12_rsp, h8] |
              rw [hs13_rsp, h8] | rw [hs14_rsp, h8] | rw [hs15_rsp, h8] |
              rw [hs16_rsp, h8] | rw [hs17_rsp, h8] | rw [hs18_rsp, h8]) <;> decide
      have hsteps_le : (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a)).length ≤ stepBound m a := by
        rw [hpath_eq]; unfold runTrace stepBound
        cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;> simp
      have hdiv_lt : (genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000 < 2 ^ 64 := by
        omega
      refine ⟨f, ?_, ?_, ?_, ?_, hreads_eq, hwrites_eq, hcalls_eq, rfl, rfl⟩
      · rw [← htr_shape]; exact hrun
      · unfold runTrace; rw [hpath_eq]
        cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;>
          simp [closes, isReturn, isCall]
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hstack_eq, hsteps_le, rfl⟩
        · dsimp only [spec, ComputeTimeAtSlot.spec]
          rw [result_ok hmul hadd]
          dsimp only [project]
          refine ⟨?_, ⟨hdiv_lt, ?_⟩⟩
          · rw [hf_regs .rax (by decide), hs18_rax]; rfl
          · rw [hf_mem, hs18_mem, hs17_mem]
            change readLE (e.cpu.mem.writeN (addr a.out)
              (BitVec.ofNat 64 ((genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000)) 8).read a.out 8 =
              (genesisTimeMsVal (genesisTimeVal m a) + slotVal m a * slotDurationMs m a) / 1000
            rw [readLE_write8 e.cpu.mem a.out _ hout_fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt]
        · intro p hp; rw [hwrites_eq, hpath_eq] at hp; exact Or.inl (hin_writes p hp)
        · intro p hp; rw [hreads_eq] at hp; exact Or.inl (hin_reads p hp)
        · intro p hnw _ _
          dsimp only [spec, ComputeTimeAtSlot.spec, writable] at hnw
          dsimp only [project]
          rw [hf_mem, hs18_mem, hs17_mem, writeSize_q_unchanged e.cpu.mem a.out _ hout_fit p hnw, hmem0]
        · intro _ p hst; cases hst
        · intro _; rfl
        · intro c hc; rw [hcalls_eq] at hc; cases hc
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hf_rip, hret_mem]
        · rw [hf_rsp_val, hs18_rsp]
        · intro g hg
          have hg' : g ≠ .rsp := by
            simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hf_regs g hg', hs18_cs g hg]
        · rw [hf_df, hs18_df, hs17_df, hs16_df, hs15_df, hs14_df, hs13_df, hs12_df,
            hs11_df, hs10_df, hs9_df, hs8_df, hs1b_df, hdf]
    · -- Overflow at add (`2 ^ 64 ≤ genesisTimeMsVal + slot * dur`)
      have hpath_eq : pathOf m a = .ovAdd := by unfold pathOf; rw [ite_eq_left hmul, ite_eq_right hadd]
      have hcf_t : s13.flags.cf = true := by rw [hs13_cf]; exact decide_eq_true (by omega)
      have hs14_rip : s14.rip = e.base + 58#64 := by
        rw [hs14_rip0, hcf_t, ite_eq_left rfl, hs13_rip, BitVec.add_assoc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      -- Step 58: mov eax, 4
      have hf58 : e.fetch s14 = some i58 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ _ _ 58 i58 hs14_load hs14_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
      obtain ⟨s15, hs15_eq⟩ : ∃ s15 : Cpu, s15 = X86.step i58 s14 := ⟨_, rfl⟩
      have hst15 := step_mov_d_imm .rax 4#64 5 s14 hs14_live
      dsimp only [i58] at hs15_eq
      rw [← hs15_eq] at hst15
      obtain ⟨hs15_live, hs15_mem0, hs15_rip0, hs15_df, hs15_rax0, hs15_regs⟩ := hst15
      have hs15_rip : s15.rip = e.base + 63#64 := by
        rw [hs15_rip0, hs14_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs15_mem : s15.mem = e.cpu.mem := by rw [hs15_mem0, hs14_mem]
      have hs15_load : bytesLoaded bytes0 e.base s15.mem := hs15_mem ▸ hload
      have hs15_rax : s15.regs.get .rax = 4#64 := by rw [hs15_rax0]; decide
      have hs15_rsp : s15.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs15_regs .rsp (by decide), hs14_rsp]
      have hs15_cs : ∀ g ∈ sysvCalleeSaved, s15.regs.get g = e.cpu.regs.get g := fun g hg => by
        have hne : g ≠ .rax := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs15_regs g hne, hs14_cs g hg]
      -- Step 63: ret
      have hf63 : e.fetch s15 = some i63 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ _ _ 63 i63 hs15_load hs15_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
      have hs15_can : canonical (s15.mem.readSize .q (s15.regs.get .rsp)) = true := by
        rw [hs15_mem, hs15_rsp]; exact hretcan
      obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i63 s15 := ⟨_, rfl⟩
      have hstf := step_ret s15 hs15_live hs15_can
      dsimp only [i63] at hf_eq
      rw [← hf_eq] at hstf
      obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
      have htr_tail :=
        run_cons hs1b_live hf27 hs1b_rip hs8_eq
          (run_cons hs8_live hf30 hs8_rip hs9_eq
            (run_cons hs9_live hf33 hs9_rip hs10_eq
              (run_cons hs10_live hf37 hs10_rip hs11_eq
                (run_cons hs11_live hf40 hs11_rip hs12_eq
                  (run_cons hs12_live hf42 hs12_rip hs13_eq
                    (run_cons hs13_live hf45 hs13_rip hs14_eq
                      (run_cons hs14_live hf58 hs14_rip hs15_eq
                        (run_cons hs15_live hf63 hs15_rip hf_eq (.nil f)))))))))
      have hrun := hpre f _ htr_tail
      have htr_shape :
          ([(e.cpu.rip, i0), (e.base + 3#64, i3), (e.base + 6#64, i6),
            (e.base + 12#64, i12), (e.base + 15#64, i15), (e.base + 18#64, i18)] ++
           (if decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) then [(e.base + 20#64, i20)] else []) ++
           [(e.base + 27#64, i27), (e.base + 30#64, i30), (e.base + 33#64, i33),
            (e.base + 37#64, i37), (e.base + 40#64, i40), (e.base + 42#64, i42),
            (e.base + 45#64, i45), (e.base + 58#64, i58), (e.base + 63#64, i63)]) =
          runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a) := by
        rw [hrip0, hpath_eq]; unfold runTrace
        cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;> rfl
      have htr_snd : (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a)).map Prod.snd =
          [i0, i3, i6, i12, i15, i18] ++
          (if decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) then [i20] else []) ++
          [i27, i30, i33, i37, i40, i42, i45, i58, i63] := by
        rw [hpath_eq]
        cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;> rfl
      have hacc58 : accessOf i58 s14 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have hacc63 : accessOf i63 s15 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        simp [accessOf, dataAccesses, hs15_rsp]
      have hret_filt := ret_accesses_filtered e s15 i63 rfl (by rw [hbound, hsb]; decide)
        (by rw [hbound, hsb]; decide) hs15_rsp
      have hobs_tail : observe s_1b [i27, i30, i33, i37, i40, i42, i45, i58, i63] =
          [(s_1b, i27), (s8, i30), (s9, i33), (s10, i37), (s11, i40), (s12, i42),
           (s13, i45), (s14, i58), (s15, i63)] := by
        simp only [observe, hs8_eq, hs9_eq, hs10_eq, hs11_eq, hs12_eq, hs13_eq,
          hs14_eq, hs15_eq]
      have hreads_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).reads =
          expectedReads e a := by
        dsimp only [project]
        rw [htr_snd, hobs_pre, hobs_tail]
        have hsp := hret_filt.1
        rw [hacc63] at hsp
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
        unfold dataBytes accessList expectedReads
        unfold accessList at hpre_reads
        rw [List.flatMap_append, hpre_reads]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hacc27, hacc30, hacc33, hacc37, hacc40, hacc42, hacc45, hacc58, hacc63]
        simp [hsp, List.filter_append, List.append_assoc]
      have hwrites_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).writes =
          expectedWrites e a (pathOf m a) := by
        dsimp only [project]
        rw [htr_snd, hobs_pre, hobs_tail]
        unfold dataBytes expectedWrites accessList
        unfold accessList at hpre_w
        rw [hpath_eq, ite_eq_right (by decide), List.flatMap_append, List.filter_append, hpre_w, List.nil_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hacc27, hacc30, hacc33, hacc37, hacc40, hacc42, hacc45, hacc58, hacc63]
        simp
      have hcalls_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).calls = [] := by
        dsimp only [project]
        rw [htr_snd, hobs_pre, hobs_tail, calls_append, hpre_calls, List.nil_append]
        apply calls_eq_nil_of_no_call
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hstack_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).stack ≤
          spec.stackBound .x86_64 m a := by
        dsimp only [project]
        rw [htr_snd, hobs_pre, hobs_tail, hsb]
        apply stackUse_le_of_all
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx1 | hx2
        · rw [hpre_rsp x hx1, h8]; decide
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          rcases hx2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only <;>
            (first | rw [hs1b_rsp, h8] | rw [hs8_rsp, h8] | rw [hs9_rsp, h8] |
              rw [hs10_rsp, h8] | rw [hs11_rsp, h8] | rw [hs12_rsp, h8] |
              rw [hs13_rsp, h8] | rw [hs14_rsp, h8] | rw [hs15_rsp, h8]) <;> decide
      have hsteps_le : (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a)).length ≤ stepBound m a := by
        rw [hpath_eq]; unfold runTrace stepBound
        cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;> simp
      refine ⟨f, ?_, ?_, ?_, ?_, hreads_eq, hwrites_eq, hcalls_eq, rfl, rfl⟩
      · rw [← htr_shape]; exact hrun
      · unfold runTrace; rw [hpath_eq]
        cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;>
          simp [closes, isReturn, isCall]
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hstack_eq, hsteps_le, rfl⟩
        · dsimp only [spec, ComputeTimeAtSlot.spec]
          rw [result_overflow (Or.inr (by omega))]
          dsimp only [project, Status.INVALID_OVERFLOW]
          rw [hf_regs .rax (by decide), hs15_rax]; rfl
        · intro p hp; rw [hwrites_eq] at hp; unfold expectedWrites at hp; rw [hpath_eq] at hp; cases hp
        · intro p hp; rw [hreads_eq] at hp; exact Or.inl (hin_reads p hp)
        · intro p _ _ _; dsimp only [project]; rw [hf_mem, hs15_mem, hmem0]
        · intro _ p hst; cases hst
        · intro _; rfl
        · intro c hc; rw [hcalls_eq] at hc; cases hc
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hf_rip, hs15_mem, hs15_rsp]
        · rw [hf_rsp_val, hs15_rsp]
        · intro g hg
          have hg' : g ≠ .rsp := by
            simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hf_regs g hg', hs15_cs g hg]
        · rw [hf_df, hs15_df, hs14_df, hs13_df, hs12_df, hs11_df, hs10_df, hs9_df, hs8_df, hs1b_df, hdf]
  · -- Overflow at mul (`2 ^ 64 ≤ slot * dur`)
    have hpath_eq : pathOf m a = .ovMul := by unfold pathOf; rw [ite_eq_right hmul]
    have hzf_f : s11.flags.zf = false := by rw [hs11_zf]; exact decide_eq_false hmul
    have hs12_rip : s12.rip = e.base + 58#64 := by
      rw [hs12_rip0, hzf_f]; simp [hs11_rip, BitVec.add_assoc]
    -- Step 58: mov eax, 4
    have hf58 : e.fetch s12 = some i58 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 58 i58 hs12_load hs12_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    obtain ⟨s13, hs13_eq⟩ : ∃ s13 : Cpu, s13 = X86.step i58 s12 := ⟨_, rfl⟩
    have hst13 := step_mov_d_imm .rax 4#64 5 s12 hs12_live
    dsimp only [i58] at hs13_eq
    rw [← hs13_eq] at hst13
    obtain ⟨hs13_live, hs13_mem0, hs13_rip0, hs13_df, hs13_rax0, hs13_regs⟩ := hst13
    have hs13_rip : s13.rip = e.base + 63#64 := by
      rw [hs13_rip0, hs12_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs13_mem : s13.mem = e.cpu.mem := by rw [hs13_mem0, hs12_mem]
    have hs13_load : bytesLoaded bytes0 e.base s13.mem := hs13_mem ▸ hload
    have hs13_rax : s13.regs.get .rax = 4#64 := by rw [hs13_rax0]; decide
    have hs13_rsp : s13.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs13_regs .rsp (by decide), hs12_rsp]
    have hs13_cs : ∀ g ∈ sysvCalleeSaved, s13.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hne : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs13_regs g hne, hs12_cs g hg]
    -- Step 63: ret
    have hf63 : e.fetch s13 = some i63 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 63 i63 hs13_load hs13_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    have hs13_can : canonical (s13.mem.readSize .q (s13.regs.get .rsp)) = true := by
      rw [hs13_mem, hs13_rsp]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i63 s13 := ⟨_, rfl⟩
    have hstf := step_ret s13 hs13_live hs13_can
    dsimp only [i63] at hf_eq
    rw [← hf_eq] at hstf
    obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
    have htr_tail :=
      run_cons hs1b_live hf27 hs1b_rip hs8_eq
        (run_cons hs8_live hf30 hs8_rip hs9_eq
          (run_cons hs9_live hf33 hs9_rip hs10_eq
            (run_cons hs10_live hf37 hs10_rip hs11_eq
              (run_cons hs11_live hf40 hs11_rip hs12_eq
                (run_cons hs12_live hf58 hs12_rip hs13_eq
                  (run_cons hs13_live hf63 hs13_rip hf_eq (.nil f)))))))
    have hrun := hpre f _ htr_tail
    have htr_shape :
        ([(e.cpu.rip, i0), (e.base + 3#64, i3), (e.base + 6#64, i6),
          (e.base + 12#64, i12), (e.base + 15#64, i15), (e.base + 18#64, i18)] ++
         (if decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) then [(e.base + 20#64, i20)] else []) ++
         [(e.base + 27#64, i27), (e.base + 30#64, i30), (e.base + 33#64, i33),
          (e.base + 37#64, i37), (e.base + 40#64, i40), (e.base + 58#64, i58), (e.base + 63#64, i63)]) =
        runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a) := by
      rw [hrip0, hpath_eq]
      cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;> rfl
    have htr_snd : (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a)).map Prod.snd =
        [i0, i3, i6, i12, i15, i18] ++
        (if decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) then [i20] else []) ++
        [i27, i30, i33, i37, i40, i58, i63] := by
      rw [hpath_eq]
      cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;> rfl
    have hacc58 : accessOf i58 s12 = [] := by simp [accessOf, dataAccesses, operandAccess]
    have hacc63 : accessOf i63 s13 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, hs13_rsp]
    have hret_filt := ret_accesses_filtered e s13 i63 rfl (by rw [hbound, hsb]; decide)
      (by rw [hbound, hsb]; decide) hs13_rsp
    have hobs_tail : observe s_1b [i27, i30, i33, i37, i40, i58, i63] =
        [(s_1b, i27), (s8, i30), (s9, i33), (s10, i37), (s11, i40), (s12, i58), (s13, i63)] := by
      simp only [observe, hs8_eq, hs9_eq, hs10_eq, hs11_eq, hs12_eq, hs13_eq]
    have hreads_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).reads =
        expectedReads e a := by
      dsimp only [project]
      rw [htr_snd, hobs_pre, hobs_tail]
      have hsp := hret_filt.1
      rw [hacc63] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList expectedReads
      unfold accessList at hpre_reads
      rw [List.flatMap_append, hpre_reads]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc27, hacc30, hacc33, hacc37, hacc40, hacc58, hacc63]
      simp [hsp, List.filter_append, List.append_assoc]
    have hwrites_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).writes =
        expectedWrites e a (pathOf m a) := by
      dsimp only [project]
      rw [htr_snd, hobs_pre, hobs_tail]
      unfold dataBytes expectedWrites accessList
      unfold accessList at hpre_w
      rw [hpath_eq, ite_eq_right (by decide), List.flatMap_append, List.filter_append, hpre_w, List.nil_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc27, hacc30, hacc33, hacc37, hacc40, hacc58, hacc63]
      simp
    have hcalls_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).calls = [] := by
      dsimp only [project]
      rw [htr_snd, hobs_pre, hobs_tail, calls_append, hpre_calls, List.nil_append]
      apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstack_eq : (project e f (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a))).stack ≤
        spec.stackBound .x86_64 m a := by
      dsimp only [project]
      rw [htr_snd, hobs_pre, hobs_tail, hsb]
      apply stackUse_le_of_all
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · rw [hpre_rsp x hx1, h8]; decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
        rcases hx2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only <;>
          (first | rw [hs1b_rsp, h8] | rw [hs8_rsp, h8] | rw [hs9_rsp, h8] |
            rw [hs10_rsp, h8] | rw [hs11_rsp, h8] | rw [hs12_rsp, h8] | rw [hs13_rsp, h8]) <;> decide
    have hsteps_le : (runTrace e (decide (2 ^ 64 ≤ genesisTimeVal m a * 1000)) (pathOf m a)).length ≤ stepBound m a := by
      rw [hpath_eq]; unfold runTrace stepBound
      cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;> simp
    refine ⟨f, ?_, ?_, ?_, ?_, hreads_eq, hwrites_eq, hcalls_eq, rfl, rfl⟩
    · rw [← htr_shape]; exact hrun
    · unfold runTrace; rw [hpath_eq]
      cases decide (2 ^ 64 ≤ genesisTimeVal m a * 1000) <;>
        simp [closes, isReturn, isCall]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hstack_eq, hsteps_le, rfl⟩
      · dsimp only [spec, ComputeTimeAtSlot.spec]
        rw [result_overflow (Or.inl (by omega))]
        dsimp only [project, Status.INVALID_OVERFLOW]
        rw [hf_regs .rax (by decide), hs13_rax]; rfl
      · intro p hp; rw [hwrites_eq] at hp; unfold expectedWrites at hp; rw [hpath_eq] at hp; cases hp
      · intro p hp; rw [hreads_eq] at hp; exact Or.inl (hin_reads p hp)
      · intro p _ _ _; dsimp only [project]; rw [hf_mem, hs13_mem, hmem0]
      · intro _ p hst; cases hst
      · intro _; rfl
      · intro c hc; rw [hcalls_eq] at hc; cases hc
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs13_mem, hs13_rsp]
      · rw [hf_rsp_val, hs13_rsp]
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs13_cs g hg]
      · rw [hf_df, hs13_df, hs12_df, hs11_df, hs10_df, hs9_df, hs8_df, hs1b_df, hdf]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, hrun, hcl, hguar, hret, _⟩ := eval_fn_full e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f (runTrace e _ _), runTrace e _ _, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem u64At_eq_of_public {m₁ m₂ : Lantern.Reference.Memory} (a : Args)
    {base : Nat} (hread : ∀ j < 8, spec.readable m₁ a (addr (base + j)))
    (hpub : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ base = u64At m₂ base := by
  have hbyte : ∀ j < 8, byteAt m₁ (base + j) = byteAt m₂ (base + j) := by
    intro j hj
    unfold byteAt
    congr 1
    exact hpub (addr (base + j)) (hread j hj) (by intro hs; cases hs)
  have h0 := hbyte 0 (by omega)
  have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega)
  have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega)
  have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega)
  have h7 := hbyte 7 (by omega)
  simp only [u64At, readLE, Nat.add_zero] at *
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨hfix₁, hadm₁, hbound₁⟩ ⟨hfix₂, hadm₂, hbound₂⟩
    hsame hpub ⟨tr₁, hrun₁, hcl₁, htr₁⟩ ⟨tr₂, hrun₂, hcl₂, htr₂⟩
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htext_eq, _, hbound_eq, _, hrsp_eq, _, _⟩ := hsame
  have hfilt_eq : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, stackLow, hrsp_eq, hbound_eq])
    have hcd : decide (code e₁ p) = decide (code e₂ p) :=
      decide_eq_decide.mpr (by simp [code, hbase_eq, htext_eq])
    rw [hstk, hcd]
  have hg_fit := hent₁.2.1
  have hs_fit := hent₁.2.2.2.1
  have hcfg_fit := hent₁.2.2.2.2.2.1
  have hg_eq : genesisTimeVal m₁ a = genesisTimeVal m₂ a := by
    apply u64At_eq_of_public a
    · intro j hj
      rw [← addr_add_nat _ j (by unfold Fits at hg_fit; omega)]
      exact Or.inl (within_of_add hg_fit hj)
    · exact hpub
  have hs_eq : slotVal m₁ a = slotVal m₂ a := by
    apply u64At_eq_of_public a
    · intro j hj
      rw [← addr_add_nat _ j (by unfold Fits at hs_fit; omega)]
      exact Or.inr (Or.inl (within_of_add hs_fit hj))
    · exact hpub
  have hdur_eq : slotDurationMs m₁ a = slotDurationMs m₂ a := by
    apply u64At_eq_of_public a
    · intro j hj
      dsimp only [spec, ComputeTimeAtSlot.spec, readable, Within, addr, Lantern.Reference.addr]
      have hlt : a.config + CONFIG_SLOT_DURATION_MS + j < 2 ^ 64 := by
        unfold Fits CONFIG_SIZE at hcfg_fit; unfold CONFIG_SLOT_DURATION_MS; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold Fits CONFIG_SIZE at hcfg_fit; unfold CONFIG_SLOT_DURATION_MS CONFIG_SIZE; right; right; omega
    · exact hpub
  have hsat_eq : decide (2 ^ 64 ≤ genesisTimeVal m₁ a * 1000) =
      decide (2 ^ 64 ≤ genesisTimeVal m₂ a * 1000) := by rw [hg_eq]
  have hpath_eq : pathOf m₁ a = pathOf m₂ a := by
    unfold pathOf; rw [hg_eq, hs_eq, hdur_eq]
  obtain ⟨f₁', hrun₁', hcl₁', _, _, hreads₁, hwrites₁, hcalls₁, heff₁, hsteps₁⟩ :=
    eval_fn_full e₁ m₁ a hent₁ hfix₁ hadm₁ hbound₁
  obtain ⟨f₂', hrun₂', hcl₂', _, _, hreads₂, hwrites₂, hcalls₂, heff₂, hsteps₂⟩ :=
    eval_fn_full e₂ m₂ a hent₂ hfix₂ hadm₂ hbound₂
  obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
  obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
  subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
  rw [htr₁, htr₂, hreads₁, hreads₂, hwrites₁, hwrites₂, hcalls₁, hcalls₂, heff₁, heff₂, hsteps₁, hsteps₂]
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · unfold expectedReads; rw [hfilt_eq]
  · unfold expectedWrites; rw [hpath_eq]; split <;> simp [hfilt_eq]
  · rw [hsat_eq, hpath_eq]; unfold runTrace
    cases decide (2 ^ 64 ≤ genesisTimeVal m₂ a * 1000) <;> cases pathOf m₂ a <;> simp

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x21000, 0x22000, 0x23000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    ((((({} : Regs).set .rsp rsp).set .rdi (addr a.genesisTime)).set .rsi (addr a.slot)).set .rdx (addr a.config)).set .rcx (addr a.out)
  let cpu : Cpu := { (default : Cpu) with rip := base, regs := regs, mem := mem }
  let auth : Authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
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
  have hret_val : mem.readSize .q rsp = 0#64 := by
    have h0 : ∀ j < 8, ¬Within base.toNat bytes0.size (rsp + BitVec.ofNat 64 j) := by
      intro j hj hw
      have hw' : 0x1000 ≤ (rsp + BitVec.ofNat 64 j).toNat ∧ (rsp + BitVec.ofNat 64 j).toNat < 0x1040 := by
        simpa [Within, base, bytes0_size] using hw
      have hnat : (rsp + BitVec.ofNat 64 j).toNat = 0x10008 + j := by
        simp [rsp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      omega
    have hmem_zero : ∀ p, ¬Within base.toNat bytes0.size p → mem.read p = 0#8 := by
      intro p hnot
      change (mkCodeMem base bytes0).read p = 0#8
      unfold mkCodeMem Mem.read
      have hfind : (List.map (fun (i : Fin bytes0.size) => (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat))
          (List.finRange bytes0.size)).find? (fun q => q.fst == p) = none := by
        rw [List.find?_eq_none]
        intro q hq hdec
        rw [List.mem_map] at hq
        rcases hq with ⟨k, _, rfl⟩
        apply hnot
        have hpk : p = base + BitVec.ofNat 64 k.val := (beq_iff_eq.mp hdec).symm
        rw [hpk]
        exact within_of_add (by unfold Fits; simp [base, bytes0_size]) k.isLt
      change (match (List.map (fun (i : Fin bytes0.size) => (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat))
          (List.finRange bytes0.size)).find? (fun q => q.fst == p) with
        | some q => q.snd | none => 0) = 0#8
      rw [hfind]
      rfl
    have h8 : ∀ k : Nat, ∀ p : Val, (∀ j < k, ¬Within base.toNat bytes0.size (p + BitVec.ofNat 64 j)) →
        mem.readN p k = 0 := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro p hp
        unfold Mem.readN
        have h0' : ¬Within base.toNat bytes0.size p := by simpa using hp 0 (by omega)
        have hk' : ∀ j < k, ¬Within base.toNat bytes0.size ((p + 1) + BitVec.ofNat 64 j) := by
          intro j hj
          have := hp (j + 1) (by omega)
          have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          rwa [← heq]
        rw [hmem_zero p h0', ih (p + 1) hk']
        rfl
    unfold Mem.readSize Size.bytes
    rw [h8 8 rsp h0]
    rfl
  refine ⟨e, fun p => mem.read p, a, ?_, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  · refine ⟨by decide, by unfold Fits a; decide, by decide, by unfold Fits a; decide,
      by decide, by unfold Fits CONFIG_SIZE a; decide, by decide, by unfold Fits a; decide,
      by unfold Apart a; decide, by unfold Apart a; decide,
      by unfold Apart CONFIG_SIZE a; decide⟩
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := fun x hx => by
          simp [argsList, a] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | 3 => rfl
          | n + 4 => simp [argsList] at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by change canonical (mem.readSize .q rsp) = true; rw [hret_val]; decide
        stackApart := fun p hp => by
          have hp' : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
            unfold stack stackLow at hp
            dsimp only [e, cpu, regs, rsp] at hp
            have hlow : (0x10008#64 + 8 - BitVec.ofNat 64 8 : Val) = 0x10008#64 := by decide
            change (p - (0x10008#64 + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
            rw [hlow] at hp
            have hlt := p.isLt
            rw [BitVec.toNat_sub] at hp
            have hval : (0x10008#64 : Val).toNat = 0x10008 := rfl
            rw [hval] at hp
            by_cases hge : 0x10008 ≤ p.toNat
            · have : (2 ^ 64 - 0x10008 + p.toNat) % 2 ^ 64 = p.toNat - 0x10008 := by omega
              omega
            · have : (2 ^ 64 - 0x10008 + p.toNat) % 2 ^ 64 = 2 ^ 64 - 0x10008 + p.toNat := by omega
              omega
          refine ⟨?_, ?_, ?_⟩
          · intro hc; unfold code at hc; dsimp only [e, base] at hc; rw [bytes0_size] at hc
            have hlt := p.isLt
            rw [BitVec.toNat_sub] at hc
            have hval : (0x1000#64 : Val).toNat = 0x1000 := rfl
            rw [hval] at hc
            have : (2 ^ 64 - 0x1000 + p.toNat) % 2 ^ 64 = p.toNat - 0x1000 := by omega
            omega
          · intro hr; rcases hr with hr | hr | hr
            · dsimp only [spec, ComputeTimeAtSlot.spec, readable, Within, a] at hr; omega
            · dsimp only [spec, ComputeTimeAtSlot.spec, readable, Within, a] at hr; omega
            · dsimp only [spec, ComputeTimeAtSlot.spec, readable, Within, CONFIG_SIZE, a] at hr; omega
          · intro hw; dsimp only [spec, ComputeTimeAtSlot.spec, writable, Within, a] at hw; omega
        dataApart := fun p hw hc => by
          dsimp only [spec, ComputeTimeAtSlot.spec, writable, Within, a] at hw
          unfold code at hc; dsimp only [e, base] at hc; rw [bytes0_size] at hc
          have hlt := p.isLt
          rw [BitVec.toNat_sub] at hc
          have hval : (0x1000#64 : Val).toNat = 0x1000 := rfl
          rw [hval] at hc
          have : (2 ^ 64 - 0x1000 + p.toNat) % 2 ^ 64 = p.toNat - 0x1000 := by omega
          omega
        codePerm := fun _ _ => ⟨trivial, trivial⟩
        stackPerm := fun _ _ => ⟨trivial, trivial⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ _ => ⟨trivial, trivial⟩ }

end Lantern.X86_64.lantern_compute_time_at_slot
