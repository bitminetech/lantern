import LanternReference.IsFutureSlot
import LanternModels.X86_64.lantern_is_future_slotImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_is_future_slot` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0) across all 8 forks (`phase0`..`gloas`),
both presets (`mainnet`, `minimal`), and all 3 supported OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_is_future_slot

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_future_slot
open Lantern.Reference
open Lantern.Reference.IsFutureSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsFutureSlot.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 15

private theorem bytes0_size : bytes0.size = 59 := by decide

private def i0  : Instr := ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩
private def i3  : Instr := ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
private def i6  : Instr := ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩
private def i13 : Instr := ⟨.jcc .b 6#64, 2⟩
private def i15 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 0x10#64 }), 4⟩
private def i19 : Instr := ⟨.jcc .ae 7#64, 2⟩
private def i21 : Instr := ⟨.mov .q (.reg .rax) (.imm (-1#64)), 7⟩
private def i28 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private def i31 : Instr := ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩
private def i34 : Instr := ⟨.bin .add .q (.reg .rdx) (.mem { base := some .rdi, disp := 0x280#64 }), 7⟩
private def i41 : Instr := ⟨.jcc .ae 7#64, 2⟩
private def i43 : Instr := ⟨.mov .q (.reg .rdx) (.imm (-1#64)), 7⟩
private def i50 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i52 : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
private def i55 : Instr := ⟨.setcc .b (.reg .rax), 3⟩
private def i58 : Instr := ⟨.ret, 1⟩

def instrAt (off : Nat) : Option Instr :=
  match off with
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

private def tailTrace (e : Env) : List (Val × Instr) :=
  [(e.base + 28#64, i28), (e.base + 31#64, i31), (e.base + 34#64, i34),
   (e.base + 41#64, i41), (e.base + 50#64, i50), (e.base + 52#64, i52),
   (e.base + 55#64, i55), (e.base + 58#64, i58)]

private def runTrace (e : Env) (mulOvf addOvf : Bool) : List (Val × Instr) :=
  let head := [(e.base, i0), (e.base + 3#64, i3), (e.base + 6#64, i6), (e.base + 13#64, i13)]
  let mid :=
    if mulOvf then
      [(e.base + 21#64, i21)]
    else if addOvf then
      [(e.base + 15#64, i15), (e.base + 19#64, i19), (e.base + 21#64, i21)]
    else
      [(e.base + 15#64, i15), (e.base + 19#64, i19)]
  head ++ mid ++ tailTrace e

/-! ## Arithmetic & Step Lemmas -/

private theorem mulOverflow_q_iff (x y : Val) :
    Value.mulOverflow .q x y = decide (2 ^ 64 ≤ x.toNat * y.toNat) := by
  unfold Value.mulOverflow Value.mulPair
  rw [uval_q, uval_q]
  have hb : Size.q.bits = 64 := rfl
  rw [hb]
  have hx := x.isLt
  have hy := y.isLt
  have hdiv : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := by
    have hmul : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
  have h1 : (BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64)).toNat = x.toNat * y.toNat / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]
  have h0n : (0 : Val).toNat = 0 := rfl
  constructor
  · intro h
    by_cases hlt : 2 ^ 64 ≤ x.toNat * y.toNat
    · exact hlt
    · exfalso
      apply h
      apply BitVec.eq_of_toNat_eq
      rw [h1, h0n]
      omega
  · intro hge h0
    have h2 := congrArg BitVec.toNat h0
    rw [h1, h0n] at h2
    omega

private theorem mulPair_q_fst (x y : Val) :
    (Value.mulPair .q x y).1 = BitVec.ofNat 64 (x.toNat * y.toNat) := by
  unfold Value.mulPair
  rw [uval_q, uval_q]
  apply BitVec.eq_of_toNat_eq
  simp [Size.bits]

private theorem step_mov_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s =
      (s.setReg .q dst (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_qi (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get dst = v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst) (.imm v), len⟩ s =
      (s.setReg .q dst (Value.trunc .q v)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i6 (s : Cpu) (hlive : s.ms = none) :
    let a := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
    let lo := s.regs.get .rax
    let s' := X86.step i6 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ lo.toNat * a.toNat) ∧
    s'.regs.get .rax = BitVec.ofNat 64 (lo.toNat * a.toNat) ∧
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
    simp [X86.step, hstop, i6, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setMdPair, Cpu.setFlags, Cpu.undefBit, Flags.mulFlags]
  · simp [Cpu.setRip, Cpu.setMdPair, Cpu.setFlags, Flags.mulFlags, mulOverflow_q_iff]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx .rax (by decide), mulPair_q_fst]
  · intro g hrax hrdx
    simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx g hrdx.symm, regs_set_ne _ .rax g hrax.symm]

private theorem step_jcc (c : Cc) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : c.eval s.flags = true → canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    let s' := X86.step ⟨.jcc c disp, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if c.eval s.flags then s.rip + BitVec.ofNat 64 len + disp
              else s.rip + BitVec.ofNat 64 len) ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hc : c.eval s.flags = true
  · have heq : X86.step ⟨.jcc c disp, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len + disp) := by
      simp [X86.step, hstop, Op.lockIllegal, hc, Cpu.setRipChecked, hcan hc, Cpu.setRip]
    rw [heq, hc]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have heq : X86.step ⟨.jcc c disp, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, hstop, Op.lockIllegal, hc, Cpu.setRip]
    rw [heq, ite_eq_right hc]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_add_rm (dst : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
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
  have hres : Flags.addResult .q (s.getReg .q dst) (s.mem.readSize .q (s.regs.get .rdi + disp)) =
      s.regs.get dst + s.mem.readSize .q (s.regs.get .rdi + disp) := by
    simp [Flags.addResult, getReg_q]
  have hcf : (Flags.add .q (s.getReg .q dst) (s.mem.readSize .q (s.regs.get .rdi + disp)) s.flags).cf =
      decide (2 ^ 64 ≤ (s.regs.get dst).toNat + (s.mem.readSize .q (s.regs.get .rdi + disp)).toNat) := by
    simp [Flags.add, Flags.addCF, uval_q, getReg_q]
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some .rdi, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get .rdi + disp)
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, hcf, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, hres]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i50 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i50 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i50 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i50, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i52 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i52 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rdx).toNat < (s.regs.get .rcx).toNat) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcf : (Flags.sub .q (s.getReg .q .rdx) (s.getReg .q .rcx) s.flags).cf =
      decide ((s.regs.get .rdx).toNat < (s.regs.get .rcx).toNat) := by
    simp [Flags.sub, Flags.subCF, uval_q, getReg_q]
  have heq : X86.step i52 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rdx) (s.getReg .q .rcx) s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i52, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, hcf, rfl⟩

private theorem step_i55 (s : Cpu) (hlive : s.ms = none) (hrax0 : s.regs.get .rax = 0#64) :
    let s' := X86.step i55 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags = s.flags ∧
    s'.regs.get .rax = (if s.flags.cf then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i55 s =
      (s.setReg .b .rax (if Cc.eval .b s.flags then 1 else 0)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i55, Op.lockIllegal, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, Cpu.setReg, Regs.get_set_same, hrax0]
    cases hcf : s.flags.cf <;> simp [Cc.eval, hcf] <;> decide
  · intro g hg
    rw [Cpu.setRip_regs, Cpu.setReg, Regs.get_set_ne _ _ _ _ hg.symm]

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

/-! ## Execution & Trace Proofs -/

private theorem exec_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem)
    (hmem0 : ∀ p, e.cpu.mem.read p = m p)
    (hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (ht_lt : a.current_time_ms < 2 ^ 64)
    (hlatest_lt : latestTime m a < 2 ^ 64 - 1)
    (hdisp_fit : Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8)
    (s5 : Cpu)
    (hs5_live : s5.ms = none) (hs5_mem : s5.mem = e.cpu.mem) (hs5_rip : s5.rip = e.base + 28#64)
    (hs5_df : s5.flags.df = false)
    (hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (slotTimeSat m a))
    (hs5_r8 : s5.regs.get .r8 = addr a.current_time_ms)
    (hs5_rdi : s5.regs.get .rdi = addr a.store)
    (hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g) :
    ∃ f, Run e.fetch s5 (tailTrace e) f ∧
      f.mem = e.cpu.mem ∧
      f.regs.get .rax = (if latestTime m a < slotTimeSat m a then 1#64 else 0#64) ∧
      Returned e f ∧
      accessList (observe s5 (tailTrace e |>.map Prod.snd)) =
        [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩,
         ⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
      (∀ x ∈ observe s5 (tailTrace e |>.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      (∀ x ∈ observe s5 (tailTrace e |>.map Prod.snd), isCall x.2 = false) := by
  have hs5_load : bytesLoaded bytes0 e.base s5.mem := hs5_mem ▸ hload
  have hadd_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) :=
    addr_add_nat a.store STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY (by unfold Fits at hdisp_fit; omega)
  have hdisp_read : e.cpu.mem.readSize .q (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)) =
      BitVec.ofNat 64 (maxGossipClockDisparity m a) :=
    readSize_q_eq_ofNat_u64At e.cpu.mem m (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) hmem0 hdisp_fit
  have ht_nat : (addr a.current_time_ms).toNat = a.current_time_ms := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht_lt]
  have hdisp_nat : (BitVec.ofNat 64 (maxGossipClockDisparity m a)).toNat = maxGossipClockDisparity m a := by
    dsimp only [maxGossipClockDisparity]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (IsFutureSlot.u64At_lt m _)]
  have hsat_lt : slotTimeSat m a < 2 ^ 64 := by unfold slotTimeSat; omega
  have hsat_nat : (BitVec.ofNat 64 (slotTimeSat m a)).toNat = slotTimeSat m a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsat_lt]
  have hlatest_64 : a.current_time_ms + maxGossipClockDisparity m a < 2 ^ 64 := by
    have := hlatest_lt; unfold latestTime at this; omega
  -- Step 28: mov rcx, rax
  have hf28 : e.fetch s5 = some i28 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 28 i28 hs5_load hs5_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i28 s5 := ⟨_, rfl⟩
  have hst6 := step_mov_rr .rcx .rax 3 s5 hs5_live
  have hs6_eq' : s6 = X86.step ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩ s5 := hs6_eq
  rw [← hs6_eq'] at hst6
  obtain ⟨hs6_live, hs6_mem0, hs6_rip0, hs6_fl, hs6_rcx0, hs6_regs⟩ := hst6
  have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_mem0, hs5_mem]
  have hs6_load : bytesLoaded bytes0 e.base s6.mem := hs6_mem ▸ hload
  have hs6_rip : s6.rip = e.base + 31#64 := by
    rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs6_df : s6.flags.df = false := by rw [hs6_fl, hs5_df]
  have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (slotTimeSat m a) := by rw [hs6_rcx0, hs5_rax]
  have hs6_r8 : s6.regs.get .r8 = addr a.current_time_ms := by rw [hs6_regs .r8 (by decide), hs5_r8]
  have hs6_rdi : s6.regs.get .rdi = addr a.store := by rw [hs6_regs .rdi (by decide), hs5_rdi]
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs .rsp (by decide), hs5_rsp]
  have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rcx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs6_regs g hg', hs5_cs g hg]
  -- Step 31: mov rdx, r8
  have hf31 : e.fetch s6 = some i31 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 31 i31 hs6_load hs6_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i31 s6 := ⟨_, rfl⟩
  have hst7 := step_mov_rr .rdx .r8 3 s6 hs6_live
  have hs7_eq' : s7 = X86.step ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩ s6 := hs7_eq
  rw [← hs7_eq'] at hst7
  obtain ⟨hs7_live, hs7_mem0, hs7_rip0, hs7_fl, hs7_rdx0, hs7_regs⟩ := hst7
  have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_mem0, hs6_mem]
  have hs7_load : bytesLoaded bytes0 e.base s7.mem := hs7_mem ▸ hload
  have hs7_rip : s7.rip = e.base + 34#64 := by
    rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs7_df : s7.flags.df = false := by rw [hs7_fl, hs6_df]
  have hs7_rdx : s7.regs.get .rdx = addr a.current_time_ms := by rw [hs7_rdx0, hs6_r8]
  have hs7_rcx : s7.regs.get .rcx = BitVec.ofNat 64 (slotTimeSat m a) := by
    rw [hs7_regs .rcx (by decide), hs6_rcx]
  have hs7_rdi : s7.regs.get .rdi = addr a.store := by rw [hs7_regs .rdi (by decide), hs6_rdi]
  have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_regs .rsp (by decide), hs6_rsp]
  have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs7_regs g hg', hs6_cs g hg]
  -- Step 34: add rdx, [rdi + 0x280]
  have hf34 : e.fetch s7 = some i34 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 34 i34 hs7_load hs7_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i34 s7 := ⟨_, rfl⟩
  have hst8 := step_add_rm .rdx 0x280#64 7 s7 hs7_live
  have hs8_eq' : s8 = X86.step ⟨.bin .add .q (.reg .rdx) (.mem { base := some .rdi, disp := 0x280#64 }), 7⟩ s7 := hs8_eq
  rw [← hs8_eq'] at hst8
  obtain ⟨hs8_live, hs8_mem0, hs8_rip0, hs8_df0, hs8_cf0, hs8_rdx0, hs8_regs⟩ := hst8
  have hs8_mem : s8.mem = e.cpu.mem := by rw [hs8_mem0, hs7_mem]
  have hs8_load : bytesLoaded bytes0 e.base s8.mem := hs8_mem ▸ hload
  have hs8_rip : s8.rip = e.base + 41#64 := by
    rw [hs8_rip0, hs7_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs8_df : s8.flags.df = false := by rw [hs8_df0, hs7_df]
  have hs8_cf : s8.flags.cf = false := by
    rw [hs8_cf0, hs7_rdx, hs7_mem, hs7_rdi, hadd_disp, hdisp_read, ht_nat, hdisp_nat]
    exact decide_eq_false (by omega)
  have hs8_rdx : s8.regs.get .rdx = BitVec.ofNat 64 (latestTime m a) := by
    rw [hs8_rdx0, hs7_rdx, hs7_mem, hs7_rdi, hadd_disp, hdisp_read]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ht_nat, hdisp_nat, BitVec.toNat_ofNat]
    rfl
  have hs8_rcx : s8.regs.get .rcx = BitVec.ofNat 64 (slotTimeSat m a) := by
    rw [hs8_regs .rcx (by decide), hs7_rcx]
  have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_regs .rsp (by decide), hs7_rsp]
  have hs8_cs : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs8_regs g hg', hs7_cs g hg]
  -- Step 41: jae +7
  have hf41 : e.fetch s8 = some i41 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 41 i41 hs8_load hs8_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  have hcan50 : canonical (s8.rip + BitVec.ofNat 64 2 + 7#64) = true := by
    have h50 : s8.rip + BitVec.ofNat 64 2 + 7#64 = e.base + BitVec.ofNat 64 50 := by
      rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h50]
    exact bytesLoaded_canonical_at hload 50 (by rw [bytes0_size]; decide)
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step i41 s8 := ⟨_, rfl⟩
  have hst9 := step_jcc .ae 7#64 2 s8 hs8_live (fun _ => hcan50)
  have hs9_eq' : s9 = X86.step ⟨.jcc .ae 7#64, 2⟩ s8 := hs9_eq
  rw [← hs9_eq'] at hst9
  obtain ⟨hs9_live, hs9_mem0, hs9_rip0, hs9_fl, hs9_regs⟩ := hst9
  have hs9_mem : s9.mem = e.cpu.mem := by rw [hs9_mem0, hs8_mem]
  have hs9_load : bytesLoaded bytes0 e.base s9.mem := hs9_mem ▸ hload
  have hs9_ae : Cc.eval .ae s8.flags = true := by simp [Cc.eval, hs8_cf]
  have hs9_rip : s9.rip = e.base + 50#64 := by
    rw [hs9_rip0, hs9_ae, ite_eq_left rfl, hs8_rip, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide)
  have hs9_df : s9.flags.df = false := by rw [hs9_fl, hs8_df]
  have hs9_rdx : s9.regs.get .rdx = BitVec.ofNat 64 (latestTime m a) := by rw [hs9_regs, hs8_rdx]
  have hs9_rcx : s9.regs.get .rcx = BitVec.ofNat 64 (slotTimeSat m a) := by rw [hs9_regs, hs8_rcx]
  have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_regs, hs8_rsp]
  have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs9_regs, hs8_cs g hg]
  -- Step 50: xor eax, eax
  have hf50 : e.fetch s9 = some i50 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 50 i50 hs9_load hs9_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Cpu, s10 = X86.step i50 s9 := ⟨_, rfl⟩
  have hst10 := step_i50 s9 hs9_live
  rw [← hs10_eq] at hst10
  obtain ⟨hs10_live, hs10_mem0, hs10_rip0, hs10_df0, hs10_rax, hs10_regs⟩ := hst10
  have hs10_mem : s10.mem = e.cpu.mem := by rw [hs10_mem0, hs9_mem]
  have hs10_load : bytesLoaded bytes0 e.base s10.mem := hs10_mem ▸ hload
  have hs10_rip : s10.rip = e.base + 52#64 := by
    rw [hs10_rip0, hs9_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs10_df : s10.flags.df = false := by rw [hs10_df0, hs9_df]
  have hs10_rdx : s10.regs.get .rdx = BitVec.ofNat 64 (latestTime m a) := by
    rw [hs10_regs .rdx (by decide), hs9_rdx]
  have hs10_rcx : s10.regs.get .rcx = BitVec.ofNat 64 (slotTimeSat m a) := by
    rw [hs10_regs .rcx (by decide), hs9_rcx]
  have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs10_regs .rsp (by decide), hs9_rsp]
  have hs10_cs : ∀ g ∈ sysvCalleeSaved, s10.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs10_regs g hg', hs9_cs g hg]
  -- Step 52: cmp rdx, rcx
  have hf52 : e.fetch s10 = some i52 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 52 i52 hs10_load hs10_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Cpu, s11 = X86.step i52 s10 := ⟨_, rfl⟩
  have hst11 := step_i52 s10 hs10_live
  rw [← hs11_eq] at hst11
  obtain ⟨hs11_live, hs11_mem0, hs11_rip0, hs11_df0, hs11_cf0, hs11_regs⟩ := hst11
  have hs11_mem : s11.mem = e.cpu.mem := by rw [hs11_mem0, hs10_mem]
  have hs11_load : bytesLoaded bytes0 e.base s11.mem := hs11_mem ▸ hload
  have hs11_rip : s11.rip = e.base + 55#64 := by
    rw [hs11_rip0, hs10_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs11_df : s11.flags.df = false := by rw [hs11_df0, hs10_df]
  have hs11_cf : s11.flags.cf = decide (latestTime m a < slotTimeSat m a) := by
    rw [hs11_cf0, hs10_rdx, hs10_rcx,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show latestTime m a < 2 ^ 64 from hlatest_64), hsat_nat]
  have hs11_rax : s11.regs.get .rax = 0#64 := by rw [hs11_regs, hs10_rax]
  have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs11_regs, hs10_rsp]
  have hs11_cs : ∀ g ∈ sysvCalleeSaved, s11.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs11_regs, hs10_cs g hg]
  -- Step 55: setb al
  have hf55 : e.fetch s11 = some i55 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 55 i55 hs11_load hs11_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s12, hs12_eq⟩ : ∃ s12 : Cpu, s12 = X86.step i55 s11 := ⟨_, rfl⟩
  have hst12 := step_i55 s11 hs11_live hs11_rax
  rw [← hs12_eq] at hst12
  obtain ⟨hs12_live, hs12_mem0, hs12_rip0, hs12_fl, hs12_rax0, hs12_regs⟩ := hst12
  have hs12_mem : s12.mem = e.cpu.mem := by rw [hs12_mem0, hs11_mem]
  have hs12_load : bytesLoaded bytes0 e.base s12.mem := hs12_mem ▸ hload
  have hs12_rip : s12.rip = e.base + 58#64 := by
    rw [hs12_rip0, hs11_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs12_df : s12.flags.df = false := by rw [hs12_fl, hs11_df]
  have hs12_rax : s12.regs.get .rax = if latestTime m a < slotTimeSat m a then 1#64 else 0#64 := by
    rw [hs12_rax0, hs11_cf]; cases hdec : decide (latestTime m a < slotTimeSat m a) <;> simp_all
  have hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs12_regs .rsp (by decide), hs11_rsp]
  have hs12_cs : ∀ g ∈ sysvCalleeSaved, s12.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs12_regs g hg', hs11_cs g hg]
  -- Step 58: ret
  have hf58 : e.fetch s12 = some i58 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 58 i58 hs12_load hs12_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  have hs12_can : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
    rw [hs12_mem, hs12_rsp]; exact hretcan
  obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i58 s12 := ⟨_, rfl⟩
  have hstf := step_ret s12 hs12_live hs12_can
  dsimp only [i58] at hf_eq
  rw [← hf_eq] at hstf
  obtain ⟨_, hf_mem0, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
  have hf_mem : f.mem = e.cpu.mem := by rw [hf_mem0, hs12_mem]
  have hrun_tr : Run e.fetch s5
      [(s5.rip, i28), (s6.rip, i31), (s7.rip, i34), (s8.rip, i41),
       (s9.rip, i50), (s10.rip, i52), (s11.rip, i55), (s12.rip, i58)] f :=
    .step hs5_live hf28
      (hs6_eq ▸ .step hs6_live hf31
        (hs7_eq ▸ .step hs7_live hf34
          (hs8_eq ▸ .step hs8_live hf41
            (hs9_eq ▸ .step hs9_live hf50
              (hs10_eq ▸ .step hs10_live hf52
                (hs11_eq ▸ .step hs11_live hf55
                  (hs12_eq ▸ .step hs12_live hf58 (hf_eq ▸ .nil f))))))))
  have htr_eq : [(s5.rip, i28), (s6.rip, i31), (s7.rip, i34), (s8.rip, i41),
      (s9.rip, i50), (s10.rip, i52), (s11.rip, i55), (s12.rip, i58)] = tailTrace e := by
    unfold tailTrace
    rw [hs5_rip, hs6_rip, hs7_rip, hs8_rip, hs9_rip, hs10_rip, hs11_rip, hs12_rip]
  have hobs : observe s5 (tailTrace e |>.map Prod.snd) =
      [(s5, i28), (s6, i31), (s7, i34), (s8, i41), (s9, i50), (s10, i52), (s11, i55), (s12, i58)] := by
    unfold tailTrace
    simp only [List.map_cons, List.map_nil, observe]
    rw [← hs6_eq, ← hs7_eq, ← hs8_eq, ← hs9_eq, ← hs10_eq, ← hs11_eq, ← hs12_eq]
  have hacc28 : accessOf i28 s5 = [] := by simp [accessOf, dataAccesses, i28, operandAccess]
  have hacc31 : accessOf i31 s6 = [] := by simp [accessOf, dataAccesses, i31, operandAccess]
  have hacc34 : accessOf i34 s7 =
      [⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩] := by
    simp [accessOf, dataAccesses, i34, operandAccess, Ea.addr, Ea.offset, hs7_rdi, hadd_disp]
  have hacc41 : accessOf i41 s8 = [] := by simp [accessOf, dataAccesses, i41]
  have hacc50 : accessOf i50 s9 = [] := by simp [accessOf, dataAccesses, i50, operandAccess]
  have hacc52 : accessOf i52 s10 = [] := by simp [accessOf, dataAccesses, i52, operandAccess]
  have hacc55 : accessOf i55 s11 = [] := by simp [accessOf, dataAccesses, i55, operandAccess]
  have hacc58 : accessOf i58 s12 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    simp [accessOf, dataAccesses, i58, hs12_rsp]
  refine ⟨f, htr_eq ▸ hrun_tr, hf_mem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_regs .rax (by decide), hs12_rax]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_rip, hs12_mem, hs12_rsp]
    · rw [hf_rsp_val, hs12_rsp]
    · intro g hg
      have hg' : g ≠ .rsp := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hf_regs g hg', hs12_cs g hg]
    · rw [hf_df, hs12_df]
  · rw [hobs]
    simp [accessList, hacc28, hacc31, hacc34, hacc41, hacc50, hacc52, hacc55, hacc58]
  · rw [hobs]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs5_rsp
    · exact hs6_rsp
    · exact hs7_rsp
    · exact hs8_rsp
    · exact hs9_rsp
    · exact hs10_rsp
    · exact hs11_rsp
    · exact hs12_rsp
  · rw [hobs]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem run_append {fetch : Cpu → Option Instr} {s s1 f : Cpu} {t1 t2 : List (Val × Instr)}
    (h1 : Run fetch s t1 s1) (h2 : Run fetch s1 t2 f) : Run fetch s (t1 ++ t2) f := by
  induction h1 with
  | nil _ => exact h2
  | step hlive hfet _ ih => exact .step hlive hfet (ih h2)

private theorem exec_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    let mulOvf := decide (2 ^ 64 ≤ a.slot * slotDurationMs m a)
    let addOvf := decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a)
    ∃ f, Run e.fetch e.cpu (runTrace e mulOvf addOvf) f ∧
      closes 0 (runTrace e mulOvf addOvf) = true ∧
      (project e f (runTrace e mulOvf addOvf)).status =
        (if latestTime m a < slotTimeSat m a then 1 else 0) ∧
      (∀ p, (project e f (runTrace e mulOvf addOvf)).after p = m p) ∧
      (project e f (runTrace e mulOvf addOvf)).reads =
        (((DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩) ++
          (if mulOvf then [] else DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩) ++
          (DataAccess.addresses ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f (runTrace e mulOvf addOvf)).writes = [] ∧
      (project e f (runTrace e mulOvf addOvf)).calls = [] ∧
      (project e f (runTrace e mulOvf addOvf)).stack = 8 ∧
      Returned e f := by
  obtain ⟨_, hst_fit, hs_lt, ht_lt, _, hlatest_lt⟩ := hent
  obtain ⟨_, hfetch, hload_eq, hentry, _⟩ := hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_eq]; exact hadm.loaded
  have hlive := hadm.live
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hdf : e.cpu.flags.df = false := hadm.direction
  have hrdi : e.cpu.regs.get .rdi = addr a.store := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.slot := hadm.argValues 1 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.current_time_ms := hadm.argValues 2 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [hentry] using hadm.pc
  have hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true := hadm.returnCanonical
  have hgen_fit : Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold Fits STORE_GENESIS_TIME_MS; omega
  have hdur_fit : Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS; omega
  have hdisp_fit : Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY; omega
  have hadd_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS) :=
    addr_add_nat a.store STORE_GENESIS_TIME_MS (by unfold Fits at hgen_fit; omega)
  have hadd_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS) :=
    addr_add_nat a.store STORE_SLOT_DURATION_MS (by unfold Fits at hdur_fit; omega)
  have hgen_read : e.cpu.mem.readSize .q (addr (a.store + STORE_GENESIS_TIME_MS)) =
      BitVec.ofNat 64 (genesisTimeMs m a) :=
    readSize_q_eq_ofNat_u64At e.cpu.mem m (a.store + STORE_GENESIS_TIME_MS) hmem0 hgen_fit
  have hdur_read : e.cpu.mem.readSize .q (addr (a.store + STORE_SLOT_DURATION_MS)) =
      BitVec.ofNat 64 (slotDurationMs m a) :=
    readSize_q_eq_ofNat_u64At e.cpu.mem m (a.store + STORE_SLOT_DURATION_MS) hmem0 hdur_fit
  have hs_nat : (addr a.slot).toNat = a.slot := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_lt]
  have hgen_nat : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
    dsimp only [genesisTimeMs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (IsFutureSlot.u64At_lt m _)]
  have hdur_nat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    dsimp only [slotDurationMs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (IsFutureSlot.u64At_lt m _)]
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  -- Step 0: mov r8, rdx
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 0 i0 hload (by simpa using hrip0) (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_mov_rr .r8 .rdx 3 e.cpu hlive
  have hs1_eq' : s1 = X86.step ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩ e.cpu := hs1_eq
  rw [← hs1_eq'] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_fl, hs1_r80, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0]
  have hs1_load : bytesLoaded bytes0 e.base s1.mem := hs1_mem ▸ hload
  have hs1_df : s1.flags.df = false := by rw [hs1_fl, hdf]
  have hs1_r8 : s1.regs.get .r8 = addr a.current_time_ms := by rw [hs1_r80, hrdx]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = addr a.slot := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide)]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .r8 := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hs1_regs g hg'
  -- Step 3: mov rax, rsi
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 3 i3 hs1_load hs1_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have hst2 := step_mov_rr .rax .rsi 3 s1 hs1_live
  have hs2_eq' : s2 = X86.step ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ s1 := hs2_eq
  rw [← hs2_eq'] at hst2
  obtain ⟨hs2_live, hs2_mem0, hs2_rip0, hs2_fl, hs2_rax0, hs2_regs⟩ := hst2
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_rip : s2.rip = e.base + 6#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_load : bytesLoaded bytes0 e.base s2.mem := hs2_mem ▸ hload
  have hs2_df : s2.flags.df = false := by rw [hs2_fl, hs1_df]
  have hs2_rax : s2.regs.get .rax = addr a.slot := by rw [hs2_rax0, hs1_rsi]
  have hs2_r8 : s2.regs.get .r8 = addr a.current_time_ms := by rw [hs2_regs .r8 (by decide), hs1_r8]
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g hg', hs1_cs g hg]
  -- Step 6: mulq 0x1a0(rdi)
  have hf6 : e.fetch s2 = some i6 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 6 i6 hs2_load hs2_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i6 s2 := ⟨_, rfl⟩
  have hst3 := step_i6 s2 hs2_live
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem0, hs3_rip0, hs3_df0, hs3_cf0, hs3_rax0, hs3_regs⟩ := hst3
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_rip : s3.rip = e.base + 13#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_load : bytesLoaded bytes0 e.base s3.mem := hs3_mem ▸ hload
  have hs3_df : s3.flags.df = false := by rw [hs3_df0, hs2_df]
  have hs3_cf : s3.flags.cf = decide (2 ^ 64 ≤ a.slot * slotDurationMs m a) := by
    rw [hs3_cf0, hs2_rax, hs2_mem, hs2_rdi, hadd_dur, hdur_read, hs_nat, hdur_nat]
  have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (a.slot * slotDurationMs m a) := by
    rw [hs3_rax0, hs2_rax, hs2_mem, hs2_rdi, hadd_dur, hdur_read, hs_nat, hdur_nat]
  have hs3_r8 : s3.regs.get .r8 = addr a.current_time_ms := by
    rw [hs3_regs .r8 (by decide) (by decide), hs2_r8]
  have hs3_rdi : s3.regs.get .rdi = addr a.store := by
    rw [hs3_regs .rdi (by decide) (by decide), hs2_rdi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs3_regs .rsp (by decide) (by decide), hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    have h1 : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : g ≠ .rdx := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs3_regs g h1 h2, hs2_cs g hg]
  -- Step 13: jb +6
  have hf13 : e.fetch s3 = some i13 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 13 i13 hs3_load hs3_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  have hcan21 : canonical (s3.rip + BitVec.ofNat 64 2 + 6#64) = true := by
    have h21 : s3.rip + BitVec.ofNat 64 2 + 6#64 = e.base + BitVec.ofNat 64 21 := by
      rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h21]
    exact bytesLoaded_canonical_at hload 21 (by rw [bytes0_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i13 s3 := ⟨_, rfl⟩
  have hst4 := step_jcc .b 6#64 2 s3 hs3_live (fun _ => hcan21)
  have hs4_eq' : s4 = X86.step ⟨.jcc .b 6#64, 2⟩ s3 := hs4_eq
  rw [← hs4_eq'] at hst4
  obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_fl, hs4_regs⟩ := hst4
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_load : bytesLoaded bytes0 e.base s4.mem := hs4_mem ▸ hload
  have hs4_df : s4.flags.df = false := by rw [hs4_fl, hs3_df]
  have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (a.slot * slotDurationMs m a) := by
    rw [hs4_regs, hs3_rax]
  have hs4_r8 : s4.regs.get .r8 = addr a.current_time_ms := by rw [hs4_regs, hs3_r8]
  have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hs4_regs, hs3_rdi]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs, hs3_rsp]
  have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs4_regs, hs3_cs g hg]
  have hpre : Run e.fetch e.cpu
      [(e.base, i0), (e.base + 3#64, i3), (e.base + 6#64, i6), (e.base + 13#64, i13)] s4 := by
    have hr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i6), (s3.rip, i13)] s4 :=
      Run.step hlive hf0
        (hs1_eq ▸ Run.step hs1_live hf3
          (hs2_eq ▸ Run.step hs2_live hf6
            (hs3_eq ▸ Run.step hs3_live hf13 (hs4_eq ▸ Run.nil s4))))
    rw [hrip0, hs1_rip, hs2_rip, hs3_rip] at hr
    exact hr
  have hobs_head : observe e.cpu [i0, i3, i6, i13] = [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i13)] := by
    simp only [observe, hs1_eq, hs2_eq, hs3_eq]
  have hacc0 : accessOf i0 e.cpu = [] := by simp [accessOf, dataAccesses, i0, operandAccess]
  have hacc3 : accessOf i3 s1 = [] := by simp [accessOf, dataAccesses, i3, operandAccess]
  have hacc6 : accessOf i6 s2 = [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] := by
    simp [accessOf, dataAccesses, i6, operandAccess, Ea.addr, Ea.offset, hs2_rdi, hadd_dur]
  have hacc13 : accessOf i13 s3 = [] := by simp [accessOf, dataAccesses, i13]
  have hfilter_sp : ((DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter
      fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    have hsp_mem : stack e p := by
      unfold stack stackLow
      rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      have hsub : (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) -
          (e.cpu.regs.get .rsp + 8 - 8#64) = BitVec.ofNat 64 k := by
        change (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) -
          (e.cpu.regs.get .rsp + 8#64 - 8#64) = BitVec.ofNat 64 k
        rw [BitVec.add_sub_cancel, BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      exact hk
    simp [hsp_mem]
  dsimp only
  by_cases hmul : 2 ^ 64 ≤ a.slot * slotDurationMs m a
  · -- Branch 1: mulOvf = true -> jump to 21 (mov rax, -1), then 28
    have hmul_b : decide (2 ^ 64 ≤ a.slot * slotDurationMs m a) = true := decide_eq_true hmul
    have hs3_b : Cc.eval .b s3.flags = true := by simp [Cc.eval, hs3_cf, hmul_b]
    have hs4_rip : s4.rip = e.base + 21#64 := by
      rw [hs4_rip0, hs3_b, ite_eq_left rfl, hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hf21 : e.fetch s4 = some i21 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 21 i21 hs4_load hs4_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i21 s4 := ⟨_, rfl⟩
    have hst5 := step_mov_qi .rax (-1#64) 7 s4 hs4_live
    have hs5_eq' : s5 = X86.step ⟨.mov .q (.reg .rax) (.imm (-1#64)), 7⟩ s4 := hs5_eq
    rw [← hs5_eq'] at hst5
    obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_fl, hs5_rax0, hs5_regs⟩ := hst5
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_rip : s5.rip = e.base + 28#64 := by
      rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_df : s5.flags.df = false := by rw [hs5_fl, hs4_df]
    have hsat_eq : slotTimeSat m a = 2 ^ 64 - 1 := by unfold slotTimeSat; omega
    have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (slotTimeSat m a) := by
      rw [hs5_rax0, hsat_eq]; decide
    have hs5_r8 : s5.regs.get .r8 = addr a.current_time_ms := by rw [hs5_regs .r8 (by decide), hs4_r8]
    have hs5_rdi : s5.regs.get .rdi = addr a.store := by rw [hs5_regs .rdi (by decide), hs4_rdi]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide), hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5_regs g hg', hs4_cs g hg]
    obtain ⟨f, htail_run, hf_mem, hf_rax, hf_ret, htail_acc, htail_sp, htail_nc⟩ := exec_tail e m a hfetch hload hmem0 hretcan
      ht_lt hlatest_lt hdisp_fit s5 hs5_live hs5_mem hs5_rip hs5_df hs5_rax hs5_r8 hs5_rdi hs5_rsp hs5_cs
    have hmid : Run e.fetch s4 [(e.base + 21#64, i21)] s5 := by
      have hm : Run e.fetch s4 [(s4.rip, i21)] s5 :=
        Run.step hs4_live hf21 (hs5_eq ▸ Run.nil s5)
      rw [hs4_rip] at hm
      exact hm
    have hfull : Run e.fetch e.cpu (runTrace e true (decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a))) f := by
      unfold runTrace
      simp only [↓reduceIte, List.append_assoc]
      exact run_append hpre (run_append hmid htail_run)
    have hf_pre : [i0, i3, i6, i13].foldl (fun st i => X86.step i st) e.cpu = s4 := by
      simpa using run_foldl_eq hpre
    have hf_mid : ([i0, i3, i6, i13] ++ [i21]).foldl (fun st i => X86.step i st) e.cpu = s5 := by
      simpa using run_foldl_eq (run_append hpre hmid)
    have hobs_full : observe e.cpu ((runTrace e true (decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a))).map Prod.snd) =
        [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i13), (s4, i21)] ++ observe s5 (tailTrace e |>.map Prod.snd) := by
      unfold runTrace
      simp only [↓reduceIte, List.map_append, List.map_cons, List.map_nil, observe_append, hobs_head,
        hf_pre, hf_mid]
      simp only [observe, List.cons_append, List.nil_append]
    have hacc21 : accessOf i21 s4 = [] := by simp [accessOf, dataAccesses, i21, operandAccess]
    have haccs : accessList (observe e.cpu ((runTrace e true (decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a))).map Prod.snd)) =
        [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
         ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩,
         ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      rw [hobs_full]
      unfold accessList
      rw [List.flatMap_append]
      change accessList [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i13), (s4, i21)] ++
        accessList (observe s5 (tailTrace e |>.map Prod.snd)) = _
      rw [htail_acc]
      simp [accessList, hacc0, hacc3, hacc6, hacc13, hacc21]
    rw [hmul_b]
    refine ⟨f, hfull, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hf_ret⟩
    · simp [runTrace, tailTrace, closes, isReturn, isCall, i0, i3, i6, i13, i21, i28, i31, i34, i41, i50, i52, i55, i58]
    · simp only [project, hf_rax]
      by_cases hlt : latestTime m a < slotTimeSat m a <;> simp [hlt]
    · intro p; dsimp only [project]; rw [hf_mem, hmem0]
    · dsimp only [project]; unfold dataBytes
      rw [haccs]
      simp [List.filter_append, hfilter_sp]
    · dsimp only [project]; unfold dataBytes
      rw [haccs]; simp
    · change calls e (observe e.cpu ((runTrace e true (decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a))).map Prod.snd)) = []
      rw [hobs_full]
      apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl) | hx
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact htail_nc x hx
    · change stackUse e (observe e.cpu ((runTrace e true (decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a))).map Prod.snd)) = 8
      rw [hobs_full]
      apply stackUse_eq_of_const e _ 8
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl | rfl) | hx
        · exact h8
        · dsimp only; rw [hs1_rsp]; exact h8
        · dsimp only; rw [hs2_rsp]; exact h8
        · dsimp only; rw [hs3_rsp]; exact h8
        · dsimp only; rw [hs4_rsp]; exact h8
        · rw [htail_sp x hx]; exact h8
      · simp
  · -- Branch 2: mulOvf = false -> fall through to 15 (add rax, [rdi + 0x10])
    have hmul_lt : a.slot * slotDurationMs m a < 2 ^ 64 := by omega
    have hmul_b : decide (2 ^ 64 ≤ a.slot * slotDurationMs m a) = false := decide_eq_false hmul
    have hs3_b : Cc.eval .b s3.flags = false := by simp [Cc.eval, hs3_cf, hmul_b]
    have hs4_rip : s4.rip = e.base + 15#64 := by
      rw [hs4_rip0, hs3_b, ite_eq_right (by decide), hs3_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 15: add rax, [rdi + 0x10]
    have hf15 : e.fetch s4 = some i15 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 15 i15 hs4_load hs4_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    obtain ⟨s5a, hs5a_eq⟩ : ∃ s5a : Cpu, s5a = X86.step i15 s4 := ⟨_, rfl⟩
    have hst5a := step_add_rm .rax 0x10#64 4 s4 hs4_live
    have hs5a_eq' : s5a = X86.step ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 0x10#64 }), 4⟩ s4 := hs5a_eq
    rw [← hs5a_eq'] at hst5a
    obtain ⟨hs5a_live, hs5a_mem0, hs5a_rip0, hs5a_df0, hs5a_cf0, hs5a_rax0, hs5a_regs⟩ := hst5a
    have hs5a_mem : s5a.mem = e.cpu.mem := by rw [hs5a_mem0, hs4_mem]
    have hs5a_load : bytesLoaded bytes0 e.base s5a.mem := hs5a_mem ▸ hload
    have hs5a_rip : s5a.rip = e.base + 19#64 := by
      rw [hs5a_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5a_df : s5a.flags.df = false := by rw [hs5a_df0, hs4_df]
    have hprod_nat : (BitVec.ofNat 64 (a.slot * slotDurationMs m a)).toNat =
        a.slot * slotDurationMs m a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt]
    have hs5a_cf : s5a.flags.cf =
        decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs5a_cf0, hs4_rax, hs4_mem, hs4_rdi, hadd_gen, hgen_read, hprod_nat, hgen_nat]
    have hs5a_rax : s5a.regs.get .rax =
        BitVec.ofNat 64 (a.slot * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs5a_rax0, hs4_rax, hs4_mem, hs4_rdi, hadd_gen, hgen_read]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hprod_nat, hgen_nat, BitVec.toNat_ofNat]
    have hs5a_r8 : s5a.regs.get .r8 = addr a.current_time_ms := by
      rw [hs5a_regs .r8 (by decide), hs4_r8]
    have hs5a_rdi : s5a.regs.get .rdi = addr a.store := by
      rw [hs5a_regs .rdi (by decide), hs4_rdi]
    have hs5a_rsp : s5a.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs5a_regs .rsp (by decide), hs4_rsp]
    have hs5a_cs : ∀ g ∈ sysvCalleeSaved, s5a.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5a_regs g hg', hs4_cs g hg]
    -- Step 19: jae +7
    have hf19 : e.fetch s5a = some i19 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 19 i19 hs5a_load hs5a_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    have hcan28 : canonical (s5a.rip + BitVec.ofNat 64 2 + 7#64) = true := by
      have h28 : s5a.rip + BitVec.ofNat 64 2 + 7#64 = e.base + BitVec.ofNat 64 28 := by
        rw [hs5a_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      rw [h28]
      exact bytesLoaded_canonical_at hload 28 (by rw [bytes0_size]; decide)
    obtain ⟨s5b, hs5b_eq⟩ : ∃ s5b : Cpu, s5b = X86.step i19 s5a := ⟨_, rfl⟩
    have hst5b := step_jcc .ae 7#64 2 s5a hs5a_live (fun _ => hcan28)
    have hs5b_eq' : s5b = X86.step ⟨.jcc .ae 7#64, 2⟩ s5a := hs5b_eq
    rw [← hs5b_eq'] at hst5b
    obtain ⟨hs5b_live, hs5b_mem0, hs5b_rip0, hs5b_fl, hs5b_regs⟩ := hst5b
    have hs5b_mem : s5b.mem = e.cpu.mem := by rw [hs5b_mem0, hs5a_mem]
    have hs5b_load : bytesLoaded bytes0 e.base s5b.mem := hs5b_mem ▸ hload
    have hs5b_df : s5b.flags.df = false := by rw [hs5b_fl, hs5a_df]
    have hs5b_rax : s5b.regs.get .rax =
        BitVec.ofNat 64 (a.slot * slotDurationMs m a + genesisTimeMs m a) := by
      rw [hs5b_regs, hs5a_rax]
    have hs5b_r8 : s5b.regs.get .r8 = addr a.current_time_ms := by rw [hs5b_regs, hs5a_r8]
    have hs5b_rdi : s5b.regs.get .rdi = addr a.store := by rw [hs5b_regs, hs5a_rdi]
    have hs5b_rsp : s5b.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5b_regs, hs5a_rsp]
    have hs5b_cs : ∀ g ∈ sysvCalleeSaved, s5b.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs5b_regs, hs5a_cs g hg]
    have hacc15 : accessOf i15 s4 = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] := by
      simp [accessOf, dataAccesses, i15, operandAccess, Ea.addr, Ea.offset, hs4_rdi, hadd_gen]
    have hacc19 : accessOf i19 s5a = [] := by simp [accessOf, dataAccesses, i19]
    by_cases hadd : 2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a
    · -- Branch 2a: addOvf = true -> fall through to 21 (mov rax, -1), then 28
      have hadd_b : decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a) = true :=
        decide_eq_true hadd
      have hs5a_ae : Cc.eval .ae s5a.flags = false := by simp [Cc.eval, hs5a_cf, hadd_b]
      have hs5b_rip : s5b.rip = e.base + 21#64 := by
        rw [hs5b_rip0, hs5a_ae, ite_eq_right (by decide), hs5a_rip, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      have hf21 : e.fetch s5b = some i21 := by
        rw [hfetch]
        exact fetchAt_of_loaded _ _ _ _ 21 i21 hs5b_load hs5b_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i21 s5b := ⟨_, rfl⟩
      have hst5 := step_mov_qi .rax (-1#64) 7 s5b hs5b_live
      have hs5_eq' : s5 = X86.step ⟨.mov .q (.reg .rax) (.imm (-1#64)), 7⟩ s5b := hs5_eq
      rw [← hs5_eq'] at hst5
      obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_fl, hs5_rax0, hs5_regs⟩ := hst5
      have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem0, hs5b_mem]
      have hs5_rip : s5.rip = e.base + 28#64 := by
        rw [hs5_rip0, hs5b_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_df : s5.flags.df = false := by rw [hs5_fl, hs5b_df]
      have hsat_eq : slotTimeSat m a = 2 ^ 64 - 1 := by unfold slotTimeSat; omega
      have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (slotTimeSat m a) := by
        rw [hs5_rax0, hsat_eq]; decide
      have hs5_r8 : s5.regs.get .r8 = addr a.current_time_ms := by
        rw [hs5_regs .r8 (by decide), hs5b_r8]
      have hs5_rdi : s5.regs.get .rdi = addr a.store := by
        rw [hs5_regs .rdi (by decide), hs5b_rdi]
      have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs5_regs .rsp (by decide), hs5b_rsp]
      have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
        have hg' : g ≠ .rax := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs5_regs g hg', hs5b_cs g hg]
      obtain ⟨f, htail_run, hf_mem, hf_rax, hf_ret, htail_acc, htail_sp, htail_nc⟩ := exec_tail e m a hfetch hload hmem0 hretcan
        ht_lt hlatest_lt hdisp_fit s5 hs5_live hs5_mem hs5_rip hs5_df hs5_rax hs5_r8 hs5_rdi hs5_rsp hs5_cs
      have hmid : Run e.fetch s4 [(e.base + 15#64, i15), (e.base + 19#64, i19), (e.base + 21#64, i21)] s5 := by
        have hm : Run e.fetch s4 [(s4.rip, i15), (s5a.rip, i19), (s5b.rip, i21)] s5 :=
          Run.step hs4_live hf15 (hs5a_eq ▸ Run.step hs5a_live hf19 (hs5b_eq ▸ Run.step hs5b_live hf21 (hs5_eq ▸ Run.nil s5)))
        rw [hs4_rip, hs5a_rip, hs5b_rip] at hm
        exact hm
      have hfull : Run e.fetch e.cpu (runTrace e false true) f := by
        unfold runTrace
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
        exact run_append hpre (run_append hmid htail_run)
      have hf_pre : [i0, i3, i6, i13].foldl (fun st i => X86.step i st) e.cpu = s4 := by
        simpa using run_foldl_eq hpre
      have hf_mid : ([i0, i3, i6, i13] ++ [i15, i19, i21]).foldl (fun st i => X86.step i st) e.cpu = s5 := by
        simpa using run_foldl_eq (run_append hpre hmid)
      have hobs_full : observe e.cpu ((runTrace e false true).map Prod.snd) =
          [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i13), (s4, i15), (s5a, i19), (s5b, i21)] ++
            observe s5 (tailTrace e |>.map Prod.snd) := by
        unfold runTrace
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, observe_append, hobs_head,
          hf_pre, hf_mid]
        simp only [observe, ← hs5a_eq, ← hs5b_eq, List.cons_append, List.nil_append]
      have hacc21 : accessOf i21 s5b = [] := by simp [accessOf, dataAccesses, i21, operandAccess]
      have haccs : accessList (observe e.cpu ((runTrace e false true).map Prod.snd)) =
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩,
           ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩,
           ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        rw [hobs_full]
        unfold accessList
        rw [List.flatMap_append]
        change accessList [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i13), (s4, i15), (s5a, i19), (s5b, i21)] ++
          accessList (observe s5 (tailTrace e |>.map Prod.snd)) = _
        rw [htail_acc]
        simp [accessList, hacc0, hacc3, hacc6, hacc13, hacc15, hacc19, hacc21]
      rw [hmul_b, hadd_b]
      refine ⟨f, hfull, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hf_ret⟩
      · simp [runTrace, tailTrace, closes, isReturn, isCall, i0, i3, i6, i13, i15, i19, i21, i28, i31, i34, i41, i50, i52, i55, i58]
      · simp only [project, hf_rax]
        by_cases hlt : latestTime m a < slotTimeSat m a <;> simp [hlt]
      · intro p; dsimp only [project]; rw [hf_mem, hmem0]
      · dsimp only [project]; unfold dataBytes
        rw [haccs]
        simp [List.filter_append, hfilter_sp]
      · dsimp only [project]; unfold dataBytes
        rw [haccs]; simp
      · change calls e (observe e.cpu ((runTrace e false true).map Prod.snd)) = []
        rw [hobs_full]
        apply calls_eq_nil_of_no_call
        intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact htail_nc x hx
      · change stackUse e (observe e.cpu ((runTrace e false true).map Prod.snd)) = 8
        rw [hobs_full]
        apply stackUse_eq_of_const e _ 8
        · intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
          · exact h8
          · dsimp only; rw [hs1_rsp]; exact h8
          · dsimp only; rw [hs2_rsp]; exact h8
          · dsimp only; rw [hs3_rsp]; exact h8
          · dsimp only; rw [hs4_rsp]; exact h8
          · dsimp only; rw [hs5a_rsp]; exact h8
          · dsimp only; rw [hs5b_rsp]; exact h8
          · rw [htail_sp x hx]; exact h8
        · simp
    · -- Branch 2b: addOvf = false -> jump directly to 28
      have hadd_b : decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a) = false :=
        decide_eq_false hadd
      have hs5a_ae : Cc.eval .ae s5a.flags = true := by simp [Cc.eval, hs5a_cf, hadd_b]
      have hs5b_rip : s5b.rip = e.base + 28#64 := by
        rw [hs5b_rip0, hs5a_ae, ite_eq_left rfl, hs5a_rip, BitVec.add_assoc, BitVec.add_assoc]
        exact congrArg (e.base + ·) (by decide)
      have hsat_eq : slotTimeSat m a = a.slot * slotDurationMs m a + genesisTimeMs m a := by
        unfold slotTimeSat; omega
      have hs5b_rax' : s5b.regs.get .rax = BitVec.ofNat 64 (slotTimeSat m a) := by
        rw [hs5b_rax, hsat_eq]
      obtain ⟨f, htail_run, hf_mem, hf_rax, hf_ret, htail_acc, htail_sp, htail_nc⟩ := exec_tail e m a hfetch hload hmem0 hretcan
        ht_lt hlatest_lt hdisp_fit s5b hs5b_live hs5b_mem hs5b_rip hs5b_df hs5b_rax' hs5b_r8 hs5b_rdi hs5b_rsp hs5b_cs
      have hmid : Run e.fetch s4 [(e.base + 15#64, i15), (e.base + 19#64, i19)] s5b := by
        have hm : Run e.fetch s4 [(s4.rip, i15), (s5a.rip, i19)] s5b :=
          Run.step hs4_live hf15 (hs5a_eq ▸ Run.step hs5a_live hf19 (hs5b_eq ▸ Run.nil s5b))
        rw [hs4_rip, hs5a_rip] at hm
        exact hm
      have hfull : Run e.fetch e.cpu (runTrace e false false) f := by
        unfold runTrace
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
        exact run_append hpre (run_append hmid htail_run)
      have hf_pre : [i0, i3, i6, i13].foldl (fun st i => X86.step i st) e.cpu = s4 := by
        simpa using run_foldl_eq hpre
      have hf_mid : ([i0, i3, i6, i13] ++ [i15, i19]).foldl (fun st i => X86.step i st) e.cpu = s5b := by
        simpa using run_foldl_eq (run_append hpre hmid)
      have hobs_full : observe e.cpu ((runTrace e false false).map Prod.snd) =
          [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i13), (s4, i15), (s5a, i19)] ++
            observe s5b (tailTrace e |>.map Prod.snd) := by
        unfold runTrace
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, observe_append, hobs_head,
          hf_pre, hf_mid]
        simp only [observe, ← hs5a_eq, List.cons_append, List.nil_append]
      have haccs : accessList (observe e.cpu ((runTrace e false false).map Prod.snd)) =
          [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩,
           ⟨false, addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY), 8⟩,
           ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        rw [hobs_full]
        unfold accessList
        rw [List.flatMap_append]
        change accessList [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i13), (s4, i15), (s5a, i19)] ++
          accessList (observe s5b (tailTrace e |>.map Prod.snd)) = _
        rw [htail_acc]
        simp [accessList, hacc0, hacc3, hacc6, hacc13, hacc15, hacc19]
      rw [hmul_b, hadd_b]
      refine ⟨f, hfull, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hf_ret⟩
      · simp [runTrace, tailTrace, closes, isReturn, isCall, i0, i3, i6, i13, i15, i19, i28, i31, i34, i41, i50, i52, i55, i58]
      · simp only [project, hf_rax]
        by_cases hlt : latestTime m a < slotTimeSat m a <;> simp [hlt]
      · intro p; dsimp only [project]; rw [hf_mem, hmem0]
      · dsimp only [project]; unfold dataBytes
        rw [haccs]
        simp [List.filter_append, hfilter_sp]
      · dsimp only [project]; unfold dataBytes
        rw [haccs]; simp
      · change calls e (observe e.cpu ((runTrace e false false).map Prod.snd)) = []
        rw [hobs_full]
        apply calls_eq_nil_of_no_call
        intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | hx
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact htail_nc x hx
      · change stackUse e (observe e.cpu ((runTrace e false false).map Prod.snd)) = 8
        rw [hobs_full]
        apply stackUse_eq_of_const e _ 8
        · intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | hx
          · exact h8
          · dsimp only; rw [hs1_rsp]; exact h8
          · dsimp only; rw [hs2_rsp]; exact h8
          · dsimp only; rw [hs3_rsp]; exact h8
          · dsimp only; rw [hs4_rsp]; exact h8
          · dsimp only; rw [hs5a_rsp]; exact h8
          · rw [htail_sp x hx]; exact h8
        · simp

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f := by
  obtain ⟨f, hrun, hcl, hstat, hafter, hreads, hwrites, hcalls, hstack, hret⟩ :=
    exec_fn e m a hent hfix hadm hbound
  have hst_fit := hent.2.1
  have hgen_fit : Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold Fits STORE_GENESIS_TIME_MS; omega
  have hdur_fit : Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS; omega
  have hdisp_fit : Fits (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY STORE_CONFIG CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY; omega
  have hwithin_of : ∀ off, Fits (a.store + off) 8 → off + 8 ≤ STORE_FIXED →
      ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + off), 8⟩, spec.readable m a p := by
    intro off hof hle p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have hlt : a.store + off + k < 2 ^ 64 := by unfold Fits at hof; omega
    have hpn : (addr (a.store + off) + BitVec.ofNat 64 k).toNat = a.store + off + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.store + off < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt hlt]
    exact ⟨by omega, by omega⟩
  refine ⟨f, _, hrun, hcl, ?_, hret⟩
  refine
    { result := (result_iff hent).mpr ⟨hafter, hstat⟩
      writes := fun p hp => by rw [hwrites] at hp; simp at hp
      reads := fun p hp => by
        rw [hreads, List.mem_filter] at hp
        simp only [List.mem_append] at hp
        rcases hp.1 with (hp_dur | hp_gen) | hp2
        · exact Or.inl (hwithin_of STORE_SLOT_DURATION_MS hdur_fit (by decide) p hp_dur)
        · by_cases hmul : decide (2 ^ 64 ≤ a.slot * slotDurationMs m a) = true
          · simp [hmul] at hp_gen
          · simp [hmul] at hp_gen
            exact Or.inl (hwithin_of STORE_GENESIS_TIME_MS hgen_fit (by decide) p hp_gen)
        · exact Or.inl (hwithin_of STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY hdisp_fit (by decide) p hp2)
      unchanged := fun p _ _ _ => hafter p
      rollback := fun _ p _ => hafter p
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hcalls] at hc; simp at hc
      stack := by rw [hstack]; exact Nat.le_refl _
      steps := by
        dsimp only [project, runTrace, tailTrace, stepBound]
        by_cases h1 : decide (2 ^ 64 ≤ a.slot * slotDurationMs m a) = true <;>
          by_cases h2 : decide (2 ^ 64 ≤ a.slot * slotDurationMs m a + genesisTimeMs m a) = true <;>
          simp [h1, h2]
      effects := rfl }

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem u64At_eq_of_readable {m1 m2 : Lantern.Reference.Memory} {a : Args}
    (hfit : Fits a.store STORE_FIXED)
    (hagree : ∀ p, spec.readable m1 a p → ¬spec.secret m1 a p → m1 p = m2 p)
    (off : Nat) (hoff : off + 8 ≤ STORE_FIXED) :
    u64At m1 (a.store + off) = u64At m2 (a.store + off) := by
  have hstep : ∀ w k, k + w ≤ 8 →
      readLE m1 (a.store + off + k) w = readLE m2 (a.store + off + k) w := by
    intro w
    induction w with
    | zero => intro k _; rfl
    | succ w ih =>
      intro k hk
      unfold readLE byteAt
      have hlt : a.store + off + k < 2 ^ 64 := by unfold Fits at hfit; omega
      have haddr : (addr (a.store + off + k)).toNat = a.store + off + k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hwithin : spec.readable m1 a (addr (a.store + off + k)) := by
        change Within a.store STORE_FIXED (addr (a.store + off + k))
        rw [Within, haddr]; omega
      have hbyte : m1 (addr (a.store + off + k)) = m2 (addr (a.store + off + k)) :=
        hagree _ hwithin (by simp [spec, IsFutureSlot.spec])
      have htail := ih (k + 1) (by omega)
      rw [← Nat.add_assoc] at htail
      rw [hbyte, htail]
  exact hstep 8 0 (by omega)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hnonsec hex1 hex2
  change Env at e₁ e₂
  obtain ⟨f₁', hrun1, hcl1, _, _, hreads1, hwrites1, hcalls1, _, _⟩ :=
    exec_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', hrun2, hcl2, _, _, hreads2, hwrites2, hcalls2, _, _⟩ :=
    exec_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  obtain ⟨tr₁, hr₁, hc₁, hp₁⟩ := hex1
  obtain ⟨tr₂, hr₂, hc₂, hp₂⟩ := hex2
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr₂ hc₂
  have hdur : slotDurationMs m₁ a = slotDurationMs m₂ a :=
    u64At_eq_of_readable hent1.2.1 hnonsec STORE_SLOT_DURATION_MS (by decide)
  have hgen : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_eq_of_readable hent1.2.1 hnonsec STORE_GENESIS_TIME_MS (by decide)
  obtain ⟨hbase, htext, _, hbound, _, hrsp, _, _⟩ := hpub
  have hstack_eq : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by
    unfold stack stackLow; rw [hrsp, hbound]
  have hcode_eq : ∀ p, code e₁ p ↔ code e₂ p := fun p => by
    unfold code; rw [hbase, htext]
  have hfilt_eq : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    have h1 : decide (stack e₁ p) = decide (stack e₂ p) := by
      by_cases hs : stack e₁ p
      · simp [hs, (hstack_eq p).mp hs]
      · simp [hs, mt (hstack_eq p).mpr hs]
    have h2 : decide (code e₁ p) = decide (code e₂ p) := by
      by_cases hc : code e₁ p
      · simp [hc, (hcode_eq p).mp hc]
      · simp [hc, mt (hcode_eq p).mpr hc]
    rw [h1, h2]
  rw [hp₁, hp₂]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hreads1, hreads2, hdur, hfilt_eq]
  · rw [hwrites1, hwrites2]
  · rw [hcalls1, hcalls2]
  · rfl
  · dsimp only [project, runTrace, tailTrace]
    rw [hdur, hgen]
    cases decide (2 ^ 64 ≤ a.slot * slotDurationMs m₂ a) <;>
      cases decide (2 ^ 64 ≤ a.slot * slotDurationMs m₂ a + genesisTimeMs m₂ a) <;> rfl

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let a : Args := ⟨0x20000, 5, 1000⟩
  let codeMem : Mem := mkCodeMem base bytes0
  let mem : Mem := codeMem.write (addr (a.store + STORE_SLOT_DURATION_MS)) 1#8
  let regs : Regs := (((({} : Regs).set .rsp rsp).set .rdi (addr a.store)).set .rsi (addr a.slot)).set .rdx (addr a.current_time_ms)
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
  have hnot_code : ∀ j : Fin bytes0.size,
      base + BitVec.ofNat 64 j.val ≠ addr (a.store + STORE_SLOT_DURATION_MS) := by
    intro j heq
    have h1 := congrArg BitVec.toNat heq
    have hj : j.val < 59 := by rw [← bytes0_size]; exact j.isLt
    have hb0 : (0x1000#64 : Val).toNat = 0x1000 := rfl
    have hj_lt : j.val < 2 ^ 64 := by omega
    have hs_lt : 0x1000 + j.val < 2 ^ 64 := by omega
    have hd_lt : a.store + STORE_SLOT_DURATION_MS < 2 ^ 64 := by
      simp only [a, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS]; omega
    have hlhs : (base + BitVec.ofNat 64 j.val).toNat = 0x1000 + j.val := by
      change (0x1000#64 + BitVec.ofNat 64 j.val).toNat = 0x1000 + j.val
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hs_lt]
    have hrhs : (addr (a.store + STORE_SLOT_DURATION_MS)).toNat = a.store + STORE_SLOT_DURATION_MS := by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_lt]
    rw [hlhs, hrhs] at h1
    simp only [a, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] at h1
    omega
  have hcm := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hload : bytesLoaded bytes0 base mem := by
    refine ⟨hcm.1, fun k => ⟨(hcm.2 k).1, ?_⟩⟩
    rw [Mem.read_write_ne _ _ _ _ (hnot_code k)]
    exact (hcm.2 k).2
  have hdur_nz : slotDurationMs mem.read a ≠ 0 := by
    have hb0 : mem.read (addr (a.store + STORE_SLOT_DURATION_MS)) = 1#8 :=
      Mem.read_write_same codeMem (addr (a.store + STORE_SLOT_DURATION_MS)) 1#8
    have hbyte0 : (byteAt mem.read (a.store + STORE_SLOT_DURATION_MS)).toNat = 1 := by
      simp [byteAt, hb0]; decide
    have hu : slotDurationMs mem.read a =
        (byteAt mem.read (a.store + STORE_SLOT_DURATION_MS)).toNat +
          256 * readLE mem.read (a.store + STORE_SLOT_DURATION_MS + 1) 7 := rfl
    rw [hu, hbyte0]
    omega
  have hcode_zero : ∀ p : Val, 0x20000 ≤ p.toNat → p.toNat < 0x20000 + STORE_FIXED →
      codeMem.read p = 0#8 := by
    intro p hp1 hp2
    unfold codeMem mkCodeMem Mem.read
    rw [List.find?_eq_none.mpr]
    · simp
    · intro x hx
      simp only [List.mem_map, List.mem_finRange] at hx
      obtain ⟨j, _, rfl⟩ := hx
      have hj : j.val < 59 := by rw [← bytes0_size]; exact j.isLt
      have h1 : (base + BitVec.ofNat 64 j.val).toNat = 0x1000 + j.val := by
        change (0x1000#64 + BitVec.ofNat 64 j.val).toNat = 0x1000 + j.val
        rw [BitVec.toNat_add, show (0x1000#64 : Val).toNat = 0x1000 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x1000 + j.val < 2 ^ 64)]
      simp only [beq_iff_eq]
      intro heq
      have hpt := congrArg BitVec.toNat heq
      rw [h1] at hpt
      omega
  have hdisp_zero : maxGossipClockDisparity mem.read a = 0 := by
    have hbyte : ∀ k, k < 8 → mem.read (addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k)) = 0#8 := by
      intro k hk
      have hne : addr (a.store + STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) ≠
          addr (a.store + STORE_SLOT_DURATION_MS) := by
        intro heq
        have h1 := congrArg BitVec.toNat heq
        simp only [a, STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY, STORE_SLOT_DURATION_MS, STORE_CONFIG,
          CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY, CONFIG_SLOT_DURATION_MS] at h1
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
        omega
      rw [Mem.read_write_ne _ _ _ _ hne]
      apply hcode_zero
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
        unfold readLE byteAt
        rw [hbyte k (by omega)]
        have htail := ih (k + 1) (by omega)
        rw [← Nat.add_assoc] at htail
        rw [htail]
        rfl
    exact hstep 8 0 (by omega)
  have hlatest_lt : latestTime mem.read a < 2 ^ 64 - 1 := by
    unfold latestTime; rw [hdisp_zero]; simp only [a]; omega
  refine ⟨e, mem.read, a, ⟨by decide, by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide,
    by decide, by decide, hdur_nz, hlatest_lt⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList] at hi; omega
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
        · change ¬(p - 0x1000#64).toNat < 59
          have hb0 : (0x1000#64 : Val).toNat = 0x1000 := rfl
          rw [BitVec.toNat_sub, hb0]
          have plt := p.isLt
          omega
        · rintro ⟨h1, h2⟩; dsimp only [a, STORE_FIXED, STORE_CONFIG, CONFIG_SIZE] at h1 h2; omega
        · intro hw; cases hw
      dataApart := fun _ hw => by cases hw
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun _ hw => by cases hw }

end Lantern.X86_64.lantern_is_future_slot
