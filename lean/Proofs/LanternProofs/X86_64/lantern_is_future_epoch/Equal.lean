import LanternReference.IsFutureEpoch
import LanternModels.X86_64.lantern_is_future_epochImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
Formal verification of `lantern_is_future_epoch` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0) across both presets (`mainnet`, `minimal`)
and all 8 forks (`phase0`..`gloas`), covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_is_future_epoch

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_future_epoch
open Lantern.Reference
open Lantern.Reference.IsFutureEpoch
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsFutureEpoch.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 12

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, _, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem variantBytes_eq_presetBytes {v : Variant} (hv : v ∈ variants) :
    variantBytes v = presetBytes v.preset := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 54 := by
  cases p <;> decide

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩
private def i3 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 0x280#64 }), 7⟩
private def i10 : Instr := ⟨.jcc .ae 7#64, 2⟩
private def i12 : Instr := ⟨.mov .q (.reg .rax) (.imm 0xffffffffffffffff#64), 7⟩
private def i19 : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rdi, disp := 0x10#64 }), 4⟩
private def i23 : Instr := ⟨.jcc .b 0x17#64, 2⟩
private def i25 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i27 : Instr := ⟨.muldiv .div .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩
private def i34 (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i38 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩
private def i41 : Instr := ⟨.setcc .b (.reg .rax), 3⟩
private def i44 : Instr := ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
private def i47 : Instr := ⟨.ret, 1⟩
private def i48 : Instr := ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩
private def i53 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 10 => some i10
  | 12 => some i12
  | 19 => some i19
  | 23 => some i23
  | 25 => some i25
  | 27 => some i27
  | 34 => some (i34 p)
  | 38 => some i38
  | 41 => some i41
  | 44 => some i44
  | 47 => some i47
  | 48 => some i48
  | 53 => some i53
  | _  => none

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := presetBytes v.preset
  e.textSize = bs.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bs (instrAt v.preset) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

private def runTrace (e : Env) (p : Preset) (afterGenesis : Bool) : List (Val × Instr) :=
  if afterGenesis then
    [(e.base, i0), (e.base + 3#64, i3), (e.base + 10#64, i10), (e.base + 19#64, i19),
     (e.base + 23#64, i23), (e.base + 25#64, i25), (e.base + 27#64, i27),
     (e.base + 34#64, i34 p), (e.base + 38#64, i38), (e.base + 41#64, i41),
     (e.base + 44#64, i44), (e.base + 47#64, i47)]
  else
    [(e.base, i0), (e.base + 3#64, i3), (e.base + 10#64, i10), (e.base + 19#64, i19),
     (e.base + 23#64, i23), (e.base + 48#64, i48), (e.base + 53#64, i53)]

/-! ## Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rdx ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s = (s.setReg .q .rax (s.getReg .q .rdx)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i3 (s : Cpu) (hlive : s.ms = none) :
    let d := s.mem.readSize .q (s.regs.get .rdi + 0x280#64)
    let s' := X86.step i3 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .rax).toNat + d.toNat) ∧
    s'.regs.get .rax = s.regs.get .rax + d ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i3 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rax)
        (s.mem.readSize .q (s.regs.get .rdi + 0x280#64)) s.flags)).setReg .q .rax
        (Value.trunc .q (Flags.addResult .q (s.getReg .q .rax)
          (s.mem.readSize .q (s.regs.get .rdi + 0x280#64))))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip_flags, Cpu.setReg_flags, Cpu.setFlags_flags, Flags.add, Flags.addCF,
      getReg_q, uval_q]
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.addResult, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i10_taken (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = false)
    (hcan : canonical (s.rip + 2#64 + 7#64) = true) :
    let s' := X86.step i10 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 7#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i10 s = s.setRip (s.rip + 2#64 + 7#64) := by
    simp [X86.step, hstop, i10, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan, Cpu.setRip]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i19 (s : Cpu) (hlive : s.ms = none) :
    let d := s.mem.readSize .q (s.regs.get .rdi + 0x10#64)
    let s' := X86.step i19 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rax).toNat < d.toNat) ∧
    s'.regs.get .rax = s.regs.get .rax - d ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rax)
        (s.mem.readSize .q (s.regs.get .rdi + 0x10#64)) s.flags)).setReg .q .rax
        (Value.trunc .q (Flags.subResult .q (s.getReg .q .rax)
          (s.mem.readSize .q (s.regs.get .rdi + 0x10#64))))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip_flags, Cpu.setReg_flags, Cpu.setFlags_flags, Flags.sub, Flags.subCF,
      getReg_q, uval_q]
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.subResult, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i23 (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 0x17#64) = true) :
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 0x17#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step i23 s = s.setRip (s.rip + 2#64 + 0x17#64) := by
      simp [X86.step, hstop, i23, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq, hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have heq : X86.step i23 s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, i23, Op.lockIllegal, Cc.eval, hcf, Cpu.setRip]
    rw [heq, ite_eq_right hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i25 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i25 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rdx = 0#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i25 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))
        s.undefBit.1 s.flags)).setReg .d .rdx
        (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i25, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rdx g hg.symm]

private theorem step_i27 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64)
    (hdnz : s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64) ≠ 0#64) :
    let s' := X86.step i27 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64
      ((s.regs.get .rax).toNat / (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  let d := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 }) = d := by
    simp [Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, d]
  have hdnz_nat : d.toNat ≠ 0 := by
    intro h0
    apply hdnz
    apply BitVec.eq_of_toNat_eq
    simpa [d] using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 })) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / d.toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % d.toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / d.toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat d.toNat
      omega
    simp [hdnz_nat, hge]
  have heq : X86.step i27 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 })) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 7#64)) := by
    simp [X86.step, hstop, i27, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]; rfl
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem shiftCount_nonzero (p : Preset) :
    Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) ≠ 0 := by
  cases p <;> decide

private theorem shiftCount_eq (p : Preset) :
    Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) = log2SlotsPerEpoch p := by
  cases p <;> decide

private theorem step_i34 (p : Preset) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i34 p) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rax >>> log2SlotsPerEpoch p ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hL : X86.Live s := by simp [X86.Live, hlive]
  have hs := X86.step_shift_reg_nonzero (len := 4) .shr .q .rax
    (BitVec.ofNat 8 (log2SlotsPerEpoch p)) hL (shiftCount_nonzero p)
  change X86.step (i34 p) s = _ at hs
  rw [hs]
  have hsc : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) = log2SlotsPerEpoch p :=
    shiftCount_eq p
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only
    rw [regs_set_same]
    simp [Value.writeView, getReg_q, hsc]
  · intro g hg
    dsimp only
    rw [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_i38 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i38 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rax).toNat < (s.regs.get .rsi).toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i38 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rax) (s.getReg .q .rsi) s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i38, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.subCF, getReg_q, uval_q]

private theorem trunc_b_writeView_b (x v : Val) :
    Value.trunc .b (Value.writeView .b x v) = Value.trunc .b v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [Value.trunc, Value.writeView, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  by_cases hk8 : k < 8
  · have hm : (Size.b.mask : Val).getLsbD k = true := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [hm]
  · have hm : (Size.b.mask : Val).getLsbD k = false := by
      change (0xff#64 : Val).getLsbD k = false
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0xff < 2 ^ 64), Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not]
      have h256 : 0xff < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 0xff < 2 ^ 8)
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt h256]; decide
    simp [hm]

private theorem step_i41 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i41 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    Value.trunc .b (s'.regs.get .rax) = (if s.flags.cf then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i41 s =
      (s.setReg .b .rax (if Cc.b.eval s.flags then 1 else 0)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i41, Op.lockIllegal, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · have hcc : Cc.b.eval s.flags = s.flags.cf := rfl
    rw [hcc, Cpu.setRip_regs, Cpu.setReg]
    simp only [Bool.false_eq_true, ↓reduceIte, regs_set_same, trunc_b_writeView_b]
    cases s.flags.cf <;> decide
  · intro g hg
    simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i44 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i44 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = Value.trunc .b (s.regs.get .rax) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i44 s =
      (s.setReg .d .rax (Value.zext .b (s.readOperand .b (s.rip + 3#64) (.reg .rax)))).setRip
        (s.rip + 3#64) := by
    simp [X86.step, hstop, i44, Op.lockIllegal]
  have hzext : Value.zext .b (s.readOperand .b (s.rip + 3#64) (.reg .rax)) =
      Value.trunc .b (s.regs.get .rax) := by
    simp only [Cpu.readOperand, Cpu.getReg, Value.zext, Value.trunc, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.and_assoc]
    have hmask : Size.b.mask &&& Size.b.mask = Size.b.mask := by decide
    rw [hmask]
  have htrunc_d : Value.trunc .d (Value.trunc .b (s.regs.get .rax)) =
      Value.trunc .b (s.regs.get .rax) := by
    simp only [Value.trunc, BitVec.and_assoc]
    have hmask : Size.b.mask &&& Size.d.mask = Size.b.mask := by decide
    rw [hmask]
  rw [heq, hzext]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, htrunc_d]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i48 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i48 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 1#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i48 s = (s.setReg .d .rax (Value.trunc .d 1#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i48, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (1#64 : Val) = 1#64 := by decide
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, htrunc]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    (X86.step ⟨.ret, 1⟩ s).ms = none ∧ (X86.step ⟨.ret, 1⟩ s).mem = s.mem ∧
    (X86.step ⟨.ret, 1⟩ s).rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    (X86.step ⟨.ret, 1⟩ s).flags.df = s.flags.df ∧
    (X86.step ⟨.ret, 1⟩ s).regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → (X86.step ⟨.ret, 1⟩ s).regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_⟩
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ## Execution & Guarantees -/

private theorem exec_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (afterGenesis : Bool)
    (hbranch : if afterGenesis = true then
        genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a
      else
        a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hfmatch : PresetMatch e a.preset) :
    let ep := ((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
      slotDurationMs m a) >>> log2SlotsPerEpoch a.preset
    ∃ f, Run e.fetch e.cpu (runTrace e a.preset afterGenesis) f ∧
      closes 0 (runTrace e a.preset afterGenesis) = true ∧
      (project e f (runTrace e a.preset afterGenesis)).status =
        (if afterGenesis = true then (if ep < a.epoch then 1 else 0) else 1) ∧
      Returned e f ∧
      (∀ p, f.mem.read p = m p) := by
  intro ep
  obtain ⟨_, hstore_fit, hep_lt, htime_lt, hdur_nz, hnoOv⟩ := hent
  obtain ⟨v, _, hvp, htext, hentry, hfetch, hload_eq, _⟩ := hfmatch
  have hbs_size : (presetBytes v.preset).size = 54 := presetBytes_size v.preset
  have hload : bytesLoaded (presetBytes v.preset) e.base e.cpu.mem := by
    rw [← hload_eq]; exact hadm.loaded
  have hlive := hadm.live
  have hmem0 := hadm.memory
  have hdf := hadm.direction
  have hretcan := hadm.returnCanonical
  have hrdi : e.cpu.regs.get .rdi = addr a.store := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.epoch := hadm.argValues 1 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.currentTimeMs := hadm.argValues 2 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by
    have hpc := hadm.pc; rw [hentry] at hpc; simpa using hpc
  have hrip0_off : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa using hrip0
  have hfit_store_nat : a.store + 2224 ≤ 2 ^ 64 := hstore_fit
  have hfit_disp : Fits (a.store + STORE_MAX_DISPARITY_OFFSET) 8 := by
    unfold Fits STORE_MAX_DISPARITY_OFFSET STORE_CONFIG_OFFSET
      CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY_OFFSET
    omega
  have hfit_gen : Fits (a.store + STORE_GENESIS_TIME_MS_OFFSET) 8 := by
    unfold Fits STORE_GENESIS_TIME_MS_OFFSET; omega
  have hfit_dur : Fits (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8 := by
    unfold Fits STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET; omega
  have hea_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAX_DISPARITY_OFFSET) :=
    addr_add_nat a.store 0x280 (by unfold Fits at hfit_disp; omega)
  have hea_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS_OFFSET) :=
    addr_add_nat a.store 16 (by unfold Fits at hfit_gen; omega)
  have hea_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) :=
    addr_add_nat a.store 416 (by unfold Fits at hfit_dur; omega)
  have hdisp_val : e.cpu.mem.readSize .q (addr a.store + 0x280#64) =
      BitVec.ofNat 64 (maxGossipClockDisparity m a) := by
    rw [hea_disp]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_disp
  have hgen_val : e.cpu.mem.readSize .q (addr a.store + 0x10#64) =
      BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hea_gen]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_gen
  have hdur_val : e.cpu.mem.readSize .q (addr a.store + 0x1a0#64) =
      BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hea_dur]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_dur
  -- Step 0: i0 (mov rax, rdx)
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch, hvp]
    exact fetchAt_of_loaded _ _ _ _ 0 i0 (by rw [← hvp]; exact hload) hrip0_off (by simp [instrAt])
      (by rw [presetBytes_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0]
  have hs1_load : bytesLoaded (presetBytes v.preset) e.base s1.mem := hs1_mem ▸ hload
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = addr a.epoch := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide)]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hs1_regs g hg'
  have hs1_rax_val : s1.regs.get .rax = BitVec.ofNat 64 a.currentTimeMs := by rw [hs1_rax, hrdx]
  -- Step 1: i3 (add rax, [rdi + 0x280])
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch, hvp]
    exact fetchAt_of_loaded _ _ _ _ 3 i3 (by rw [← hvp]; exact hs1_load) hs1_rip (by simp [instrAt])
      (by rw [presetBytes_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have hst2 := step_i3 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_cf0, hs2_rax0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 10#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_load : bytesLoaded (presetBytes v.preset) e.base s2.mem := hs2_mem ▸ hs1_load
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_rsi : s2.regs.get .rsi = addr a.epoch := by rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g hg', hs1_cs g hg]
  have hs2_disp : s1.mem.readSize .q (s1.regs.get .rdi + 0x280#64) =
      BitVec.ofNat 64 (maxGossipClockDisparity m a) := by
    rw [hs1_mem, hs1_rdi, hdisp_val]
  have hsum_nat : (s1.regs.get .rax).toNat +
      (s1.mem.readSize .q (s1.regs.get .rdi + 0x280#64)).toNat =
        a.currentTimeMs + maxGossipClockDisparity m a := by
    rw [hs1_rax_val, hs2_disp, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htime_lt, Nat.mod_eq_of_lt (maxGossipClockDisparity_lt m a)]
  have hs2_cf : s2.flags.cf = false := by
    rw [hs2_cf0, hsum_nat]
    exact decide_eq_false (by omega)
  have hs2_rax : s2.regs.get .rax =
      BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
    rw [hs2_rax0, hs1_rax_val, hs2_disp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htime_lt, Nat.mod_eq_of_lt (maxGossipClockDisparity_lt m a)]
  -- Step 2: i10 (jae +7 -> 19)
  have hf10 : e.fetch s2 = some i10 := by
    rw [hfetch, hvp]
    exact fetchAt_of_loaded _ _ _ _ 10 i10 (by rw [← hvp]; exact hs2_load) hs2_rip (by simp [instrAt])
      (by rw [presetBytes_size]; decide)
  have hcan19 : canonical (s2.rip + 2#64 + 7#64) = true := by
    have hr19 : s2.rip + 2#64 + 7#64 = e.base + BitVec.ofNat 64 19 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [hr19]
    exact bytesLoaded_canonical_at hload 19 (by rw [hbs_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i10 s2 := ⟨_, rfl⟩
  have hst3 := step_i10_taken s2 hs2_live hs2_cf hcan19
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 19#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide)
  have hs3_load : bytesLoaded (presetBytes v.preset) e.base s3.mem := hs3_mem ▸ hs2_load
  have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hs3_regs, hs2_rdi]
  have hs3_rsi : s3.regs.get .rsi = addr a.epoch := by rw [hs3_regs, hs2_rsi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs3_regs, hs2_cs g hg]
  have hs3_rax : s3.regs.get .rax =
      BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
    rw [hs3_regs, hs2_rax]
  -- Step 3: i19 (sub rax, [rdi + 0x10])
  have hf19 : e.fetch s3 = some i19 := by
    rw [hfetch, hvp]
    exact fetchAt_of_loaded _ _ _ _ 19 i19 (by rw [← hvp]; exact hs3_load) hs3_rip (by simp [instrAt])
      (by rw [presetBytes_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i19 s3 := ⟨_, rfl⟩
  have hst4 := step_i19 s3 hs3_live
  rw [← hs4_eq] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_cf0, hs4_rax0, hs4_regs⟩ := hst4
  have hs4_rip : s4.rip = e.base + 23#64 := by
    rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_load : bytesLoaded (presetBytes v.preset) e.base s4.mem := hs4_mem ▸ hs3_load
  have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hs4_regs .rdi (by decide), hs3_rdi]
  have hs4_rsi : s4.regs.get .rsi = addr a.epoch := by rw [hs4_regs .rsi (by decide), hs3_rsi]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
  have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs4_regs g hg', hs3_cs g hg]
  have hs4_cf : s4.flags.cf =
      decide (a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a) := by
    rw [hs4_cf0, hs3_rax, hs3_mem, hs2_mem, hs1_mem, hs3_rdi, hgen_val,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hnoOv, Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
  have hs4_rax : s4.regs.get .rax =
      BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) -
        BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs4_rax0, hs3_rax, hs3_mem, hs2_mem, hs1_mem, hs3_rdi, hgen_val]
  -- Step 4: i23 (jb +0x17 -> 48)
  have hf23 : e.fetch s4 = some i23 := by
    rw [hfetch, hvp]
    exact fetchAt_of_loaded _ _ _ _ 23 i23 (by rw [← hvp]; exact hs4_load) hs4_rip (by simp [instrAt])
      (by rw [presetBytes_size]; decide)
  have hcan48 : s4.flags.cf = true → canonical (s4.rip + 2#64 + 0x17#64) = true := by
    intro _
    have hr48 : s4.rip + 2#64 + 0x17#64 = e.base + BitVec.ofNat 64 48 := by
      rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [hr48]
    exact bytesLoaded_canonical_at hload 48 (by rw [hbs_size]; decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i23 s4 := ⟨_, rfl⟩
  have hst5 := step_i23 s4 hs4_live hcan48
  rw [← hs5_eq] at hst5
  obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_regs⟩ := hst5
  cases afterGenesis
  · -- Before genesis: latest < genesisTimeMs -> jump to 48, return 1
    have hlt : a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a := by
      simpa using hbranch
    have hcf_true : s4.flags.cf = true := by rw [hs4_cf]; exact decide_eq_true hlt
    have hs5_rip : s5.rip = e.base + 48#64 := by
      rw [hs5_rip0, hcf_true, ite_eq_left rfl, hs4_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs5_load : bytesLoaded (presetBytes v.preset) e.base s5.mem := hs5_mem ▸ hs4_load
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs, hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs5_regs, hs4_cs g hg]
    -- Step 5: i48 (mov eax, 1)
    have hf48 : e.fetch s5 = some i48 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 48 i48 (by rw [← hvp]; exact hs5_load) hs5_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i48 s5 := ⟨_, rfl⟩
    have hst6 := step_i48 s5 hs5_live
    rw [← hs6_eq] at hst6
    obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_rax, hs6_regs⟩ := hst6
    have hs6_rip : s6.rip = e.base + 53#64 := by
      rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_load : bytesLoaded (presetBytes v.preset) e.base s6.mem := hs6_mem ▸ hs5_load
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs .rsp (by decide), hs5_rsp]
    have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs6_regs g hg', hs5_cs g hg]
    -- Step 6: i53 (ret)
    have hf53 : e.fetch s6 = some i53 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 53 i53 (by rw [← hvp]; exact hs6_load) hs6_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    have hs6_can : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
      rw [hs6_rsp, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i53 s6 := ⟨_, rfl⟩
    have hstf : (X86.step i53 s6).ms = none ∧ (X86.step i53 s6).mem = s6.mem ∧
        (X86.step i53 s6).rip = s6.mem.readSize .q (s6.regs.get .rsp) ∧
        (X86.step i53 s6).flags.df = s6.flags.df ∧
        (X86.step i53 s6).regs.get .rsp = s6.regs.get .rsp + 8#64 ∧
        (∀ g, g ≠ .rsp → (X86.step i53 s6).regs.get g = s6.regs.get g) :=
      step_ret s6 hs6_live hs6_can
    rw [← hf_eq] at hstf
    obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i10), (s3.rip, i19),
         (s4.rip, i23), (s5.rip, i48), (s6.rip, i53)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf3
          (hs2_eq ▸ .step hs2_live hf10
            (hs3_eq ▸ .step hs3_live hf19
              (hs4_eq ▸ .step hs4_live hf23
                (hs5_eq ▸ .step hs5_live hf48
                  (hs6_eq ▸ .step hs6_live hf53 (hf_eq ▸ .nil f)))))))
    have htr_eq : [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i10), (s3.rip, i19),
        (s4.rip, i23), (s5.rip, i48), (s6.rip, i53)] = runTrace e a.preset false := by
      unfold runTrace
      rw [ite_eq_right (by decide), hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · simp [runTrace, closes, isReturn, isCall, i0, i3, i10, i19, i23, i48, i53]
    · simp only [project, Bool.false_eq_true, ↓reduceIte]
      rw [hf_regs .rax (by decide), hs6_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs6_rsp, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
      · rw [hf_rsp_val, hs6_rsp]; rfl
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs6_cs g hg]
      · rw [hf_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro p
      rw [hf_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hmem0]
  · -- After genesis: genesisTimeMs ≤ latest
    have hle : genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a := by
      simpa using hbranch
    have hcf_false : s4.flags.cf = false := by rw [hs4_cf]; exact decide_eq_false (by omega)
    have hs5_rip : s5.rip = e.base + 25#64 := by
      rw [hs5_rip0, hcf_false, ite_eq_right (by decide), hs4_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs5_load : bytesLoaded (presetBytes v.preset) e.base s5.mem := hs5_mem ▸ hs4_load
    have hs5_rdi : s5.regs.get .rdi = addr a.store := by rw [hs5_regs, hs4_rdi]
    have hs5_rsi : s5.regs.get .rsi = addr a.epoch := by rw [hs5_regs, hs4_rsi]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs, hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs5_regs, hs4_cs g hg]
    have hs5_rax : s5.regs.get .rax =
        BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) := by
      rw [hs5_regs, hs4_rax]
      have hge_bv : BitVec.ofNat 64 (genesisTimeMs m a) ≤
          BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (genesisTimeMs_lt m a), Nat.mod_eq_of_lt hnoOv]
        exact hle
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le hge_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnoOv, Nat.mod_eq_of_lt (genesisTimeMs_lt m a),
        Nat.mod_eq_of_lt (by omega)]
    -- Step 5: i25 (xor edx, edx)
    have hf25 : e.fetch s5 = some i25 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 25 i25 (by rw [← hvp]; exact hs5_load) hs5_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i25 s5 := ⟨_, rfl⟩
    have hst6 := step_i25 s5 hs5_live
    rw [← hs6_eq] at hst6
    obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_rdx, hs6_regs⟩ := hst6
    have hs6_rip : s6.rip = e.base + 27#64 := by
      rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_load : bytesLoaded (presetBytes v.preset) e.base s6.mem := hs6_mem ▸ hs5_load
    have hs6_rdi : s6.regs.get .rdi = addr a.store := by rw [hs6_regs .rdi (by decide), hs5_rdi]
    have hs6_rsi : s6.regs.get .rsi = addr a.epoch := by rw [hs6_regs .rsi (by decide), hs5_rsi]
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs .rsp (by decide), hs5_rsp]
    have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rdx := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs6_regs g hg', hs5_cs g hg]
    have hs6_rax : s6.regs.get .rax =
        BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) := by
      rw [hs6_regs .rax (by decide), hs5_rax]
    -- Step 6: i27 (divq [rdi + 0x1a0])
    have hf27 : e.fetch s6 = some i27 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 27 i27 (by rw [← hvp]; exact hs6_load) hs6_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    have hs6_dur : s6.mem.readSize .q (s6.regs.get .rdi + 0x1a0#64) =
        BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs6_rdi, hdur_val]
    have hs6_dur_nz : s6.mem.readSize .q (s6.regs.get .rdi + 0x1a0#64) ≠ 0#64 := by
      rw [hs6_dur]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a), BitVec.toNat_zero] at this
      omega
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i27 s6 := ⟨_, rfl⟩
    have hst7 := step_i27 s6 hs6_live hs6_rdx hs6_dur_nz
    rw [← hs7_eq] at hst7
    obtain ⟨hs7_live, hs7_mem, hs7_rip0, hs7_df, hs7_rax0, hs7_regs⟩ := hst7
    have hs7_rip : s7.rip = e.base + 34#64 := by
      rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_load : bytesLoaded (presetBytes v.preset) e.base s7.mem := hs7_mem ▸ hs6_load
    have hs7_rsi : s7.regs.get .rsi = addr a.epoch := by
      rw [hs7_regs .rsi (by decide) (by decide), hs6_rsi]
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs7_regs .rsp (by decide) (by decide), hs6_rsp]
    have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg1 : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg2 : g ≠ .rdx := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs7_regs g hg1 hg2, hs6_cs g hg]
    have hs7_rax : s7.regs.get .rax =
        BitVec.ofNat 64 ((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
          slotDurationMs m a) := by
      rw [hs7_rax0, hs6_rax, hs6_dur, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a < 2 ^ 64),
        Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
    -- Step 7: i34 (shr rax, log2SlotsPerEpoch)
    have hi34_len : 34 + (i34 a.preset).len ≤ (presetBytes a.preset).size := by
      rw [presetBytes_size]; cases a.preset <;> decide
    have hf34 : e.fetch s7 = some (i34 a.preset) := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 34 (i34 a.preset) (by rw [← hvp]; exact hs7_load) hs7_rip
        (by simp [instrAt]) hi34_len
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step (i34 a.preset) s7 := ⟨_, rfl⟩
    have hst8 := step_i34 a.preset s7 hs7_live
    rw [← hs8_eq] at hst8
    obtain ⟨hs8_live, hs8_mem, hs8_rip0, hs8_df, hs8_rax0, hs8_regs⟩ := hst8
    have hs8_rip : s8.rip = e.base + 38#64 := by
      rw [hs8_rip0, hs7_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs8_load : bytesLoaded (presetBytes v.preset) e.base s8.mem := hs8_mem ▸ hs7_load
    have hs8_rsi : s8.regs.get .rsi = addr a.epoch := by rw [hs8_regs .rsi (by decide), hs7_rsi]
    have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_regs .rsp (by decide), hs7_rsp]
    have hs8_cs : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs8_regs g hg', hs7_cs g hg]
    have hep_lt64 : ep < 2 ^ 64 := by
      have hdiv_le : (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
          slotDurationMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a :=
        Nat.div_le_self _ _
      have hsh_le : ep ≤ (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
          slotDurationMs m a := by
        dsimp only [ep]; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      omega
    have hs8_rax : s8.regs.get .rax = BitVec.ofNat 64 ep := by
      rw [hs8_rax0, hs7_rax]
      apply BitVec.eq_of_toNat_eq
      have hdiv_lt : (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
          slotDurationMs m a < 2 ^ 64 := by
        have := Nat.div_le_self (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a)
          (slotDurationMs m a)
        omega
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep_lt64]
    -- Step 8: i38 (cmp rax, rsi)
    have hf38 : e.fetch s8 = some i38 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 38 i38 (by rw [← hvp]; exact hs8_load) hs8_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step i38 s8 := ⟨_, rfl⟩
    have hst9 := step_i38 s8 hs8_live
    rw [← hs9_eq] at hst9
    obtain ⟨hs9_live, hs9_mem, hs9_rip0, hs9_df, hs9_cf0, hs9_regs⟩ := hst9
    have hs9_rip : s9.rip = e.base + 41#64 := by
      rw [hs9_rip0, hs8_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs9_load : bytesLoaded (presetBytes v.preset) e.base s9.mem := hs9_mem ▸ hs8_load
    have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_regs, hs8_rsp]
    have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs9_regs, hs8_cs g hg]
    have hs9_cf : s9.flags.cf = decide (ep < a.epoch) := by
      rw [hs9_cf0, hs8_rax, hs8_rsi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hep_lt64, Nat.mod_eq_of_lt hep_lt]
    -- Step 9: i41 (setb al)
    have hf41 : e.fetch s9 = some i41 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 41 i41 (by rw [← hvp]; exact hs9_load) hs9_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Cpu, s10 = X86.step i41 s9 := ⟨_, rfl⟩
    have hst10 := step_i41 s9 hs9_live
    rw [← hs10_eq] at hst10
    obtain ⟨hs10_live, hs10_mem, hs10_rip0, hs10_df, hs10_al, hs10_regs⟩ := hst10
    have hs10_rip : s10.rip = e.base + 44#64 := by
      rw [hs10_rip0, hs9_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs10_load : bytesLoaded (presetBytes v.preset) e.base s10.mem := hs10_mem ▸ hs9_load
    have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs10_regs .rsp (by decide), hs9_rsp]
    have hs10_cs : ∀ g ∈ sysvCalleeSaved, s10.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs10_regs g hg', hs9_cs g hg]
    -- Step 10: i44 (movzbl al, eax)
    have hf44 : e.fetch s10 = some i44 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 44 i44 (by rw [← hvp]; exact hs10_load) hs10_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Cpu, s11 = X86.step i44 s10 := ⟨_, rfl⟩
    have hst11 := step_i44 s10 hs10_live
    rw [← hs11_eq] at hst11
    obtain ⟨hs11_live, hs11_mem, hs11_rip0, hs11_df, hs11_rax0, hs11_regs⟩ := hst11
    have hs11_rip : s11.rip = e.base + 47#64 := by
      rw [hs11_rip0, hs10_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs11_load : bytesLoaded (presetBytes v.preset) e.base s11.mem := hs11_mem ▸ hs10_load
    have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs11_regs .rsp (by decide), hs10_rsp]
    have hs11_cs : ∀ g ∈ sysvCalleeSaved, s11.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs11_regs g hg', hs10_cs g hg]
    have hs11_rax : s11.regs.get .rax = if ep < a.epoch then 1#64 else 0#64 := by
      rw [hs11_rax0, hs10_al, hs9_cf]
      by_cases h : ep < a.epoch <;> simp [h]
    -- Step 11: i47 (ret)
    have hf47 : e.fetch s11 = some i47 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 47 i47 (by rw [← hvp]; exact hs11_load) hs11_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    have hs11_can : canonical (s11.mem.readSize .q (s11.regs.get .rsp)) = true := by
      rw [hs11_rsp, hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem,
        hs4_mem, hs3_mem, hs2_mem, hs1_mem]
      exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i47 s11 := ⟨_, rfl⟩
    have hstf : (X86.step i47 s11).ms = none ∧ (X86.step i47 s11).mem = s11.mem ∧
        (X86.step i47 s11).rip = s11.mem.readSize .q (s11.regs.get .rsp) ∧
        (X86.step i47 s11).flags.df = s11.flags.df ∧
        (X86.step i47 s11).regs.get .rsp = s11.regs.get .rsp + 8#64 ∧
        (∀ g, g ≠ .rsp → (X86.step i47 s11).regs.get g = s11.regs.get g) :=
      step_ret s11 hs11_live hs11_can
    rw [← hf_eq] at hstf
    obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i10), (s3.rip, i19),
         (s4.rip, i23), (s5.rip, i25), (s6.rip, i27), (s7.rip, i34 a.preset),
         (s8.rip, i38), (s9.rip, i41), (s10.rip, i44), (s11.rip, i47)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf3
          (hs2_eq ▸ .step hs2_live hf10
            (hs3_eq ▸ .step hs3_live hf19
              (hs4_eq ▸ .step hs4_live hf23
                (hs5_eq ▸ .step hs5_live hf25
                  (hs6_eq ▸ .step hs6_live hf27
                    (hs7_eq ▸ .step hs7_live hf34
                      (hs8_eq ▸ .step hs8_live hf38
                        (hs9_eq ▸ .step hs9_live hf41
                          (hs10_eq ▸ .step hs10_live hf44
                            (hs11_eq ▸ .step hs11_live hf47 (hf_eq ▸ .nil f))))))))))))
    have htr_eq : [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i10), (s3.rip, i19),
        (s4.rip, i23), (s5.rip, i25), (s6.rip, i27), (s7.rip, i34 a.preset),
        (s8.rip, i38), (s9.rip, i41), (s10.rip, i44), (s11.rip, i47)] =
        runTrace e a.preset true := by
      unfold runTrace
      rw [ite_eq_left rfl, hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip,
        hs7_rip, hs8_rip, hs9_rip, hs10_rip, hs11_rip]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · simp [runTrace, closes, isReturn, isCall, i0, i3, i10, i19, i23, i25, i27, i34, i38, i41, i44, i47]
    · simp only [project, ↓reduceIte]
      rw [hf_regs .rax (by decide), hs11_rax]
      by_cases h : ep < a.epoch <;> simp [h]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs11_rsp, hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem,
          hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
      · rw [hf_rsp_val, hs11_rsp]; rfl
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs11_cs g hg]
      · rw [hf_df, hs11_df, hs10_df, hs9_df, hs8_df, hs7_df, hs6_df, hs5_df, hs4_df,
          hs3_df, hs2_df, hs1_df, hdf]
    · intro p
      rw [hf_mem, hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem, hs6_mem, hs5_mem,
        hs4_mem, hs3_mem, hs2_mem, hs1_mem, hmem0]

private theorem obs_properties (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (afterGenesis : Bool)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfmatch : PresetMatch e a.preset) :
    let obs := observe e.cpu ((runTrace e a.preset afterGenesis).map Prod.snd)
    dataBytes e false obs =
      (if afterGenesis = true then
        ((DataAccess.addresses ⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))
       else
        ((DataAccess.addresses ⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
    dataBytes e true obs = [] ∧
    (∀ p ∈ dataBytes e false obs, spec.readable m a p) ∧
    calls e obs = [] ∧
    stackUse e obs = 8 ∧
    (runTrace e a.preset afterGenesis).length ≤ stepBound m a := by
  obtain ⟨_, hstore_fit, _, htime_lt, hdur_nz, hnoOv⟩ := hent
  obtain ⟨v, _, _, _, hentry, _, hload_eq, _⟩ := hfmatch
  have hload : bytesLoaded (presetBytes v.preset) e.base e.cpu.mem := by
    rw [← hload_eq]; exact hadm.loaded
  have hlive := hadm.live
  have hmem0 := hadm.memory
  have hrdi : e.cpu.regs.get .rdi = addr a.store := hadm.argValues 0 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.currentTimeMs := hadm.argValues 2 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by
    have hpc := hadm.pc; rw [hentry] at hpc; simpa using hpc
  have hbound_ge : 8 ≤ e.bound := by rw [hbound]; change 8 ≤ stackBytes .x86_64; decide
  have hbound_lt : e.bound < 2 ^ 64 := by rw [hbound]; change stackBytes .x86_64 < 2 ^ 64; decide
  have hfit_store_nat : a.store + 2224 ≤ 2 ^ 64 := hstore_fit
  have hfit_disp : Fits (a.store + STORE_MAX_DISPARITY_OFFSET) 8 := by
    unfold Fits STORE_MAX_DISPARITY_OFFSET STORE_CONFIG_OFFSET
      CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY_OFFSET
    omega
  have hfit_gen : Fits (a.store + STORE_GENESIS_TIME_MS_OFFSET) 8 := by
    unfold Fits STORE_GENESIS_TIME_MS_OFFSET; omega
  have hfit_dur : Fits (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8 := by
    unfold Fits STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET; omega
  have hea_disp : addr a.store + 0x280#64 = addr (a.store + STORE_MAX_DISPARITY_OFFSET) :=
    addr_add_nat a.store 0x280 (by unfold Fits at hfit_disp; omega)
  have hea_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS_OFFSET) :=
    addr_add_nat a.store 16 (by unfold Fits at hfit_gen; omega)
  have hea_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) :=
    addr_add_nat a.store 416 (by unfold Fits at hfit_dur; omega)
  have hdisp_val : e.cpu.mem.readSize .q (addr a.store + 0x280#64) =
      BitVec.ofNat 64 (maxGossipClockDisparity m a) := by
    rw [hea_disp]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.store + STORE_MAX_DISPARITY_OFFSET) hmem0 hfit_disp
  have hdur_val : e.cpu.mem.readSize .q (addr a.store + 0x1a0#64) =
      BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hea_dur]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.store + STORE_SLOT_DURATION_MS_OFFSET) hmem0 hfit_dur
  have hread_disp_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hw := within_of_add hfit_disp hj
    unfold Within at hw; change Within a.store STORE_FIXED _; unfold Within
    unfold STORE_MAX_DISPARITY_OFFSET STORE_CONFIG_OFFSET
      CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY_OFFSET STORE_FIXED CONFIG_SIZE at *; omega
  have hread_gen_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hw := within_of_add hfit_gen hj
    unfold Within at hw; change Within a.store STORE_FIXED _; unfold Within
    unfold STORE_GENESIS_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE at *; omega
  have hread_dur_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hw := within_of_add hfit_dur hj
    unfold Within at hw; change Within a.store STORE_FIXED _; unfold Within
    unfold STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET
      STORE_FIXED CONFIG_SIZE at *; omega
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, _, hs1_rax, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 3#64 := by rw [hs1_rip0, hrip0]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide)]
  have hs1_rax_val : s1.regs.get .rax = BitVec.ofNat 64 a.currentTimeMs := by rw [hs1_rax, hrdx]
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have hst2 := step_i3 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, _, hs2_cf0, _, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 10#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_disp : s1.mem.readSize .q (s1.regs.get .rdi + 0x280#64) =
      BitVec.ofNat 64 (maxGossipClockDisparity m a) := by rw [hs1_mem, hs1_rdi, hdisp_val]
  have hsum_nat : (s1.regs.get .rax).toNat +
      (s1.mem.readSize .q (s1.regs.get .rdi + 0x280#64)).toNat =
        a.currentTimeMs + maxGossipClockDisparity m a := by
    rw [hs1_rax_val, hs2_disp, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htime_lt, Nat.mod_eq_of_lt (maxGossipClockDisparity_lt m a)]
  have hs2_cf : s2.flags.cf = false := by
    rw [hs2_cf0, hsum_nat]; exact decide_eq_false (by omega)
  have hcan19 : canonical (s2.rip + 2#64 + 7#64) = true := by
    have hr19 : s2.rip + 2#64 + 7#64 = e.base + BitVec.ofNat 64 19 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [hr19]
    exact bytesLoaded_canonical_at hload 19 (by rw [presetBytes_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i10 s2 := ⟨_, rfl⟩
  have hst3 := step_i10_taken s2 hs2_live hs2_cf hcan19
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, _, hs3_regs⟩ := hst3
  have hs3_rip : s3.rip = e.base + 19#64 := by
    rw [hs3_rip0, hs2_rip, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (e.base + ·) (by decide)
  have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hs3_regs, hs2_rdi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i19 s3 := ⟨_, rfl⟩
  have hst4 := step_i19 s3 hs3_live
  rw [← hs4_eq] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip0, _, _, _, hs4_regs⟩ := hst4
  have hs4_rip : s4.rip = e.base + 23#64 := by
    rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hs4_regs .rdi (by decide), hs3_rdi]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
  have hcan48 : s4.flags.cf = true → canonical (s4.rip + 2#64 + 0x17#64) = true := by
    intro _
    have hr48 : s4.rip + 2#64 + 0x17#64 = e.base + BitVec.ofNat 64 48 := by
      rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [hr48]
    exact bytesLoaded_canonical_at hload 48 (by rw [presetBytes_size]; decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i23 s4 := ⟨_, rfl⟩
  have hst5 := step_i23 s4 hs4_live hcan48
  rw [← hs5_eq] at hst5
  obtain ⟨hs5_live, hs5_mem, _, _, hs5_regs⟩ := hst5
  have hs5_rdi : s5.regs.get .rdi = addr a.store := by rw [hs5_regs, hs4_rdi]
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs, hs4_rsp]
  have hacc0 : accessOf i0 e.cpu = [] := by simp [accessOf, dataAccesses, i0, operandAccess]
  have hacc3 : accessOf i3 s1 = [⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩] := by
    simp [accessOf, dataAccesses, i3, operandAccess, Ea.addr, Ea.offset, hs1_rdi, hea_disp, Size.bytes]
  have hacc10 : accessOf i10 s2 = [] := by simp [accessOf, dataAccesses, i10]
  have hacc19 : accessOf i19 s3 = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩] := by
    simp [accessOf, dataAccesses, i19, operandAccess, Ea.addr, Ea.offset, hs3_rdi, hea_gen, Size.bytes]
  have hacc23 : accessOf i23 s4 = [] := by simp [accessOf, dataAccesses, i23]
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  cases afterGenesis
  · -- Before genesis (7 steps)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i48 s5 := ⟨_, rfl⟩
    have hst6 := step_i48 s5 hs5_live
    rw [← hs6_eq] at hst6
    obtain ⟨_, _, _, _, _, hs6_regs⟩ := hst6
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs .rsp (by decide), hs5_rsp]
    have hacc48 : accessOf i48 s5 = [] := by simp [accessOf, dataAccesses, i48, operandAccess]
    have hacc53 : accessOf i53 s6 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i53, hs6_rsp]
    have hret_filt := ret_accesses_filtered e s6 i53 rfl hbound_ge hbound_lt hs6_rsp
    have hmap : (runTrace e a.preset false).map Prod.snd =
        [i0, i3, i10, i19, i23, i48, i53] := rfl
    have hobs : observe e.cpu [i0, i3, i10, i19, i23, i48, i53] =
        [(e.cpu, i0), (s1, i3), (s2, i10), (s3, i19), (s4, i23), (s5, i48), (s6, i53)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
    rw [hmap, hobs]
    have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i3), (s2, i10), (s3, i19),
        (s4, i23), (s5, i48), (s6, i53)] =
        ((DataAccess.addresses ⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)) := by
      have hsp := hret_filt.1
      rw [hacc53] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc3, hacc10, hacc19, hacc23, hacc48, hacc53]
      simp [hsp, List.filter_append]
    have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i3), (s2, i10), (s3, i19),
        (s4, i23), (s5, i48), (s6, i53)] = [] := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc3, hacc10, hacc19, hacc23, hacc48, hacc53]
      simp
    refine ⟨by simpa using hread_eq, hwrite_eq, ?_, ?_, ?_, by simp [runTrace, stepBound]⟩
    · intro p hp
      rw [hread_eq, List.mem_filter] at hp
      rcases List.mem_append.mp hp.1 with h1 | h2
      · exact hread_disp_mem p h1
      · exact hread_gen_mem p h2
    · apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply stackUse_eq_of_const e _ 8
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h8
        · dsimp only; rw [hs1_rsp]; exact h8
        · dsimp only; rw [hs2_rsp]; exact h8
        · dsimp only; rw [hs3_rsp]; exact h8
        · dsimp only; rw [hs4_rsp]; exact h8
        · dsimp only; rw [hs5_rsp]; exact h8
        · dsimp only; rw [hs6_rsp]; exact h8
      · simp
  · -- After genesis (12 steps)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i25 s5 := ⟨_, rfl⟩
    have hst6 := step_i25 s5 hs5_live
    rw [← hs6_eq] at hst6
    obtain ⟨hs6_live, hs6_mem, _, _, hs6_rdx, hs6_regs⟩ := hst6
    have hs6_rdi : s6.regs.get .rdi = addr a.store := by rw [hs6_regs .rdi (by decide), hs5_rdi]
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs .rsp (by decide), hs5_rsp]
    have hs6_dur : s6.mem.readSize .q (s6.regs.get .rdi + 0x1a0#64) =
        BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs6_rdi, hdur_val]
    have hs6_dur_nz : s6.mem.readSize .q (s6.regs.get .rdi + 0x1a0#64) ≠ 0#64 := by
      rw [hs6_dur]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a), BitVec.toNat_zero] at this
      omega
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i27 s6 := ⟨_, rfl⟩
    have hst7 := step_i27 s6 hs6_live hs6_rdx hs6_dur_nz
    rw [← hs7_eq] at hst7
    obtain ⟨hs7_live, _, _, _, _, hs7_regs⟩ := hst7
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs7_regs .rsp (by decide) (by decide), hs6_rsp]
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step (i34 a.preset) s7 := ⟨_, rfl⟩
    have hst8 := step_i34 a.preset s7 hs7_live
    rw [← hs8_eq] at hst8
    obtain ⟨hs8_live, _, _, _, _, hs8_regs⟩ := hst8
    have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_regs .rsp (by decide), hs7_rsp]
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step i38 s8 := ⟨_, rfl⟩
    have hst9 := step_i38 s8 hs8_live
    rw [← hs9_eq] at hst9
    obtain ⟨hs9_live, _, _, _, _, hs9_regs⟩ := hst9
    have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_regs, hs8_rsp]
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Cpu, s10 = X86.step i41 s9 := ⟨_, rfl⟩
    have hst10 := step_i41 s9 hs9_live
    rw [← hs10_eq] at hst10
    obtain ⟨hs10_live, _, _, _, _, hs10_regs⟩ := hst10
    have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs10_regs .rsp (by decide), hs9_rsp]
    obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Cpu, s11 = X86.step i44 s10 := ⟨_, rfl⟩
    have hst11 := step_i44 s10 hs10_live
    rw [← hs11_eq] at hst11
    obtain ⟨_, _, _, _, _, hs11_regs⟩ := hst11
    have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs11_regs .rsp (by decide), hs10_rsp]
    have hacc25 : accessOf i25 s5 = [] := by simp [accessOf, dataAccesses, i25, operandAccess]
    have hacc27 : accessOf i27 s6 = [⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩] := by
      simp [accessOf, dataAccesses, i27, operandAccess, Ea.addr, Ea.offset, hs6_rdi, hea_dur, Size.bytes]
    have hacc34 : accessOf (i34 a.preset) s7 = [] := by simp [accessOf, dataAccesses, i34, operandAccess]
    have hacc38 : accessOf i38 s8 = [] := by simp [accessOf, dataAccesses, i38, operandAccess]
    have hacc41 : accessOf i41 s9 = [] := by simp [accessOf, dataAccesses, i41, operandAccess]
    have hacc44 : accessOf i44 s10 = [] := by simp [accessOf, dataAccesses, i44, operandAccess]
    have hacc47 : accessOf i47 s11 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i47, hs11_rsp]
    have hret_filt := ret_accesses_filtered e s11 i47 rfl hbound_ge hbound_lt hs11_rsp
    have hmap : (runTrace e a.preset true).map Prod.snd =
        [i0, i3, i10, i19, i23, i25, i27, i34 a.preset, i38, i41, i44, i47] := rfl
    have hobs : observe e.cpu [i0, i3, i10, i19, i23, i25, i27, i34 a.preset, i38, i41, i44, i47] =
        [(e.cpu, i0), (s1, i3), (s2, i10), (s3, i19), (s4, i23), (s5, i25),
         (s6, i27), (s7, i34 a.preset), (s8, i38), (s9, i41), (s10, i44), (s11, i47)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq,
        hs7_eq, hs8_eq, hs9_eq, hs10_eq, hs11_eq]
    rw [hmap, hobs]
    have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i3), (s2, i10), (s3, i19),
        (s4, i23), (s5, i25), (s6, i27), (s7, i34 a.preset), (s8, i38), (s9, i41),
        (s10, i44), (s11, i47)] =
        ((DataAccess.addresses ⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)) := by
      have hsp := hret_filt.1
      rw [hacc47] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc3, hacc10, hacc19, hacc23, hacc25, hacc27, hacc34, hacc38, hacc41, hacc44, hacc47]
      simp [hsp, List.filter_append, List.append_assoc]
    have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i3), (s2, i10), (s3, i19),
        (s4, i23), (s5, i25), (s6, i27), (s7, i34 a.preset), (s8, i38), (s9, i41),
        (s10, i44), (s11, i47)] = [] := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc3, hacc10, hacc19, hacc23, hacc25, hacc27, hacc34, hacc38, hacc41, hacc44, hacc47]
      simp
    refine ⟨by simpa using hread_eq, hwrite_eq, ?_, ?_, ?_, by simp [runTrace, stepBound]⟩
    · intro p hp
      rw [hread_eq, List.mem_filter] at hp
      rcases List.mem_append.mp hp.1 with h | h
      · rcases List.mem_append.mp h with h1 | h2
        · exact hread_disp_mem p h1
        · exact hread_gen_mem p h2
      · exact hread_dur_mem p h
    · apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply stackUse_eq_of_const e _ 8
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h8
        · dsimp only; rw [hs1_rsp]; exact h8
        · dsimp only; rw [hs2_rsp]; exact h8
        · dsimp only; rw [hs3_rsp]; exact h8
        · dsimp only; rw [hs4_rsp]; exact h8
        · dsimp only; rw [hs5_rsp]; exact h8
        · dsimp only; rw [hs6_rsp]; exact h8
        · dsimp only; rw [hs7_rsp]; exact h8
        · dsimp only; rw [hs8_rsp]; exact h8
        · dsimp only; rw [hs9_rsp]; exact h8
        · dsimp only; rw [hs10_rsp]; exact h8
        · dsimp only; rw [hs11_rsp]; exact h8
      · simp

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfmatch : PresetMatch e a.preset) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f := by
  by_cases hafter : genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a
  · obtain ⟨f, hrun, hcl, hst, hret, hmem⟩ :=
      exec_fn e m a true hafter hent hadm hfmatch
    have hobs := obs_properties e m a true hent hadm hbound hfmatch
    refine ⟨f, runTrace e a.preset true, hrun, hcl, ?_, hret⟩
    refine
      { result := ?_
        writes := fun p hp => by simp [project, hobs.2.1] at hp
        reads := fun p hp => Or.inl (hobs.2.2.1 p hp)
        unchanged := fun p _ _ _ => hmem p
        rollback := fun _ _ hst => absurd hst id
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by simp [project, hobs.2.2.2.1] at hc
        stack := by
          change stackUse e _ ≤ stackBytes .x86_64
          rw [hobs.2.2.2.2.1]; decide
        steps := hobs.2.2.2.2.2
        effects := rfl }
    dsimp only [spec, IsFutureEpoch.spec]
    rw [result_after_genesis hent.2.2.1 hent.2.2.2.1 hent.2.2.2.2.2 hafter hent.2.2.2.2.1]
    refine ⟨hmem, ?_⟩
    simpa only [↓reduceIte] using hst
  · have hbefore : a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a := by omega
    obtain ⟨f, hrun, hcl, hst, hret, hmem⟩ :=
      exec_fn e m a false hbefore hent hadm hfmatch
    have hobs := obs_properties e m a false hent hadm hbound hfmatch
    refine ⟨f, runTrace e a.preset false, hrun, hcl, ?_, hret⟩
    refine
      { result := ?_
        writes := fun p hp => by simp [project, hobs.2.1] at hp
        reads := fun p hp => Or.inl (hobs.2.2.1 p hp)
        unchanged := fun p _ _ _ => hmem p
        rollback := fun _ _ hst => absurd hst id
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by simp [project, hobs.2.2.2.1] at hc
        stack := by
          change stackUse e _ ≤ stackBytes .x86_64
          rw [hobs.2.2.2.2.1]; decide
        steps := hobs.2.2.2.2.2
        effects := rfl }
    dsimp only [spec, IsFutureEpoch.spec]
    rw [result_before_genesis hent.2.2.2.1 hent.2.2.2.2.2 hbefore]
    refine ⟨hmem, ?_⟩
    simpa only [Bool.false_eq_true, ↓reduceIte] using hst

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hfmatch⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret⟩ := eval_fn e m a hent hfix hadm hbound hfmatch
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem u64At_store_eq (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (off : Nat) (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED)
    (hpub : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hfit_off : Fits (a.store + off) 8 := by unfold Fits at hfit ⊢; omega
  have hbyte : ∀ j < 8, m₁ (addr (a.store + off + j)) = m₂ (addr (a.store + off + j)) := by
    intro j hj
    apply hpub
    · change Within a.store STORE_FIXED (addr (a.store + off + j))
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_off; omega)]
      omega
    · exact id
  simp only [u64At, readLE, byteAt]
  have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0]
  rw [show a.store + off + 1 = a.store + off + 1 from rfl, h1]
  rw [show a.store + off + 1 + 1 = a.store + off + 2 from rfl, h2]
  rw [show a.store + off + 2 + 1 = a.store + off + 3 from rfl, h3]
  rw [show a.store + off + 3 + 1 = a.store + off + 4 from rfl, h4]
  rw [show a.store + off + 4 + 1 = a.store + off + 5 from rfl, h5]
  rw [show a.store + off + 5 + 1 = a.store + off + 6 from rfl, h6]
  rw [show a.store + off + 6 + 1 = a.store + off + 7 from rfl, h7]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨⟨_, hadm₁, hbound₁⟩, hfmatch₁⟩ ⟨⟨_, hadm₂, hbound₂⟩, hfmatch₂⟩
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
  have hdisp_eq : maxGossipClockDisparity m₁ a = maxGossipClockDisparity m₂ a :=
    u64At_store_eq m₁ m₂ a STORE_MAX_DISPARITY_OFFSET (by decide) hent₁.2.1 hpub
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_store_eq m₁ m₂ a STORE_GENESIS_TIME_MS_OFFSET (by decide) hent₁.2.1 hpub
  by_cases hafter₁ : genesisTimeMs m₁ a ≤ a.currentTimeMs + maxGossipClockDisparity m₁ a
  · have hafter₂ : genesisTimeMs m₂ a ≤ a.currentTimeMs + maxGossipClockDisparity m₂ a := by
      rw [← hdisp_eq, ← hgen_eq]; exact hafter₁
    obtain ⟨f₁', hrun₁', hcl₁', _, _, _⟩ := exec_fn e₁ m₁ a true hafter₁ hent₁ hadm₁ hfmatch₁
    obtain ⟨f₂', hrun₂', hcl₂', _, _, _⟩ := exec_fn e₂ m₂ a true hafter₂ hent₂ hadm₂ hfmatch₂
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    rw [htr₁, htr₂]
    have hobs₁ := obs_properties e₁ m₁ a true hent₁ hadm₁ hbound₁ hfmatch₁
    have hobs₂ := obs_properties e₂ m₂ a true hent₂ hadm₂ hbound₂ hfmatch₂
    dsimp only [project]
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.1, hobs₂.2.1]
    · rw [hobs₁.2.2.2.1, hobs₂.2.2.2.1]
    · simp [runTrace]
  · have hbefore₁ : a.currentTimeMs + maxGossipClockDisparity m₁ a < genesisTimeMs m₁ a := by omega
    have hbefore₂ : a.currentTimeMs + maxGossipClockDisparity m₂ a < genesisTimeMs m₂ a := by
      rw [← hdisp_eq, ← hgen_eq]; exact hbefore₁
    obtain ⟨f₁', hrun₁', hcl₁', _, _, _⟩ := exec_fn e₁ m₁ a false hbefore₁ hent₁ hadm₁ hfmatch₁
    obtain ⟨f₂', hrun₂', hcl₂', _, _, _⟩ := exec_fn e₂ m₂ a false hbefore₂ hent₂ hadm₂ hfmatch₂
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    rw [htr₁, htr₂]
    have hobs₁ := obs_properties e₁ m₁ a false hent₁ hadm₁ hbound₁ hfmatch₁
    have hobs₂ := obs_properties e₂ m₂ a false hent₂ hadm₂ hbound₂ hfmatch₂
    dsimp only [project]
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.1, hobs₂.2.1]
    · rw [hobs₁.2.2.2.1, hobs₂.2.2.2.1]
    · simp [runTrace]

private theorem mem_writeSize_preserves_loaded (bs : ByteArray) (hbs : bs.size = 54)
    (base : Val) (mem : Mem) (a : Nat) (v : Val)
    (ha : Fits a 8) (hloaded : bytesLoaded bs base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bs.size)) :
    bytesLoaded bs base (mem.writeSize .q (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged mem a v ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact k.isLt

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 10, 0⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let codeMem : Mem := mkCodeMem base bytes0
  let mem : Mem := codeMem.writeSize .q (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) 12000#64
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.store)).set .rsi (addr a.epoch)).set .rdx
      (addr a.currentTimeMs)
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
      fetch := fetchAt bytes0 (instrAt .mainnet) base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hv : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hcodeLoad : bytesLoaded bytes0 base codeMem :=
    mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hfit_dur : Fits (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8 := by
    unfold Fits STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET a
    decide
  have hfit_disp : Fits (a.store + STORE_MAX_DISPARITY_OFFSET) 8 := by
    unfold Fits STORE_MAX_DISPARITY_OFFSET STORE_CONFIG_OFFSET
      CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY_OFFSET a
    decide
  have hload : bytesLoaded bytes0 base mem := by
    apply mem_writeSize_preserves_loaded bytes0 (by decide) base codeMem
      (a.store + STORE_SLOT_DURATION_MS_OFFSET) 12000#64 hfit_dur hcodeLoad
    intro q hq hc
    change 0x20000 + 416 ≤ q.toNat ∧ q.toNat < 0x20000 + 416 + 8 at hq
    change (q - 0x1000#64).toNat < 54 at hc
    have hge : (0x1000#64 : Val) ≤ q := by
      simp only [BitVec.le_def]; change 0x1000 ≤ q.toNat; omega
    rw [BitVec.toNat_sub_of_le hge, show (0x1000#64 : Val).toNat = 0x1000 from rfl] at hc
    omega
  have hdur_nz : 0 < slotDurationMs mem.read a := by
    unfold slotDurationMs u64At
    change 0 < readLE (codeMem.writeN (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) 12000#64 8).read
      (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8
    rw [readLE_write8 codeMem _ 12000#64 hfit_dur]
    decide
  have hdisp_zero : maxGossipClockDisparity mem.read a = 0 := by
    unfold maxGossipClockDisparity u64At
    change readLE (codeMem.writeN (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) 12000#64 8).read
      (a.store + STORE_MAX_DISPARITY_OFFSET) 8 = 0
    have hnw : ∀ p, Within (a.store + STORE_MAX_DISPARITY_OFFSET) 8 p →
        ¬Within (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8 p := by
      intro p hp hw
      unfold Within at hp hw
      change 0x20000 + 640 ≤ p.toNat ∧ p.toNat < 0x20000 + 640 + 8 at hp
      change 0x20000 + 416 ≤ p.toNat ∧ p.toNat < 0x20000 + 416 + 8 at hw
      omega
    have hread_zero : ∀ k, k ≤ 8 →
        readLE (codeMem.writeN (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) 12000#64 8).read
          (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - k)) k = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold readLE byteAt
        have ha_nat : (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))).toNat =
            a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)) := by
          dsimp only [addr, Lantern.Reference.addr]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_disp; omega)]
        have hp : Within (a.store + STORE_MAX_DISPARITY_OFFSET) 8
            (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))) := by
          unfold Within; rw [ha_nat]; omega
        have hnotw : ¬Within (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8
            (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))) := hnw _ hp
        have hwrite := writeN_read_outside_within codeMem 12000#64 8
          (a.store + STORE_SLOT_DURATION_MS_OFFSET) hfit_dur _ hnotw
        have hcode_zero : codeMem.read
            (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))) = 0#8 := by
          dsimp only [codeMem, mkCodeMem, Mem.read]
          have hnone : (List.map (fun i : Fin bytes0.size =>
              (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat))
              (List.finRange bytes0.size)).find?
              (fun p => p.fst == addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))) =
              none := by
            rw [List.find?_eq_none]
            intro q hq
            simp only [List.mem_map, List.mem_finRange, true_and] at hq
            rcases hq with ⟨i, rfl⟩
            dsimp only
            intro heq_b
            have heq : base + BitVec.ofNat 64 i.val =
                addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1))) :=
              eq_of_beq heq_b
            have hnat := congrArg BitVec.toNat heq
            have hi : i.val < 54 := i.isLt
            have hbase_nat : base.toNat = 0x1000 := rfl
            have hsum : (base + BitVec.ofNat 64 i.val).toNat = 0x1000 + i.val := by
              rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 0x1000 + i.val < 2 ^ 64)]
            rw [hsum, ha_nat] at hnat
            change 0x1000 + i.val = 0x20000 + 640 + (8 - (k + 1)) at hnat
            omega
          rw [hnone]
          rfl
        have hstep : a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)) + 1 =
            a.store + STORE_MAX_DISPARITY_OFFSET + (8 - k) := by omega
        rw [hwrite, hcode_zero, hstep, ih (by omega)]
        rfl
    simpa using hread_zero 8 (Nat.le_refl 8)
  refine ⟨e, mem.read, a, ⟨by decide,
    by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; decide,
    by decide, by decide, hdur_nz, by rw [hdisp_zero]; decide⟩,
    ⟨⟨⟨_, hv, him⟩, ?_, rfl⟩, ⟨_, hv, rfl, him⟩⟩⟩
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
        · change ¬(p - 0x1000#64).toNat < 54
          have hge : (0x1000#64 : Val) ≤ p := by
            simp only [BitVec.le_def]; change 0x1000 ≤ p.toNat; omega
          rw [BitVec.toNat_sub_of_le hge, show (0x1000#64 : Val).toNat = 0x1000 from rfl]; omega
        · rintro ⟨h1, h2⟩; dsimp only [a, STORE_FIXED, STORE_CONFIG_OFFSET, CONFIG_SIZE] at h1 h2; omega
        · intro hw; exact hw
      dataApart := fun p hw => False.elim hw
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), hp⟩
      readPerm := fun p hp => Or.inr (Or.inr hp)
      writePerm := fun p hw => False.elim hw }

end Lantern.X86_64.lantern_is_future_epoch
