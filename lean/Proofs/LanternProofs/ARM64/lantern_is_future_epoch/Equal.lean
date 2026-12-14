import LanternReference.IsFutureEpoch
import LanternModels.ARM64.lantern_is_future_epochImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_is_future_epoch` on ARM64
(`Armv8.0-A`, AAPCS64) across both presets (`mainnet`, `minimal`) and
all 8 forks (`phase0`..`gloas`), covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_is_future_epoch

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_future_epoch
open Lantern.Reference
open Lantern.Reference.IsFutureEpoch
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsFutureEpoch.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 12

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 0x280#64)
private def i1 : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 3#5) (.gpr 2#5) (.gpr 16#5) .LSL 0
private def i2 : Arm64.Instr := .condSelect .W64 .CSINV (.gpr 3#5) (.gpr 3#5) .xzr .CC
private def i3 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x10#64)
private def i4 : Arm64.Instr := .addSubShift .W64 .SUBS (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LSL 0
private def i5 : Arm64.Instr := .bCond .CC 0x1c#64
private def i6 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x1a0#64)
private def i7 : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 3#5) (.gpr 3#5) (.gpr 4#5)
private def i8 (p : Preset) : Arm64.Instr :=
  .bitfield .W64 .UBFM (.gpr 3#5) (.gpr 3#5) (log2SlotsPerEpoch p) 63
private def i9 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 1#5) .LSL 0
private def i10 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 0#5) .xzr .xzr .CS
private def i11 : Arm64.Instr := .ret (.gpr 30#5)
private def i12 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0
private def i13 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide
private theorem dec8_mainnet : Arm64.decode words0[8] = some (i8 .mainnet) := by decide
private theorem dec8_minimal : Arm64.decode words1[8] = some (i8 .minimal) := by decide
private theorem dec9 : Arm64.decode words0[9] = some i9 := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide
private theorem dec12 : Arm64.decode words0[12] = some i12 := by decide
private theorem dec13 : Arm64.decode words0[13] = some i13 := by decide

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, _, _⟩ => words0
  | ⟨none, .minimal, _, _⟩ => words1
  | _ => words0

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def HasImage (e : Env) (v : Variant) : Prop :=
  let ws := presetWords v.preset
  e.prog = Arm64.Program.ofWords e.base ws.toList ∧
  e.textBytes = 4 * ws.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

private theorem presetWords_size (p : Preset) : (presetWords p).size = 14 := by
  cases p <;> decide

private theorem dec_presetWords_8 (p : Preset) :
    Arm64.decode ((presetWords p)[8]'(by rw [presetWords_size]; decide)) = some (i8 p) := by
  cases p <;> decide

private theorem presetWords_eq_words0 (p : Preset) (k : Nat) (hk : k < 14) (hne : k ≠ 8) :
    (presetWords p)[k]'(by rw [presetWords_size]; exact hk) =
      words0[k]'(by rw [show words0.size = 14 from by decide]; exact hk) := by
  cases p <;> (
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
                       k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hne
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl)

/-! ## Step Lemmas -/

private theorem addWithCarry64_sub_props (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).1 = a - b ∧
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have ha := a.isLt
  have hb := b.isLt
  let usum : BitVec 65 := 1#65 + (BitVec.zeroExtend 65 (~~~b) + BitVec.zeroExtend 65 a)
  have husum : usum.toNat = 2 ^ 64 + a.toNat - b.toNat := by
    dsimp [usum]
    simp only [BitVec.toNat_setWidth, hnot]
    have h1 : 2 ^ 64 - 1 - b.toNat + a.toNat < 2 ^ 65 := by omega
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - b.toNat < 2 ^ 65),
        Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 65),
        Nat.mod_eq_of_lt h1]
    have h2 : 1 + (2 ^ 64 - 1 - b.toNat + a.toNat) < 2 ^ 65 := by omega
    rw [Nat.mod_eq_of_lt h2]
    omega
  simp only [AddWithCarry64, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    change (BitVec.truncate 64 usum).toNat = (a - b).toNat
    simp only [BitVec.truncate, BitVec.toNat_setWidth, husum, BitVec.toNat_sub]
    by_cases hle : b.toNat ≤ a.toNat
    · rw [show 2 ^ 64 + a.toNat - b.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · change usum.msb = decide (b.toNat ≤ a.toNat)
    rw [BitVec.msb_eq_decide]
    change decide (2 ^ 64 ≤ usum.toNat) = decide (b.toNat ≤ a.toNat)
    rw [husum]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea) (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hea, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i1 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 2#5)).toNat + (s.readReg64 (.gpr 16#5)).toNat) ∧
    s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 2#5) + s.readReg64 (.gpr 16#5) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hev : prog.evalInst i1 s =
      { (s.writeReg64 (.gpr 3#5)
          (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (s.readReg64 (.gpr 16#5)) false).1) with
        pstate := (AddWithCarry64 (s.readReg64 (.gpr 2#5)) (s.readReg64 (.gpr 16#5)) false).2,
        pc := s.pc + 4#64 } := by
    simp only [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, execAddSubShift, shiftVal, shift64,
      evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState,
      Arm64.State.advancePC, ↓reduceIte, Nat.zero_mod, BitVec.shiftLeft_zero]
    rfl
  have hv := addWithCarry64_false_res (s.readReg64 (.gpr 2#5)) (s.readReg64 (.gpr 16#5))
  have hc := addWithCarry64_false_c (s.readReg64 (.gpr 2#5)) (s.readReg64 (.gpr 16#5))
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, hc, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide) _, hv]
  · intro k hk
    change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) (hc : s.pstate.c = false) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hev : prog.evalInst i2 s =
      (s.writeReg64 (.gpr 3#5) (s.readReg64 (.gpr 3#5))).advancePC := by
    simp only [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, execCondSelect,
      ConditionHolds, hc, Bool.not_false, ↓reduceIte, Arm64.State.readReg,
      Arm64.State.writeReg]
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, fun k => ?_⟩
  by_cases hk : k = 3#5
  · subst hk; exact writeReg64_readReg64_same _ _ (by decide) _
  · exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr 4#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat) ∧
    s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) - s.readReg64 (.gpr 4#5) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hev : prog.evalInst i4 s =
      { (s.writeReg64 (.gpr 3#5)
          (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (~~~(s.readReg64 (.gpr 4#5))) true).1) with
        pstate := (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (~~~(s.readReg64 (.gpr 4#5))) true).2,
        pc := s.pc + 4#64 } := by
    simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc, execAddSubShift, shiftVal, shift64,
      evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState,
      Arm64.State.advancePC, ↓reduceIte, Nat.zero_mod, BitVec.shiftLeft_zero]
    rfl
  obtain ⟨hv, hc⟩ := addWithCarry64_sub_props (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 4#5))
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, hc, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide) _, hv]
  · intro k hk
    change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr k) = s.readReg64 (.gpr k)
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i5 s
    s'.pc = (if !s.pstate.c then s.pc + 0x1c#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hif : prog.evalInst i5 s =
      if !s.pstate.c then s.setPC (s.pc + 0x1c#64) else s.advancePC := rfl
  rw [hif]
  cases hc : s.pstate.c <;>
    simp [Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.readReg64]

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State)
    (hx4 : s.readReg64 (.gpr 4#5) ≠ 0#64) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) / s.readReg64 (.gpr 4#5) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hdv : (s.readReg64 (.gpr 4#5) == 0#64) = false := beq_false_of_ne hx4
  simp only [Arm64.Program.evalInst, i7, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, hdv, Bool.false_eq_true, ↓reduceIte, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_i8 (p : Preset) (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst (i8 p) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) >>> log2SlotsPerEpoch p ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heval_bf :
      evalBitfield .W64 .UBFM (s.readReg .W64 (.gpr 3#5)) (s.readReg .W64 (.gpr 3#5))
        (log2SlotsPerEpoch p) 63 =
        s.readReg64 (.gpr 3#5) >>> log2SlotsPerEpoch p := by
    cases p <;> simp [evalBitfield, Arm64.State.readReg, Arm64.State.readReg64, log2SlotsPerEpoch,
      show (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true from rfl]
  simp only [Arm64.Program.evalInst, i8, Arm64.execInstWithSvc, execBitfield, heval_bf,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem writeReg64_xzr (s : Arm64.State) (v : BitVec 64) :
    s.writeReg64 .xzr v = s := by
  rfl

private theorem step_i9 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i9 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr 1#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hev : prog.evalInst i9 s =
      { s with
        pstate := (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (~~~(s.readReg64 (.gpr 1#5))) true).2,
        pc := s.pc + 4#64 } := by
    simp only [Arm64.Program.evalInst, i9, Arm64.execInstWithSvc, execAddSubShift, shiftVal, shift64,
      evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, writeReg64_xzr,
      Arm64.State.setPState, Arm64.State.advancePC, ↓reduceIte, Nat.zero_mod, BitVec.shiftLeft_zero]
  obtain ⟨_, hc⟩ := addWithCarry64_sub_props (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 1#5))
  rw [hev]
  exact ⟨rfl, rfl, rfl, rfl, hc, fun _ => rfl⟩

private theorem step_i10 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i10 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = (if s.pstate.c then 0#64 else 1#64) ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hxzr : s.readReg .W64 .xzr = 0#64 := rfl
  have hev : prog.evalInst i10 s =
      (s.writeReg64 (.gpr 0#5) (if s.pstate.c then 0#64 else 1#64)).advancePC := by
    simp only [Arm64.Program.evalInst, i10, Arm64.execInstWithSvc, execCondSelect,
      ConditionHolds, hxzr, Arm64.State.writeReg]
    cases s.pstate.c <;> rfl
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_movz0 (prog : Arm64.Program) (s : Arm64.State) (imm : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = imm.setWidth 64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  change (s.writeReg64 (.gpr 0#5) (BitVec.zeroExtend 64 imm <<< 0)).readReg64 (.gpr 0#5) = _
  rw [writeReg64_readReg64_same s 0#5 (by decide) _]
  simp [BitVec.zeroExtend]

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) (target : BitVec 64)
    (hx30 : s.readReg64 (.gpr 30#5) = target) :
    let s' := prog.evalInst i11 s
    s'.pc = target ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i11, Arm64.execInstWithSvc, hx30, Arm64.State.setPC]
  exact ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false) (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkEv 0 s1 t evs) :
    DWalk prog mkEv 0 s t (mkEv i s :: evs) := by
  subst hs1
  exact dwalk_flat_step hrun hfetch hret hcall hrest

private theorem mem_dataBytes_iff (e : Env) (w : Bool) (evs : List Event) (p : Lantern.Reference.Address)
    (hp : p ∈ dataBytes e w evs) :
    ∃ acc ∈ evs.flatMap Event.accesses, acc.write = w ∧ p ∈ acc.addresses := by
  rcases List.mem_filter.mp hp with ⟨hp', _⟩
  rcases List.mem_flatMap.mp hp' with ⟨acc, hmem, hp_acc⟩
  rcases List.mem_filter.mp hmem with ⟨hmem', hwr⟩
  exact ⟨acc, hmem', beq_iff_eq.mp hwr, hp_acc⟩

/-! ## Execution Simulation -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args) (afterGenesis : Bool)
    (hbranch : if afterGenesis = true then
        genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a
      else
        a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a)
    (hent : spec.entry m a) (hpm : PresetMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    let ep := ((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
      slotDurationMs m a) >>> log2SlotsPerEpoch a.preset
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        (if afterGenesis = true then
          [⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩,
           ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩]
         else
          [⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩,
           ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩]) ∧
      (f.readReg64 (argReg 0)).toNat =
        (if afterGenesis = true then (if ep < a.epoch then 1 else 0) else 1) ∧
      calls e evs = [] ∧
      stackUse e evs = 0 ∧
      evs.length = (if afterGenesis = true then 12 else 8) ∧
      (∀ p, f.mem.read8 p = m p) ∧
      (∀ p ∈ dataBytes e false evs, spec.readable m a p) ∧
      dataBytes e true evs = [] ∧
      Returned e f := by
  intro ep
  obtain ⟨_, hstore_fit, hep_lt, htime_lt, hdur_nz, hnoOv⟩ := hent
  obtain ⟨v, _, hvp, hprog, _htb, hmk, hentry⟩ := hpm
  rw [hvp] at hprog
  let s0 := e.state
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base := by simpa [hentry] using hadm.pc
  have hsp0 : s0.sp = e.state.sp := rfl
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.store := hadm.argRegs 0 (by simp [argsList])
  have hx1 : s0.readReg64 (.gpr 1#5) = addr a.epoch := hadm.argRegs 1 (by simp [argsList])
  have hx2 : s0.readReg64 (.gpr 2#5) = addr a.currentTimeMs := hadm.argRegs 2 (by simp [argsList])
  have hload : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s0.mem := by
    rw [← hprog]; exact hadm.loaded
  have hstore_nat : a.store + 2224 ≤ 2 ^ 64 := hstore_fit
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
  have hcanR_disp : s0.mem.canRead (addr (a.store + STORE_MAX_DISPARITY_OFFSET)) 8 = true :=
    canRead8_of_canRead1 s0.mem (addr (a.store + STORE_MAX_DISPARITY_OFFSET)) fun j hj => by
      apply hadm.readPerm
      rw [addr_add_nat _ j (by unfold Fits at hfit_disp; omega)]
      dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_disp; omega)]
      unfold STORE_MAX_DISPARITY_OFFSET STORE_CONFIG_OFFSET
        CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY_OFFSET STORE_FIXED CONFIG_SIZE; omega
  have hcanR_gen : s0.mem.canRead (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET)) 8 = true :=
    canRead8_of_canRead1 s0.mem (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET)) fun j hj => by
      apply hadm.readPerm
      rw [addr_add_nat _ j (by unfold Fits at hfit_gen; omega)]
      dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_gen; omega)]
      unfold STORE_GENESIS_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; omega
  have hcanR_dur : s0.mem.canRead (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) 8 = true :=
    canRead8_of_canRead1 s0.mem (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) fun j hj => by
      apply hadm.readPerm
      rw [addr_add_nat _ j (by unfold Fits at hfit_dur; omega)]
      dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_dur; omega)]
      unfold STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET
        STORE_FIXED CONFIG_SIZE; omega

  -- Step 0: ldr x16, [x0, #0x280]
  have hfetch0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    have hdec : Arm64.decode ((presetWords a.preset)[0]'(by rw [presetWords_size]; decide)) = some i0 := by
      rw [presetWords_eq_words0 a.preset 0 (by decide) (by decide)]; exact dec0
    rw [← hdec, hpc0, hprog]
    simpa using fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨0, by rw [presetWords_size]; decide⟩
  have hi0_acc : dataAccesses i0 s0 =
      [⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩] := by
    simp [i0, dataAccesses, evalAddrMode, hx0, hea_disp]
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Arm64.State, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hst0 := step_ldr_off e.prog s0 16#5 0#5 (by decide) 0x280#64
    (addr (a.store + STORE_MAX_DISPARITY_OFFSET)) (by rw [hx0, hea_disp]) hcanR_disp
  dsimp only [i0] at hs1_eq
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp0, hs1_x16_0, hs1_regs⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc0, hpc0]
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_sp : s1.sp = s0.sp := by rw [hs1_sp0, hsp0]
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_regs 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.epoch := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.currentTimeMs := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_x16 : s1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (maxGossipClockDisparity m a) := by
    rw [hs1_x16_0]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory _, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (maxGossipClockDisparity_lt m a)]
    rfl

  -- Step 1: adds x3, x2, x16
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    have hdec : Arm64.decode ((presetWords a.preset)[1]'(by rw [presetWords_size]; decide)) = some i1 := by
      rw [presetWords_eq_words0 a.preset 1 (by decide) (by decide)]; exact dec1
    rw [← hdec, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨1, by rw [presetWords_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Arm64.State, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hst1 := step_i1 e.prog s1
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_c0, hs2_x3_0, hs2_regs⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hs2_regs 0#5 (by decide), hs1_x0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.epoch := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_c : s2.pstate.c = false := by
    rw [hs2_c0, hs1_x2, hs1_x16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htime_lt, Nat.mod_eq_of_lt (maxGossipClockDisparity_lt m a)]
    exact decide_eq_false (by omega)
  have hs2_x3 : s2.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
    rw [hs2_x3_0, hs1_x2, hs1_x16]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt htime_lt, Nat.mod_eq_of_lt (maxGossipClockDisparity_lt m a)]

  -- Step 2: csinv x3, x3, xzr, lo
  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    have hdec : Arm64.decode ((presetWords a.preset)[2]'(by rw [presetWords_size]; decide)) = some i2 := by
      rw [presetWords_eq_words0 a.preset 2 (by decide) (by decide)]; exact dec2
    rw [← hdec, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨2, by rw [presetWords_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Arm64.State, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hst2 := step_i2 e.prog s2 hs2_c
  rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_regs⟩ := hst2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_regs, hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.epoch := by rw [hs3_regs, hs2_x1]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
    rw [hs3_regs, hs2_x3]

  -- Step 3: ldr x4, [x0, #0x10]
  have hfetch3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    have hdec : Arm64.decode ((presetWords a.preset)[3]'(by rw [presetWords_size]; decide)) = some i3 := by
      rw [presetWords_eq_words0 a.preset 3 (by decide) (by decide)]; exact dec3
    rw [← hdec, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨3, by rw [presetWords_size]; decide⟩
  have hi3_acc : dataAccesses i3 s3 =
      [⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩] := by
    simp [i3, dataAccesses, evalAddrMode, hs3_x0, hea_gen]
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Arm64.State, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hst3 := step_ldr_off e.prog s3 4#5 0#5 (by decide) 0x10#64
    (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET)) (by rw [hs3_x0, hea_gen])
    (by rw [hs3_mem]; exact hcanR_gen)
  dsimp only [i3] at hs4_eq
  rw [← hs4_eq] at hst3
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x4_0, hs4_regs⟩ := hst3
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
  have hs4_sp : s4.sp = s0.sp := by rw [hs4_sp0, hs3_sp]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_regs 0#5 (by decide), hs3_x0]
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.epoch := by rw [hs4_regs 1#5 (by decide), hs3_x1]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
    rw [hs4_regs 3#5 (by decide), hs3_x3]
  have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs4_x4_0, hs3_mem]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem m hadm.memory _, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
    rfl

  -- Step 4: subs x3, x3, x4
  have hfetch4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    have hdec : Arm64.decode ((presetWords a.preset)[4]'(by rw [presetWords_size]; decide)) = some i4 := by
      rw [presetWords_eq_words0 a.preset 4 (by decide) (by decide)]; exact dec4
    rw [← hdec, hs4_pc, hs4_mem, hprog]
    exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨4, by rw [presetWords_size]; decide⟩
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Arm64.State, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hst4 := step_i4 e.prog s4
  rw [← hs5_eq] at hst4
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_c0, hs5_x3_0, hs5_regs⟩ := hst4
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs5_mem : s5.mem = s0.mem := by rw [hs5_mem0, hs4_mem]
  have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
  have hs5_sp : s5.sp = s0.sp := by rw [hs5_sp0, hs4_sp]
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.store := by rw [hs5_regs 0#5 (by decide), hs4_x0]
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.epoch := by rw [hs5_regs 1#5 (by decide), hs4_x1]
  have hs5_c : s5.pstate.c =
      decide (genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a) := by
    rw [hs5_c0, hs4_x4, hs4_x3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (genesisTimeMs_lt m a), Nat.mod_eq_of_lt hnoOv]
  have hs5_x3 : s5.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) -
        BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs5_x3_0, hs4_x3, hs4_x4]

  -- Step 5: b.lo +0x1c
  have hfetch5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    have hdec : Arm64.decode ((presetWords a.preset)[5]'(by rw [presetWords_size]; decide)) = some i5 := by
      rw [presetWords_eq_words0 a.preset 5 (by decide) (by decide)]; exact dec5
    rw [← hdec, hs5_pc, hs5_mem, hprog]
    exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨5, by rw [presetWords_size]; decide⟩
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Arm64.State, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hst5 := step_i5 e.prog s5
  rw [← hs6_eq] at hst5
  obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs⟩ := hst5
  have hs6_mem : s6.mem = s0.mem := by rw [hs6_mem0, hs5_mem]
  have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
  have hs6_sp : s6.sp = s0.sp := by rw [hs6_sp0, hs5_sp]
  have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.store := by rw [hs6_regs, hs5_x0]
  have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.epoch := by rw [hs6_regs, hs5_x1]
  have hs6_x3 : s6.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) -
        BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs6_regs, hs5_x3]

  have hread_disp_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by unfold Fits at hfit_disp; omega)]
    dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_disp; omega)]
    unfold STORE_MAX_DISPARITY_OFFSET STORE_CONFIG_OFFSET
      CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY_OFFSET STORE_FIXED CONFIG_SIZE; omega
  have hread_gen_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by unfold Fits at hfit_gen; omega)]
    dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_gen; omega)]
    unfold STORE_GENESIS_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; omega
  have hread_dur_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by unfold Fits at hfit_dur; omega)]
    dsimp only [spec, IsFutureEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_dur; omega)]
    unfold STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET
      STORE_FIXED CONFIG_SIZE; omega

  cases afterGenesis
  · -- Before genesis: jump to idx 12, mov x0, #1, ret
    have hlt : a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a := by
      simpa using hbranch
    have hc_false : s5.pstate.c = false := by rw [hs5_c]; exact decide_eq_false (by omega)
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
      rw [hs6_pc0, hc_false]
      simp only [Bool.not_false, ↓reduceIte, hs5_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 6 (idx 12): mov x0, #1
    have hfetch12 : e.prog.fetchMem s6.mem s6.pc = some i12 := by
      have hdec : Arm64.decode ((presetWords a.preset)[12]'(by rw [presetWords_size]; decide)) = some i12 := by
        rw [presetWords_eq_words0 a.preset 12 (by decide) (by decide)]; exact dec12
      rw [← hdec, hs6_pc, hs6_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨12, by rw [presetWords_size]; decide⟩
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Arm64.State, s7 = e.prog.evalInst i12 s6 := ⟨_, rfl⟩
    have hst6 := step_movz0 e.prog s6 1#16
    dsimp only [i12] at hs7_eq
    rw [← hs7_eq] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x0, hs7_regs⟩ := hst6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
      rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = s0.mem := by rw [hs7_mem0, hs6_mem]
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_sp : s7.sp = s0.sp := by rw [hs7_sp0, hs6_sp]
    -- Step 7 (idx 13): ret
    have hfetch13 : e.prog.fetchMem s7.mem s7.pc = some i13 := by
      have hdec : Arm64.decode ((presetWords a.preset)[13]'(by rw [presetWords_size]; decide)) = some i13 := by
        rw [presetWords_eq_words0 a.preset 13 (by decide) (by decide)]; exact dec13
      rw [← hdec, hs7_pc, hs7_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨13, by rw [presetWords_size]; decide⟩
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i13 s7 := ⟨_, rfl⟩
    have hst7 := step_ret e.prog s7 (s7.readReg64 (.gpr 30#5)) rfl
    dsimp only [i13, i11] at hf_eq hst7
    rw [← hf_eq] at hst7
    obtain ⟨hf_pc, hf_mem, hf_run, hf_sp, hf_regs⟩ := hst7
    let evs := [mkEv i0 s0, mkEv i1 s1, mkEv i2 s2, mkEv i3 s3,
      mkEv i4 s4, mkEv i5 s5, mkEv i12 s6, mkEv i13 s7]
    have hwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      rw [hmk]
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
      refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
      refine dwalk_flat_step_eq hs6_run hfetch12 rfl rfl hs7_eq ?_
      rw [hf_eq]
      exact DWalk.last hs7_run hfetch13 rfl (by rw [← hf_eq, hf_run, hs7_run])
    have hacc : evs.flatMap Event.accesses =
        [⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩] := by
      dsimp only [evs, mkEv]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hi0_acc, hi3_acc]
      simp only [i1, i2, i4, i5, i12, i13, dataAccesses, List.cons_append, List.nil_append]
    have hcalls : calls e evs = [] :=
      calls_eq_nil_of_all e evs fun ev hev => by
        simp [evs, mkEv, callTarget] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstk : stackUse e evs = 0 :=
      stackUse_eq_zero_of_sp e evs fun ev hev => by
        simp [evs, mkEv] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [s0, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp]
    have hstatus : (f.readReg64 (argReg 0)).toNat = 1 := by
      change (f.readReg64 (.gpr 0#5)).toNat = 1
      rw [hf_regs 0#5, hs7_x0]; rfl
    have hk_kept : ∀ k : Nat, 18 ≤ k → k ≤ 30 →
        f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hf_regs, hs7_regs _ hne0, hs6_regs, hs5_regs _ hne3, hs4_regs _ hne4,
        hs3_regs, hs2_regs _ hne3, hs1_regs _ hne16]
    refine ⟨f, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hacc
    · simp only [Bool.false_eq_true, ↓reduceIte, hstatus]
    · exact hcalls
    · exact hstk
    · simp only [Bool.false_eq_true, ↓reduceIte, evs]; rfl
    · intro p; rw [hf_mem, hs7_mem]; exact hadm.memory p
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact hread_disp_mem p hp_acc
      · exact hread_gen_mem p hp_acc
    · rw [List.eq_nil_iff_forall_not_mem]
      intro p hp
      obtain ⟨acc, hmem, hwr, _⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> cases hwr
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_pc, ← hf_regs 30#5]; exact hk_kept 30 (by omega) (by omega)
      · rw [hf_sp, hs7_sp]
      · intro k hk1 hk2; exact hk_kept k (by omega) (by omega)
      · exact hk_kept 18 (by omega) (by omega)
  · -- After genesis: indices 6..11
    have hle : genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a := by
      simpa using hbranch
    have hc_true : s5.pstate.c = true := by rw [hs5_c]; exact decide_eq_true hle
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs6_pc0, hc_true]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs5_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 6 (idx 6): ldr x4, [x0, #0x1a0]
    have hfetch6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      have hdec : Arm64.decode ((presetWords a.preset)[6]'(by rw [presetWords_size]; decide)) = some i6 := by
        rw [presetWords_eq_words0 a.preset 6 (by decide) (by decide)]; exact dec6
      rw [← hdec, hs6_pc, hs6_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨6, by rw [presetWords_size]; decide⟩
    have hi6_acc : dataAccesses i6 s6 =
        [⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩] := by
      simp [i6, dataAccesses, evalAddrMode, hs6_x0, hea_dur]
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Arm64.State, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have hst6 := step_ldr_off e.prog s6 4#5 0#5 (by decide) 0x1a0#64
      (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) (by rw [hs6_x0, hea_dur])
      (by rw [hs6_mem]; exact hcanR_dur)
    dsimp only [i6] at hs7_eq
    rw [← hs7_eq] at hst6
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x4_0, hs7_regs⟩ := hst6
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = s0.mem := by rw [hs7_mem0, hs6_mem]
    have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
    have hs7_sp : s7.sp = s0.sp := by rw [hs7_sp0, hs6_sp]
    have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.epoch := by rw [hs7_regs 1#5 (by decide), hs6_x1]
    have hs7_x3 : s7.readReg64 (.gpr 3#5) =
        BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) -
          BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs7_regs 3#5 (by decide), hs6_x3]
    have hs7_x4 : s7.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs7_x4_0, hs6_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At s0.mem m hadm.memory _, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
      rfl
    -- Step 7 (idx 7): udiv x3, x3, x4
    have hfetch7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
      have hdec : Arm64.decode ((presetWords a.preset)[7]'(by rw [presetWords_size]; decide)) = some i7 := by
        rw [presetWords_eq_words0 a.preset 7 (by decide) (by decide)]; exact dec7
      rw [← hdec, hs7_pc, hs7_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨7, by rw [presetWords_size]; decide⟩
    have hx4_nz : s7.readReg64 (.gpr 4#5) ≠ 0#64 := by
      rw [hs7_x4]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a), BitVec.toNat_zero] at this
      omega
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Arm64.State, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
    have hst7 := step_i7 e.prog s7 hx4_nz
    rw [← hs8_eq] at hst7
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x3_0, hs8_regs⟩ := hst7
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs8_mem : s8.mem = s0.mem := by rw [hs8_mem0, hs7_mem]
    have hs8_run : s8.status = .Running := by rw [hs8_run0, hs7_run]
    have hs8_sp : s8.sp = s0.sp := by rw [hs8_sp0, hs7_sp]
    have hs8_x1 : s8.readReg64 (.gpr 1#5) = addr a.epoch := by rw [hs8_regs 1#5 (by decide), hs7_x1]
    have hs7_x3_toNat : (s7.readReg64 (.gpr 3#5)).toNat =
        a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a := by
      rw [hs7_x3]
      have h1 : (BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a)).toNat =
          a.currentTimeMs + maxGossipClockDisparity m a := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnoOv]
      have h2 : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
      have hle_bv : BitVec.ofNat 64 (genesisTimeMs m a) ≤
          BitVec.ofNat 64 (a.currentTimeMs + maxGossipClockDisparity m a) := by
        simp only [BitVec.le_def, h1, h2]; exact hle
      rw [BitVec.toNat_sub_of_le hle_bv, h1, h2]
    have hs8_x3 : s8.readReg64 (.gpr 3#5) =
        BitVec.ofNat 64 ((a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
          slotDurationMs m a) := by
      rw [hs8_x3_0]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, hs7_x3_toNat, hs7_x4, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
      have hdiv_lt : (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
          slotDurationMs m a < 2 ^ 64 := by
        have := Nat.div_le_self (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a)
          (slotDurationMs m a)
        omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt]
    -- Step 8 (idx 8): lsr x3, x3, #log2SlotsPerEpoch
    have hfetch8 : e.prog.fetchMem s8.mem s8.pc = some (i8 a.preset) := by
      have hdec := dec_presetWords_8 a.preset
      rw [← hdec, hs8_pc, hs8_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨8, by rw [presetWords_size]; decide⟩
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Arm64.State, s9 = e.prog.evalInst (i8 a.preset) s8 := ⟨_, rfl⟩
    have hst8 := step_i8 a.preset e.prog s8
    rw [← hs9_eq] at hst8
    obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_x3_0, hs9_regs⟩ := hst8
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs9_mem : s9.mem = s0.mem := by rw [hs9_mem0, hs8_mem]
    have hs9_run : s9.status = .Running := by rw [hs9_run0, hs8_run]
    have hs9_sp : s9.sp = s0.sp := by rw [hs9_sp0, hs8_sp]
    have hs9_x1 : s9.readReg64 (.gpr 1#5) = addr a.epoch := by rw [hs9_regs 1#5 (by decide), hs8_x1]
    have hep_lt64 : ep < 2 ^ 64 := by
      have hdiv_le : (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
          slotDurationMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a :=
        Nat.div_le_self _ _
      have hsh_le : ep ≤ (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
          slotDurationMs m a := by
        dsimp only [ep]; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      omega
    have hs9_x3 : s9.readReg64 (.gpr 3#5) = BitVec.ofNat 64 ep := by
      rw [hs9_x3_0, hs8_x3]
      apply BitVec.eq_of_toNat_eq
      have hdiv_lt : (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a) /
          slotDurationMs m a < 2 ^ 64 := by
        have := Nat.div_le_self (a.currentTimeMs + maxGossipClockDisparity m a - genesisTimeMs m a)
          (slotDurationMs m a)
        omega
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hep_lt64]
    -- Step 9 (idx 9): cmp x3, x1
    have hfetch9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
      have hdec : Arm64.decode ((presetWords a.preset)[9]'(by rw [presetWords_size]; decide)) = some i9 := by
        rw [presetWords_eq_words0 a.preset 9 (by decide) (by decide)]; exact dec9
      rw [← hdec, hs9_pc, hs9_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨9, by rw [presetWords_size]; decide⟩
    obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Arm64.State, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
    have hst9 := step_i9 e.prog s9
    rw [← hs10_eq] at hst9
    obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, hs10_c0, hs10_regs⟩ := hst9
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
      rw [hs10_pc0, hs9_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs10_mem : s10.mem = s0.mem := by rw [hs10_mem0, hs9_mem]
    have hs10_run : s10.status = .Running := by rw [hs10_run0, hs9_run]
    have hs10_sp : s10.sp = s0.sp := by rw [hs10_sp0, hs9_sp]
    have hs10_c : s10.pstate.c = decide (a.epoch ≤ ep) := by
      rw [hs10_c0, hs9_x1, hs9_x3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hep_lt, Nat.mod_eq_of_lt hep_lt64]
    -- Step 10 (idx 10): cset x0, lo
    have hfetch10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
      have hdec : Arm64.decode ((presetWords a.preset)[10]'(by rw [presetWords_size]; decide)) = some i10 := by
        rw [presetWords_eq_words0 a.preset 10 (by decide) (by decide)]; exact dec10
      rw [← hdec, hs10_pc, hs10_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨10, by rw [presetWords_size]; decide⟩
    obtain ⟨s11, hs11_eq⟩ : ∃ s11 : Arm64.State, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
    have hst10 := step_i10 e.prog s10
    rw [← hs11_eq] at hst10
    obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_x0_0, hs11_regs⟩ := hst10
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
      rw [hs11_pc0, hs10_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs11_mem : s11.mem = s0.mem := by rw [hs11_mem0, hs10_mem]
    have hs11_run : s11.status = .Running := by rw [hs11_run0, hs10_run]
    have hs11_sp : s11.sp = s0.sp := by rw [hs11_sp0, hs10_sp]
    have hs11_x0 : s11.readReg64 (.gpr 0#5) = if ep < a.epoch then 1#64 else 0#64 := by
      rw [hs11_x0_0, hs10_c]
      by_cases hlt : ep < a.epoch
      · have hle' : ¬(a.epoch ≤ ep) := by omega
        simp [hlt, hle']
      · have hle' : a.epoch ≤ ep := by omega
        simp [hlt, hle']
    -- Step 11 (idx 11): ret
    have hfetch11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
      have hdec : Arm64.decode ((presetWords a.preset)[11]'(by rw [presetWords_size]; decide)) = some i11 := by
        rw [presetWords_eq_words0 a.preset 11 (by decide) (by decide)]; exact dec11
      rw [← hdec, hs11_pc, hs11_mem, hprog]
      exact fetch_word_at e.base (presetWords a.preset) s0.mem hload ⟨11, by rw [presetWords_size]; decide⟩
    obtain ⟨f, hf_eq⟩ : ∃ f : Arm64.State, f = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
    have hst11 := step_ret e.prog s11 (s11.readReg64 (.gpr 30#5)) rfl
    dsimp only [i11] at hf_eq hst11
    rw [← hf_eq] at hst11
    obtain ⟨hf_pc, hf_mem, hf_run, hf_sp, hf_regs⟩ := hst11

    let evs := [mkEv i0 s0, mkEv i1 s1, mkEv i2 s2, mkEv i3 s3, mkEv i4 s4,
      mkEv i5 s5, mkEv i6 s6, mkEv i7 s7, mkEv (i8 a.preset) s8,
      mkEv i9 s9, mkEv i10 s10, mkEv i11 s11]
    have hwalk : DWalk e.prog e.mkEvent 0 s0 f evs := by
      rw [hmk]
      refine dwalk_flat_step_eq hrun0 hfetch0 rfl rfl hs1_eq ?_
      refine dwalk_flat_step_eq hs1_run hfetch1 rfl rfl hs2_eq ?_
      refine dwalk_flat_step_eq hs2_run hfetch2 rfl rfl hs3_eq ?_
      refine dwalk_flat_step_eq hs3_run hfetch3 rfl rfl hs4_eq ?_
      refine dwalk_flat_step_eq hs4_run hfetch4 rfl rfl hs5_eq ?_
      refine dwalk_flat_step_eq hs5_run hfetch5 rfl rfl hs6_eq ?_
      refine dwalk_flat_step_eq hs6_run hfetch6 rfl rfl hs7_eq ?_
      refine dwalk_flat_step_eq hs7_run hfetch7 rfl rfl hs8_eq ?_
      refine dwalk_flat_step_eq hs8_run hfetch8 rfl rfl hs9_eq ?_
      refine dwalk_flat_step_eq hs9_run hfetch9 rfl rfl hs10_eq ?_
      refine dwalk_flat_step_eq hs10_run hfetch10 rfl rfl hs11_eq ?_
      rw [hf_eq]
      exact DWalk.last hs11_run hfetch11 rfl (by rw [← hf_eq, hf_run, hs11_run])
    have hacc : evs.flatMap Event.accesses =
        [⟨false, addr (a.store + STORE_MAX_DISPARITY_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩,
         ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩] := by
      dsimp only [evs, mkEv]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hi0_acc, hi3_acc, hi6_acc]
      simp only [i1, i2, i4, i5, i7, i8, i9, i10, i11, dataAccesses, List.cons_append, List.nil_append]
    have hcalls : calls e evs = [] :=
      calls_eq_nil_of_all e evs fun ev hev => by
        simp [evs, mkEv, callTarget] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hstk : stackUse e evs = 0 :=
      stackUse_eq_zero_of_sp e evs fun ev hev => by
        simp [evs, mkEv] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [s0, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp,
            hs10_sp, hs11_sp]
    have hstatus : (f.readReg64 (argReg 0)).toNat = if ep < a.epoch then 1 else 0 := by
      change (f.readReg64 (.gpr 0#5)).toNat = _
      rw [hf_regs 0#5, hs11_x0]
      by_cases h : ep < a.epoch <;> simp [h]
    have hk_kept : ∀ k : Nat, 18 ≤ k → k ≤ 30 →
        f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
        intro h; have := congrArg BitVec.toNat h
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = s0.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hf_regs, hs11_regs _ hne0, hs10_regs, hs9_regs _ hne3, hs8_regs _ hne3,
        hs7_regs _ hne4, hs6_regs, hs5_regs _ hne3, hs4_regs _ hne4,
        hs3_regs, hs2_regs _ hne3, hs1_regs _ hne16]
    refine ⟨f, evs, hwalk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte]; exact hacc
    · simp only [↓reduceIte, hstatus]
    · exact hcalls
    · exact hstk
    · simp only [↓reduceIte, evs]; rfl
    · intro p; rw [hf_mem, hs11_mem]; exact hadm.memory p
    · intro p hp
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hread_disp_mem p hp_acc
      · exact hread_gen_mem p hp_acc
      · exact hread_dur_mem p hp_acc
    · rw [List.eq_nil_iff_forall_not_mem]
      intro p hp
      obtain ⟨acc, hmem, hwr, _⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;> cases hwr
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_pc, ← hf_regs 30#5]; exact hk_kept 30 (by omega) (by omega)
      · rw [hf_sp, hs11_sp]
      · intro k hk1 hk2; exact hk_kept k (by omega) (by omega)
      · exact hk_kept 18 (by omega) (by omega)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨_hfix, hadm⟩, hpm⟩
  change Env at e
  by_cases hafter : genesisTimeMs m a ≤ a.currentTimeMs + maxGossipClockDisparity m a
  · obtain ⟨f, evs, hwalk, _, hstatus, hcalls, hstk, hlen, hmem, hreads, hwrites, hret⟩ :=
      eval_fn e m a true hafter hent hpm hadm
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := by
          dsimp only [spec, IsFutureEpoch.spec]
          rw [result_after_genesis hent.2.2.1 hent.2.2.2.1 hent.2.2.2.2.2 hafter hent.2.2.2.2.1]
          refine ⟨hmem, ?_⟩
          simpa only [project, eq_self_iff_true, ↓reduceIte] using hstatus
        writes := fun p hp => by dsimp only [project] at hp; rw [hwrites] at hp; cases hp
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p _ _ _ => hmem p
        rollback := fun _ _ hs => False.elim hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
        stack := by dsimp only [project]; rw [hstk]; simp only [spec, IsFutureEpoch.spec]; decide
        steps := by change evs.length ≤ stepBound m a; rw [hlen]; dsimp only [stepBound]; decide
        effects := rfl }
    refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
    rw [hproj]
    exact ⟨hguar, hret⟩
  · have hbefore : a.currentTimeMs + maxGossipClockDisparity m a < genesisTimeMs m a := by omega
    obtain ⟨f, evs, hwalk, _, hstatus, hcalls, hstk, hlen, hmem, hreads, hwrites, hret⟩ :=
      eval_fn e m a false hbefore hent hpm hadm
    have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := by
          dsimp only [spec, IsFutureEpoch.spec]
          rw [result_before_genesis hent.2.2.2.1 hent.2.2.2.2.2 hbefore]
          refine ⟨hmem, ?_⟩
          simpa only [project, Bool.false_eq_true, ↓reduceIte] using hstatus
        writes := fun p hp => by dsimp only [project] at hp; rw [hwrites] at hp; cases hp
        reads := fun p hp => Or.inl (hreads p hp)
        unchanged := fun p _ _ _ => hmem p
        rollback := fun _ _ hs => False.elim hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc
        stack := by dsimp only [project]; rw [hstk]; simp only [spec, IsFutureEpoch.spec]; decide
        steps := by change evs.length ≤ stepBound m a; rw [hlen]; dsimp only [stepBound]; decide
        effects := rfl }
    refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
    intro f' run' ⟨evs', hw', hproj⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
    rw [hproj]
    exact ⟨hguar, hret⟩

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Env) (b : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hsb : e₁.stackBytes = e₂.stackBytes) (hsp : e₁.state.sp = e₂.state.sp) :
    dataBytes e₁ b evs₁ = dataBytes e₂ b evs₂ := by
  have himg : ∀ p, image e₁ p ↔ image e₂ p := fun p => by
    simp only [image, hbase, htb]
  have hstk : ∀ p, stack e₁ p ↔ stack e₂ p := fun p => by
    simp only [stack, hsp, hsb]
  unfold dataBytes
  rw [hacc]
  refine congrArg (List.filter · _) (funext fun p => ?_)
  have hs : decide (stack e₁ p) = decide (stack e₂ p) :=
    decide_eq_decide.mpr (hstk p)
  have hi : decide (image e₁ p) = decide (image e₂ p) :=
    decide_eq_decide.mpr (himg p)
  rw [hs, hi]

private theorem readLE_agree (m₁ m₂ : Lantern.Reference.Memory) (p : Nat) :
    ∀ w, (∀ i, i < w → byteAt m₁ (p + i) = byteAt m₂ (p + i)) →
      readLE m₁ p w = readLE m₂ p w
  | 0, _ => rfl
  | w + 1, h => by
    unfold readLE
    have h0 : byteAt m₁ p = byteAt m₂ p := by simpa using h 0 (by omega)
    have htail : readLE m₁ (p + 1) w = readLE m₂ (p + 1) w :=
      readLE_agree m₁ m₂ (p + 1) w fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show p + (i + 1) = p + 1 + i by omega] at this
    rw [h0, htail]

private theorem u64At_store_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (off : Nat) (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED)
    (hagree : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hfit_off : a.store + off + 8 ≤ 2 ^ 64 := by unfold Fits at hfit; omega
  have hbyteAt : ∀ i, i < 8 → byteAt m₁ (a.store + off + i) = byteAt m₂ (a.store + off + i) := by
    intro i hi
    unfold byteAt
    congr 1
    apply hagree
    · change Within a.store STORE_FIXED (addr (a.store + off + i))
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · dsimp only [spec, Spec.secret]; intro h; exact False.elim h
  exact readLE_agree m₁ m₂ (a.store + off) 8 hbyteAt

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_hfix1, hadm1⟩, hpm1⟩ ⟨⟨_hfix2, hadm2⟩, hpm2⟩
    hpub hnonsec hex1 hex2
  change Env at e₁ e₂
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, hsp, _hreg⟩ := hpub
  have hdisp_eq : maxGossipClockDisparity m₁ a = maxGossipClockDisparity m₂ a :=
    u64At_store_eq STORE_MAX_DISPARITY_OFFSET (by decide) hent1.2.1 hnonsec
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_store_eq STORE_GENESIS_TIME_MS_OFFSET (by decide) hent1.2.1 hnonsec
  by_cases hafter1 : genesisTimeMs m₁ a ≤ a.currentTimeMs + maxGossipClockDisparity m₁ a
  · have hafter2 : genesisTimeMs m₂ a ≤ a.currentTimeMs + maxGossipClockDisparity m₂ a := by
      rw [← hdisp_eq, ← hgen_eq]; exact hafter1
    obtain ⟨_f1', evs1, hwalk1, hev1, _hst1, hc1, _, hlen1, _⟩ :=
      eval_fn e₁ m₁ a true hafter1 hent1 hpm1 hadm1
    obtain ⟨_f2', evs2, hwalk2, hev2, _hst2, hc2, _, hlen2, _⟩ :=
      eval_fn e₂ m₂ a true hafter2 hent2 hpm2 hadm2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
    have hdb : ∀ b, dataBytes e₁ b evs1 = dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    simp only [↓reduceIte] at hlen1 hlen2
    refine ⟨hdb false, hdb true, hc1.trans hc2.symm, rfl, ?_⟩
    simp only [project, hlen1, hlen2]
  · have hbefore1 : a.currentTimeMs + maxGossipClockDisparity m₁ a < genesisTimeMs m₁ a := by omega
    have hbefore2 : a.currentTimeMs + maxGossipClockDisparity m₂ a < genesisTimeMs m₂ a := by
      rw [← hdisp_eq, ← hgen_eq]; exact hbefore1
    obtain ⟨_f1', evs1, hwalk1, hev1, _hst1, hc1, _, hlen1, _⟩ :=
      eval_fn e₁ m₁ a false hbefore1 hent1 hpm1 hadm1
    obtain ⟨_f2', evs2, hwalk2, hev2, _hst2, hc2, _, hlen2, _⟩ :=
      eval_fn e₂ m₂ a false hbefore2 hent2 hpm2 hadm2
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
    obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
    have hdb : ∀ b, dataBytes e₁ b evs1 = dataBytes e₂ b evs2 := fun b =>
      dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 (hev1.trans hev2.symm) hbase htb hsb hsp
    simp only [Bool.false_eq_true, ↓reduceIte] at hlen1 hlen2
    refine ⟨hdb false, hdb true, hc1.trans hc2.symm, rfl, ?_⟩
    simp only [project, hlen1, hlen2]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 10, 0⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem.cells p
        else if p.toNat = 0x20000 + STORE_SLOT_DURATION_MS_OFFSET then
          some (some Perm.ro, 1#8)
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED then
          some (some Perm.ro, 0#8)
        else none }
  let sp : BitVec 64 := 0x40000#64
  let regs0 := (((({ regs := fun _ => 0#64 } : Arm64.RegFile).write 0#5 (addr a.store)).write
    1#5 (addr a.epoch)).write 2#5 (addr a.currentTimeMs))
  let s : Arm64.State := { regs := regs0, sp := sp, pc := base, pstate := {}, mem := mem }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hcodeLoad : prog.CodeLoaded codeMem :=
    mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hlen : prog.code.length = 4 * words0.size := by
    simpa [prog, Array.length_toList] using ofWords_code_length base words0.toList
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcodeLoad ⊢
    obtain ⟨halign, hbfit, hbytes⟩ := hcodeLoad
    refine ⟨halign, hbfit, fun i hi => ?_⟩
    have hi_len : i < prog.code.length := hi
    have hadd : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (base + BitVec.ofNat 64 i).toNat = base.toNat + i
      rw [hlen] at hi_len
      have hws : words0.size = 14 := by decide
      have hbase_nat : base.toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hadd]; exact ⟨by omega, by omega⟩
    have hbi := hbytes i hi
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell] using hbi
  have hdur_nz : 0 < slotDurationMs mem.read8 a := by
    unfold slotDurationMs u64At readLE byteAt
    have hnot_code : ¬(base.toNat ≤ 0x20000 + STORE_SLOT_DURATION_MS_OFFSET ∧
        0x20000 + STORE_SLOT_DURATION_MS_OFFSET < base.toNat + prog.code.length) := by
      rw [hlen]; change ¬(0x1000 ≤ 0x20000 + 416 ∧ 0x20000 + 416 < 0x1000 + 56); omega
    have h0 : mem.read8 (addr (0x20000 + STORE_SLOT_DURATION_MS_OFFSET)) = 1#8 := by
      have hcell : mem.cells (addr (0x20000 + STORE_SLOT_DURATION_MS_OFFSET)) = some (some Perm.ro, 1#8) := by
        dsimp only [mem]
        have ha_nat : (addr (0x20000 + STORE_SLOT_DURATION_MS_OFFSET)).toNat =
            0x20000 + STORE_SLOT_DURATION_MS_OFFSET := by decide
        rw [ha_nat]
        simp only [hnot_code, ↓reduceIte]
      dsimp only [Arm64.Memory.read8]
      rw [hcell]
    change 0 < (mem.read8 (addr (0x20000 + STORE_SLOT_DURATION_MS_OFFSET))).toNat + _
    rw [h0]
    have : (1#8 : BitVec 8).toNat = 1 := rfl
    rw [this]; omega
  have hdisp_zero : maxGossipClockDisparity mem.read8 a = 0 := by
    unfold maxGossipClockDisparity u64At
    have hread_zero : ∀ k, k ≤ 8 →
        readLE mem.read8 (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - k)) k = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold readLE byteAt
        have ha_nat : (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))).toNat =
            0x20000 + 640 + (8 - (k + 1)) := by
          dsimp only [addr, Lantern.Reference.addr, a, STORE_MAX_DISPARITY_OFFSET,
            STORE_CONFIG_OFFSET, CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY_OFFSET]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hnot_code : ¬(base.toNat ≤ (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))).toNat ∧
            (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))).toNat < base.toNat + prog.code.length) := by
          have hws : words0.size = 14 := by decide
          have hbase_nat : base.toNat = 0x1000 := rfl
          rw [hlen, hws, ha_nat, hbase_nat]; change ¬(0x1000 ≤ 0x20000 + 640 + (8 - (k + 1)) ∧ _); omega
        have hnot_dur : (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))).toNat ≠
            0x20000 + STORE_SLOT_DURATION_MS_OFFSET := by
          rw [ha_nat]; unfold STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET
          omega
        have hin : 0x20000 ≤ (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))).toNat ∧
            (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))).toNat < 0x20000 + STORE_FIXED := by
          rw [ha_nat]; unfold STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; omega
        have hcell : mem.cells (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))) =
            some (some Perm.ro, 0#8) := by
          dsimp only [mem]
          simp only [hnot_code, hnot_dur, hin.1, hin.2, and_self, ↓reduceIte]
        have hbyte : mem.read8 (addr (a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)))) = 0#8 := by
          dsimp only [Arm64.Memory.read8]; rw [hcell]
        have hstep : a.store + STORE_MAX_DISPARITY_OFFSET + (8 - (k + 1)) + 1 =
            a.store + STORE_MAX_DISPARITY_OFFSET + (8 - k) := by omega
        rw [hbyte, hstep, ih (by omega)]
        rfl
    simpa using hread_zero 8 (Nat.le_refl 8)
  have hv : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a, ⟨by decide,
    by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; decide,
    by decide, by decide, hdur_nz, by rw [hdisp_zero]; decide⟩,
    ⟨⟨⟨_, hv, him⟩, ?_⟩, ⟨_, hv, rfl, him⟩⟩⟩
  refine
    { loaded := hloaded
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i < 3 := hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, a, addr, Arm64.State.readReg64,
            Arm64.RegFile.write, Arm64.RegFile.read]
      argFit := fun x hx => by
        simp [argsList, a] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [stack, e, s] at hp; omega
      dataApart := fun p hw => False.elim hw
      stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
      readPerm := fun p hp => by
        change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 56); omega
        by_cases hdur : p.toNat = 0x20000 + STORE_SLOT_DURATION_MS_OFFSET
        · have hcell : mem.cells p = some (some Perm.ro, 1#8) := by
            dsimp only [mem]
            have hnot_code' : ¬(base.toNat ≤ 0x20000 + STORE_SLOT_DURATION_MS_OFFSET ∧
                0x20000 + STORE_SLOT_DURATION_MS_OFFSET < base.toNat + prog.code.length) := by
              rwa [← hdur]
            simp only [hdur, hnot_code', ↓reduceIte]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        · have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]
            simp only [hnot_code, hdur, hp.1, hp.2, and_self, ↓reduceIte]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
      writePerm := fun p hw => False.elim hw }

end Lantern.ARM64.lantern_is_future_epoch
