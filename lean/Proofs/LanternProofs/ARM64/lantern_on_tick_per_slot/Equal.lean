import LanternModels.ARM64
import LanternModels.ARM64.lantern_on_tick_per_slotImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_update_checkpoints.Equal
import LanternReference.OnTickPerSlot

/-!
Formal verification of `lantern_on_tick_per_slot` on ARM64 (`Armv8.0-A`, AAPCS64)
against `Lantern.Reference.OnTickPerSlot.spec`, composing with verified
`Lantern.ARM64.lantern_update_checkpoints` across all `mainnet` and `minimal` variants
(`phase0..gloas`).
-/
noncomputable section

namespace Lantern.ARM64.lantern_on_tick_per_slot

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_on_tick_per_slot
open Lantern.Reference
open Lantern.Reference.OnTickPerSlot
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

private abbrev ucWords := Lantern.Models.ARM64.lantern_update_checkpoints.words0
private abbrev ucMkEv := Lantern.ARM64.lantern_update_checkpoints.mkEv

abbrev spec := Lantern.Reference.OnTickPerSlot.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.OnTickPerSlot.argsList a

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 45

def callTarget (i : Arm64.Instr) (s : Arm64.State) : Option (BitVec 64) :=
  match i with
  | .bl offset => some (s.pc + offset)
  | .blr rn => some (s.readReg64 rn)
  | _ => none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private theorem mkEv_eq_uc (i : Arm64.Instr) (s : Arm64.State) : mkEv i s = ucMkEv i s := rfl

/-- Encode A64 `B` (unconditional PC-relative branch) with 26-bit signed word offset. -/
def bWord (imm : BitVec 26) : BitVec 32 := 0b000101#6 ++ imm

private theorem bWord_getLsbD (imm : BitVec 26) (i : Nat) (_hi : i < 32) :
    (bWord imm).getLsbD i =
      if i < 26 then imm.getLsbD i else (0b000101#6 : BitVec 6).getLsbD (i - 26) := by
  dsimp only [bWord]
  rw [BitVec.getLsbD_append]

private theorem bWord_mask_ne (imm : BitVec 26) (mask pat : BitVec 32)
    (hhi : (mask &&& 0xfc000000#32) ≠ 0#32 →
      ((0x14000000#32 &&& (mask &&& 0xfc000000#32)) ≠ (pat &&& (mask &&& 0xfc000000#32))))
    (hZero : (mask &&& 0xfc000000#32) = 0#32 → False) :
    ((bWord imm &&& mask) == pat) = false := by
  by_cases hm : (mask &&& 0xfc000000#32) = 0#32
  · exact absurd hm hZero
  · have hne := hhi hm
    rw [beq_eq_false_iff_ne]
    intro heq
    apply hne
    have heq' := congrArg (· &&& (mask &&& 0xfc000000#32)) heq
    have hbw : bWord imm &&& (mask &&& 0xfc000000#32) = 0x14000000#32 &&& (mask &&& 0xfc000000#32) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, bWord_getLsbD imm i hi]
      by_cases h26 : i < 26
      · simp only [h26, ↓reduceIte]
        have h0 : (0xfc000000#32 : BitVec 32).getLsbD i = false := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
              i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨
              i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        simp [h0]
      · simp only [h26, ↓reduceIte]
        have : i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hlhs : (bWord imm &&& mask) &&& (mask &&& 0xfc000000#32) =
        bWord imm &&& (mask &&& 0xfc000000#32) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_and]; cases (mask.getLsbD i) <;> simp
    rw [hlhs, hbw] at heq'
    exact heq'

private theorem bWord_branch_mask (imm : BitVec 26) :
    ((bWord imm &&& 0x7c000000#32) == 0x14000000#32) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, bWord_getLsbD imm i hi]
  by_cases h26 : i < 26
  · simp only [h26, ↓reduceIte]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨
        i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Bool.and_false]
  · simp only [h26, ↓reduceIte]
    have : i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem bWord_bit31 (imm : BitVec 26) :
    (bWord imm).getLsbD 31 = false := by
  rw [bWord_getLsbD imm 31 (by omega)]
  rfl

private theorem bWord_imm26 (imm : BitVec 26) :
    BitVec.extractLsb' 0 26 (bWord imm) = imm := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb']
  simp only [hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [bWord_getLsbD imm i (by omega)]
  simp [hi]

private theorem bWord_ne_const (imm : BitVec 26) (pat : BitVec 32)
    (h : (0x14000000#32 &&& 0xfc000000#32) ≠ (pat &&& 0xfc000000#32)) :
    (bWord imm == pat) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  apply h
  have h2 : (bWord imm &&& 0xfc000000#32) = 0x14000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, bWord_getLsbD imm i hi]
    by_cases h26 : i < 26
    · simp only [h26, ↓reduceIte]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
          i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨
          i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Bool.and_false]
    · simp only [h26, ↓reduceIte]
      have : i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [show (0x14000000#32 : BitVec 32) &&& 0xfc000000#32 = 0x14000000#32 from by decide, ← h2, heq]

private theorem decode_bWord (imm : BitVec 26) :
    Arm64.decode (bWord imm) = some (.b ((imm.signExtend 64) <<< 2)) := by
  have hm : ∀ (mask pat : BitVec 32),
      ((mask &&& 0xfc000000#32) ≠ 0#32) →
      ((0x14000000#32 &&& (mask &&& 0xfc000000#32)) ≠ (pat &&& (mask &&& 0xfc000000#32))) →
      ((bWord imm &&& mask) == pat) = false :=
    fun mask pat h1 h2 => bWord_mask_ne imm mask pat (fun _ => h2) (fun hz => h1 hz)
  unfold Arm64.decode
  simp only [
    bWord_ne_const imm 0xd503201f#32 (by decide),
    hm 0xffe0001f#32 0xd4000001#32 (by decide) (by decide),
    hm 0xffe0001f#32 0xd4200000#32 (by decide) (by decide),
    hm 0xfffff01f#32 0xd503201f#32 (by decide) (by decide),
    hm 0xffff0000#32 0x00000000#32 (by decide) (by decide),
    hm 0xffffffe0#32 0xd50b7420#32 (by decide) (by decide),
    hm 0x1f000000#32 0x10000000#32 (by decide) (by decide),
    hm 0x1f800000#32 0x11000000#32 (by decide) (by decide),
    hm 0x1f800000#32 0x12000000#32 (by decide) (by decide),
    hm 0x1f800000#32 0x12800000#32 (by decide) (by decide),
    hm 0x1f800000#32 0x13000000#32 (by decide) (by decide),
    hm 0x7f800000#32 0x13800000#32 (by decide) (by decide),
    bWord_branch_mask, bWord_bit31, bWord_imm26,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

private theorem presetWords_size (p : Preset) : (presetWords p).size = 23 := by
  cases p <;> decide

def variantWords : Variant → Array (BitVec 32)
  | ⟨_, .mainnet, _, _⟩ => words0
  | ⟨_, .minimal, _, _⟩ => words1

def linkedWords (p : Preset) (imm : BitVec 26) : Array (BitVec 32) :=
  (presetWords p).set 21 (bWord imm) (by rw [presetWords_size]; omega)

private theorem linkedWords_size (p : Preset) (imm : BitVec 26) : (linkedWords p imm).size = 23 := by
  unfold linkedWords
  rw [Array.size_set, presetWords_size]

private theorem linkedWords_ne21 (p : Preset) (imm : BitVec 26) {k : Nat} (hk : k < 23) (hne : k ≠ 21) :
    (linkedWords p imm)[k]'(by rw [linkedWords_size]; exact hk) =
      (presetWords p)[k]'(by rw [presetWords_size]; exact hk) := by
  unfold linkedWords
  exact Array.getElem_set_ne (by rw [presetWords_size]; omega) (by rw [presetWords_size]; exact hk) hne.symm

private theorem linkedWords_at21 (p : Preset) (imm : BitVec 26) :
    (linkedWords p imm)[21]'(by rw [linkedWords_size]; omega) = bWord imm := by
  unfold linkedWords
  exact Array.getElem_set_self (by rw [presetWords_size]; omega)

/-! ### Exact Instruction Definitions & Decodes -/

private abbrev i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 0#5) 8#64)
private abbrev i1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 16#64)
private abbrev i2 : Arm64.Instr := .addSubShift .W64 .SUBS (.gpr 2#5) (.gpr 2#5) (.gpr 16#5) .LSL 0
private abbrev i3 : Arm64.Instr := .bCond .CC 0x4c#64
private abbrev i4 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 416#64)
private abbrev i5 : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 2#5) (.gpr 2#5) (.gpr 16#5)
private abbrev i6 : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset (.gpr 0#5) 8#64)
private abbrev i7 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 8#64)
private abbrev i8 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 16#64)
private abbrev i9 : Arm64.Instr := .addSubShift .W64 .SUBS (.gpr 3#5) (.gpr 3#5) (.gpr 16#5) .LSL 0
private abbrev i10 : Arm64.Instr := .bCond .CC 0x30#64
private abbrev i11 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 0#5) 416#64)
private abbrev i12 : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 3#5) (.gpr 3#5) (.gpr 16#5)
private abbrev i13 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 2#5) .LSL 0
private abbrev i14 : Arm64.Instr := .bCond .LS 0x20#64
private abbrev i15 : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset (.gpr 0#5) 184#64)
private abbrev i16 : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset (.gpr 0#5) 200#64)
private abbrev i17 (p : Preset) : Arm64.Instr :=
  .logicalImm .W64 .ANDS .xzr (.gpr 3#5) (if p = .mainnet then 31#64 else 7#64)
private abbrev i18 : Arm64.Instr := .bCond .NE 0x10#64
private abbrev i19 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 0#5) 0x68#12 false
private abbrev i20 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 2#5) (.gpr 0#5) 0x90#12 false
private abbrev i21 (off : BitVec 64) : Arm64.Instr := .b off
private abbrev i22 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 (p : Preset) : Arm64.decode ((presetWords p)[0]'(by rw [presetWords_size]; omega)) = some i0 := by cases p <;> decide
private theorem dec1 (p : Preset) : Arm64.decode ((presetWords p)[1]'(by rw [presetWords_size]; omega)) = some i1 := by cases p <;> decide
private theorem dec2 (p : Preset) : Arm64.decode ((presetWords p)[2]'(by rw [presetWords_size]; omega)) = some i2 := by cases p <;> decide
private theorem dec3 (p : Preset) : Arm64.decode ((presetWords p)[3]'(by rw [presetWords_size]; omega)) = some i3 := by cases p <;> decide
private theorem dec4 (p : Preset) : Arm64.decode ((presetWords p)[4]'(by rw [presetWords_size]; omega)) = some i4 := by cases p <;> decide
private theorem dec5 (p : Preset) : Arm64.decode ((presetWords p)[5]'(by rw [presetWords_size]; omega)) = some i5 := by cases p <;> decide
private theorem dec6 (p : Preset) : Arm64.decode ((presetWords p)[6]'(by rw [presetWords_size]; omega)) = some i6 := by cases p <;> decide
private theorem dec7 (p : Preset) : Arm64.decode ((presetWords p)[7]'(by rw [presetWords_size]; omega)) = some i7 := by cases p <;> decide
private theorem dec8 (p : Preset) : Arm64.decode ((presetWords p)[8]'(by rw [presetWords_size]; omega)) = some i8 := by cases p <;> decide
private theorem dec9 (p : Preset) : Arm64.decode ((presetWords p)[9]'(by rw [presetWords_size]; omega)) = some i9 := by cases p <;> decide
private theorem dec10 (p : Preset) : Arm64.decode ((presetWords p)[10]'(by rw [presetWords_size]; omega)) = some i10 := by cases p <;> decide
private theorem dec11 (p : Preset) : Arm64.decode ((presetWords p)[11]'(by rw [presetWords_size]; omega)) = some i11 := by cases p <;> decide
private theorem dec12 (p : Preset) : Arm64.decode ((presetWords p)[12]'(by rw [presetWords_size]; omega)) = some i12 := by cases p <;> decide
private theorem dec13 (p : Preset) : Arm64.decode ((presetWords p)[13]'(by rw [presetWords_size]; omega)) = some i13 := by cases p <;> decide
private theorem dec14 (p : Preset) : Arm64.decode ((presetWords p)[14]'(by rw [presetWords_size]; omega)) = some i14 := by cases p <;> decide
private theorem dec15 (p : Preset) : Arm64.decode ((presetWords p)[15]'(by rw [presetWords_size]; omega)) = some i15 := by cases p <;> decide
private theorem dec16 (p : Preset) : Arm64.decode ((presetWords p)[16]'(by rw [presetWords_size]; omega)) = some i16 := by cases p <;> decide
private theorem dec17 (p : Preset) : Arm64.decode ((presetWords p)[17]'(by rw [presetWords_size]; omega)) = some (i17 p) := by cases p <;> decide
private theorem dec18 (p : Preset) : Arm64.decode ((presetWords p)[18]'(by rw [presetWords_size]; omega)) = some i18 := by cases p <;> decide
private theorem dec19 (p : Preset) : Arm64.decode ((presetWords p)[19]'(by rw [presetWords_size]; omega)) = some i19 := by cases p <;> decide
private theorem dec20 (p : Preset) : Arm64.decode ((presetWords p)[20]'(by rw [presetWords_size]; omega)) = some i20 := by cases p <;> decide
private theorem dec22 (p : Preset) : Arm64.decode ((presetWords p)[22]'(by rw [presetWords_size]; omega)) = some i22 := by cases p <;> decide

private theorem fetch_caller (base : BitVec 64) (p : Preset) (imm : BitVec 26)
    (m : Arm64.Memory)
    (hload : (Arm64.Program.ofWords base (linkedWords p imm).toList).CodeLoaded m)
    (k : Nat) (hk : k < 23) (hne : k ≠ 21) (inst : Arm64.Instr)
    (hdec : Arm64.decode ((presetWords p)[k]'(by rw [presetWords_size]; exact hk)) = some inst) :
    (Arm64.Program.ofWords base (linkedWords p imm).toList).fetchMem m (base + BitVec.ofNat 64 (4 * k)) =
      some inst := by
  have hf := fetch_word_at base (linkedWords p imm) m hload ⟨k, by rw [linkedWords_size]; exact hk⟩
  rw [hf, linkedWords_ne21 p imm hk hne]
  exact hdec

private theorem fetch_caller_21 (base : BitVec 64) (p : Preset) (imm : BitVec 26)
    (m : Arm64.Memory)
    (hload : (Arm64.Program.ofWords base (linkedWords p imm).toList).CodeLoaded m) :
    (Arm64.Program.ofWords base (linkedWords p imm).toList).fetchMem m (base + BitVec.ofNat 64 (4 * 21)) =
      some (i21 ((imm.signExtend 64) <<< 2)) := by
  have hf := fetch_word_at base (linkedWords p imm) m hload ⟨21, by rw [linkedWords_size]; omega⟩
  rw [hf, linkedWords_at21]
  exact decode_bWord imm

/-! ### Machine & Admissibility Definition -/

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  ∃ calleeBase : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords p (callImm (e.base + 84#64) calleeBase)).toList ∧
    e.textBytes = 92 ∧
    e.mkEvent = mkEv ∧
    e.entryOffset = 0 ∧
    CallReach (e.base + 84#64) calleeBase ∧
    calleeBase.toNat % 4 = 0 ∧
    calleeBase.toNat + 92 ≤ 2 ^ 64 ∧
    (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded e.state.mem ∧
    (∀ q, Within calleeBase.toNat 92 q → ¬stack e q) ∧
    (∀ q, Within calleeBase.toNat 92 q → ¬image e q)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ### Generic Instruction Step Lemmas -/

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea : BitVec 64)
    (hrt : rt ≠ 31#5)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let inst := Arm64.Instr.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)
    let s' := prog.evalInst inst s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ r : BitVec 5, r ≠ rt → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro inst s'
  have hsp : checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have haddr : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by simp [evalAddrMode, hea]
  have hev : s' = (s.writeReg .W64 (.gpr rt) (s.mem.readSized .X64 false ea)).advancePC := by
    dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst, execLdr]
    simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, haddr, hcan]
  have hrd : s.mem.readSized .X64 false ea = s.mem.read64 ea := by simp [Arm64.Memory.readSized]
  rw [hev, hrd]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).readReg64 (.gpr rt) = s.mem.read64 ea
    exact writeReg64_readReg64_same s rt hrt _
  · intro r hne
    change (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).readReg64 (.gpr r) = s.readReg64 (.gpr r)
    exact writeReg64_readReg64_diff s rt r _ hne

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canWrite ea 8 = true) :
    let inst := Arm64.Instr.str .X64 (.gpr rt) (.Offset (.gpr rn) off)
    let s' := prog.evalInst inst s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem.write64 ea (s.readReg64 (.gpr rt)) ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ r : Reg, s'.readReg64 r = s.readReg64 r) := by
  intro inst s'
  have hsp : checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have haddr : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by simp [evalAddrMode, hea]
  have hev : s' = (s.setMem (s.mem.writeSized .X64 ea (s.readReg64 (.gpr rt)))).advancePC := by
    dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst, execStr]
    simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, haddr, hcan]
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun r => by cases r <;> rfl⟩

private theorem sub_carry64_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  have hx := x.isLt
  have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  have h1 : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 1 + ((2 ^ 64 - 1 - y.toNat) + x.toNat) := by
    have hsum : ((~~~y).setWidth 65 + x.setWidth 65).toNat = (2 ^ 64 - 1 - y.toNat) + x.toNat := by
      rw [BitVec.toNat_add, hny65, hx65, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl, hsum, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.msb_eq_decide, h1]
  by_cases h : y.toNat ≤ x.toNat
  · have : 2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by omega
    simp [h, this]
  · have : ¬(2 ^ 64 ≤ 1 + (2 ^ 64 - 1 - y.toNat + x.toNat)) := by omega
    simp [h, this]

private theorem sub_carry64_res (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  have hx := x.isLt
  have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  apply BitVec.eq_of_toNat_eq; unfold AddWithCarry64; dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 = (x - y).toNat
  have hx65 : (x.setWidth 65).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hny65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnot, Nat.mod_eq_of_lt (by omega)]
  have h1 : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 1 + ((2 ^ 64 - 1 - y.toNat) + x.toNat) := by
    have hsum : ((~~~y).setWidth 65 + x.setWidth 65).toNat = (2 ^ 64 - 1 - y.toNat) + x.toNat := by
      rw [BitVec.toNat_add, hny65, hx65, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl, hsum, Nat.mod_eq_of_lt (by omega)]
  rw [h1, BitVec.toNat_sub]; omega

private theorem addWithCarry64_z_eq (x y : BitVec 64) (c : Bool) :
    (AddWithCarry64 x y c).2.z = ((AddWithCarry64 x y c).1 == 0#64) := rfl

private theorem step_subs_reg (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let inst := Arm64.Instr.addSubShift .W64 .SUBS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0
    let s' := prog.evalInst inst s
    let x := s.readReg64 (.gpr rn)
    let y := s.readReg64 (.gpr rm)
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    s'.pstate.z = decide ((x - y) == 0#64) ∧
    s'.readReg64 (.gpr rd) = x - y ∧
    (∀ r : BitVec 5, r ≠ rd → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro inst s' x y
  have hev : s' = ((s.writeReg .W64 (.gpr rd) (evalAddSub .W64 .SUBS x y none).1).setPState
      (evalAddSub .W64 .SUBS x y none).2.get!).advancePC := by
    dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst, execAddSubShift, x, y]
    simp [Arm64.State.readReg, evalAddSub, shiftVal, shift64]
  have hev1 : (evalAddSub .W64 .SUBS x y none).1 = x - y := by simp [evalAddSub, sub_carry64_res]
  have hevc : ((evalAddSub .W64 .SUBS x y none).2.get!).c = decide (y.toNat ≤ x.toNat) := by
    simp [evalAddSub, sub_carry64_c]
  have hevz : ((evalAddSub .W64 .SUBS x y none).2.get!).z = decide ((x - y) == 0#64) := by
    dsimp only [evalAddSub]
    simp only [Option.get!_some, ↓reduceIte, addWithCarry64_z_eq, sub_carry64_res]
    cases (x - y == 0#64) <;> rfl
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, hevc, hevz, ?_, ?_⟩
  · change (s.writeReg64 (.gpr rd) (evalAddSub .W64 .SUBS x y none).1).readReg64 (.gpr rd) = x - y
    rw [hev1]; exact writeReg64_readReg64_same s rd hrd _
  · intro r hne
    change (s.writeReg64 (.gpr rd) (evalAddSub .W64 .SUBS x y none).1).readReg64 (.gpr r) = s.readReg64 (.gpr r)
    exact writeReg64_readReg64_diff s rd r _ hne

private theorem step_cmp_xzr (prog : Arm64.Program) (s : Arm64.State) (rn rm : BitVec 5) :
    let inst := Arm64.Instr.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0
    let s' := prog.evalInst inst s
    let x := s.readReg64 (.gpr rn)
    let y := s.readReg64 (.gpr rm)
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate.c = decide (y.toNat ≤ x.toNat) ∧
    s'.pstate.z = decide (x = y) ∧
    (∀ r : Reg, s'.readReg64 r = s.readReg64 r) := by
  intro inst s' x y
  have hwz : ∀ v, s.writeReg .W64 .xzr v = s := fun _ => by simp [Arm64.State.writeReg, Arm64.State.writeReg64]
  have hev : s' = (s.setPState (evalAddSub .W64 .SUBS x y none).2.get!).advancePC := by
    dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst, execAddSubShift, x, y]
    simp only [Arm64.State.readReg, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero]
    rw [hwz]; simp [evalAddSub]
  have hevc : ((evalAddSub .W64 .SUBS x y none).2.get!).c = decide (y.toNat ≤ x.toNat) := by
    simp [evalAddSub, sub_carry64_c]
  have hevz : ((evalAddSub .W64 .SUBS x y none).2.get!).z = decide (x = y) := by
    have hzero : (x - y = 0#64) ↔ x = y := by
      constructor
      · intro h
        have hx := x.isLt; have hy := y.isLt
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
        apply BitVec.eq_of_toNat_eq; omega
      · intro h; rw [h]; simp
    dsimp only [evalAddSub]
    simp only [Option.get!_some, ↓reduceIte, addWithCarry64_z_eq, sub_carry64_res]
    by_cases h : x = y
    · simp [h]
    · simp [h, show x - y ≠ 0#64 from fun hc => h (hzero.mp hc)]
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, hevc, hevz, fun r => by cases r <;> rfl⟩

private theorem step_bCond (prog : Arm64.Program) (s : Arm64.State)
    (cond : CondCode) (off : BitVec 64) :
    let inst := Arm64.Instr.bCond cond off
    let s' := prog.evalInst inst s
    s'.pc = (if ConditionHolds cond s.pstate then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ r : Reg, s'.readReg64 r = s.readReg64 r) := by
  intro inst s'
  dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst]
  by_cases hc : ConditionHolds cond s.pstate = true
  · simp [hc, Arm64.State.setPC]; intro r; cases r <;> rfl
  · simp [hc, Arm64.State.advancePC]; intro r; cases r <;> rfl

private theorem step_udiv (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let inst := Arm64.Instr.dataProc2 .W64 .UDIV (.gpr rd) (.gpr rn) (.gpr rm)
    let s' := prog.evalInst inst s
    let y := s.readReg64 (.gpr rm)
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) =
      (if y == 0#64 then 0#64 else BitVec.ofNat 64 ((s.readReg64 (.gpr rn)).toNat / y.toNat)) ∧
    (∀ r : BitVec 5, r ≠ rd → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro inst s' y
  have hdiv : (if (y == 0#64) = true then 0#64 else s.readReg64 (.gpr rn) / y) =
      (if (y == 0#64) = true then 0#64 else BitVec.ofNat 64 ((s.readReg64 (.gpr rn)).toNat / y.toNat)) := by
    by_cases hy : (y == 0#64) = true
    · simp [hy]
    · simp [hy]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.readReg64 (.gpr rn)).isLt)]
  have hev : s' = (s.writeReg64 (.gpr rd)
      (if y == 0#64 then 0#64 else BitVec.ofNat 64 ((s.readReg64 (.gpr rn)).toNat / y.toNat))).advancePC := by
    dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst, execDataProc2]
    simp only [Arm64.State.readReg]
    change (s.writeReg64 (.gpr rd) (if y == 0#64 then 0#64 else s.readReg64 (.gpr rn) / y)).advancePC = _
    rw [hdiv]
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr rd) = _
    exact writeReg64_readReg64_same s rd hrd _
  · intro r hne
    change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr r) = s.readReg64 (.gpr r)
    exact writeReg64_readReg64_diff s rd r _ hne

private theorem step_stp_off (prog : Arm64.Program) (s : Arm64.State)
    (rt1 rt2 : Reg) (rn : BitVec 5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan1 : s.mem.canWrite ea 8 = true)
    (hcan2 : s.mem.canWrite (ea + 8#64) 8 = true) :
    let inst := Arm64.Instr.stp .W64 rt1 rt2 (.Offset (.gpr rn) off)
    let s' := prog.evalInst inst s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = (s.mem.write64 ea (s.readReg64 rt1)).write64 (ea + 8#64) (s.readReg64 rt2) ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ r : Reg, s'.readReg64 r = s.readReg64 r) := by
  intro inst s'
  have hsp : checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have haddr : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by simp [evalAddrMode, hea]
  have hev : s' = (s.setMem ((s.mem.writeSized .X64 ea (s.readReg64 rt1)).writeSized .X64 (ea + 8#64)
      (s.readReg64 rt2))).advancePC := by
    dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst, execStp]
    simp only [hsp, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, haddr, hcan1, hcan2]
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun r => by cases r <;> rfl⟩

private theorem step_ldp_off (prog : Arm64.Program) (s : Arm64.State)
    (rt1 rt2 rn : BitVec 5) (off ea : BitVec 64)
    (hrt1 : rt1 ≠ 31#5) (hrt2 : rt2 ≠ 31#5) (hne12 : rt1 ≠ rt2)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan1 : s.mem.canRead ea 8 = true)
    (hcan2 : s.mem.canRead (ea + 8#64) 8 = true) :
    let inst := Arm64.Instr.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)
    let s' := prog.evalInst inst s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt1) = s.mem.read64 ea ∧
    s'.readReg64 (.gpr rt2) = s.mem.read64 (ea + 8#64) ∧
    (∀ r : BitVec 5, r ≠ rt1 → r ≠ rt2 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro inst s'
  have hsp : checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have haddr : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by simp [evalAddrMode, hea]
  have hev : s' = ((s.writeReg .W64 (.gpr rt1) (s.mem.readSized .X64 false ea)).writeReg .W64
      (.gpr rt2) (s.mem.readSized .X64 false (ea + 8#64))).advancePC := by
    dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst, execLdp]
    simp only [hsp, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, haddr, hcan1, hcan2]
  have hr1 : s.mem.readSized .X64 false ea = s.mem.read64 ea := by simp [Arm64.Memory.readSized]
  have hr2 : s.mem.readSized .X64 false (ea + 8#64) = s.mem.read64 (ea + 8#64) := by simp [Arm64.Memory.readSized]
  rw [hev, hr1, hr2]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change ((s.writeReg64 (.gpr rt1) (s.mem.read64 ea)).writeReg64 (.gpr rt2)
      (s.mem.read64 (ea + 8#64))).readReg64 (.gpr rt1) = s.mem.read64 ea
    rw [writeReg64_readReg64_diff _ rt2 rt1 _ hne12, writeReg64_readReg64_same _ rt1 hrt1]
  · change ((s.writeReg64 (.gpr rt1) (s.mem.read64 ea)).writeReg64 (.gpr rt2)
      (s.mem.read64 (ea + 8#64))).readReg64 (.gpr rt2) = s.mem.read64 (ea + 8#64)
    exact writeReg64_readReg64_same _ rt2 hrt2 _
  · intro r hr1_ hr2_
    change ((s.writeReg64 (.gpr rt1) (s.mem.read64 ea)).writeReg64 (.gpr rt2)
      (s.mem.read64 (ea + 8#64))).readReg64 (.gpr r) = s.readReg64 (.gpr r)
    rw [writeReg64_readReg64_diff _ rt2 r _ hr2_, writeReg64_readReg64_diff _ rt1 r _ hr1_]

private theorem step_ands_imm_xzr (prog : Arm64.Program) (s : Arm64.State)
    (rn : BitVec 5) (imm : BitVec 64) :
    let inst := Arm64.Instr.logicalImm .W64 .ANDS .xzr (.gpr rn) imm
    let s' := prog.evalInst inst s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate.z = decide ((s.readReg64 (.gpr rn) &&& imm) == 0#64) ∧
    (∀ r : Reg, s'.readReg64 r = s.readReg64 r) := by
  intro inst s'
  have hwz : ∀ v, s.writeReg .W64 .xzr v = s := fun _ => by simp [Arm64.State.writeReg, Arm64.State.writeReg64]
  have hev : s' = (s.setPState (evalLogical .W64 .ANDS (s.readReg64 (.gpr rn)) imm s.pstate).2.get!).advancePC := by
    dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst, execLogicalImm]
    simp only [Arm64.State.readReg]
    rw [hwz]; simp [evalLogical]
  rw [hev]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun r => by cases r <;> rfl⟩
  simp only [Arm64.State.advancePC, Arm64.State.setPState, evalLogical]
  cases (s.readReg64 (.gpr rn) &&& imm == 0#64) <;> rfl

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (hrd : rd ≠ 31#5) :
    let inst := Arm64.Instr.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm12 false
    let s' := prog.evalInst inst s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) + imm12.zeroExtend 64 ∧
    (∀ r : BitVec 5, r ≠ rd → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  intro inst s'
  have hev : s' = (s.writeReg .W64 (.gpr rd)
      (evalAddSub .W64 .ADD (s.readReg64 (.gpr rn)) (imm12.zeroExtend 64) none).1).advancePC := by
    dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst, execAddSubImm]
    simp [evalAddSub, Arm64.State.readReg]
  have hres : (evalAddSub .W64 .ADD (s.readReg64 (.gpr rn)) (imm12.zeroExtend 64) none).1 =
      s.readReg64 (.gpr rn) + imm12.zeroExtend 64 := by
    simp [evalAddSub, addWithCarry64_false_res]
  rw [hev, hres]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr rd) = _
    exact writeReg64_readReg64_same s rd hrd _
  · intro r hne
    change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr r) = s.readReg64 (.gpr r)
    exact writeReg64_readReg64_diff s rd r _ hne

private theorem step_b (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let inst := Arm64.Instr.b off
    let s' := prog.evalInst inst s
    s'.pc = s.pc + off ∧
    s'.mem = s.mem ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    (∀ r : Reg, s'.readReg64 r = s.readReg64 r) := by
  intro inst s'
  dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun r => by cases r <;> rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let inst := Arm64.Instr.ret (.gpr 30#5)
    let s' := prog.evalInst inst s
    s'.pc = s.readReg64 (.gpr 30#5) ∧
    s'.mem = s.mem ∧
    s'.status = s.status ∧
    s'.sp = s.sp ∧
    (∀ r : Reg, s'.readReg64 r = s.readReg64 r) := by
  intro inst s'
  dsimp only [s', inst, Arm64.Program.evalInst, execInstWithSvc, execInst]
  refine ⟨rfl, rfl, rfl, rfl, fun r => by cases r <;> rfl⟩

/-! ### `DWalk` Lifting and `lantern_update_checkpoints` Trace Shape -/

private theorem fetchMem_ofWords_eq (b1 b2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords b1 w1).fetchMem m pc = (Arm64.Program.ofWords b2 w2).fetchMem m pc := rfl

private theorem evalInst_ofWords_eq (b1 b2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (i : Arm64.Instr) (s : Arm64.State) :
    (Arm64.Program.ofWords b1 w1).evalInst i s = (Arm64.Program.ofWords b2 w2).evalInst i s := rfl

private theorem dwalk_lift {b1 b2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {d : Nat} {s f : Arm64.State} {evs : List Event}
    (hw : DWalk (Arm64.Program.ofWords b1 w1) ucMkEv d s f evs) :
    DWalk (Arm64.Program.ofWords b2 w2) mkEv d s f evs := by
  induction hw with
  | last running fetched isret alive =>
    rw [← mkEv_eq_uc]
    exact .last running (by rwa [fetchMem_ofWords_eq b2 b1 w2 w1]) isret
      (by rwa [evalInst_ofWords_eq b2 b1 w2 w1])
  | step running fetched inner rest ih =>
    rw [← mkEv_eq_uc]
    exact .step running (by rwa [fetchMem_ofWords_eq b2 b1 w2 w1]) inner
      (by rwa [evalInst_ofWords_eq b2 b1 w2 w1])

private theorem dwalk_flat_step_eq {prog : Arm64.Program} {mkE : Arm64.Instr → Arm64.State → Event}
    {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = false)
    (hcall : isCall i = false)
    (hs1 : s1 = prog.evalInst i s)
    (hrest : DWalk prog mkE 0 s1 t evs) :
    DWalk prog mkE 0 s t (mkE i s :: evs) := by
  refine dwalk_flat_step hrun hfetch hret hcall ?_
  rwa [← hs1]

private theorem u64At_of_read8_eq (m1 m2 : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  have hb : ∀ j < 8, byteAt m1 (a + j) = byteAt m2 (a + j) :=
    fun j hj => by dsimp only [byteAt]; exact UInt8.eq_of_toBitVec_eq (h j hj)
  simp only [u64At, readLE]
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0,
    show byteAt m1 (a + 1) = byteAt m2 (a + 1) from h1,
    show byteAt m1 (a + 1 + 1) = byteAt m2 (a + 1 + 1) by simpa [Nat.add_assoc] using h2,
    show byteAt m1 (a + 1 + 1 + 1) = byteAt m2 (a + 1 + 1 + 1) by simpa [Nat.add_assoc] using h3,
    show byteAt m1 (a + 1 + 1 + 1 + 1) = byteAt m2 (a + 1 + 1 + 1 + 1) by simpa [Nat.add_assoc] using h4,
    show byteAt m1 (a + 1 + 1 + 1 + 1 + 1) = byteAt m2 (a + 1 + 1 + 1 + 1 + 1) by simpa [Nat.add_assoc] using h5,
    show byteAt m1 (a + 1 + 1 + 1 + 1 + 1 + 1) = byteAt m2 (a + 1 + 1 + 1 + 1 + 1 + 1) by simpa [Nat.add_assoc] using h6,
    show byteAt m1 (a + 1 + 1 + 1 + 1 + 1 + 1 + 1) = byteAt m2 (a + 1 + 1 + 1 + 1 + 1 + 1 + 1) by simpa [Nat.add_assoc] using h7]

private theorem read64_toNat_eq_u64At_pointwise (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (p : Nat) (_hfit : Fits p 8)
    (hpt : ∀ j < 8, mem.read8 (addr (p + j)) = m (addr (p + j))) :
    (mem.read64 (addr p)).toNat = u64At m p := by
  rw [read64_toNat_eq_u64At mem (fun q => mem.read8 q) (fun _ => rfl) p]
  exact u64At_of_read8_eq _ m p hpt

private theorem ands_mask_eq_mod_zero (n : Nat) (p : Preset) (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n &&& (if p = .mainnet then 31#64 else 7#64)) == 0#64) =
      decide (n % slotsPerEpoch p = 0) := by
  cases p
  · simp only [slotsPerEpoch, ↓reduceIte]
    have hband : (BitVec.ofNat 64 n &&& 31#64).toNat = n % 32 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      change (n &&& (2 ^ 5 - 1)) = n % 2 ^ 5
      exact Nat.and_two_pow_sub_one_eq_mod n 5
    by_cases hm : n % 32 = 0
    · simp only [hm, decide_true, beq_iff_eq]
      exact BitVec.eq_of_toNat_eq (by simpa [hband] using hm)
    · simp only [hm, decide_false, beq_eq_false_iff_ne]
      intro h0; apply hm; have := congrArg BitVec.toNat h0; simpa [hband] using this
  · simp only [slotsPerEpoch, show (Preset.minimal = Preset.mainnet) = false from by decide,
      Bool.false_eq_true, ↓reduceIte]
    have hband : (BitVec.ofNat 64 n &&& 7#64).toNat = n % 8 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      change (n &&& (2 ^ 3 - 1)) = n % 2 ^ 3
      exact Nat.and_two_pow_sub_one_eq_mod n 3
    by_cases hm : n % 8 = 0
    · simp only [hm, decide_true, beq_iff_eq]
      exact BitVec.eq_of_toNat_eq (by simpa [hband] using hm)
    · simp only [hm, decide_false, beq_eq_false_iff_ne]
      intro h0; apply hm; have := congrArg BitVec.toNat h0; simpa [hband] using this

private theorem canRead40_of_within {mem : Arm64.Memory} {store : Nat}
    (hfit : Fits store STORE_FIXED)
    (hperm : ∀ p, Within store STORE_FIXED p → mem.canRead p 1 = true)
    {off : Nat} (hoff : off + 40 ≤ STORE_FIXED) {j : Nat} (hj : j + 8 ≤ 40) :
    mem.canRead (addr (store + off + j)) 8 = true := by
  apply canRead8_of_canRead1
  intro k hk
  rw [addr_add_nat (store + off + j) k (by unfold Fits at hfit; omega)]
  apply hperm; unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem canWrite40_of_within {mem : Arm64.Memory} {store : Nat}
    (hfit : Fits store STORE_FIXED)
    (hperm : ∀ p, Within (store + 24) 80 p → mem.canRead p 1 = true ∧ mem.canWrite p 1 = true)
    {dstOff : Nat} (hd0 : 24 ≤ dstOff) (hd1 : dstOff + 40 ≤ 104) {j : Nat} (hj : j + 8 ≤ 40) :
    mem.canWrite (addr (store + dstOff + j)) 8 = true := by
  apply canWrite8_of_canWrite1
  intro k hk
  have hsf : STORE_FIXED = 2224 := by decide
  rw [addr_add_nat (store + dstOff + j) k (by unfold Fits at hfit; rw [hsf] at hfit; omega)]
  exact (hperm _ (by
    unfold Within
    rw [addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Fits at hfit; rw [hsf] at hfit; omega)]
    omega)).2

private theorem codeLoaded_write64_outside {prog : Arm64.Program} {mem : Arm64.Memory}
    {a : Nat} {len : Nat} (hfit : a + len ≤ 2 ^ 64) {off : Nat} (ho : off + 8 ≤ len)
    (hload : prog.CodeLoaded mem) (v : BitVec 64)
    (hdisj : ∀ q, Within a len q → ¬Within prog.base.toNat prog.code.length q) :
    prog.CodeLoaded (mem.write64 (addr (a + off)) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  obtain ⟨h1, h2, hcode⟩ := hload
  refine ⟨h1, h2, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hcode i hi
  have hsub : (prog.base + BitVec.ofNat 64 i).toNat = prog.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hwin : Within prog.base.toNat prog.code.length (prog.base + BitVec.ofNat 64 i) := by
    unfold Within; rw [hsub]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
  have hnout : ¬Within (a + off) 8 (prog.base + BitVec.ofNat 64 i) := fun hw =>
    hdisj _ (by unfold Within at hw ⊢; omega) hwin
  refine ⟨?_, ?_, ?_⟩
  · rw [read8_write64_outside mem (a + off) (by unfold Fits; omega) v _ hnout]; exact hr
  · rw [perm_write64]; exact hp
  · exact isLazyFree_write64_false mem _ _ v hl

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) :
    m1.canRead a n = true → m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k; induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1; induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hl base h1.1, ih (base + 1#64) h1.2⟩
  intro h1; simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h1 ⊢
  exact ⟨(hall _ _ _).trans h1.1, hallL a n h1.2⟩

private theorem canWrite_of_perm_eq {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p) (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k; induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  simp [Arm64.Memory.canWrite, hall]

private theorem uc_dec0 : Arm64.decode ucWords[0] = some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) 0x18#12 false) := by decide
private theorem uc_dec1 : Arm64.decode ucWords[1] = some (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 1#5) 0#64)) := by decide
private theorem uc_dec2 : Arm64.decode ucWords[2] = some (.ldr .W64 .X64 false (.gpr 17#5) (.Offset (.gpr 3#5) 0#64)) := by decide
private theorem uc_dec3 : Arm64.decode ucWords[3] = some (.addSubShift .W64 .SUBS .xzr (.gpr 16#5) (.gpr 17#5) .LSL 0) := by decide
private theorem uc_dec4 : Arm64.decode ucWords[4] = some (.bCond .LS 0x1c#64) := by decide
private theorem uc_dec5 : Arm64.decode ucWords[5] = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 1#5) 0#64)) := by decide
private theorem uc_dec6 : Arm64.decode ucWords[6] = some (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 3#5) 0#64)) := by decide
private theorem uc_dec7 : Arm64.decode ucWords[7] = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 1#5) 16#64)) := by decide
private theorem uc_dec8 : Arm64.decode ucWords[8] = some (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 3#5) 16#64)) := by decide
private theorem uc_dec9 : Arm64.decode ucWords[9] = some (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 1#5) 32#64)) := by decide
private theorem uc_dec10 : Arm64.decode ucWords[10] = some (.str .X64 (.gpr 16#5) (.Offset (.gpr 3#5) 32#64)) := by decide
private theorem uc_dec11 : Arm64.decode ucWords[11] = some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) 0x40#12 false) := by decide
private theorem uc_dec12 : Arm64.decode ucWords[12] = some (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 2#5) 0#64)) := by decide
private theorem uc_dec13 : Arm64.decode ucWords[13] = some (.ldr .W64 .X64 false (.gpr 17#5) (.Offset (.gpr 3#5) 0#64)) := by decide
private theorem uc_dec14 : Arm64.decode ucWords[14] = some (.addSubShift .W64 .SUBS .xzr (.gpr 16#5) (.gpr 17#5) .LSL 0) := by decide
private theorem uc_dec15 : Arm64.decode ucWords[15] = some (.bCond .LS 0x1c#64) := by decide
private theorem uc_dec16 : Arm64.decode ucWords[16] = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 2#5) 0#64)) := by decide
private theorem uc_dec17 : Arm64.decode ucWords[17] = some (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 3#5) 0#64)) := by decide
private theorem uc_dec18 : Arm64.decode ucWords[18] = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 2#5) 16#64)) := by decide
private theorem uc_dec19 : Arm64.decode ucWords[19] = some (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 3#5) 16#64)) := by decide
private theorem uc_dec20 : Arm64.decode ucWords[20] = some (.ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr 2#5) 32#64)) := by decide
private theorem uc_dec21 : Arm64.decode ucWords[21] = some (.str .X64 (.gpr 16#5) (.Offset (.gpr 3#5) 32#64)) := by decide
private theorem uc_dec22 : Arm64.decode ucWords[22] = some (.ret (.gpr 30#5)) := by decide

private theorem uc_fetch_at (cb : BitVec 64) (mem : Arm64.Memory)
    (hl : (Arm64.Program.ofWords cb ucWords.toList).CodeLoaded mem)
    {k n : Nat} (hkn : k = n) (hn : n < ucWords.size) {inst : Arm64.Instr}
    (hdec : Arm64.decode (ucWords[n]'hn) = some inst) :
    (Arm64.Program.ofWords cb ucWords.toList).fetchMem mem (cb + BitVec.ofNat 64 (4 * k)) = some inst := by
  subst hkn; rw [fetch_word_at cb ucWords mem hl ⟨k, hn⟩]; exact hdec

private theorem uc_block (calleeBase : BitVec 64) (s : Arm64.State)
    (store srcOff dstOff k0 : Nat) (srcReg : BitVec 5) (dstImm12 : BitVec 12)
    (hk0 : (k0 = 0 ∧ dstOff = 24 ∧ dstImm12 = 0x18#12 ∧ srcReg = 1#5) ∨
           (k0 = 11 ∧ dstOff = 64 ∧ dstImm12 = 0x40#12 ∧ srcReg = 2#5))
    (hfit : Fits store STORE_FIXED)
    (hsrc_range : srcOff + 40 < STORE_FIXED)
    (hrun : s.status = .Running)
    (hpc : s.pc = calleeBase + BitVec.ofNat 64 (4 * k0))
    (hload : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded s.mem)
    (hx0 : s.readReg64 (.gpr 0#5) = addr store)
    (hxsrc : s.readReg64 (.gpr srcReg) = addr (store + srcOff))
    (hread_src : ∀ j, j + 8 ≤ 40 → s.mem.canRead (addr (store + srcOff + j)) 8 = true)
    (hread_dst : ∀ j, j + 8 ≤ 40 → s.mem.canRead (addr (store + dstOff + j)) 8 = true)
    (hwrite_dst : ∀ j, j + 8 ≤ 40 → s.mem.canWrite (addr (store + dstOff + j)) 8 = true)
    (hdisj_code : ∀ q, Within (store + dstOff) 40 q → ¬Within calleeBase.toNat 92 q)
    (tailFlat : List DataAccess) (tailLen : Nat)
    (hrest : ∀ sEnd : Arm64.State,
      sEnd.status = .Running →
      sEnd.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 11)) →
      sEnd.sp = s.sp →
      sEnd.readReg64 (.gpr 0#5) = addr store →
      sEnd.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      sEnd.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      sEnd.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) →
      (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded sEnd.mem →
      (∀ q, ¬Within (store + dstOff) 40 q → sEnd.mem.read8 q = s.mem.read8 q) →
      (∀ q, sEnd.mem.perm q = s.mem.perm q) →
      (∀ q, s.mem.isLazyFree q = false → sEnd.mem.isLazyFree q = false) →
      ∃ f evsTail,
        DWalk (Arm64.Program.ofWords calleeBase ucWords.toList) ucMkEv 0 sEnd f evsTail ∧
        evsTail.flatMap Event.accesses = tailFlat ∧
        evsTail.length = tailLen ∧
        (∀ ev ∈ evsTail, ev.target = none) ∧
        (∀ ev ∈ evsTail, ev.low = s.sp)) :
    let srcEpoch := (s.mem.read64 (addr (store + srcOff))).toNat
    let dstEpoch := (s.mem.read64 (addr (store + dstOff))).toNat
    ∃ f evsAll,
      DWalk (Arm64.Program.ofWords calleeBase ucWords.toList) ucMkEv 0 s f evsAll ∧
      evsAll.flatMap Event.accesses =
        ([⟨false, addr (store + srcOff), 8⟩, ⟨false, addr (store + dstOff), 8⟩] ++
          (if dstEpoch < srcEpoch then
            [⟨false, addr (store + srcOff), 8⟩, ⟨false, addr (store + srcOff + 8), 8⟩,
             ⟨true, addr (store + dstOff), 8⟩, ⟨true, addr (store + dstOff + 8), 8⟩,
             ⟨false, addr (store + srcOff + 16), 8⟩, ⟨false, addr (store + srcOff + 24), 8⟩,
             ⟨true, addr (store + dstOff + 16), 8⟩, ⟨true, addr (store + dstOff + 24), 8⟩,
             ⟨false, addr (store + srcOff + 32), 8⟩, ⟨true, addr (store + dstOff + 32), 8⟩]
           else [])) ++ tailFlat ∧
      evsAll.length = (if dstEpoch < srcEpoch then 11 else 5) + tailLen ∧
      (∀ ev ∈ evsAll, ev.target = none) ∧
      (∀ ev ∈ evsAll, ev.low = s.sp) := by
  intro srcEpoch dstEpoch
  let prog := Arm64.Program.ofWords calleeBase ucWords.toList
  have hk_size : ucWords.size = 23 := by decide
  have hcode_len : prog.code.length = 92 := by
    change (Arm64.Program.ofWords calleeBase ucWords.toList).code.length = 92
    rw [ofWords_code_length, Array.length_toList, hk_size]
  have hsf : STORE_FIXED = 2224 := by decide
  unfold Fits at hfit; rw [hsf] at hfit
  have hdisj_prog : ∀ q, Within (store + dstOff) 40 q → ¬Within prog.base.toNat prog.code.length q := by
    intro q hq hw; apply hdisj_code q hq; rw [← hcode_len]; exact hw
  have hdst_lt : store + dstOff + 40 < 2 ^ 64 := by
    rcases hk0 with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> omega
  have hsrc_lt : store + srcOff + 40 < 2 ^ 64 := by omega
  have hadd_dst0 : addr store + dstImm12.zeroExtend 64 = addr (store + dstOff) := by
    rcases hk0 with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩
    · simpa using addr_add_nat store 24 (by omega)
    · simpa using addr_add_nat store 64 (by omega)
  have hadd_dst0z : addr (store + dstOff) + 0#64 = addr (store + dstOff) := BitVec.add_zero _
  have hadd_dst8 : addr (store + dstOff) + 8#64 = addr (store + dstOff + 8) := addr_add_nat (store + dstOff) 8 (by omega)
  have hadd_dst16 : addr (store + dstOff) + 16#64 = addr (store + dstOff + 16) := addr_add_nat (store + dstOff) 16 (by omega)
  have hadd_dst24 : addr (store + dstOff + 16) + 8#64 = addr (store + dstOff + 24) := by
    rw [addr_add_nat (store + dstOff + 16) 8 (by omega), Nat.add_assoc]
  have hadd_dst32 : addr (store + dstOff) + 32#64 = addr (store + dstOff + 32) := addr_add_nat (store + dstOff) 32 (by omega)
  have hadd_src0z : addr (store + srcOff) + 0#64 = addr (store + srcOff) := BitVec.add_zero _
  have hadd_src8 : addr (store + srcOff) + 8#64 = addr (store + srcOff + 8) := addr_add_nat (store + srcOff) 8 (by omega)
  have hadd_src16 : addr (store + srcOff) + 16#64 = addr (store + srcOff + 16) := addr_add_nat (store + srcOff) 16 (by omega)
  have hadd_src24 : addr (store + srcOff + 16) + 8#64 = addr (store + srcOff + 24) := by
    rw [addr_add_nat (store + srcOff + 16) 8 (by omega), Nat.add_assoc]
  have hadd_src32 : addr (store + srcOff) + 32#64 = addr (store + srcOff + 32) := addr_add_nat (store + srcOff) 32 (by omega)
  have hsrc_ne3 : srcReg ≠ 3#5 := by rcases hk0 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> decide
  have hsrc_ne16 : srcReg ≠ 16#5 := by rcases hk0 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> decide
  have hsrc_ne17 : srcReg ≠ 17#5 := by rcases hk0 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> decide
  let j0 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 0#5) dstImm12 false
  let j1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr srcReg) 0#64)
  let j2 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 17#5) (.Offset (.gpr 3#5) 0#64)
  let j3 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 16#5) (.gpr 17#5) .LSL 0
  let j4 : Arm64.Instr := .bCond .LS 0x1c#64
  let j5 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcReg) 0#64)
  let j6 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 3#5) 0#64)
  let j7 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr srcReg) 16#64)
  let j8 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 3#5) 16#64)
  let j9 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 16#5) (.Offset (.gpr srcReg) 32#64)
  let j10 : Arm64.Instr := .str .X64 (.gpr 16#5) (.Offset (.gpr 3#5) 32#64)
  -- Step 0
  have hf0 : prog.fetchMem s.mem s.pc = some j0 := by
    rw [hpc]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec0
    · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec11
  obtain ⟨s1, hs1_def⟩ : ∃ x, x = prog.evalInst j0 s := ⟨_, rfl⟩
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_x3_0, hs1_regs0⟩ := step_add_imm prog s 3#5 0#5 dstImm12 (by decide)
  have hs1_pc : s1.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 1)) := by
    rw [hs1_def, hs1_pc0, hpc, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k0 + 4 = 4 * (k0 + 1) by omega]
  have hs1_mem : s1.mem = s.mem := by rw [hs1_def, hs1_mem0]
  have hs1_run : s1.status = .Running := by rw [hs1_def, hs1_run0, hrun]
  have hs1_sp : s1.sp = s.sp := by rw [hs1_def, hs1_sp0]
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = addr (store + dstOff) := by rw [hs1_def, hs1_x3_0, hx0, hadd_dst0]
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr store := by rw [hs1_def, hs1_regs0 0#5 (by decide), hx0]
  have hs1_xsrc : s1.readReg64 (.gpr srcReg) = addr (store + srcOff) := by rw [hs1_def, hs1_regs0 srcReg hsrc_ne3, hxsrc]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by rw [hs1_def, hs1_regs0 1#5 (by decide)]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hs1_def, hs1_regs0 2#5 (by decide)]
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by rw [hs1_def, hs1_regs0 30#5 (by decide)]
  -- Step 1
  have hf1 : prog.fetchMem s1.mem s1.pc = some j1 := by
    rw [hs1_pc, hs1_mem]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec1
    · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec12
  obtain ⟨s2, hs2_def⟩ : ∃ x, x = prog.evalInst j1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, hs2_x16_0, hs2_regs0⟩ :=
    step_ldr_off prog s1 16#5 srcReg 0#64 (addr (store + srcOff)) (by decide)
      (by rw [hs1_xsrc, hadd_src0z]) (by rw [hs1_mem]; simpa using hread_src 0 (by omega))
  have hs2_pc : s2.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 2)) := by
    rw [hs2_def, hs2_pc0, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k0 + 1) + 4 = 4 * (k0 + 2) by omega]
  have hs2_mem : s2.mem = s.mem := by rw [hs2_def, hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_def, hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s.sp := by rw [hs2_def, hs2_sp0, hs1_sp]
  have hs2_x16 : s2.readReg64 (.gpr 16#5) = s.mem.read64 (addr (store + srcOff)) := by rw [hs2_def, hs2_x16_0, hs1_mem]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = addr (store + dstOff) := by rw [hs2_def, hs2_regs0 3#5 (by decide), hs1_x3]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr store := by rw [hs2_def, hs2_regs0 0#5 (by decide), hs1_x0]
  have hs2_xsrc : s2.readReg64 (.gpr srcReg) = addr (store + srcOff) := by rw [hs2_def, hs2_regs0 srcReg hsrc_ne16, hs1_xsrc]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by rw [hs2_def, hs2_regs0 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hs2_def, hs2_regs0 2#5 (by decide), hs1_x2]
  have hs2_x30 : s2.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by rw [hs2_def, hs2_regs0 30#5 (by decide), hs1_x30]
  -- Step 2
  have hf2 : prog.fetchMem s2.mem s2.pc = some j2 := by
    rw [hs2_pc, hs2_mem]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec2
    · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec13
  obtain ⟨s3, hs3_def⟩ : ∃ x, x = prog.evalInst j2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, _, hs3_x17_0, hs3_regs0⟩ :=
    step_ldr_off prog s2 17#5 3#5 0#64 (addr (store + dstOff)) (by decide)
      (by rw [hs2_x3, hadd_dst0z]) (by rw [hs2_mem]; simpa using hread_dst 0 (by omega))
  have hs3_pc : s3.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 3)) := by
    rw [hs3_def, hs3_pc0, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k0 + 2) + 4 = 4 * (k0 + 3) by omega]
  have hs3_mem : s3.mem = s.mem := by rw [hs3_def, hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_def, hs3_run0, hs2_run]
  have hs3_sp : s3.sp = s.sp := by rw [hs3_def, hs3_sp0, hs2_sp]
  have hs3_x17 : s3.readReg64 (.gpr 17#5) = s.mem.read64 (addr (store + dstOff)) := by rw [hs3_def, hs3_x17_0, hs2_mem]
  have hs3_x16 : s3.readReg64 (.gpr 16#5) = s.mem.read64 (addr (store + srcOff)) := by rw [hs3_def, hs3_regs0 16#5 (by decide), hs2_x16]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = addr (store + dstOff) := by rw [hs3_def, hs3_regs0 3#5 (by decide), hs2_x3]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr store := by rw [hs3_def, hs3_regs0 0#5 (by decide), hs2_x0]
  have hs3_xsrc : s3.readReg64 (.gpr srcReg) = addr (store + srcOff) := by rw [hs3_def, hs3_regs0 srcReg hsrc_ne17, hs2_xsrc]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by rw [hs3_def, hs3_regs0 1#5 (by decide), hs2_x1]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hs3_def, hs3_regs0 2#5 (by decide), hs2_x2]
  have hs3_x30 : s3.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by rw [hs3_def, hs3_regs0 30#5 (by decide), hs2_x30]
  -- Step 3
  have hf3 : prog.fetchMem s3.mem s3.pc = some j3 := by
    rw [hs3_pc, hs3_mem]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec3
    · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec14
  obtain ⟨s4, hs4_def⟩ : ∃ x, x = prog.evalInst j3 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_c0, hs4_z0, hs4_regs0⟩ := step_cmp_xzr prog s3 16#5 17#5
  have hs4_pc : s4.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 4)) := by
    rw [hs4_def, hs4_pc0, hs3_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k0 + 3) + 4 = 4 * (k0 + 4) by omega]
  have hs4_mem : s4.mem = s.mem := by rw [hs4_def, hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4_def, hs4_run0, hs3_run]
  have hs4_sp : s4.sp = s.sp := by rw [hs4_def, hs4_sp0, hs3_sp]
  have hs4_c : s4.pstate.c = decide (dstEpoch ≤ srcEpoch) := by rw [hs4_def, hs4_c0, hs3_x16, hs3_x17]
  have hs4_z : s4.pstate.z = decide (s.mem.read64 (addr (store + srcOff)) = s.mem.read64 (addr (store + dstOff))) := by
    rw [hs4_def, hs4_z0, hs3_x16, hs3_x17]
  have hs4_ls : ConditionHolds .LS s4.pstate = decide (srcEpoch ≤ dstEpoch) := by
    simp only [ConditionHolds, hs4_c, hs4_z]
    by_cases hlt : srcEpoch ≤ dstEpoch
    · rcases Nat.lt_or_eq_of_le hlt with hlt' | heq'
      · simp [hlt, show ¬(dstEpoch ≤ srcEpoch) by omega]
      · simp [hlt, BitVec.eq_of_toNat_eq heq']
    · have h1 : dstEpoch ≤ srcEpoch := by omega
      have hneb : s.mem.read64 (addr (store + srcOff)) ≠ s.mem.read64 (addr (store + dstOff)) := fun h =>
        hlt (Nat.le_of_eq (congrArg BitVec.toNat h))
      simp [hlt, h1, hneb]
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = addr (store + dstOff) := by rw [hs4_def, hs4_regs0 (.gpr 3#5), hs3_x3]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr store := by rw [hs4_def, hs4_regs0 (.gpr 0#5), hs3_x0]
  have hs4_xsrc : s4.readReg64 (.gpr srcReg) = addr (store + srcOff) := by rw [hs4_def, hs4_regs0 (.gpr srcReg), hs3_xsrc]
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by rw [hs4_def, hs4_regs0 (.gpr 1#5), hs3_x1]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hs4_def, hs4_regs0 (.gpr 2#5), hs3_x2]
  have hs4_x30 : s4.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by rw [hs4_def, hs4_regs0 (.gpr 30#5), hs3_x30]
  -- Step 4
  have hf4 : prog.fetchMem s4.mem s4.pc = some j4 := by
    rw [hs4_pc, hs4_mem]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec4
    · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec15
  obtain ⟨s5, hs5_def⟩ : ∃ x, x = prog.evalInst j4 s4 := ⟨_, rfl⟩
  obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_regs0⟩ := step_bCond prog s4 .LS 0x1c#64
  have hs5_mem : s5.mem = s.mem := by rw [hs5_def, hs5_mem0, hs4_mem]
  have hs5_run : s5.status = .Running := by rw [hs5_def, hs5_run0, hs4_run]
  have hs5_sp : s5.sp = s.sp := by rw [hs5_def, hs5_sp0, hs4_sp]
  have hs5_x3 : s5.readReg64 (.gpr 3#5) = addr (store + dstOff) := by rw [hs5_def, hs5_regs0 (.gpr 3#5), hs4_x3]
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr store := by rw [hs5_def, hs5_regs0 (.gpr 0#5), hs4_x0]
  have hs5_xsrc : s5.readReg64 (.gpr srcReg) = addr (store + srcOff) := by rw [hs5_def, hs5_regs0 (.gpr srcReg), hs4_xsrc]
  have hs5_x1 : s5.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by rw [hs5_def, hs5_regs0 (.gpr 1#5), hs4_x1]
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hs5_def, hs5_regs0 (.gpr 2#5), hs4_x2]
  have hs5_x30 : s5.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by rw [hs5_def, hs5_regs0 (.gpr 30#5), hs4_x30]
  have hev0 : ucMkEv j0 s = ⟨s.pc, s.sp, [], none⟩ := by simp [ucMkEv, lantern_update_checkpoints.mkEv, j0, dataAccesses]
  have hev1 : ucMkEv j1 s1 = ⟨s1.pc, s.sp, [⟨false, addr (store + srcOff), 8⟩], none⟩ := by
    simp [ucMkEv, lantern_update_checkpoints.mkEv, j1, dataAccesses, evalAddrMode, hs1_sp, hs1_xsrc, hadd_src0z]
  have hev2 : ucMkEv j2 s2 = ⟨s2.pc, s.sp, [⟨false, addr (store + dstOff), 8⟩], none⟩ := by
    simp [ucMkEv, lantern_update_checkpoints.mkEv, j2, dataAccesses, evalAddrMode, hs2_sp, hs2_x3, hadd_dst0z]
  have hev3 : ucMkEv j3 s3 = ⟨s3.pc, s.sp, [], none⟩ := by simp [ucMkEv, lantern_update_checkpoints.mkEv, j3, dataAccesses, hs3_sp]
  have hev4 : ucMkEv j4 s4 = ⟨s4.pc, s.sp, [], none⟩ := by simp [ucMkEv, lantern_update_checkpoints.mkEv, j4, dataAccesses, hs4_sp]
  by_cases hlt : dstEpoch < srcEpoch
  · have hls_false : ConditionHolds .LS s4.pstate = false := by rw [hs4_ls]; exact decide_eq_false (by omega)
    have hs5_pc : s5.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 5)) := by
      rw [hs5_def, hs5_pc0, hls_false]; simp only [Bool.false_eq_true, ↓reduceIte, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [show 4 * (k0 + 4) + 4 = 4 * (k0 + 5) by omega]
    -- Step 5
    have hf5 : prog.fetchMem s5.mem s5.pc = some j5 := by
      rw [hs5_pc, hs5_mem]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec5
      · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec16
    obtain ⟨s6, hs6_def⟩ : ∃ x, x = prog.evalInst j5 s5 := ⟨_, rfl⟩
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, _, _, hs6_regs0⟩ :=
      step_ldp_off prog s5 16#5 17#5 srcReg 0#64 (addr (store + srcOff)) (by decide) (by decide) (by decide)
        (by rw [hs5_xsrc, hadd_src0z])
        (by rw [hs5_mem]; simpa using hread_src 0 (by omega))
        (by rw [hs5_mem, hadd_src8]; simpa using hread_src 8 (by omega))
    have hs6_pc : s6.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 6)) := by
      rw [hs6_def, hs6_pc0, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k0 + 5) + 4 = 4 * (k0 + 6) by omega]
    have hs6_mem : s6.mem = s.mem := by rw [hs6_def, hs6_mem0, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6_def, hs6_run0, hs5_run]
    have hs6_sp : s6.sp = s.sp := by rw [hs6_def, hs6_sp0, hs5_sp]
    have hs6_x3 : s6.readReg64 (.gpr 3#5) = addr (store + dstOff) := by rw [hs6_def, hs6_regs0 3#5 (by decide) (by decide), hs5_x3]
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr store := by rw [hs6_def, hs6_regs0 0#5 (by decide) (by decide), hs5_x0]
    have hs6_xsrc : s6.readReg64 (.gpr srcReg) = addr (store + srcOff) := by rw [hs6_def, hs6_regs0 srcReg hsrc_ne16 hsrc_ne17, hs5_xsrc]
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by rw [hs6_def, hs6_regs0 1#5 (by decide) (by decide), hs5_x1]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hs6_def, hs6_regs0 2#5 (by decide) (by decide), hs5_x2]
    have hs6_x30 : s6.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by rw [hs6_def, hs6_regs0 30#5 (by decide) (by decide), hs5_x30]
    -- Step 6
    have hf6 : prog.fetchMem s6.mem s6.pc = some j6 := by
      rw [hs6_pc, hs6_mem]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec6
      · exact uc_fetch_at calleeBase s.mem hload rfl (by decide) uc_dec17
    obtain ⟨s7, hs7_def⟩ : ∃ x, x = prog.evalInst j6 s6 := ⟨_, rfl⟩
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, _, hs7_regs0⟩ :=
      step_stp_off prog s6 (.gpr 16#5) (.gpr 17#5) 3#5 0#64 (addr (store + dstOff))
        (by rw [hs6_x3, hadd_dst0z])
        (by rw [hs6_mem]; simpa using hwrite_dst 0 (by omega))
        (by rw [hs6_mem, hadd_dst8]; simpa using hwrite_dst 8 (by omega))
    have hs7_pc : s7.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 7)) := by
      rw [hs7_def, hs7_pc0, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k0 + 6) + 4 = 4 * (k0 + 7) by omega]
    have hs7_mem_eq : s7.mem = (s.mem.write64 (addr (store + dstOff)) (s6.readReg64 (.gpr 16#5))).write64
        (addr (store + dstOff + 8)) (s6.readReg64 (.gpr 17#5)) := by
      rw [hs7_def, hs7_mem0, hs6_mem, hadd_dst8]
    have hs7_load : prog.CodeLoaded s7.mem := by
      rw [hs7_mem_eq]
      have hl1 := codeLoaded_write64_outside (a := store + dstOff) (len := 40) (by omega) (off := 0) (by omega)
        hload (s6.readReg64 (.gpr 16#5)) hdisj_prog
      rw [Nat.add_zero] at hl1
      exact codeLoaded_write64_outside (a := store + dstOff) (len := 40) (by omega) (off := 8) (by omega)
        hl1 (s6.readReg64 (.gpr 17#5)) hdisj_prog
    have hs7_perm : ∀ q, s7.mem.perm q = s.mem.perm q := fun q => by rw [hs7_mem_eq, perm_write64, perm_write64]
    have hs7_lf : ∀ q, s.mem.isLazyFree q = false → s7.mem.isLazyFree q = false := fun q h => by
      rw [hs7_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ h)
    have hs7_run : s7.status = .Running := by rw [hs7_def, hs7_run0, hs6_run]
    have hs7_sp : s7.sp = s.sp := by rw [hs7_def, hs7_sp0, hs6_sp]
    have hs7_x3 : s7.readReg64 (.gpr 3#5) = addr (store + dstOff) := by rw [hs7_def, hs7_regs0 (.gpr 3#5), hs6_x3]
    have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr store := by rw [hs7_def, hs7_regs0 (.gpr 0#5), hs6_x0]
    have hs7_xsrc : s7.readReg64 (.gpr srcReg) = addr (store + srcOff) := by rw [hs7_def, hs7_regs0 (.gpr srcReg), hs6_xsrc]
    have hs7_x1 : s7.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by rw [hs7_def, hs7_regs0 (.gpr 1#5), hs6_x1]
    have hs7_x2 : s7.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hs7_def, hs7_regs0 (.gpr 2#5), hs6_x2]
    have hs7_x30 : s7.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by rw [hs7_def, hs7_regs0 (.gpr 30#5), hs6_x30]
    -- Step 7
    have hf7 : prog.fetchMem s7.mem s7.pc = some j7 := by
      rw [hs7_pc]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact uc_fetch_at calleeBase s7.mem hs7_load rfl (by decide) uc_dec7
      · exact uc_fetch_at calleeBase s7.mem hs7_load rfl (by decide) uc_dec18
    obtain ⟨s8, hs8_def⟩ : ∃ x, x = prog.evalInst j7 s7 := ⟨_, rfl⟩
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, _, _, _, hs8_regs0⟩ :=
      step_ldp_off prog s7 16#5 17#5 srcReg 16#64 (addr (store + srcOff + 16)) (by decide) (by decide) (by decide)
        (by rw [hs7_xsrc, hadd_src16])
        (canRead_of_perm_mono hs7_perm hs7_lf _ _ (by simpa using hread_src 16 (by omega)))
        (by rw [hadd_src24]; exact canRead_of_perm_mono hs7_perm hs7_lf _ _ (by simpa using hread_src 24 (by omega)))
    have hs8_pc : s8.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 8)) := by
      rw [hs8_def, hs8_pc0, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k0 + 7) + 4 = 4 * (k0 + 8) by omega]
    have hs8_mem : s8.mem = s7.mem := by rw [hs8_def, hs8_mem0]
    have hs8_run : s8.status = .Running := by rw [hs8_def, hs8_run0, hs7_run]
    have hs8_sp : s8.sp = s.sp := by rw [hs8_def, hs8_sp0, hs7_sp]
    have hs8_x3 : s8.readReg64 (.gpr 3#5) = addr (store + dstOff) := by rw [hs8_def, hs8_regs0 3#5 (by decide) (by decide), hs7_x3]
    have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr store := by rw [hs8_def, hs8_regs0 0#5 (by decide) (by decide), hs7_x0]
    have hs8_xsrc : s8.readReg64 (.gpr srcReg) = addr (store + srcOff) := by rw [hs8_def, hs8_regs0 srcReg hsrc_ne16 hsrc_ne17, hs7_xsrc]
    have hs8_x1 : s8.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by rw [hs8_def, hs8_regs0 1#5 (by decide) (by decide), hs7_x1]
    have hs8_x2 : s8.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hs8_def, hs8_regs0 2#5 (by decide) (by decide), hs7_x2]
    have hs8_x30 : s8.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by rw [hs8_def, hs8_regs0 30#5 (by decide) (by decide), hs7_x30]
    -- Step 8
    have hf8 : prog.fetchMem s8.mem s8.pc = some j8 := by
      rw [hs8_pc, hs8_mem]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact uc_fetch_at calleeBase s7.mem hs7_load rfl (by decide) uc_dec8
      · exact uc_fetch_at calleeBase s7.mem hs7_load rfl (by decide) uc_dec19
    obtain ⟨s9, hs9_def⟩ : ∃ x, x = prog.evalInst j8 s8 := ⟨_, rfl⟩
    obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, _, hs9_regs0⟩ :=
      step_stp_off prog s8 (.gpr 16#5) (.gpr 17#5) 3#5 16#64 (addr (store + dstOff + 16))
        (by rw [hs8_x3, hadd_dst16])
        (by rw [hs8_mem, canWrite_of_perm_eq hs7_perm]; simpa using hwrite_dst 16 (by omega))
        (by rw [hs8_mem, hadd_dst24, canWrite_of_perm_eq hs7_perm]; simpa using hwrite_dst 24 (by omega))
    have hs9_pc : s9.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 9)) := by
      rw [hs9_def, hs9_pc0, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k0 + 8) + 4 = 4 * (k0 + 9) by omega]
    have hs9_mem_eq : s9.mem = (s7.mem.write64 (addr (store + dstOff + 16)) (s8.readReg64 (.gpr 16#5))).write64
        (addr (store + dstOff + 24)) (s8.readReg64 (.gpr 17#5)) := by
      rw [hs9_def, hs9_mem0, hs8_mem, hadd_dst24]
    have hs9_load : prog.CodeLoaded s9.mem := by
      rw [hs9_mem_eq]
      have hl1 := codeLoaded_write64_outside (a := store + dstOff) (len := 40) (by omega) (off := 16) (by omega)
        hs7_load (s8.readReg64 (.gpr 16#5)) hdisj_prog
      exact codeLoaded_write64_outside (a := store + dstOff) (len := 40) (by omega) (off := 24) (by omega)
        hl1 (s8.readReg64 (.gpr 17#5)) hdisj_prog
    have hs9_perm : ∀ q, s9.mem.perm q = s.mem.perm q := fun q => by rw [hs9_mem_eq, perm_write64, perm_write64, hs7_perm]
    have hs9_lf : ∀ q, s.mem.isLazyFree q = false → s9.mem.isLazyFree q = false := fun q h => by
      rw [hs9_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs7_lf q h))
    have hs9_run : s9.status = .Running := by rw [hs9_def, hs9_run0, hs8_run]
    have hs9_sp : s9.sp = s.sp := by rw [hs9_def, hs9_sp0, hs8_sp]
    have hs9_x3 : s9.readReg64 (.gpr 3#5) = addr (store + dstOff) := by rw [hs9_def, hs9_regs0 (.gpr 3#5), hs8_x3]
    have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr store := by rw [hs9_def, hs9_regs0 (.gpr 0#5), hs8_x0]
    have hs9_x1 : s9.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by rw [hs9_def, hs9_regs0 (.gpr 1#5), hs8_x1]
    have hs9_x2 : s9.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hs9_def, hs9_regs0 (.gpr 2#5), hs8_x2]
    have hs9_x30 : s9.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by rw [hs9_def, hs9_regs0 (.gpr 30#5), hs8_x30]
    have hs9_xsrc : s9.readReg64 (.gpr srcReg) = addr (store + srcOff) := by rw [hs9_def, hs9_regs0 (.gpr srcReg), hs8_xsrc]
    -- Step 9
    have hf9 : prog.fetchMem s9.mem s9.pc = some j9 := by
      rw [hs9_pc]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact uc_fetch_at calleeBase s9.mem hs9_load rfl (by decide) uc_dec9
      · exact uc_fetch_at calleeBase s9.mem hs9_load rfl (by decide) uc_dec20
    obtain ⟨s10, hs10_def⟩ : ∃ x, x = prog.evalInst j9 s9 := ⟨_, rfl⟩
    obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, _, _, hs10_regs0⟩ :=
      step_ldr_off prog s9 16#5 srcReg 32#64 (addr (store + srcOff + 32)) (by decide)
        (by rw [hs9_xsrc, hadd_src32])
        (canRead_of_perm_mono hs9_perm hs9_lf _ _ (by simpa using hread_src 32 (by omega)))
    have hs10_pc : s10.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 10)) := by
      rw [hs10_def, hs10_pc0, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k0 + 9) + 4 = 4 * (k0 + 10) by omega]
    have hs10_mem : s10.mem = s9.mem := by rw [hs10_def, hs10_mem0]
    have hs10_run : s10.status = .Running := by rw [hs10_def, hs10_run0, hs9_run]
    have hs10_sp : s10.sp = s.sp := by rw [hs10_def, hs10_sp0, hs9_sp]
    have hs10_x3 : s10.readReg64 (.gpr 3#5) = addr (store + dstOff) := by rw [hs10_def, hs10_regs0 3#5 (by decide), hs9_x3]
    have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr store := by rw [hs10_def, hs10_regs0 0#5 (by decide), hs9_x0]
    have hs10_x1 : s10.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) := by rw [hs10_def, hs10_regs0 1#5 (by decide), hs9_x1]
    have hs10_x2 : s10.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) := by rw [hs10_def, hs10_regs0 2#5 (by decide), hs9_x2]
    have hs10_x30 : s10.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) := by rw [hs10_def, hs10_regs0 30#5 (by decide), hs9_x30]
    -- Step 10
    have hf10 : prog.fetchMem s10.mem s10.pc = some j10 := by
      rw [hs10_pc, hs10_mem]; rcases hk0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact uc_fetch_at calleeBase s9.mem hs9_load rfl (by decide) uc_dec10
      · exact uc_fetch_at calleeBase s9.mem hs9_load rfl (by decide) uc_dec21
    obtain ⟨s11, hs11_def⟩ : ∃ x, x = prog.evalInst j10 s10 := ⟨_, rfl⟩
    obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, _, hs11_regs0⟩ :=
      step_str_off prog s10 16#5 3#5 32#64 (addr (store + dstOff + 32))
        (by rw [hs10_x3, hadd_dst32])
        (by rw [hs10_mem, canWrite_of_perm_eq hs9_perm]; simpa using hwrite_dst 32 (by omega))
    have hs11_pc : s11.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 11)) := by
      rw [hs11_def, hs11_pc0, hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (k0 + 10) + 4 = 4 * (k0 + 11) by omega]
    have hs11_mem_eq : s11.mem = s9.mem.write64 (addr (store + dstOff + 32)) (s10.readReg64 (.gpr 16#5)) := by
      rw [hs11_def, hs11_mem0, hs10_mem]
    have hs11_load : prog.CodeLoaded s11.mem := by
      rw [hs11_mem_eq]
      exact codeLoaded_write64_outside (a := store + dstOff) (len := 40) (by omega) (off := 32) (by omega)
        hs9_load (s10.readReg64 (.gpr 16#5)) hdisj_prog
    have hs11_perm : ∀ q, s11.mem.perm q = s.mem.perm q := fun q => by rw [hs11_mem_eq, perm_write64, hs9_perm]
    have hs11_lf : ∀ q, s.mem.isLazyFree q = false → s11.mem.isLazyFree q = false := fun q h => by
      rw [hs11_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (hs9_lf q h)
    have hs11_unch : ∀ q, ¬Within (store + dstOff) 40 q → s11.mem.read8 q = s.mem.read8 q := fun q hnq => by
      rw [hs11_mem_eq, read8_write64_outside s9.mem (store + dstOff + 32) (by unfold Fits; omega) _ q (fun hw => hnq (by unfold Within at hw ⊢; omega)),
        hs9_mem_eq, read8_write64_outside _ (store + dstOff + 24) (by unfold Fits; omega) _ q (fun hw => hnq (by unfold Within at hw ⊢; omega)),
        read8_write64_outside _ (store + dstOff + 16) (by unfold Fits; omega) _ q (fun hw => hnq (by unfold Within at hw ⊢; omega)),
        hs7_mem_eq, read8_write64_outside _ (store + dstOff + 8) (by unfold Fits; omega) _ q (fun hw => hnq (by unfold Within at hw ⊢; omega)),
        read8_write64_outside _ (store + dstOff) (by unfold Fits; omega) _ q (fun hw => hnq (by unfold Within at hw ⊢; omega))]
    obtain ⟨f, evsTail, hwalkTail, hflatTail, hlenTail, htargTail, hlowTail⟩ :=
      hrest s11 (by rw [hs11_def, hs11_run0, hs10_run]) hs11_pc
        (by rw [hs11_def, hs11_sp0, hs10_sp])
        (by rw [hs11_def, hs11_regs0 (.gpr 0#5), hs10_x0])
        (by rw [hs11_def, hs11_regs0 (.gpr 1#5), hs10_x1])
        (by rw [hs11_def, hs11_regs0 (.gpr 2#5), hs10_x2])
        (by rw [hs11_def, hs11_regs0 (.gpr 30#5), hs10_x30])
        hs11_load hs11_unch hs11_perm hs11_lf
    have hev5 : ucMkEv j5 s5 = ⟨s5.pc, s.sp, [⟨false, addr (store + srcOff), 8⟩, ⟨false, addr (store + srcOff + 8), 8⟩], none⟩ := by
      simp [ucMkEv, lantern_update_checkpoints.mkEv, j5, dataAccesses, evalAddrMode, hs5_sp, hs5_xsrc, hadd_src0z, hadd_src8]
    have hev6 : ucMkEv j6 s6 = ⟨s6.pc, s.sp, [⟨true, addr (store + dstOff), 8⟩, ⟨true, addr (store + dstOff + 8), 8⟩], none⟩ := by
      simp [ucMkEv, lantern_update_checkpoints.mkEv, j6, dataAccesses, evalAddrMode, hs6_sp, hs6_x3, hadd_dst0z, hadd_dst8]
    have hev7 : ucMkEv j7 s7 = ⟨s7.pc, s.sp, [⟨false, addr (store + srcOff + 16), 8⟩, ⟨false, addr (store + srcOff + 24), 8⟩], none⟩ := by
      simp [ucMkEv, lantern_update_checkpoints.mkEv, j7, dataAccesses, evalAddrMode, hs7_sp, hs7_xsrc, hadd_src16, hadd_src24]
    have hev8 : ucMkEv j8 s8 = ⟨s8.pc, s.sp, [⟨true, addr (store + dstOff + 16), 8⟩, ⟨true, addr (store + dstOff + 24), 8⟩], none⟩ := by
      simp [ucMkEv, lantern_update_checkpoints.mkEv, j8, dataAccesses, evalAddrMode, hs8_sp, hs8_x3, hadd_dst16, hadd_dst24]
    have hev9 : ucMkEv j9 s9 = ⟨s9.pc, s.sp, [⟨false, addr (store + srcOff + 32), 8⟩], none⟩ := by
      simp [ucMkEv, lantern_update_checkpoints.mkEv, j9, dataAccesses, evalAddrMode, hs9_sp, hs9_xsrc, hadd_src32]
    have hev10 : ucMkEv j10 s10 = ⟨s10.pc, s.sp, [⟨true, addr (store + dstOff + 32), 8⟩], none⟩ := by
      simp [ucMkEv, lantern_update_checkpoints.mkEv, j10, dataAccesses, evalAddrMode, hs10_sp, hs10_x3, hadd_dst32]
    let evsPref := [ucMkEv j0 s, ucMkEv j1 s1, ucMkEv j2 s2, ucMkEv j3 s3, ucMkEv j4 s4,
      ucMkEv j5 s5, ucMkEv j6 s6, ucMkEv j7 s7, ucMkEv j8 s8, ucMkEv j9 s9, ucMkEv j10 s10]
    refine ⟨f, evsPref ++ evsTail, ?_, ?_, ?_, ?_, ?_⟩
    · refine dwalk_flat_step_eq hrun hf0 rfl rfl hs1_def ?_
      refine dwalk_flat_step_eq hs1_run hf1 rfl rfl hs2_def ?_
      refine dwalk_flat_step_eq hs2_run hf2 rfl rfl hs3_def ?_
      refine dwalk_flat_step_eq hs3_run hf3 rfl rfl hs4_def ?_
      refine dwalk_flat_step_eq hs4_run hf4 rfl rfl hs5_def ?_
      refine dwalk_flat_step_eq hs5_run hf5 rfl rfl hs6_def ?_
      refine dwalk_flat_step_eq hs6_run hf6 rfl rfl hs7_def ?_
      refine dwalk_flat_step_eq hs7_run hf7 rfl rfl hs8_def ?_
      refine dwalk_flat_step_eq hs8_run hf8 rfl rfl hs9_def ?_
      refine dwalk_flat_step_eq hs9_run hf9 rfl rfl hs10_def ?_
      refine dwalk_flat_step_eq hs10_run hf10 rfl rfl hs11_def hwalkTail
    · simp [evsPref, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hlt, hflatTail]
    · simp [evsPref, hlt, hlenTail]; omega
    · intro ev hev; rcases List.mem_append.mp hev with h1 | h1
      · simp only [evsPref, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10]
      · exact htargTail ev h1
    · intro ev hev; rcases List.mem_append.mp hev with h1 | h1
      · simp only [evsPref, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10]
      · exact hlowTail ev h1
  · have hls_true : ConditionHolds .LS s4.pstate = true := by rw [hs4_ls]; exact decide_eq_true (by omega)
    have hs5_pc : s5.pc = calleeBase + BitVec.ofNat 64 (4 * (k0 + 11)) := by
      rw [hs5_def, hs5_pc0, hls_true]; simp only [↓reduceIte, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [show 4 * (k0 + 4) + 28 = 4 * (k0 + 11) by omega]
    obtain ⟨f, evsTail, hwalkTail, hflatTail, hlenTail, htargTail, hlowTail⟩ :=
      hrest s5 hs5_run hs5_pc hs5_sp hs5_x0 hs5_x1 hs5_x2 hs5_x30
        (by rw [hs5_mem]; exact hload) (fun q _ => by rw [hs5_mem]) (fun q => by rw [hs5_mem]) (fun q h => by rw [hs5_mem]; exact h)
    let evsPref := [ucMkEv j0 s, ucMkEv j1 s1, ucMkEv j2 s2, ucMkEv j3 s3, ucMkEv j4 s4]
    refine ⟨f, evsPref ++ evsTail, ?_, ?_, ?_, ?_, ?_⟩
    · refine dwalk_flat_step_eq hrun hf0 rfl rfl hs1_def ?_
      refine dwalk_flat_step_eq hs1_run hf1 rfl rfl hs2_def ?_
      refine dwalk_flat_step_eq hs2_run hf2 rfl rfl hs3_def ?_
      refine dwalk_flat_step_eq hs3_run hf3 rfl rfl hs4_def ?_
      refine dwalk_flat_step_eq hs4_run hf4 rfl rfl hs5_def hwalkTail
    · simp [evsPref, hev0, hev1, hev2, hev3, hev4, hlt, hflatTail]
    · simp [evsPref, hlt, hlenTail]; omega
    · intro ev hev; rcases List.mem_append.mp hev with h1 | h1
      · simp only [evsPref, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> simp [hev0, hev1, hev2, hev3, hev4]
      · exact htargTail ev h1
    · intro ev hev; rcases List.mem_append.mp hev with h1 | h1
      · simp only [evsPref, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> simp [hev0, hev1, hev2, hev3, hev4]
      · exact hlowTail ev h1

private theorem uc_trace_shape (calleeBase : BitVec 64) (s : Arm64.State)
    (store : Nat) (hfit : Fits store STORE_FIXED)
    (hrun : s.status = .Running)
    (hpc : s.pc = calleeBase)
    (hload : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded s.mem)
    (hx0 : s.readReg64 (.gpr 0#5) = addr store)
    (hx1 : s.readReg64 (.gpr 1#5) = addr (store + 104))
    (hx2 : s.readReg64 (.gpr 2#5) = addr (store + 144))
    (hread_store : ∀ p, Within store STORE_FIXED p → s.mem.canRead p 1 = true)
    (hwrite_cp : ∀ p, Within (store + 24) 80 p → s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true)
    (hdisj : ∀ q, Within (store + 24) 80 q → ¬Within calleeBase.toNat 92 q) :
    let e24 := (s.mem.read64 (addr (store + 24))).toNat
    let e104 := (s.mem.read64 (addr (store + 104))).toNat
    let e64 := (s.mem.read64 (addr (store + 64))).toNat
    let e144 := (s.mem.read64 (addr (store + 144))).toNat
    ∃ f evs,
      DWalk (Arm64.Program.ofWords calleeBase ucWords.toList) ucMkEv 0 s f evs ∧
      evs.flatMap Event.accesses =
        ([⟨false, addr (store + 104), 8⟩, ⟨false, addr (store + 24), 8⟩] ++
          (if e24 < e104 then
            [⟨false, addr (store + 104), 8⟩, ⟨false, addr (store + 112), 8⟩,
             ⟨true, addr (store + 24), 8⟩, ⟨true, addr (store + 32), 8⟩,
             ⟨false, addr (store + 120), 8⟩, ⟨false, addr (store + 128), 8⟩,
             ⟨true, addr (store + 40), 8⟩, ⟨true, addr (store + 48), 8⟩,
             ⟨false, addr (store + 136), 8⟩, ⟨true, addr (store + 56), 8⟩]
           else [])) ++
        ([⟨false, addr (store + 144), 8⟩, ⟨false, addr (store + 64), 8⟩] ++
          (if e64 < e144 then
            [⟨false, addr (store + 144), 8⟩, ⟨false, addr (store + 152), 8⟩,
             ⟨true, addr (store + 64), 8⟩, ⟨true, addr (store + 72), 8⟩,
             ⟨false, addr (store + 160), 8⟩, ⟨false, addr (store + 168), 8⟩,
             ⟨true, addr (store + 80), 8⟩, ⟨true, addr (store + 88), 8⟩,
             ⟨false, addr (store + 176), 8⟩, ⟨true, addr (store + 96), 8⟩]
           else [])) ∧
      evs.length = (if e24 < e104 then 11 else 5) + (if e64 < e144 then 11 else 5) + 1 ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.low = s.sp) := by
  intro e24 e104 e64 e144
  let prog := Arm64.Program.ofWords calleeBase ucWords.toList
  have hsf : STORE_FIXED = 2224 := by decide
  have hk_size : ucWords.size = 23 := by decide
  have hdec22 : Arm64.decode ucWords[22] = some i22 := uc_dec22
  have hpc0 : s.pc = calleeBase + BitVec.ofNat 64 (4 * 0) := by simpa using hpc
  have hread104 : ∀ j, j + 8 ≤ 40 → s.mem.canRead (addr (store + 104 + j)) 8 = true := fun j hj =>
    canRead40_of_within hfit hread_store (by rw [hsf]; omega) hj
  have hread24 : ∀ j, j + 8 ≤ 40 → s.mem.canRead (addr (store + 24 + j)) 8 = true := fun j hj =>
    canRead40_of_within hfit hread_store (by rw [hsf]; omega) hj
  have hwrite24 : ∀ j, j + 8 ≤ 40 → s.mem.canWrite (addr (store + 24 + j)) 8 = true := fun j hj =>
    canWrite40_of_within hfit hwrite_cp (by omega) (by omega) hj
  have hdisj24 : ∀ q, Within (store + 24) 40 q → ¬Within calleeBase.toNat 92 q := fun q hq =>
    hdisj q (by unfold Within at hq ⊢; omega)
  have hdisj64 : ∀ q, Within (store + 64) 40 q → ¬Within calleeBase.toNat 92 q := fun q hq =>
    hdisj q (by unfold Within at hq ⊢; omega)
  let b2Flat : List DataAccess := [⟨false, addr (store + 144), 8⟩, ⟨false, addr (store + 64), 8⟩] ++
    (if e64 < e144 then
      [⟨false, addr (store + 144), 8⟩, ⟨false, addr (store + 152), 8⟩,
       ⟨true, addr (store + 64), 8⟩, ⟨true, addr (store + 72), 8⟩,
       ⟨false, addr (store + 160), 8⟩, ⟨false, addr (store + 168), 8⟩,
       ⟨true, addr (store + 80), 8⟩, ⟨true, addr (store + 88), 8⟩,
       ⟨false, addr (store + 176), 8⟩, ⟨true, addr (store + 96), 8⟩]
     else [])
  let b2Len := (if e64 < e144 then 11 else 5) + 1
  obtain ⟨f, evs, hw, hflat, hlen, htarg, hlow⟩ :=
    uc_block calleeBase s store 104 24 0 1#5 0x18#12 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      hfit (by rw [hsf]; omega) hrun hpc0 hload hx0 hx1 hread104 hread24 hwrite24 hdisj24
      b2Flat b2Len (by
        intro sMid hMid_run hMid_pc hMid_sp hMid_x0 hMid_x1 hMid_x2 hMid_x30 hMid_load
          hMid_unch hMid_perm hMid_lf
        have hMid_read144 : ∀ j, j + 8 ≤ 40 → sMid.mem.canRead (addr (store + 144 + j)) 8 = true := fun j hj =>
          canRead_of_perm_mono hMid_perm hMid_lf _ _
            (canRead40_of_within hfit hread_store (by rw [hsf]; omega) hj)
        have hMid_read64 : ∀ j, j + 8 ≤ 40 → sMid.mem.canRead (addr (store + 64 + j)) 8 = true := fun j hj =>
          canRead_of_perm_mono hMid_perm hMid_lf _ _
            (canRead40_of_within hfit hread_store (by rw [hsf]; omega) hj)
        have hMid_write64 : ∀ j, j + 8 ≤ 40 → sMid.mem.canWrite (addr (store + 64 + j)) 8 = true := fun j hj => by
          rw [canWrite_of_perm_eq hMid_perm]
          exact canWrite40_of_within hfit hwrite_cp (by omega) (by omega) hj
        have hMid_64 : (sMid.mem.read64 (addr (store + 64))).toNat = e64 := by
          apply congrArg BitVec.toNat
          unfold Arm64.Memory.read64; dsimp only
          have hb : ∀ j < 8, sMid.mem.read8 (addr (store + 64) + BitVec.ofNat 64 j) =
              s.mem.read8 (addr (store + 64) + BitVec.ofNat 64 j) := fun j hj => by
            apply hMid_unch
            rw [addr_add_nat (store + 64) j (by unfold Fits at hfit; rw [hsf] at hfit; omega)]
            unfold Within
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; rw [hsf] at hfit; omega)]
            omega
          have h0 := hb 0 (by omega)
          change sMid.mem.read8 (addr (store + 64) + 0#64) = s.mem.read8 (addr (store + 64) + 0#64) at h0
          rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
            hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
        have hMid_144 : (sMid.mem.read64 (addr (store + 144))).toNat = e144 := by
          apply congrArg BitVec.toNat
          unfold Arm64.Memory.read64; dsimp only
          have hb : ∀ j < 8, sMid.mem.read8 (addr (store + 144) + BitVec.ofNat 64 j) =
              s.mem.read8 (addr (store + 144) + BitVec.ofNat 64 j) := fun j hj => by
            apply hMid_unch
            rw [addr_add_nat (store + 144) j (by unfold Fits at hfit; rw [hsf] at hfit; omega)]
            unfold Within
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; rw [hsf] at hfit; omega)]
            omega
          have h0 := hb 0 (by omega)
          change sMid.mem.read8 (addr (store + 144) + 0#64) = s.mem.read8 (addr (store + 144) + 0#64) at h0
          rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
            hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
        obtain ⟨f', evs2, hw2, hflat2, hlen2, htarg2, hlow2⟩ :=
          uc_block calleeBase sMid store 144 64 11 2#5 0x40#12 (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
            hfit (by rw [hsf]; omega) hMid_run hMid_pc hMid_load hMid_x0 (by rw [hMid_x2]; exact hx2)
            hMid_read144 hMid_read64 hMid_write64 hdisj64 [] 1 (by
              intro s22 h22_run h22_pc h22_sp _ _ _ _ h22_load _ _ _
              have hf22 : prog.fetchMem s22.mem s22.pc = some i22 := by
                rw [← hdec22, h22_pc]
                exact fetch_word_at calleeBase ucWords s22.mem h22_load ⟨22, by rw [hk_size]; omega⟩
              obtain ⟨_, _, hret_run, _, _⟩ := step_ret prog s22
              have hev22 : ucMkEv i22 s22 = ⟨s22.pc, s22.sp, [], none⟩ := by
                simp [ucMkEv, lantern_update_checkpoints.mkEv, dataAccesses]
              refine ⟨prog.evalInst i22 s22, [ucMkEv i22 s22],
                DWalk.last h22_run hf22 rfl (by rw [hret_run]; exact h22_run), ?_, rfl, ?_, ?_⟩
              · simp [hev22]
              · intro ev hev; simp only [List.mem_singleton] at hev; rw [hev, hev22]
              · intro ev hev; simp only [List.mem_singleton] at hev; rw [hev, hev22]; exact h22_sp)
        rw [hMid_64, hMid_144] at hflat2 hlen2
        refine ⟨f', evs2, hw2, by simpa [b2Flat] using hflat2, hlen2, htarg2, ?_⟩
        intro ev hev; rw [hlow2 ev hev, hMid_sp])
  refine ⟨f, evs, hw, ?_, ?_, htarg, hlow⟩
  · simpa [b2Flat, List.append_assoc] using hflat
  · simpa [b2Len, Nat.add_assoc] using hlen

/-! ### Main Simulation (`eval_fn_mod0` and `eval_fn`) -/

private theorem eval_fn_mod0 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hprog : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset (callImm (e.base + 84#64) calleeBase)).toList)
    (_htext : e.textBytes = 92) (hmk : e.mkEvent = mkEv) (_heo : e.entryOffset = 0)
    (hreach : CallReach (e.base + 84#64) calleeBase)
    (hcAlign : calleeBase.toNat % 4 = 0) (hcFit : calleeBase.toNat + 92 ≤ 2 ^ 64)
    (hcLoad : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded e.state.mem)
    (_hcApart : ∀ q, Within calleeBase.toNat 92 q → ¬image e q)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hstore8 : a.store % 8 = 0) (hstoreFit : Fits a.store STORE_FIXED)
    (htimeLt : a.timeMs < 2 ^ 64) (hprev_le : genesisTimeMs m a ≤ storeTimeMs m a)
    (hcurrLe : genesisTimeMs m a ≤ a.timeMs) (hdurNz : slotDurationMs m a ≠ 0)
    (hnew_slot : prevSlot m a < currSlot m a) (hmod0 : currSlot m a % slotsPerEpoch a.preset = 0)
    (s19 : Arm64.State)
    (evs19 : List Event)
    (hs19_run : s19.status = .Running)
    (hs19_pc : s19.pc = e.base + BitVec.ofNat 64 (4 * 19))
    (hs19_sp : s19.sp = e.state.sp)
    (hs19_x0 : s19.readReg64 (.gpr 0#5) = addr a.store)
    (hs19_x30 : s19.readReg64 (.gpr 30#5) = ret e)
    (hs19_saved : ∀ k, 19 ≤ k → k ≤ 29 → s19.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hs19_x18 : s19.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hs19_load : e.prog.CodeLoaded s19.mem)
    (hs19_cload : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded s19.mem)
    (hs19_perm : ∀ q, s19.mem.perm q = e.state.mem.perm q)
    (hs19_lf : ∀ q, e.state.mem.isLazyFree q = false → s19.mem.isLazyFree q = false)
    (hs19_unch : ∀ q, ¬Within (a.store + 8) 8 q → ¬Within (a.store + 184) 32 q → s19.mem.read8 q = m q)
    (hs19_time : HoldsU64 (fun p => s19.mem.read8 p) (a.store + 8) (UInt64.ofNat a.timeMs).toNat)
    (hs19_pbr : HoldsRoot (fun p => s19.mem.read8 p) (a.store + 184) (Vector.replicate 32 0))
    (hevs19_flat : evs19.flatMap Event.accesses =
      [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
       ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩,
       ⟨true, addr (a.store + 184), 8⟩, ⟨true, addr (a.store + 192), 8⟩,
       ⟨true, addr (a.store + 200), 8⟩, ⟨true, addr (a.store + 208), 8⟩])
    (hevs19_len : evs19.length = 19)
    (hevs19_targ : ∀ ev ∈ evs19, ev.target = none)
    (hevs19_low : ∀ ev ∈ evs19, ev.low = e.state.sp)
    (hwrap19 : ∀ f evsTail, DWalk e.prog e.mkEvent 0 s19 f evsTail →
      DWalk e.prog e.mkEvent 0 e.state f (evs19 ++ evsTail)) :
    let accPre : List DataAccess :=
      [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
       ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
       ⟨false, addr (a.store + 416), 8⟩,
       ⟨true, addr (a.store + 184), 8⟩, ⟨true, addr (a.store + 192), 8⟩,
       ⟨true, addr (a.store + 200), 8⟩, ⟨true, addr (a.store + 208), 8⟩]
    let accUC : List DataAccess :=
      ([⟨false, addr (a.store + 104), 8⟩, ⟨false, addr (a.store + 24), 8⟩] ++
        (if u64At m (a.store + 24) < u64At m (a.store + 104) then
          [⟨false, addr (a.store + 104), 8⟩, ⟨false, addr (a.store + 112), 8⟩,
           ⟨true, addr (a.store + 24), 8⟩, ⟨true, addr (a.store + 32), 8⟩,
           ⟨false, addr (a.store + 120), 8⟩, ⟨false, addr (a.store + 128), 8⟩,
           ⟨true, addr (a.store + 40), 8⟩, ⟨true, addr (a.store + 48), 8⟩,
           ⟨false, addr (a.store + 136), 8⟩, ⟨true, addr (a.store + 56), 8⟩]
         else [])) ++
      ([⟨false, addr (a.store + 144), 8⟩, ⟨false, addr (a.store + 64), 8⟩] ++
        (if u64At m (a.store + 64) < u64At m (a.store + 144) then
          [⟨false, addr (a.store + 144), 8⟩, ⟨false, addr (a.store + 152), 8⟩,
           ⟨true, addr (a.store + 64), 8⟩, ⟨true, addr (a.store + 72), 8⟩,
           ⟨false, addr (a.store + 160), 8⟩, ⟨false, addr (a.store + 168), 8⟩,
           ⟨true, addr (a.store + 80), 8⟩, ⟨true, addr (a.store + 88), 8⟩,
           ⟨false, addr (a.store + 176), 8⟩, ⟨true, addr (a.store + 96), 8⟩]
         else []))
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      evs.flatMap Event.accesses = accPre ++ accUC ∧
      evs.length = 22 + ((if u64At m (a.store + 24) < u64At m (a.store + 104) then 11 else 5) +
        (if u64At m (a.store + 64) < u64At m (a.store + 144) then 11 else 5) + 1) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) := by
  intro accPre accUC
  have hsf : STORE_FIXED = 2224 := by decide
  have hadd104 : addr a.store + (0x68#12 : BitVec 12).zeroExtend 64 = addr (a.store + 104) := by
    simpa using addr_add_nat a.store 104 (by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega)
  have hadd144 : addr a.store + (0x90#12 : BitVec 12).zeroExtend 64 = addr (a.store + 144) := by
    simpa using addr_add_nat a.store 144 (by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega)
  -- Step 19: add x1, x0, #0x68
  have hf19 : e.prog.fetchMem s19.mem s19.pc = some i19 := by
    rw [hprog, hs19_pc]; exact fetch_caller e.base a.preset _ s19.mem (by rw [← hprog]; exact hs19_load) 19 (by omega) (by omega) i19 (dec19 a.preset)
  obtain ⟨s20, hs20_def⟩ : ∃ x, x = e.prog.evalInst i19 s19 := ⟨_, rfl⟩
  obtain ⟨hs20_pc0, hs20_mem0, hs20_run0, hs20_sp0, _, hs20_x1_0, hs20_regs0⟩ := step_add_imm e.prog s19 1#5 0#5 0x68#12 (by decide)
  have hs20_pc : s20.pc = e.base + BitVec.ofNat 64 (4 * 20) := by
    rw [hs20_def]; dsimp only [i19]; rw [hs20_pc0, hs19_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs20_mem : s20.mem = s19.mem := by rw [hs20_def]; dsimp only [i19]; rw [hs20_mem0]
  have hs20_run : s20.status = .Running := by rw [hs20_def]; dsimp only [i19]; rw [hs20_run0, hs19_run]
  have hs20_sp : s20.sp = e.state.sp := by rw [hs20_def]; dsimp only [i19]; rw [hs20_sp0, hs19_sp]
  have hs20_x0 : s20.readReg64 (.gpr 0#5) = addr a.store := by rw [hs20_def]; dsimp only [i19]; rw [hs20_regs0 0#5 (by decide), hs19_x0]
  have hs20_x1 : s20.readReg64 (.gpr 1#5) = addr (a.store + 104) := by rw [hs20_def]; dsimp only [i19]; rw [hs20_x1_0, hs19_x0, hadd104]
  have hs20_x30 : s20.readReg64 (.gpr 30#5) = ret e := by rw [hs20_def]; dsimp only [i19]; rw [hs20_regs0 30#5 (by decide), hs19_x30]
  -- Step 20: add x2, x0, #0x90
  have hf20 : e.prog.fetchMem s20.mem s20.pc = some i20 := by
    rw [hprog, hs20_pc, hs20_mem]; exact fetch_caller e.base a.preset _ s19.mem (by rw [← hprog]; exact hs19_load) 20 (by omega) (by omega) i20 (dec20 a.preset)
  obtain ⟨s21, hs21_def⟩ : ∃ x, x = e.prog.evalInst i20 s20 := ⟨_, rfl⟩
  obtain ⟨hs21_pc0, hs21_mem0, hs21_run0, hs21_sp0, _, hs21_x2_0, hs21_regs0⟩ := step_add_imm e.prog s20 2#5 0#5 0x90#12 (by decide)
  have hs21_pc : s21.pc = e.base + BitVec.ofNat 64 (4 * 21) := by
    rw [hs21_def]; dsimp only [i20]; rw [hs21_pc0, hs20_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs21_mem : s21.mem = s19.mem := by rw [hs21_def]; dsimp only [i20]; rw [hs21_mem0, hs20_mem]
  have hs21_run : s21.status = .Running := by rw [hs21_def]; dsimp only [i20]; rw [hs21_run0, hs20_run]
  have hs21_sp : s21.sp = e.state.sp := by rw [hs21_def]; dsimp only [i20]; rw [hs21_sp0, hs20_sp]
  have hs21_x0 : s21.readReg64 (.gpr 0#5) = addr a.store := by rw [hs21_def]; dsimp only [i20]; rw [hs21_regs0 0#5 (by decide), hs20_x0]
  have hs21_x1 : s21.readReg64 (.gpr 1#5) = addr (a.store + 104) := by rw [hs21_def]; dsimp only [i20]; rw [hs21_regs0 1#5 (by decide), hs20_x1]
  have hs21_x2 : s21.readReg64 (.gpr 2#5) = addr (a.store + 144) := by rw [hs21_def]; dsimp only [i20]; rw [hs21_x2_0, hs20_x0, hadd144]
  have hs21_x30 : s21.readReg64 (.gpr 30#5) = ret e := by rw [hs21_def]; dsimp only [i20]; rw [hs21_regs0 30#5 (by decide), hs20_x30]
  -- Step 21: b calleeBase
  have hf21 : e.prog.fetchMem s21.mem s21.pc = some (i21 (((callImm (e.base + 84#64) calleeBase).signExtend 64) <<< 2)) := by
    rw [hprog, hs21_pc, hs21_mem]; exact fetch_caller_21 e.base a.preset _ s19.mem (by rw [← hprog]; exact hs19_load)
  obtain ⟨s22, hs22_def⟩ : ∃ x, x = e.prog.evalInst (i21 (((callImm (e.base + 84#64) calleeBase).signExtend 64) <<< 2)) s21 := ⟨_, rfl⟩
  obtain ⟨hs22_pc0, hs22_mem0, hs22_run0, hs22_sp0, _, hs22_regs0⟩ :=
    step_b e.prog s21 (((callImm (e.base + 84#64) calleeBase).signExtend 64) <<< 2)
  have hs22_pc : s22.pc = calleeBase := by
    rw [hs22_def]; dsimp only [i21]; rw [hs22_pc0, hs21_pc]; change e.base + 84#64 + (((callImm (e.base + 84#64) calleeBase).signExtend 64) <<< 2) = calleeBase
    unfold CallReach at hreach; rw [hreach, BitVec.add_comm, BitVec.sub_add_cancel]
  have hs22_mem : s22.mem = s19.mem := by rw [hs22_def]; dsimp only [i21]; rw [hs22_mem0, hs21_mem]
  have hs22_run : s22.status = .Running := by rw [hs22_def]; dsimp only [i21]; rw [hs22_run0, hs21_run]
  have hs22_sp : s22.sp = e.state.sp := by rw [hs22_def]; dsimp only [i21]; rw [hs22_sp0, hs21_sp]
  have hs22_x0 : s22.readReg64 (.gpr 0#5) = addr a.store := by rw [hs22_def]; dsimp only [i21]; rw [hs22_regs0 (.gpr 0#5), hs21_x0]
  have hs22_x1 : s22.readReg64 (.gpr 1#5) = addr (a.store + 104) := by rw [hs22_def]; dsimp only [i21]; rw [hs22_regs0 (.gpr 1#5), hs21_x1]
  have hs22_x2 : s22.readReg64 (.gpr 2#5) = addr (a.store + 144) := by rw [hs22_def]; dsimp only [i21]; rw [hs22_regs0 (.gpr 2#5), hs21_x2]
  have hs22_x30 : s22.readReg64 (.gpr 30#5) = ret e := by rw [hs22_def]; dsimp only [i21]; rw [hs22_regs0 (.gpr 30#5), hs21_x30]
  have hs22_saved : ∀ k, 19 ≤ k → k ≤ 29 → s22.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hk_cases : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
    have h21 : s21.readReg64 (argReg k) = s20.readReg64 (argReg k) := by
      dsimp only [argReg]; rw [hs21_def]; exact hs21_regs0 _ (by
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have h20 : s20.readReg64 (argReg k) = s19.readReg64 (argReg k) := by
      dsimp only [argReg]; rw [hs20_def]; exact hs20_regs0 _ (by
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    rw [hs22_def]; dsimp only [i21]; rw [hs22_regs0 _, h21, h20, hs19_saved k hk1 hk2]
  have hs22_x18 : s22.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    have h19 := hs19_x18
    dsimp only [argReg] at h19 ⊢
    rw [hs22_def, hs22_regs0 _, hs21_def, hs21_regs0 _ (by decide),
      hs20_def, hs20_regs0 _ (by decide), h19]
  -- Invoke `Lantern.ARM64.lantern_update_checkpoints.equal`
  let cArgs : UpdateCheckpoints.Args := ⟨a.store, a.store + 104, a.store + 144⟩
  let mC : Lantern.Reference.Memory := fun p => s22.mem.read8 p
  let eC : Env :=
    { state := s22
      prog := Arm64.Program.ofWords calleeBase ucWords.toList
      base := calleeBase
      textBytes := 92
      calleeName := e.calleeName
      mkEvent := ucMkEv
      stackBytes := 0
      entryOffset := 0 }
  have hcEnt : UpdateCheckpoints.spec.entry mC cArgs := by
    dsimp only [UpdateCheckpoints.spec, UpdateCheckpoints.entry, cArgs]
    unfold Fits Apart UpdateCheckpoints.STORE_FIXED UpdateCheckpoints.STORE_CONFIG_OFFSET UpdateCheckpoints.CONFIG_SIZE
      UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.CHECKPOINT_BYTES
    unfold Fits at hstoreFit; rw [hsf] at hstoreFit
    refine ⟨hstore8, by omega, by omega, by omega, by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩
  have hCImg : Lantern.ARM64.lantern_update_checkpoints.HasImage eC := ⟨rfl, rfl, rfl, rfl⟩
  have hCAdm : Lantern.ARM64.lantern_update_checkpoints.machine.admissible eC mC cArgs := by
    refine ⟨hCImg, ?_⟩
    refine
      { loaded := by rw [hs22_mem]; exact hs19_cload
        placed := by dsimp only [eC]; exact hcFit
        running := hs22_run
        pc := by simpa [eC] using hs22_pc
        memory := fun _ => rfl
        argCount := by simp [UpdateCheckpoints.argsList]
        argRegs := fun i hi => by
          match i with
          | 0 => simpa [UpdateCheckpoints.argsList, cArgs, argReg] using hs22_x0
          | 1 => simpa [UpdateCheckpoints.argsList, cArgs, argReg] using hs22_x1
          | 2 => simpa [UpdateCheckpoints.argsList, cArgs, argReg] using hs22_x2
          | n + 3 => simp [UpdateCheckpoints.argsList] at hi; omega
        argFit := fun x hx => by
          simp [UpdateCheckpoints.argsList, cArgs] at hx
          unfold Fits at hstoreFit; rw [hsf] at hstoreFit; rcases hx with rfl | rfl | rfl <;> omega
        spAligned := by dsimp only [eC]; rw [hs22_sp]; exact hadm.spAligned
        stackBytes := rfl
        stackRoom := by simp [UpdateCheckpoints.spec, UpdateCheckpoints.stackBytes]
        stackApart := fun p hp => by simp [stack, eC, hs22_sp] at hp; omega
        dataApart := fun p hw hc => by
          have hw' : spec.writable m a p := Or.inr (Or.inl (by
            rcases hw with hw | hw <;>
              (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
                UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES,
                STORE_JUSTIFIED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES] at hw ⊢; omega)))
          have hc' : Within calleeBase.toNat 92 p := by simpa [image, eC] using hc
          have hcl' : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded e.state.mem := hcLoad
          rw [Arm64.Program.CodeLoaded] at hcl'
          have hlen : (Arm64.Program.ofWords calleeBase ucWords.toList).code.length = 92 := by
            rw [ofWords_code_length, Array.length_toList]; decide
          have hidx : p.toNat - calleeBase.toNat < (Arm64.Program.ofWords calleeBase ucWords.toList).code.length := by
            unfold Within at hc'; rw [hlen]; omega
          have hpt := hcl'.2.2 (p.toNat - calleeBase.toNat) hidx
          have heq_addr : (Arm64.Program.ofWords calleeBase ucWords.toList).base +
              BitVec.ofNat 64 (p.toNat - calleeBase.toNat) = p := by
            apply BitVec.eq_of_toNat_eq
            change (calleeBase + BitVec.ofNat 64 (p.toNat - calleeBase.toNat)).toNat = p.toNat
            unfold Within at hc'
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          rw [heq_addr] at hpt
          have hwr := (hadm.writePerm p hw').2
          simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, hpt.2.1] at hwr
          cases hwr
        stackPerm := fun p hp => by simp [stack, eC, hs22_sp] at hp; omega
        readPerm := fun p hr => by
          have hr' : spec.readable m a p := by
            change Within a.store STORE_FIXED p
            rcases hr with hr | hr | hr | hr <;>
              (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
                UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES] at hr ⊢;
               rw [hsf]; omega)
          exact canRead_of_perm_mono (by rw [hs22_mem]; exact hs19_perm) (by rw [hs22_mem]; exact hs19_lf) p 1 (hadm.readPerm p hr')
        writePerm := fun p hw => by
          have hw' : spec.writable m a p := Or.inr (Or.inl (by
            rcases hw with hw | hw <;>
              (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
                UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES,
                STORE_JUSTIFIED_CHECKPOINT_OFFSET, CHECKPOINT_BYTES] at hw ⊢; omega)))
          have hwp := hadm.writePerm p hw'
          refine ⟨canRead_of_perm_mono (by rw [hs22_mem]; exact hs19_perm) (by rw [hs22_mem]; exact hs19_lf) p 1 hwp.1, ?_⟩
          rw [canWrite_of_perm_eq (by rw [hs22_mem]; exact hs19_perm)]; exact hwp.2 }
  obtain ⟨⟨fc, runC, trC, hrunC, hclC_eq⟩, hForallC⟩ :=
    Lantern.ARM64.lantern_update_checkpoints.equal eC mC cArgs hcEnt hCAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc runC ⟨trC, hrunC, hclC_eq⟩
  rw [hclC_eq] at hGC
  have hDisj24_80 : ∀ q, Within (a.store + 24) 80 q → ¬Within calleeBase.toNat 92 q := fun q hq hc => by
    have hw' : spec.writable m a q := Or.inr (Or.inl hq)
    have hcl' : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded e.state.mem := hcLoad
    rw [Arm64.Program.CodeLoaded] at hcl'
    have hlen : (Arm64.Program.ofWords calleeBase ucWords.toList).code.length = 92 := by
      rw [ofWords_code_length, Array.length_toList]; decide
    have hidx : q.toNat - calleeBase.toNat < (Arm64.Program.ofWords calleeBase ucWords.toList).code.length := by
      unfold Within at hc; rw [hlen]; omega
    have hpt := hcl'.2.2 (q.toNat - calleeBase.toNat) hidx
    have heq_addr : (Arm64.Program.ofWords calleeBase ucWords.toList).base +
        BitVec.ofNat 64 (q.toNat - calleeBase.toNat) = q := by
      apply BitVec.eq_of_toNat_eq
      change (calleeBase + BitVec.ofNat 64 (q.toNat - calleeBase.toNat)).toNat = q.toNat
      unfold Within at hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [heq_addr] at hpt
    have hwr := (hadm.writePerm q hw').2
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, hpt.2.1] at hwr
    cases hwr
  obtain ⟨fc_sh, evsC_sh, hwalkC_sh, hflatC_sh, hlenC_sh, htargC_sh, hlowC_sh⟩ :=
    uc_trace_shape calleeBase s22 a.store hstoreFit hs22_run hs22_pc (by rw [hs22_mem]; exact hs19_cload)
      hs22_x0 hs22_x1 hs22_x2
      (fun p hp => canRead_of_perm_mono (by rw [hs22_mem]; exact hs19_perm) (by rw [hs22_mem]; exact hs19_lf) p 1 (hadm.readPerm p hp))
      (fun p hp =>
        have hwp := hadm.writePerm p (Or.inr (Or.inl hp))
        ⟨canRead_of_perm_mono (by rw [hs22_mem]; exact hs19_perm) (by rw [hs22_mem]; exact hs19_lf) p 1 hwp.1,
         by rw [canWrite_of_perm_eq (by rw [hs22_mem]; exact hs19_perm)]; exact hwp.2⟩)
      hDisj24_80
  obtain ⟨hfc_eq, hevsC_eq⟩ := DWalk.unique hrunC hwalkC_sh
  have hrunC_lifted : DWalk e.prog e.mkEvent 0 s22 fc trC := by
    rw [hprog, hmk]; exact dwalk_lift hrunC
  let e19 := e.mkEvent i19 s19
  let e20 := e.mkEvent i20 s20
  let e21 := e.mkEvent (i21 (((callImm (e.base + 84#64) calleeBase).signExtend 64) <<< 2)) s21
  let evs : List Event := evs19 ++ ([e19, e20, e21] ++ trC)
  have hev19 : e19 = ⟨s19.pc, e.state.sp, [], none⟩ := by simp [e19, hmk, mkEv, callTarget, dataAccesses, hs19_sp]
  have hev20 : e20 = ⟨s20.pc, e.state.sp, [], none⟩ := by simp [e20, hmk, mkEv, callTarget, dataAccesses, hs20_sp]
  have hev21 : e21 = ⟨s21.pc, e.state.sp, [], none⟩ := by simp [e21, hmk, mkEv, callTarget, dataAccesses, hs21_sp]
  have hwalk1922 : DWalk e.prog e.mkEvent 0 s19 fc ([e19, e20, e21] ++ trC) :=
    dwalk_flat_step_eq hs19_run hf19 rfl rfl hs20_def
      (dwalk_flat_step_eq hs20_run hf20 rfl rfl hs21_def
        (dwalk_flat_step_eq hs21_run hf21 rfl rfl hs22_def hrunC_lifted))
  have hwalk : DWalk e.prog e.mkEvent 0 e.state fc evs := hwrap19 fc _ hwalk1922
  have hs22_mem_outside : ∀ p, ¬Within (a.store + 8) 8 p → ¬Within (a.store + 184) 32 p → s22.mem.read8 p = m p :=
    fun p hn8 hn32 => by rw [hs22_mem]; exact hs19_unch p hn8 hn32
  have hfc_unch_uc : ∀ p, ¬Within (a.store + 24) 80 p → fc.mem.read8 p = s22.mem.read8 p := by
    intro p hnw
    have hnwC : ¬UpdateCheckpoints.spec.writable mC cArgs p := by
      intro hw; apply hnw
      rcases hw with hw | hw <;>
        (simp only [cArgs, Within, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
          UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET, UpdateCheckpoints.CHECKPOINT_BYTES] at hw ⊢; omega)
    exact hGC.unchanged p hnwC (fun h => h) (fun h => by dsimp only [Lantern.ARM64.lantern_update_checkpoints.machine, Lantern.Proofs.ARM64.Contract.machine, Lantern.Proofs.ARM64.Contract.stack, eC] at h; omega)
  have hm_eq_chk : ∀ off, (off = 24 ∨ off = 64 ∨ off = 104 ∨ off = 144) → u64At mC (a.store + off) = u64At m (a.store + off) := by
    intro off hoff
    apply u64At_of_read8_eq; intro j hj
    have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; rcases hoff with rfl | rfl | rfl | rfl <;> omega
    apply hs22_mem_outside
    · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hoff with rfl | rfl | rfl | rfl <;> omega
    · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hoff with rfl | rfl | rfl | rfl <;> omega
  have hs22_u64 : ∀ off, (off = 24 ∨ off = 64 ∨ off = 104 ∨ off = 144) →
      (s22.mem.read64 (addr (a.store + off))).toNat = u64At m (a.store + off) := by
    intro off hoff
    have hfit_off : Fits (a.store + off) 8 := by
      unfold Fits at hstoreFit ⊢; rw [hsf] at hstoreFit; rcases hoff with rfl | rfl | rfl | rfl <;> omega
    apply read64_toNat_eq_u64At_pointwise s22.mem m (a.store + off) hfit_off
    intro j hj
    have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hfit_off; omega
    apply hs22_mem_outside
    · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hoff with rfl | rfl | rfl | rfl <;> omega
    · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hoff with rfl | rfl | rfl | rfl <;> omega
  have hs22_24 := hs22_u64 24 (Or.inl rfl)
  have hs22_64 := hs22_u64 64 (Or.inr (Or.inl rfl))
  have hs22_104 := hs22_u64 104 (Or.inr (Or.inr (Or.inl rfl)))
  have hs22_144 := hs22_u64 144 (Or.inr (Or.inr (Or.inr rfl)))
  have hflat : evs.flatMap Event.accesses = accPre ++ accUC := by
    dsimp only [evs, accPre, accUC]
    rw [List.flatMap_append, List.flatMap_append, hevs19_flat, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, List.flatMap_nil, hev19, hev20, hev21]
    simp only [List.nil_append, hevsC_eq]
    rw [hflatC_sh, hs22_24, hs22_64, hs22_104, hs22_144]
  have hlen : evs.length = 22 + ((if u64At m (a.store + 24) < u64At m (a.store + 104) then 11 else 5) +
      (if u64At m (a.store + 64) < u64At m (a.store + 144) then 11 else 5) + 1) := by
    dsimp only [evs]
    rw [List.length_append, List.length_append, hevs19_len, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil, hevsC_eq, hlenC_sh, hs22_24, hs22_64, hs22_104, hs22_144]
    omega
  have htarg : ∀ ev ∈ evs, ev.target = none := by
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h1
    · exact hevs19_targ ev h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;> simp [hev19, hev20, hev21]
      · rw [hevsC_eq] at h1; exact htargC_sh ev h1
  have hlow : ∀ ev ∈ evs, ev.low = e.state.sp := by
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h1
    · exact hevs19_low ev h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;> simp [hev19, hev20, hev21]
      · rw [hevsC_eq] at h1; exact (hlowC_sh ev h1).trans hs22_sp
  -- Result proof
  have hres : spec.result m a (project e fc evs).status (project e fc evs).after := by
    dsimp only [spec, OnTickPerSlot.spec, Spec.result, project]; unfold OnTickPerSlot.result
    obtain ⟨st, hst_eq, hst_t, hst_p, hst_j, hst_f⟩ := ref_ok_fields htimeLt hprev_le hcurrLe hdurNz
    rw [hst_eq]; dsimp only; rw [hst_t, hst_p, hst_j, hst_f]
    simp only [hnew_slot, hmod0, and_self, ↓reduceIte]
    have htime_ok : HoldsU64 (fun p => fc.mem.read8 p) (a.store + 8) (UInt64.ofNat a.timeMs).toNat := by
      have hpt : ∀ j < 8, fc.mem.read8 (addr (a.store + 8 + j)) = s19.mem.read8 (addr (a.store + 8 + j)) := by
        intro j hj
        have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega
        have hn80 : ¬Within (a.store + 24) 80 (addr (a.store + 8 + j)) := by
          unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
        rw [hfc_unch_uc _ hn80, hs22_mem]
      refine ⟨hs19_time.1, ?_⟩
      have hu := u64At_of_read8_eq (fun p => fc.mem.read8 p) (fun p => s19.mem.read8 p) (a.store + 8) hpt
      refine Eq.trans ?_ hs19_time.2; rw [← hu]
    have hroot_ok : HoldsRoot (fun p => fc.mem.read8 p) (a.store + 184) (Vector.replicate 32 0) := by
      rw [holdsRoot_zero_iff]; intro i hi
      have hlt64 : a.store + 184 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega
      have hn80 : ¬Within (a.store + 24) 80 (addr (a.store + 184 + i)) := by
        unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
      change fc.mem.read8 (addr (a.store + 184 + i)) = 0#8
      rw [hfc_unch_uc _ hn80, hs22_mem]
      exact (holdsRoot_zero_iff (fun p => s19.mem.read8 p) (a.store + 184)).mp hs19_pbr i hi
    have hm_eq_cp : ∀ off, (off = 24 ∨ off = 64 ∨ off = 104 ∨ off = 144) →
        UpdateCheckpoints.checkpointAt mC (a.store + off) = UpdateCheckpoints.checkpointAt m (a.store + off) := by
      intro off hoff
      have hpt : ∀ i < 40, mC (addr (a.store + off + i)) = m (addr (a.store + off + i)) := by
        intro i hi
        have hlt64 : a.store + off + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; rcases hoff with rfl | rfl | rfl | rfl <;> omega
        apply hs22_mem_outside
        · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hoff with rfl | rfl | rfl | rfl <;> omega
        · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; rcases hoff with rfl | rfl | rfl | rfl <;> omega
      unfold UpdateCheckpoints.checkpointAt UpdateCheckpoints.CHECKPOINT_EPOCH_OFFSET UpdateCheckpoints.CHECKPOINT_ROOT_OFFSET
      simp only [Nat.add_zero]
      have hE : UInt64.ofNat (u64At mC (a.store + off)) = UInt64.ofNat (u64At m (a.store + off)) := congrArg UInt64.ofNat (hm_eq_chk off hoff)
      have hR : Vector.ofFn (fun i : Fin 32 => byteAt mC (a.store + off + 8 + i.val)) =
          Vector.ofFn (fun i : Fin 32 => byteAt m (a.store + off + 8 + i.val)) := by
        refine congrArg Vector.ofFn (funext fun i => ?_)
        dsimp only [byteAt]; rw [Nat.add_assoc]; exact UInt8.eq_of_toBitVec_eq (hpt (8 + i.val) (by omega))
      rw [hE, hR]
    have hresC := hGC.result
    dsimp only [Lantern.ARM64.lantern_update_checkpoints.spec, UpdateCheckpoints.spec,
      Spec.result, UpdateCheckpoints.result, project] at hresC
    rw [UpdateCheckpoints.expectedStore_justifiedCheckpoint, UpdateCheckpoints.expectedStore_finalizedCheckpoint] at hresC
    dsimp only [cArgs, UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET,
      UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET] at hresC
    simp only [hm_eq_chk 24 (Or.inl rfl), hm_eq_chk 104 (Or.inr (Or.inr (Or.inl rfl))),
      hm_eq_chk 64 (Or.inr (Or.inl rfl)), hm_eq_chk 144 (Or.inr (Or.inr (Or.inr rfl))),
      hm_eq_cp 24 (Or.inl rfl), hm_eq_cp 104 (Or.inr (Or.inr (Or.inl rfl))),
      hm_eq_cp 64 (Or.inr (Or.inl rfl)), hm_eq_cp 144 (Or.inr (Or.inr (Or.inr rfl)))] at hresC
    dsimp only [project, STORE_JUSTIFIED_CHECKPOINT_OFFSET, STORE_UNREALIZED_JUSTIFIED_CHECKPOINT_OFFSET,
      STORE_FINALIZED_CHECKPOINT_OFFSET, STORE_UNREALIZED_FINALIZED_CHECKPOINT_OFFSET]
    exact ⟨htime_ok, hroot_ok, hresC.1, hresC.2⟩
  have hret : Returned e fc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hRetC.1; change fc.pc = ret eC at h1; dsimp only [ret, eC, argReg] at h1 ⊢; rw [h1, hs22_x30]; rfl
    · have h1 := hRetC.2.1; change fc.sp = s22.sp at h1; rw [h1, hs22_sp]
    · intro k hk1 hk2; have h1 := hRetC.2.2.1 k hk1 hk2; change fc.readReg64 (argReg k) = s22.readReg64 (argReg k) at h1
      rw [h1, hs22_saved k hk1 hk2]
    · have h1 := hRetC.2.2.2; change fc.readReg64 (argReg 18) = s22.readReg64 (argReg 18) at h1
      rw [h1, hs22_x18]
  -- Guarantees
  have hcalls : calls e evs = [] := calls_eq_nil_of_all e evs htarg
  have hstk : stackUse e evs = 0 := stackUse_eq_zero_of_sp e evs hlow
  have h_in_read : ∀ {off len}, off + len ≤ STORE_FIXED →
      ∀ p ∈ (List.range len).map (fun j => addr (a.store + off) + BitVec.ofNat 64 j), spec.readable m a p := by
    intro off len hle p hp
    rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
    have hjL := List.mem_range.mp hj
    have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; omega
    rw [addr_add_nat (a.store + off) j hlt64]
    exact ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
           by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega⟩
  have hreads_in : ∀ p ∈ (project e fc evs).reads, spec.readable m a p := by
    intro p hp
    dsimp only [project, dataBytes] at hp
    have hm := (List.mem_filter.mp hp).1
    rw [hflat] at hm
    simp only [accPre, accUC, List.mem_flatMap, List.mem_filter, List.mem_append] at hm
    rcases hm with ⟨da, hda_mem, hda_addr⟩
    have hda_da := hda_mem.1
    have h_addr_in : ∀ {off len}, off + len ≤ STORE_FIXED → da = ⟨false, addr (a.store + off), len⟩ →
        spec.readable m a p := by
      intro off len hle hda
      subst hda; exact h_in_read hle p hda_addr
    -- Decompose membership of da in accPre ++ accUC
    rcases hda_da with h1 | h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h_addr_in (by rw [hsf]; omega) rfl
      · exact h_addr_in (by rw [hsf]; omega) rfl
      · exact h_addr_in (by rw [hsf]; omega) rfl
      · cases hda_mem.2
      · exact h_addr_in (by rw [hsf]; omega) rfl
      · exact h_addr_in (by rw [hsf]; omega) rfl
      · exact h_addr_in (by rw [hsf]; omega) rfl
      · cases hda_mem.2
      · cases hda_mem.2
      · cases hda_mem.2
      · cases hda_mem.2
    · rcases h1 with h1 | h1
      · rcases h1 with h1 | h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact h_addr_in (by rw [hsf]; omega) rfl
          · exact h_addr_in (by rw [hsf]; omega) rfl
        · split at h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact h_addr_in (by rw [hsf]; omega) rfl
            · exact h_addr_in (by rw [hsf]; omega) rfl
            · cases hda_mem.2
            · cases hda_mem.2
            · exact h_addr_in (by rw [hsf]; omega) rfl
            · exact h_addr_in (by rw [hsf]; omega) rfl
            · cases hda_mem.2
            · cases hda_mem.2
            · exact h_addr_in (by rw [hsf]; omega) rfl
            · cases hda_mem.2
          · cases h1
      · rcases h1 with h1 | h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact h_addr_in (by rw [hsf]; omega) rfl
          · exact h_addr_in (by rw [hsf]; omega) rfl
        · split at h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact h_addr_in (by rw [hsf]; omega) rfl
            · exact h_addr_in (by rw [hsf]; omega) rfl
            · cases hda_mem.2
            · cases hda_mem.2
            · exact h_addr_in (by rw [hsf]; omega) rfl
            · exact h_addr_in (by rw [hsf]; omega) rfl
            · cases hda_mem.2
            · cases hda_mem.2
            · exact h_addr_in (by rw [hsf]; omega) rfl
            · cases hda_mem.2
          · cases h1
  have hwrites_in : ∀ p ∈ (project e fc evs).writes, spec.writable m a p := by
    intro p hp
    dsimp only [project, dataBytes] at hp
    have hm := (List.mem_filter.mp hp).1
    rw [hflat] at hm
    simp only [accPre, accUC, List.mem_flatMap, List.mem_filter, List.mem_append] at hm
    rcases hm with ⟨da, hda_mem, hda_addr⟩
    have hda_da := hda_mem.1
    have h_w_8 : p ∈ (List.range 8).map (fun j => addr (a.store + 8) + BitVec.ofNat 64 j) → spec.writable m a p := by
      intro hpm; rcases List.mem_map.mp hpm with ⟨j, hj, rfl⟩
      have hj8 : j < 8 := by simpa using List.mem_range.mp hj
      have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega
      rw [addr_add_nat (a.store + 8) j hlt64]
      exact Or.inl ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_TIME_MS_OFFSET; omega,
                    by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_TIME_MS_OFFSET; omega⟩
    have h_w_pbr : ∀ off, (off = 184 ∨ off = 192 ∨ off = 200 ∨ off = 208) →
        p ∈ (List.range 8).map (fun j => addr (a.store + off) + BitVec.ofNat 64 j) → spec.writable m a p := by
      intro off hoff hpm; rcases List.mem_map.mp hpm with ⟨j, hj, rfl⟩
      have hj8 : j < 8 := by simpa using List.mem_range.mp hj
      have hlt64 : a.store + off + j < 2 ^ 64 := by
        unfold Fits at hstoreFit; rw [hsf] at hstoreFit; rcases hoff with rfl | rfl | rfl | rfl <;> omega
      rw [addr_add_nat (a.store + off) j hlt64]
      exact Or.inr (Or.inr ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET; rcases hoff with rfl | rfl | rfl | rfl <;> omega,
                             by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; rcases hoff with rfl | rfl | rfl | rfl <;> omega⟩)
    have h_w_cp : ∀ off, (24 ≤ off ∧ off + 8 ≤ 104) →
        p ∈ (List.range 8).map (fun j => addr (a.store + off) + BitVec.ofNat 64 j) → spec.writable m a p := by
      intro off hoff hpm; rcases List.mem_map.mp hpm with ⟨j, hj, rfl⟩
      have hj8 : j < 8 := by simpa using List.mem_range.mp hj
      have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega
      rw [addr_add_nat (a.store + off) j hlt64]
      exact Or.inr (Or.inl (by
        change Within (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES) (addr (a.store + off + j))
        unfold Within STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET CHECKPOINT_BYTES UpdateCheckpoints.CHECKPOINT_BYTES
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
        exact ⟨by omega, by omega⟩))
    rcases hda_da with h1 | h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hda_mem.2
      · cases hda_mem.2
      · cases hda_mem.2
      · exact h_w_8 hda_addr
      · cases hda_mem.2
      · cases hda_mem.2
      · cases hda_mem.2
      · exact h_w_pbr 184 (Or.inl rfl) hda_addr
      · exact h_w_pbr 192 (Or.inr (Or.inl rfl)) hda_addr
      · exact h_w_pbr 200 (Or.inr (Or.inr (Or.inl rfl))) hda_addr
      · exact h_w_pbr 208 (Or.inr (Or.inr (Or.inr rfl))) hda_addr
    · rcases h1 with h1 | h1
      · rcases h1 with h1 | h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;> cases hda_mem.2
        · split at h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · cases hda_mem.2
            · cases hda_mem.2
            · exact h_w_cp 24 (by omega) hda_addr
            · exact h_w_cp 32 (by omega) hda_addr
            · cases hda_mem.2
            · cases hda_mem.2
            · exact h_w_cp 40 (by omega) hda_addr
            · exact h_w_cp 48 (by omega) hda_addr
            · cases hda_mem.2
            · exact h_w_cp 56 (by omega) hda_addr
          · cases h1
      · rcases h1 with h1 | h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;> cases hda_mem.2
        · split at h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · cases hda_mem.2
            · cases hda_mem.2
            · exact h_w_cp 64 (by omega) hda_addr
            · exact h_w_cp 72 (by omega) hda_addr
            · cases hda_mem.2
            · cases hda_mem.2
            · exact h_w_cp 80 (by omega) hda_addr
            · exact h_w_cp 88 (by omega) hda_addr
            · cases hda_mem.2
            · exact h_w_cp 96 (by omega) hda_addr
          · cases h1
  refine ⟨fc, evs, hwalk, ⟨hres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hret, hflat, hlen, htarg, hlow⟩
  · intro p hp; exact Or.inl (hwrites_in p hp)
  · intro p hp; exact Or.inl (hreads_in p hp)
  · intro p hnw _ _; change fc.mem.read8 p = m p
    have hn8 : ¬Within (a.store + 8) 8 p := fun h => hnw (Or.inl h)
    have hn80 : ¬Within (a.store + 24) 80 p := fun h => hnw (Or.inr (Or.inl h))
    have hn32 : ¬Within (a.store + 184) 32 p := fun h => hnw (Or.inr (Or.inr h))
    rw [hfc_unch_uc p hn80, hs22_mem_outside p hn8 hn32]
  · intro _ p hst; exact False.elim hst
  · intro _; rfl
  · intro c hc; dsimp only [project] at hc; rw [hcalls] at hc; cases hc
  · dsimp only [project]; rw [hstk]; dsimp only [spec, Spec.stackBound, OnTickPerSlot.spec, stackBytes]; omega
  · dsimp only [project]; rw [hlen]; unfold stepBound
    by_cases hA : u64At m (a.store + 24) < u64At m (a.store + 104) <;>
      by_cases hB : u64At m (a.store + 64) < u64At m (a.store + 144) <;>
      simp only [hA, hB, ↓reduceIte] <;> decide

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hcp : HasCalleePreset e a.preset)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    let acc1 := [⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩]
    let acc2 := [⟨false, addr (a.store + 416), 8⟩, ⟨true, addr (a.store + 8), 8⟩,
      ⟨false, addr (a.store + 8), 8⟩, ⟨false, addr (a.store + 16), 8⟩,
      ⟨false, addr (a.store + 416), 8⟩]
    let acc3 := [⟨true, addr (a.store + 184), 8⟩, ⟨true, addr (a.store + 192), 8⟩,
      ⟨true, addr (a.store + 200), 8⟩, ⟨true, addr (a.store + 208), 8⟩]
    let accUC :=
      ([⟨false, addr (a.store + 104), 8⟩, ⟨false, addr (a.store + 24), 8⟩] ++
        (if u64At m (a.store + 24) < u64At m (a.store + 104) then
          [⟨false, addr (a.store + 104), 8⟩, ⟨false, addr (a.store + 112), 8⟩,
           ⟨true, addr (a.store + 24), 8⟩, ⟨true, addr (a.store + 32), 8⟩,
           ⟨false, addr (a.store + 120), 8⟩, ⟨false, addr (a.store + 128), 8⟩,
           ⟨true, addr (a.store + 40), 8⟩, ⟨true, addr (a.store + 48), 8⟩,
           ⟨false, addr (a.store + 136), 8⟩, ⟨true, addr (a.store + 56), 8⟩]
         else [])) ++
      ([⟨false, addr (a.store + 144), 8⟩, ⟨false, addr (a.store + 64), 8⟩] ++
        (if u64At m (a.store + 64) < u64At m (a.store + 144) then
          [⟨false, addr (a.store + 144), 8⟩, ⟨false, addr (a.store + 152), 8⟩,
           ⟨true, addr (a.store + 64), 8⟩, ⟨true, addr (a.store + 72), 8⟩,
           ⟨false, addr (a.store + 160), 8⟩, ⟨false, addr (a.store + 168), 8⟩,
           ⟨true, addr (a.store + 80), 8⟩, ⟨true, addr (a.store + 88), 8⟩,
           ⟨false, addr (a.store + 176), 8⟩, ⟨true, addr (a.store + 96), 8⟩]
         else []))
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      evs.flatMap Event.accesses =
        (if storeTimeMs m a < genesisTimeMs m a then acc1
         else if ¬(prevSlot m a < currSlot m a) then acc1 ++ acc2
         else if currSlot m a % slotsPerEpoch a.preset ≠ 0 then acc1 ++ acc2 ++ acc3
         else (acc1 ++ acc2 ++ acc3) ++ accUC) ∧
      evs.length =
        (if storeTimeMs m a < genesisTimeMs m a then 5
         else if ¬(prevSlot m a < currSlot m a) then 16
         else if currSlot m a % slotsPerEpoch a.preset ≠ 0 then 20
         else 22 + ((if u64At m (a.store + 24) < u64At m (a.store + 104) then 11 else 5) +
           (if u64At m (a.store + 64) < u64At m (a.store + 144) then 11 else 5) + 1)) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) := by
  intro acc1 acc2 acc3 accUC
  obtain ⟨calleeBase, hprog, htext, hmk, heo, hreach, hcAlign, hcFit, hcLoad, hcStk, hcApart⟩ := hcp
  obtain ⟨hstore8, hstoreFit, htimeLt, hcurrLe, hdurNz⟩ := hent
  have hsf : STORE_FIXED = 2224 := by decide
  have htime_fit : Fits (a.store + 8) 8 := by unfold Fits at hstoreFit ⊢; rw [hsf] at hstoreFit; omega
  have hgen_fit : Fits (a.store + 16) 8 := by unfold Fits at hstoreFit ⊢; rw [hsf] at hstoreFit; omega
  have hdur_fit : Fits (a.store + 416) 8 := by unfold Fits at hstoreFit ⊢; rw [hsf] at hstoreFit; omega
  have hpbr_fit : Fits (a.store + 184) 32 := by unfold Fits at hstoreFit ⊢; rw [hsf] at hstoreFit; omega
  have hadd8 : addr a.store + 8#64 = addr (a.store + 8) := addr_add_nat a.store 8 (by unfold Fits at htime_fit; omega)
  have hadd16 : addr a.store + 16#64 = addr (a.store + 16) := addr_add_nat a.store 16 (by unfold Fits at hgen_fit; omega)
  have hadd416 : addr a.store + 416#64 = addr (a.store + 416) := addr_add_nat a.store 416 (by unfold Fits at hdur_fit; omega)
  have hadd184 : addr a.store + 184#64 = addr (a.store + 184) := addr_add_nat a.store 184 (by unfold Fits at hpbr_fit; omega)
  have hadd192 : addr (a.store + 184) + 8#64 = addr (a.store + 192) := by rw [addr_add_nat (a.store + 184) 8 (by unfold Fits at hpbr_fit; omega), Nat.add_assoc]
  have hadd200 : addr a.store + 200#64 = addr (a.store + 200) := addr_add_nat a.store 200 (by unfold Fits at hpbr_fit; omega)
  have hadd208 : addr (a.store + 200) + 8#64 = addr (a.store + 208) := by rw [addr_add_nat (a.store + 200) 8 (by unfold Fits at hpbr_fit; omega), Nat.add_assoc]
  have hcanR_of : ∀ off, off + 8 ≤ STORE_FIXED → e.state.mem.canRead (addr (a.store + off)) 8 = true := fun off ho => by
    apply canRead8_of_canRead1; intro k hk
    rw [addr_add_nat (a.store + off) k (by unfold Fits at hstoreFit; omega)]
    apply hadm.readPerm
    dsimp only [spec, OnTickPerSlot.spec, OnTickPerSlot.readable, Within]
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstoreFit; omega)]; omega
  have hcanW_8 : e.state.mem.canWrite (addr (a.store + 8)) 8 = true := by
    apply canWrite8_of_canWrite1; intro k hk
    rw [addr_add_nat (a.store + 8) k (by unfold Fits at htime_fit; omega)]
    exact (hadm.writePerm _ (Or.inl (by
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htime_fit; omega)]
      unfold STORE_TIME_MS_OFFSET; omega))).2
  have hcanW_pbr : ∀ off, (off = 184 ∨ off = 192 ∨ off = 200 ∨ off = 208) →
      e.state.mem.canWrite (addr (a.store + off)) 8 = true := fun off hoff => by
    apply canWrite8_of_canWrite1; intro k hk
    rw [addr_add_nat (a.store + off) k (by unfold Fits at hpbr_fit; rcases hoff with rfl | rfl | rfl | rfl <;> omega)]
    exact (hadm.writePerm _ (Or.inr (Or.inr (by
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hpbr_fit; rcases hoff with rfl | rfl | rfl | rfl <;> omega)]
      unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; rcases hoff with rfl | rfl | rfl | rfl <;> omega)))).2
  have hdisj_caller : ∀ off len, off + len ≤ STORE_FIXED →
      (∀ p, Within (a.store + off) len p → spec.writable m a p) →
      ∀ q, Within (a.store + off) len q → ¬Within e.prog.base.toNat e.prog.code.length q := by
    intro off len hle hwr q hq himg
    apply hadm.dataApart q (hwr q hq)
    have hlen : e.prog.code.length = 92 := by
      rw [hprog, ofWords_code_length, Array.length_toList, linkedWords_size]
    unfold image; rw [htext]
    rw [hprog, ofWords_code_length, Array.length_toList, linkedWords_size] at himg
    exact himg
  have hdisj_callee : ∀ off len,
      (∀ p, Within (a.store + off) len p → spec.writable m a p) →
      ∀ q, Within (a.store + off) len q → ¬Within calleeBase.toNat 92 q := by
    intro off len hwr q hq hc
    have hcl' : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded e.state.mem := hcLoad
    rw [Arm64.Program.CodeLoaded] at hcl'
    have hlen : (Arm64.Program.ofWords calleeBase ucWords.toList).code.length = 92 := by
      rw [ofWords_code_length, Array.length_toList]; decide
    have hidx : q.toNat - calleeBase.toNat < (Arm64.Program.ofWords calleeBase ucWords.toList).code.length := by
      unfold Within at hc; rw [hlen]; omega
    have hpt := hcl'.2.2 (q.toNat - calleeBase.toNat) hidx
    have heq_addr : (Arm64.Program.ofWords calleeBase ucWords.toList).base + BitVec.ofNat 64 (q.toNat - calleeBase.toNat) = q := by
      apply BitVec.eq_of_toNat_eq
      change (calleeBase + BitVec.ofNat 64 (q.toNat - calleeBase.toNat)).toNat = q.toNat
      unfold Within at hc; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [heq_addr] at hpt
    have hcanw := (hadm.writePerm q (hwr q hq)).2
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, hpt.2.1] at hcanw
    cases hcanw
  have hw8_spec : ∀ p, Within (a.store + 8) 8 p → spec.writable m a p := fun p hp =>
    Or.inl (by unfold STORE_TIME_MS_OFFSET; exact hp)
  have hw184_spec : ∀ p, Within (a.store + 184) 32 p → spec.writable m a p := fun p hp =>
    Or.inr (Or.inr (by unfold STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES; exact hp))
  let s0 := e.state
  have hload0 : e.prog.CodeLoaded s0.mem := hadm.loaded
  have hrun0 : s0.status = .Running := hadm.running
  have hpc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * 0) := by simpa [heo] using hadm.pc
  have hx0 : s0.readReg64 (.gpr 0#5) = addr a.store := by
    have h := hadm.argRegs 0 (by simp only [argsList, OnTickPerSlot.argsList, List.length_cons, List.length_nil]; decide)
    simp only [argReg, argsList, OnTickPerSlot.argsList, List.getElem_cons_zero] at h
    exact h
  have hx1 : s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.timeMs := by
    have h := hadm.argRegs 1 (by simp only [argsList, OnTickPerSlot.argsList, List.length_cons, List.length_nil]; decide)
    simp only [argReg, argsList, OnTickPerSlot.argsList, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact h
  have hx30 : s0.readReg64 (.gpr 30#5) = ret e := rfl
  -- Step 0: ldr x2, [x0, #8]
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hprog, hpc0]; exact fetch_caller e.base a.preset _ s0.mem (by rw [← hprog]; exact hload0) 0 (by omega) (by omega) i0 (dec0 a.preset)
  obtain ⟨s1, hs1_def⟩ : ∃ x, x = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, _, hs1_x2_0, hs1_regs0⟩ :=
    step_ldr_off e.prog s0 2#5 0#5 8#64 (addr (a.store + 8)) (by decide) (by rw [hx0, hadd8]) (hcanR_of 8 (by rw [hsf]; omega))
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_def, hs1_pc0, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_mem : s1.mem = s0.mem := by rw [hs1_def, hs1_mem0]
  have hs1_run : s1.status = .Running := by rw [hs1_def, hs1_run0, hrun0]
  have hs1_sp : s1.sp = s0.sp := by rw [hs1_def, hs1_sp0]
  have hmem0 : ∀ p, s0.mem.read8 p = m p := hadm.memory
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (storeTimeMs m a) := by
    rw [hs1_def, hs1_x2_0]; apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem m hmem0 (a.store + 8), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show storeTimeMs m a < 2 ^ 64 from u64At_lt m _)]
    rfl
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.store := by rw [hs1_def, hs1_regs0 0#5 (by decide), hx0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.timeMs := by rw [hs1_def, hs1_regs0 1#5 (by decide), hx1]
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = ret e := by rw [hs1_def, hs1_regs0 30#5 (by decide), hx30]
  -- Step 1: ldr x16, [x0, #16]
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hprog, hs1_pc, hs1_mem]; exact fetch_caller e.base a.preset _ s0.mem (by rw [← hprog]; exact hload0) 1 (by omega) (by omega) i1 (dec1 a.preset)
  obtain ⟨s2, hs2_def⟩ : ∃ x, x = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, _, hs2_x16_0, hs2_regs0⟩ :=
    step_ldr_off e.prog s1 16#5 0#5 16#64 (addr (a.store + 16)) (by decide) (by rw [hs1_x0, hadd16]) (by rw [hs1_mem]; exact hcanR_of 16 (by rw [hsf]; omega))
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_def, hs2_pc0, hs1_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_mem : s2.mem = s0.mem := by rw [hs2_def, hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_def, hs2_run0, hs1_run]
  have hs2_sp : s2.sp = s0.sp := by rw [hs2_def, hs2_sp0, hs1_sp]
  have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs2_def, hs2_x16_0, hs1_mem]; apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s0.mem m hmem0 (a.store + 16), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show genesisTimeMs m a < 2 ^ 64 from u64At_lt m _)]
    rfl
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (storeTimeMs m a) := by rw [hs2_def, hs2_regs0 2#5 (by decide), hs1_x2]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.store := by rw [hs2_def, hs2_regs0 0#5 (by decide), hs1_x0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.timeMs := by rw [hs2_def, hs2_regs0 1#5 (by decide), hs1_x1]
  have hs2_x30 : s2.readReg64 (.gpr 30#5) = ret e := by rw [hs2_def, hs2_regs0 30#5 (by decide), hs1_x30]
  -- Step 2: subs x2, x2, x16
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hprog, hs2_pc, hs2_mem]; exact fetch_caller e.base a.preset _ s0.mem (by rw [← hprog]; exact hload0) 2 (by omega) (by omega) i2 (dec2 a.preset)
  obtain ⟨s3, hs3_def⟩ : ∃ x, x = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_c0, _, hs3_x2_0, hs3_regs0⟩ := step_subs_reg e.prog s2 2#5 2#5 16#5 (by decide)
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_def, hs3_pc0, hs2_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_mem : s3.mem = s0.mem := by rw [hs3_def, hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_def, hs3_run0, hs2_run]
  have hs3_sp : s3.sp = s0.sp := by rw [hs3_def, hs3_sp0, hs2_sp]
  have hs3_c : s3.pstate.c = decide (genesisTimeMs m a ≤ storeTimeMs m a) := by
    rw [hs3_def, hs3_c0, hs2_x2, hs2_x16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show storeTimeMs m a < 2 ^ 64 from u64At_lt m _),
      Nat.mod_eq_of_lt (show genesisTimeMs m a < 2 ^ 64 from u64At_lt m _)]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (storeTimeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs3_def, hs3_x2_0, hs2_x2, hs2_x16]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.store := by rw [hs3_def, hs3_regs0 0#5 (by decide), hs2_x0]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.timeMs := by rw [hs3_def, hs3_regs0 1#5 (by decide), hs2_x1]
  have hs3_x30 : s3.readReg64 (.gpr 30#5) = ret e := by rw [hs3_def, hs3_regs0 30#5 (by decide), hs2_x30]
  -- Step 3: b.cc +0x4c
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hprog, hs3_pc, hs3_mem]; exact fetch_caller e.base a.preset _ s0.mem (by rw [← hprog]; exact hload0) 3 (by omega) (by omega) i3 (dec3 a.preset)
  obtain ⟨s4, hs4_def⟩ : ∃ x, x = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, _, hs4_regs0⟩ := step_bCond e.prog s3 .CC 0x4c#64
  have hs4_mem : s4.mem = s0.mem := by rw [hs4_def, hs4_mem0, hs3_mem]
  have hs4_run : s4.status = .Running := by rw [hs4_def, hs4_run0, hs3_run]
  have hs4_sp : s4.sp = s0.sp := by rw [hs4_def, hs4_sp0, hs3_sp]
  have hev0 : e.mkEvent i0 s0 = ⟨s0.pc, s0.sp, [⟨false, addr (a.store + 8), 8⟩], none⟩ := by
    rw [hmk]; simp [mkEv, callTarget, dataAccesses, evalAddrMode, hx0, hadd8]
  have hev1 : e.mkEvent i1 s1 = ⟨s1.pc, s0.sp, [⟨false, addr (a.store + 16), 8⟩], none⟩ := by
    rw [hmk]; simp [mkEv, callTarget, dataAccesses, evalAddrMode, hs1_sp, hs1_x0, hadd16]
  have hev2 : e.mkEvent i2 s2 = ⟨s2.pc, s0.sp, [], none⟩ := by
    rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs2_sp]
  have hev3 : e.mkEvent i3 s3 = ⟨s3.pc, s0.sp, [], none⟩ := by
    rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs3_sp]
  by_cases hunder : storeTimeMs m a < genesisTimeMs m a
  · -- Branch 1: Underflow (`storeTimeMs < genesisTimeMs`), early exit at step 4 (`ret`)
    have hcc_true : ConditionHolds .CC s3.pstate = true := by
      simp [ConditionHolds, hs3_c]; omega
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 22) := by
      rw [hs4_def, hs4_pc0, hcc_true]; simp only [↓reduceIte, hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some i22 := by
      rw [hprog, hs4_pc, hs4_mem]; exact fetch_caller e.base a.preset _ s0.mem (by rw [← hprog]; exact hload0) 22 (by omega) (by omega) i22 (dec22 a.preset)
    obtain ⟨f, hf_def⟩ : ∃ x, x = e.prog.evalInst i22 s4 := ⟨_, rfl⟩
    obtain ⟨hf_pc0, hf_mem0, hf_run0, hf_sp0, hf_regs0⟩ := step_ret e.prog s4
    let evs := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i22 s4]
    have hev4 : e.mkEvent i22 s4 = ⟨s4.pc, s0.sp, [], none⟩ := by
      rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs4_sp]
    have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
      refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_def ?_
      refine dwalk_flat_step_eq hs1_run hf1 rfl rfl hs2_def ?_
      refine dwalk_flat_step_eq hs2_run hf2 rfl rfl hs3_def ?_
      refine dwalk_flat_step_eq hs3_run hf3 rfl rfl hs4_def ?_
      rw [hf_def]; exact DWalk.last hs4_run hf4 rfl (by rw [hf_run0, hs4_run])
    have hflat : evs.flatMap Event.accesses = acc1 := by simp [evs, acc1, hev0, hev1, hev2, hev3, hev4]
    have htarg : ∀ ev ∈ evs, ev.target = none := fun ev hev => by
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> simp [hev0, hev1, hev2, hev3, hev4, s0]
    have hlow : ∀ ev ∈ evs, ev.low = e.state.sp := fun ev hev => by
      simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;> simp [hev0, hev1, hev2, hev3, hev4, s0]
    have hf_mem : ∀ p, f.mem.read8 p = m p := fun p => by
      rw [hf_def, hf_mem0, hs4_mem]; exact hmem0 p
    have hres : spec.result m a (project e f evs).status (project e f evs).after := by
      dsimp only [spec, OnTickPerSlot.spec, project]; unfold OnTickPerSlot.result
      rw [ref_underflow hunder]; exact hf_mem
    have hret : Returned e f := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_def, hf_pc0, hs4_def, hs4_regs0 (.gpr 30#5), hs3_x30]
      · rw [hf_def, hf_sp0, hs4_sp]
      · intro k hk1 hk2
        have hk_cases : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
        have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        dsimp only [argReg]
        rw [hf_def, hf_regs0 _, hs4_def, hs4_regs0 _, hs3_def, hs3_regs0 _ hne2, hs2_def, hs2_regs0 _ hne16, hs1_def, hs1_regs0 _ hne2]
      · dsimp only [argReg]
        rw [hf_def, hf_regs0 _, hs4_def, hs4_regs0 _, hs3_def, hs3_regs0 _ (by decide), hs2_def, hs2_regs0 _ (by decide), hs1_def, hs1_regs0 _ (by decide)]
    have hreads_in : ∀ p ∈ (project e f evs).reads, spec.readable m a p := by
      intro p hp; dsimp only [project, dataBytes] at hp
      have hm := (List.mem_filter.mp hp).1; rw [hflat] at hm
      simp only [acc1, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨da, ⟨rfl | rfl, hda_w⟩, hda_addr⟩
      · rcases List.mem_map.mp hda_addr with ⟨j, hj, rfl⟩
        have hj8 : j < 8 := List.mem_range.mp hj
        unfold Fits at htime_fit
        rw [addr_add_nat (a.store + 8) j (by omega)]
        change a.store ≤ (addr (a.store + 8 + j)).toNat ∧ (addr (a.store + 8 + j)).toNat < a.store + STORE_FIXED
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.store + 8 + j < 2 ^ 64)]
        rw [hsf]; exact ⟨by omega, by omega⟩
      · rcases List.mem_map.mp hda_addr with ⟨j, hj, rfl⟩
        have hj8 : j < 8 := List.mem_range.mp hj
        unfold Fits at hgen_fit
        rw [addr_add_nat (a.store + 16) j (by omega)]
        change a.store ≤ (addr (a.store + 16 + j)).toNat ∧ (addr (a.store + 16 + j)).toNat < a.store + STORE_FIXED
        simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.store + 16 + j < 2 ^ 64)]
        rw [hsf]; exact ⟨by omega, by omega⟩
    have hwrites_in : ∀ p ∈ (project e f evs).writes, spec.writable m a p := by
      intro p hp; dsimp only [project, dataBytes] at hp
      have hm := (List.mem_filter.mp hp).1; rw [hflat] at hm
      simp only [acc1, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨da, ⟨rfl | rfl, hda_w⟩, _⟩ <;> cases hda_w
    have hcalls := calls_eq_nil_of_all e evs htarg
    have hstk := stackUse_eq_zero_of_sp e evs hlow
    refine ⟨f, evs, hwalk, ⟨hres, fun p hp => Or.inl (hwrites_in p hp), fun p hp => Or.inl (hreads_in p hp),
      fun p _ _ _ => hf_mem p, fun _ p hst => False.elim hst, (fun _ => rfl),
      (fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc),
      (by dsimp only [project]; rw [hstk]; dsimp only [spec, Spec.stackBound, OnTickPerSlot.spec, stackBytes]; omega),
      (by dsimp only [project, evs, stepBound]; simp only [List.length_cons, List.length_nil]; omega), rfl⟩,
      hret, ?_, ?_, htarg, hlow⟩
    · simp only [hunder, ↓reduceIte]; exact hflat
    · simp only [hunder, ↓reduceIte]; rfl
  · have hprev_le : genesisTimeMs m a ≤ storeTimeMs m a := by omega
    have hcc_false : ConditionHolds .CC s3.pstate = false := by simp [ConditionHolds, hs3_c, hprev_le]
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs4_def, hs4_pc0, hcc_false]; simp only [Bool.false_eq_true, ↓reduceIte, hs3_pc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.store := by rw [hs4_def, hs4_regs0 (.gpr 0#5), hs3_x0]
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.timeMs := by rw [hs4_def, hs4_regs0 (.gpr 1#5), hs3_x1]
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (storeTimeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs4_def, hs4_regs0 (.gpr 2#5), hs3_x2]
    have hs4_x30 : s4.readReg64 (.gpr 30#5) = ret e := by rw [hs4_def, hs4_regs0 (.gpr 30#5), hs3_x30]
    -- Step 4: ldr x16, [x0, #416]
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      rw [hprog, hs4_pc, hs4_mem]; exact fetch_caller e.base a.preset _ s0.mem (by rw [← hprog]; exact hload0) 4 (by omega) (by omega) i4 (dec4 a.preset)
    obtain ⟨s5, hs5_def⟩ : ∃ x, x = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, _, hs5_x16_0, hs5_regs0⟩ :=
      step_ldr_off e.prog s4 16#5 0#5 416#64 (addr (a.store + 416)) (by decide) (by rw [hs4_x0, hadd416]) (by rw [hs4_mem]; exact hcanR_of 416 (by rw [hsf]; omega))
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_def, hs5_pc0, hs4_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs5_mem : s5.mem = s0.mem := by rw [hs5_def, hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_def, hs5_run0, hs4_run]
    have hs5_sp : s5.sp = s0.sp := by rw [hs5_def, hs5_sp0, hs4_sp]
    have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs5_def, hs5_x16_0, hs4_mem]; apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At s0.mem m hmem0 (a.store + 416), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show slotDurationMs m a < 2 ^ 64 from u64At_lt m _)]; rfl
    have hs5_x16_nz : (s5.readReg64 (.gpr 16#5) == 0#64) = false := by
      rw [hs5_x16, beq_eq_false_iff_ne]; intro h0; apply hdurNz
      have := congrArg BitVec.toNat h0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show slotDurationMs m a < 2 ^ 64 from u64At_lt m _)] at this; exact this
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.store := by rw [hs5_def, hs5_regs0 0#5 (by decide), hs4_x0]
    have hs5_x1 : s5.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.timeMs := by rw [hs5_def, hs5_regs0 1#5 (by decide), hs4_x1]
    have hs5_x2 : s5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (storeTimeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs5_def, hs5_regs0 2#5 (by decide), hs4_x2]
    have hs5_x30 : s5.readReg64 (.gpr 30#5) = ret e := by rw [hs5_def, hs5_regs0 30#5 (by decide), hs4_x30]
    -- Step 5: udiv x2, x2, x16
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      rw [hprog, hs5_pc, hs5_mem]; exact fetch_caller e.base a.preset _ s0.mem (by rw [← hprog]; exact hload0) 5 (by omega) (by omega) i5 (dec5 a.preset)
    obtain ⟨s6, hs6_def⟩ : ∃ x, x = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, _, hs6_x2_0, hs6_regs0⟩ := step_udiv e.prog s5 2#5 2#5 16#5 (by decide)
    have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6_def, hs6_pc0, hs5_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs6_mem : s6.mem = s0.mem := by rw [hs6_def, hs6_mem0, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6_def, hs6_run0, hs5_run]
    have hs6_sp : s6.sp = s0.sp := by rw [hs6_def, hs6_sp0, hs5_sp]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (prevSlot m a) := by
      rw [hs6_def, hs6_x2_0]
      simp only [hs5_x16_nz, Bool.false_eq_true, ↓reduceIte]
      rw [hs5_x2, hs5_x16]
      have hsub : (BitVec.ofNat 64 (storeTimeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a)).toNat = storeTimeMs m a - genesisTimeMs m a := by
        have hle_bv : BitVec.ofNat 64 (genesisTimeMs m a) ≤ BitVec.ofNat 64 (storeTimeMs m a) :=
          BitVec.le_def.mpr (by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show genesisTimeMs m a < 2 ^ 64 from u64At_lt m _),
              Nat.mod_eq_of_lt (show storeTimeMs m a < 2 ^ 64 from u64At_lt m _)]; exact hprev_le)
        rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show storeTimeMs m a < 2 ^ 64 from u64At_lt m _),
          Nat.mod_eq_of_lt (show genesisTimeMs m a < 2 ^ 64 from u64At_lt m _)]
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show slotDurationMs m a < 2 ^ 64 from u64At_lt m _)]; rfl
    have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.store := by rw [hs6_def, hs6_regs0 0#5 (by decide), hs5_x0]
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.timeMs := by rw [hs6_def, hs6_regs0 1#5 (by decide), hs5_x1]
    have hs6_x30 : s6.readReg64 (.gpr 30#5) = ret e := by rw [hs6_def, hs6_regs0 30#5 (by decide), hs5_x30]
    -- Step 6: str x1, [x0, #8]
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      rw [hprog, hs6_pc, hs6_mem]; exact fetch_caller e.base a.preset _ s0.mem (by rw [← hprog]; exact hload0) 6 (by omega) (by omega) i6 (dec6 a.preset)
    obtain ⟨s7, hs7_def⟩ : ∃ x, x = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, _, hs7_regs0⟩ :=
      step_str_off e.prog s6 1#5 0#5 8#64 (addr (a.store + 8)) (by rw [hs6_x0, hadd8]) (by rw [hs6_mem]; exact hcanW_8)
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_def, hs7_pc0, hs6_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs7_mem_eq : s7.mem = s0.mem.write64 (addr (a.store + 8)) (BitVec.ofNat 64 a.timeMs) := by
      rw [hs7_def, hs7_mem0, hs6_mem, hs6_x1]
    have hs7_run : s7.status = .Running := by rw [hs7_def, hs7_run0, hs6_run]
    have hs7_sp : s7.sp = s0.sp := by rw [hs7_def, hs7_sp0, hs6_sp]
    have hfit8 : a.store + 8 + 8 ≤ 2 ^ 64 := by unfold Fits at htime_fit; omega
    have hs7_load : e.prog.CodeLoaded s7.mem := by
      rw [hs7_mem_eq]
      have hd := hdisj_caller 8 8 (by rw [hsf]; omega) hw8_spec
      have h := codeLoaded_write64_outside (a := a.store + 8) (len := 8) hfit8 (off := 0) (by omega) hload0 (BitVec.ofNat 64 a.timeMs) hd
      simpa only [Nat.add_zero] using h
    have hs7_cload : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded s7.mem := by
      rw [hs7_mem_eq]
      have hd : ∀ q, Within (a.store + 8) 8 q →
          ¬Within calleeBase.toNat (Arm64.Program.ofWords calleeBase ucWords.toList).code.length q := fun q hq hw => by
        have hlen : (Arm64.Program.ofWords calleeBase ucWords.toList).code.length = 92 := by rw [ofWords_code_length, Array.length_toList]; decide
        rw [hlen] at hw; exact hdisj_callee 8 8 hw8_spec q hq hw
      have h := codeLoaded_write64_outside (a := a.store + 8) (len := 8) hfit8 (off := 0) (by omega) hcLoad (BitVec.ofNat 64 a.timeMs) hd
      simpa only [Nat.add_zero] using h
    have hs7_perm : ∀ q, s7.mem.perm q = s0.mem.perm q := fun q => by rw [hs7_mem_eq, perm_write64]
    have hs7_lf : ∀ q, s0.mem.isLazyFree q = false → s7.mem.isLazyFree q = false := fun q h => by
      rw [hs7_mem_eq]; exact isLazyFree_write64_false _ _ _ _ h
    have hs7_unch : ∀ q, ¬Within (a.store + 8) 8 q → s7.mem.read8 q = m q := fun q hnw => by
      rw [hs7_mem_eq, read8_write64_outside s0.mem (a.store + 8) htime_fit _ q hnw]; exact hmem0 q
    have hs7_time : HoldsU64 (fun p => s7.mem.read8 p) (a.store + 8) (UInt64.ofNat a.timeMs).toNat := by
      rw [hs7_mem_eq]; refine ⟨by rw [UInt64.toNat_ofNat_of_lt' htimeLt]; exact htimeLt, ?_⟩
      rw [readLE_write64 s0.mem (a.store + 8) _ htime_fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htimeLt, UInt64.toNat_ofNat_of_lt' htimeLt]
    have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.store := by rw [hs7_def, hs7_regs0 (.gpr 0#5), hs6_x0]
    have hs7_x2 : s7.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (prevSlot m a) := by rw [hs7_def, hs7_regs0 (.gpr 2#5), hs6_x2]
    have hs7_x30 : s7.readReg64 (.gpr 30#5) = ret e := by rw [hs7_def, hs7_regs0 (.gpr 30#5), hs6_x30]
    -- Step 7: ldr x3, [x0, #8]
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
      rw [hprog, hs7_pc]; exact fetch_caller e.base a.preset _ s7.mem (by rw [← hprog]; exact hs7_load) 7 (by omega) (by omega) i7 (dec7 a.preset)
    obtain ⟨s8, hs8_def⟩ : ∃ x, x = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
    obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, _, hs8_x3_0, hs8_regs0⟩ :=
      step_ldr_off e.prog s7 3#5 0#5 8#64 (addr (a.store + 8)) (by decide) (by rw [hs7_x0, hadd8])
        (canRead_of_perm_mono hs7_perm hs7_lf _ _ (hcanR_of 8 (by rw [hsf]; omega)))
    have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_def, hs8_pc0, hs7_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs8_mem : s8.mem = s7.mem := by rw [hs8_def, hs8_mem0]
    have hs8_run : s8.status = .Running := by rw [hs8_def, hs8_run0, hs7_run]
    have hs8_sp : s8.sp = s0.sp := by rw [hs8_def, hs8_sp0, hs7_sp]
    have hs8_x3 : s8.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.timeMs := by
      rw [hs8_def, hs8_x3_0, hs7_mem_eq]; apply BitVec.eq_of_toNat_eq
      have hr8 : (s0.mem.write64 (addr (a.store + 8)) (BitVec.ofNat 64 a.timeMs)).read64 (addr (a.store + 8)) = BitVec.ofNat 64 a.timeMs := by
        have h := read64_toNat_eq_u64At (s0.mem.write64 (addr (a.store + 8)) (BitVec.ofNat 64 a.timeMs))
          (fun p => (s0.mem.write64 (addr (a.store + 8)) (BitVec.ofNat 64 a.timeMs)).read8 p) (fun _ => rfl) (a.store + 8)
        apply BitVec.eq_of_toNat_eq
        rw [h, readLE_write64 s0.mem (a.store + 8) _ htime_fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htimeLt]
      rw [hr8]
    have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.store := by rw [hs8_def, hs8_regs0 0#5 (by decide), hs7_x0]
    have hs8_x2 : s8.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (prevSlot m a) := by rw [hs8_def, hs8_regs0 2#5 (by decide), hs7_x2]
    have hs8_x30 : s8.readReg64 (.gpr 30#5) = ret e := by rw [hs8_def, hs8_regs0 30#5 (by decide), hs7_x30]
    -- Step 8: ldr x16, [x0, #16]
    have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
      rw [hprog, hs8_pc, hs8_mem]; exact fetch_caller e.base a.preset _ s7.mem (by rw [← hprog]; exact hs7_load) 8 (by omega) (by omega) i8 (dec8 a.preset)
    obtain ⟨s9, hs9_def⟩ : ∃ x, x = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
    obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, _, hs9_x16_0, hs9_regs0⟩ :=
      step_ldr_off e.prog s8 16#5 0#5 16#64 (addr (a.store + 16)) (by decide) (by rw [hs8_x0, hadd16])
        (by rw [hs8_mem]; exact canRead_of_perm_mono hs7_perm hs7_lf _ _ (hcanR_of 16 (by rw [hsf]; omega)))
    have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [hs9_def, hs9_pc0, hs8_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs9_mem : s9.mem = s7.mem := by rw [hs9_def, hs9_mem0, hs8_mem]
    have hs9_run : s9.status = .Running := by rw [hs9_def, hs9_run0, hs8_run]
    have hs9_sp : s9.sp = s0.sp := by rw [hs9_def, hs9_sp0, hs8_sp]
    have hs9_x16 : s9.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs9_def, hs9_x16_0, hs8_mem]; apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At_pointwise s7.mem m (a.store + 16) hgen_fit (fun j hj => by
        apply hs7_unch; unfold Within
        have hlt64 : a.store + 16 + j < 2 ^ 64 := by unfold Fits at hgen_fit; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64])]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show genesisTimeMs m a < 2 ^ 64 from u64At_lt m _)]; rfl
    have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.store := by rw [hs9_def, hs9_regs0 0#5 (by decide), hs8_x0]
    have hs9_x2 : s9.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (prevSlot m a) := by rw [hs9_def, hs9_regs0 2#5 (by decide), hs8_x2]
    have hs9_x3 : s9.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.timeMs := by rw [hs9_def, hs9_regs0 3#5 (by decide), hs8_x3]
    have hs9_x30 : s9.readReg64 (.gpr 30#5) = ret e := by rw [hs9_def, hs9_regs0 30#5 (by decide), hs8_x30]
    -- Step 9: subs x3, x3, x16
    have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
      rw [hprog, hs9_pc, hs9_mem]; exact fetch_caller e.base a.preset _ s7.mem (by rw [← hprog]; exact hs7_load) 9 (by omega) (by omega) i9 (dec9 a.preset)
    obtain ⟨s10, hs10_def⟩ : ∃ x, x = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
    obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, hs10_c0, _, hs10_x3_0, hs10_regs0⟩ := step_subs_reg e.prog s9 3#5 3#5 16#5 (by decide)
    have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by rw [hs10_def, hs10_pc0, hs9_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs10_mem : s10.mem = s7.mem := by rw [hs10_def, hs10_mem0, hs9_mem]
    have hs10_run : s10.status = .Running := by rw [hs10_def, hs10_run0, hs9_run]
    have hs10_sp : s10.sp = s0.sp := by rw [hs10_def, hs10_sp0, hs9_sp]
    have hs10_c : s10.pstate.c = true := by
      rw [hs10_def, hs10_c0, hs9_x3, hs9_x16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt htimeLt, Nat.mod_eq_of_lt (show genesisTimeMs m a < 2 ^ 64 from u64At_lt m _)]
      exact decide_eq_true hcurrLe
    have hs10_x3 : s10.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.timeMs - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs10_def, hs10_x3_0, hs9_x3, hs9_x16]
    have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr a.store := by rw [hs10_def, hs10_regs0 0#5 (by decide), hs9_x0]
    have hs10_x2 : s10.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (prevSlot m a) := by rw [hs10_def, hs10_regs0 2#5 (by decide), hs9_x2]
    have hs10_x30 : s10.readReg64 (.gpr 30#5) = ret e := by rw [hs10_def, hs10_regs0 30#5 (by decide), hs9_x30]
    -- Step 10: b.cc +0x30 (not taken)
    have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
      rw [hprog, hs10_pc, hs10_mem]; exact fetch_caller e.base a.preset _ s7.mem (by rw [← hprog]; exact hs7_load) 10 (by omega) (by omega) i10 (dec10 a.preset)
    obtain ⟨s11, hs11_def⟩ : ∃ x, x = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
    obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, _, hs11_regs0⟩ := step_bCond e.prog s10 .CC 0x30#64
    have hcc10 : ConditionHolds .CC s10.pstate = false := by simp [ConditionHolds, hs10_c]
    have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
      rw [hs11_def, hs11_pc0, hcc10]; simp only [Bool.false_eq_true, ↓reduceIte, hs10_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs11_mem : s11.mem = s7.mem := by rw [hs11_def, hs11_mem0, hs10_mem]
    have hs11_run : s11.status = .Running := by rw [hs11_def, hs11_run0, hs10_run]
    have hs11_sp : s11.sp = s0.sp := by rw [hs11_def, hs11_sp0, hs10_sp]
    have hs11_x0 : s11.readReg64 (.gpr 0#5) = addr a.store := by rw [hs11_def, hs11_regs0 (.gpr 0#5), hs10_x0]
    have hs11_x2 : s11.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (prevSlot m a) := by rw [hs11_def, hs11_regs0 (.gpr 2#5), hs10_x2]
    have hs11_x3 : s11.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.timeMs - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs11_def, hs11_regs0 (.gpr 3#5), hs10_x3]
    have hs11_x30 : s11.readReg64 (.gpr 30#5) = ret e := by rw [hs11_def, hs11_regs0 (.gpr 30#5), hs10_x30]
    -- Step 11: ldr x16, [x0, #416]
    have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
      rw [hprog, hs11_pc, hs11_mem]; exact fetch_caller e.base a.preset _ s7.mem (by rw [← hprog]; exact hs7_load) 11 (by omega) (by omega) i11 (dec11 a.preset)
    obtain ⟨s12, hs12_def⟩ : ∃ x, x = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
    obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, _, hs12_x16_0, hs12_regs0⟩ :=
      step_ldr_off e.prog s11 16#5 0#5 416#64 (addr (a.store + 416)) (by decide) (by rw [hs11_x0, hadd416])
        (by rw [hs11_mem]; exact canRead_of_perm_mono hs7_perm hs7_lf _ _ (hcanR_of 416 (by rw [hsf]; omega)))
    have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by rw [hs12_def, hs12_pc0, hs11_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs12_mem : s12.mem = s7.mem := by rw [hs12_def, hs12_mem0, hs11_mem]
    have hs12_run : s12.status = .Running := by rw [hs12_def, hs12_run0, hs11_run]
    have hs12_sp : s12.sp = s0.sp := by rw [hs12_def, hs12_sp0, hs11_sp]
    have hs12_x16 : s12.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs12_def, hs12_x16_0, hs11_mem]; apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At_pointwise s7.mem m (a.store + 416) hdur_fit (fun j hj => by
        have hlt64 : a.store + 416 + j < 2 ^ 64 := by unfold Fits at hdur_fit; omega
        apply hs7_unch <;> (unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega))]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show slotDurationMs m a < 2 ^ 64 from u64At_lt m _)]; rfl
    have hs12_x16_nz : (s12.readReg64 (.gpr 16#5) == 0#64) = false := by
      rw [hs12_x16, beq_eq_false_iff_ne]; intro h0; apply hdurNz
      have := congrArg BitVec.toNat h0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show slotDurationMs m a < 2 ^ 64 from u64At_lt m _)] at this; exact this
    have hs12_x0 : s12.readReg64 (.gpr 0#5) = addr a.store := by rw [hs12_def, hs12_regs0 0#5 (by decide), hs11_x0]
    have hs12_x2 : s12.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (prevSlot m a) := by rw [hs12_def, hs12_regs0 2#5 (by decide), hs11_x2]
    have hs12_x3 : s12.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.timeMs - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs12_def, hs12_regs0 3#5 (by decide), hs11_x3]
    have hs12_x30 : s12.readReg64 (.gpr 30#5) = ret e := by rw [hs12_def, hs12_regs0 30#5 (by decide), hs11_x30]
    -- Step 12: udiv x3, x3, x16
    have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
      rw [hprog, hs12_pc, hs12_mem]; exact fetch_caller e.base a.preset _ s7.mem (by rw [← hprog]; exact hs7_load) 12 (by omega) (by omega) i12 (dec12 a.preset)
    obtain ⟨s13, hs13_def⟩ : ∃ x, x = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
    obtain ⟨hs13_pc0, hs13_mem0, hs13_run0, hs13_sp0, _, hs13_x3_0, hs13_regs0⟩ := step_udiv e.prog s12 3#5 3#5 16#5 (by decide)
    have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 13) := by rw [hs13_def, hs13_pc0, hs12_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs13_mem : s13.mem = s7.mem := by rw [hs13_def, hs13_mem0, hs12_mem]
    have hs13_run : s13.status = .Running := by rw [hs13_def, hs13_run0, hs12_run]
    have hs13_sp : s13.sp = s0.sp := by rw [hs13_def, hs13_sp0, hs12_sp]
    have hs13_x3 : s13.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currSlot m a) := by
      rw [hs13_def, hs13_x3_0]
      simp only [hs12_x16_nz, Bool.false_eq_true, ↓reduceIte]
      rw [hs12_x3, hs12_x16]
      have hsub : (BitVec.ofNat 64 a.timeMs - BitVec.ofNat 64 (genesisTimeMs m a)).toNat = a.timeMs - genesisTimeMs m a := by
        have hle_bv : BitVec.ofNat 64 (genesisTimeMs m a) ≤ BitVec.ofNat 64 a.timeMs :=
          BitVec.le_def.mpr (by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show genesisTimeMs m a < 2 ^ 64 from u64At_lt m _),
              Nat.mod_eq_of_lt htimeLt]; exact hcurrLe)
        rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt htimeLt, Nat.mod_eq_of_lt (show genesisTimeMs m a < 2 ^ 64 from u64At_lt m _)]
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show slotDurationMs m a < 2 ^ 64 from u64At_lt m _)]; rfl
    have hs13_x0 : s13.readReg64 (.gpr 0#5) = addr a.store := by rw [hs13_def, hs13_regs0 0#5 (by decide), hs12_x0]
    have hs13_x2 : s13.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (prevSlot m a) := by rw [hs13_def, hs13_regs0 2#5 (by decide), hs12_x2]
    have hs13_x30 : s13.readReg64 (.gpr 30#5) = ret e := by rw [hs13_def, hs13_regs0 30#5 (by decide), hs12_x30]
    -- Step 13: cmp x3, x2
    have hf13 : e.prog.fetchMem s13.mem s13.pc = some i13 := by
      rw [hprog, hs13_pc, hs13_mem]; exact fetch_caller e.base a.preset _ s7.mem (by rw [← hprog]; exact hs7_load) 13 (by omega) (by omega) i13 (dec13 a.preset)
    obtain ⟨s14, hs14_def⟩ : ∃ x, x = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
    obtain ⟨hs14_pc0, hs14_mem0, hs14_run0, hs14_sp0, hs14_c0, hs14_z0, hs14_regs0⟩ := step_cmp_xzr e.prog s13 3#5 2#5
    have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 14) := by rw [hs14_def, hs14_pc0, hs13_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs14_mem : s14.mem = s7.mem := by rw [hs14_def, hs14_mem0, hs13_mem]
    have hs14_run : s14.status = .Running := by rw [hs14_def, hs14_run0, hs13_run]
    have hs14_sp : s14.sp = s0.sp := by rw [hs14_def, hs14_sp0, hs13_sp]
    have hprev_lt : prevSlot m a < 2 ^ 64 := prevSlot_lt m a
    have hcurr_lt : currSlot m a < 2 ^ 64 := currSlot_lt m a htimeLt
    have hs14_ls : ConditionHolds .LS s14.pstate = decide (currSlot m a ≤ prevSlot m a) := by
      have hc : s14.pstate.c = decide (prevSlot m a ≤ currSlot m a) := by
        rw [hs14_def, hs14_c0, hs13_x3, hs13_x2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcurr_lt, Nat.mod_eq_of_lt hprev_lt]
      have hz : s14.pstate.z = decide (BitVec.ofNat 64 (currSlot m a) = BitVec.ofNat 64 (prevSlot m a)) := by
        rw [hs14_def, hs14_z0, hs13_x3, hs13_x2]
      simp only [ConditionHolds, hc, hz]
      by_cases hle : currSlot m a ≤ prevSlot m a
      · rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
        · simp [hle, show ¬(prevSlot m a ≤ currSlot m a) by omega]
        · simp [heq']
      · have hgt : prevSlot m a ≤ currSlot m a := by omega
        have hne : BitVec.ofNat 64 (currSlot m a) ≠ BitVec.ofNat 64 (prevSlot m a) := fun h => by
          have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcurr_lt, Nat.mod_eq_of_lt hprev_lt] at this; omega
        simp [hle, hgt, hne]
    have hs14_x0 : s14.readReg64 (.gpr 0#5) = addr a.store := by rw [hs14_def, hs14_regs0 (.gpr 0#5), hs13_x0]
    have hs14_x3 : s14.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currSlot m a) := by rw [hs14_def, hs14_regs0 (.gpr 3#5), hs13_x3]
    have hs14_x30 : s14.readReg64 (.gpr 30#5) = ret e := by rw [hs14_def, hs14_regs0 (.gpr 30#5), hs13_x30]
    -- Step 14: b.ls +0x20
    have hf14 : e.prog.fetchMem s14.mem s14.pc = some i14 := by
      rw [hprog, hs14_pc, hs14_mem]; exact fetch_caller e.base a.preset _ s7.mem (by rw [← hprog]; exact hs7_load) 14 (by omega) (by omega) i14 (dec14 a.preset)
    obtain ⟨s15, hs15_def⟩ : ∃ x, x = e.prog.evalInst i14 s14 := ⟨_, rfl⟩
    obtain ⟨hs15_pc0, hs15_mem0, hs15_run0, hs15_sp0, _, hs15_regs0⟩ := step_bCond e.prog s14 .LS 0x20#64
    have hs15_mem : s15.mem = s7.mem := by rw [hs15_def, hs15_mem0, hs14_mem]
    have hs15_run : s15.status = .Running := by rw [hs15_def, hs15_run0, hs14_run]
    have hs15_sp : s15.sp = s0.sp := by rw [hs15_def, hs15_sp0, hs14_sp]
    have hs15_x30 : s15.readReg64 (.gpr 30#5) = ret e := by rw [hs15_def, hs15_regs0 (.gpr 30#5), hs14_x30]
    have hev4 : e.mkEvent i4 s4 = ⟨s4.pc, s0.sp, [⟨false, addr (a.store + 416), 8⟩], none⟩ := by
      rw [hmk]; simp [mkEv, callTarget, dataAccesses, evalAddrMode, hs4_sp, hs4_x0, hadd416]
    have hev5 : e.mkEvent i5 s5 = ⟨s5.pc, s0.sp, [], none⟩ := by rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs5_sp]
    have hev6 : e.mkEvent i6 s6 = ⟨s6.pc, s0.sp, [⟨true, addr (a.store + 8), 8⟩], none⟩ := by
      rw [hmk]; simp [mkEv, callTarget, dataAccesses, evalAddrMode, hs6_sp, hs6_x0, hadd8]
    have hev7 : e.mkEvent i7 s7 = ⟨s7.pc, s0.sp, [⟨false, addr (a.store + 8), 8⟩], none⟩ := by
      rw [hmk]; simp [mkEv, callTarget, dataAccesses, evalAddrMode, hs7_sp, hs7_x0, hadd8]
    have hev8 : e.mkEvent i8 s8 = ⟨s8.pc, s0.sp, [⟨false, addr (a.store + 16), 8⟩], none⟩ := by
      rw [hmk]; simp [mkEv, callTarget, dataAccesses, evalAddrMode, hs8_sp, hs8_x0, hadd16]
    have hev9 : e.mkEvent i9 s9 = ⟨s9.pc, s0.sp, [], none⟩ := by rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs9_sp]
    have hev10 : e.mkEvent i10 s10 = ⟨s10.pc, s0.sp, [], none⟩ := by rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs10_sp]
    have hev11 : e.mkEvent i11 s11 = ⟨s11.pc, s0.sp, [⟨false, addr (a.store + 416), 8⟩], none⟩ := by
      rw [hmk]; simp [mkEv, callTarget, dataAccesses, evalAddrMode, hs11_sp, hs11_x0, hadd416]
    have hev12 : e.mkEvent i12 s12 = ⟨s12.pc, s0.sp, [], none⟩ := by rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs12_sp]
    have hev13 : e.mkEvent i13 s13 = ⟨s13.pc, s0.sp, [], none⟩ := by rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs13_sp]
    have hev14 : e.mkEvent i14 s14 = ⟨s14.pc, s0.sp, [], none⟩ := by rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs14_sp]
    let evs15 := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
      e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8,
      e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11, e.mkEvent i12 s12,
      e.mkEvent i13 s13, e.mkEvent i14 s14]
    have hwrap15 : ∀ f evsTail, DWalk e.prog e.mkEvent 0 s15 f evsTail →
        DWalk e.prog e.mkEvent 0 e.state f (evs15 ++ evsTail) := fun f evsTail ht => by
      refine dwalk_flat_step_eq hrun0 hf0 rfl rfl hs1_def ?_
      refine dwalk_flat_step_eq hs1_run hf1 rfl rfl hs2_def ?_
      refine dwalk_flat_step_eq hs2_run hf2 rfl rfl hs3_def ?_
      refine dwalk_flat_step_eq hs3_run hf3 rfl rfl hs4_def ?_
      refine dwalk_flat_step_eq hs4_run hf4 rfl rfl hs5_def ?_
      refine dwalk_flat_step_eq hs5_run hf5 rfl rfl hs6_def ?_
      refine dwalk_flat_step_eq hs6_run hf6 rfl rfl hs7_def ?_
      refine dwalk_flat_step_eq hs7_run hf7 rfl rfl hs8_def ?_
      refine dwalk_flat_step_eq hs8_run hf8 rfl rfl hs9_def ?_
      refine dwalk_flat_step_eq hs9_run hf9 rfl rfl hs10_def ?_
      refine dwalk_flat_step_eq hs10_run hf10 rfl rfl hs11_def ?_
      refine dwalk_flat_step_eq hs11_run hf11 rfl rfl hs12_def ?_
      refine dwalk_flat_step_eq hs12_run hf12 rfl rfl hs13_def ?_
      refine dwalk_flat_step_eq hs13_run hf13 rfl rfl hs14_def ?_
      exact dwalk_flat_step_eq hs14_run hf14 rfl rfl hs15_def ht
    by_cases hnew : prevSlot m a < currSlot m a
    · have hls_false : ConditionHolds .LS s14.pstate = false := by rw [hs14_ls]; exact decide_eq_false (by omega)
      have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
        rw [hs15_def, hs15_pc0, hls_false]; simp only [Bool.false_eq_true, ↓reduceIte, hs14_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs15_x0 : s15.readReg64 (.gpr 0#5) = addr a.store := by rw [hs15_def, hs15_regs0 (.gpr 0#5), hs14_x0]
      have hs15_x3 : s15.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currSlot m a) := by rw [hs15_def, hs15_regs0 (.gpr 3#5), hs14_x3]
      have hs15_x30 : s15.readReg64 (.gpr 30#5) = ret e := by rw [hs15_def, hs15_regs0 (.gpr 30#5), hs14_x30]
      -- Step 15: stp xzr, xzr, [x0, #184]
      have hf15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
        rw [hprog, hs15_pc, hs15_mem]; exact fetch_caller e.base a.preset _ s7.mem (by rw [← hprog]; exact hs7_load) 15 (by omega) (by omega) i15 (dec15 a.preset)
      obtain ⟨s16, hs16_def⟩ : ∃ x, x = e.prog.evalInst i15 s15 := ⟨_, rfl⟩
      obtain ⟨hs16_pc0, hs16_mem0, hs16_run0, hs16_sp0, _, hs16_regs0⟩ :=
        step_stp_off e.prog s15 .xzr .xzr 0#5 184#64 (addr (a.store + 184)) (by rw [hs15_x0, hadd184])
          (by rw [hs15_mem, canWrite_of_perm_eq hs7_perm]; exact hcanW_pbr 184 (Or.inl rfl))
          (by rw [hs15_mem, hadd192, canWrite_of_perm_eq hs7_perm]; exact hcanW_pbr 192 (Or.inr (Or.inl rfl)))
      have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 (4 * 16) := by rw [hs16_def, hs16_pc0, hs15_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs16_mem_eq : s16.mem = (s7.mem.write64 (addr (a.store + 184)) 0#64).write64 (addr (a.store + 192)) 0#64 := by
        rw [hs16_def, hs16_mem0, hs15_mem, hadd192]; rfl
      have hfit184 : a.store + 184 + 32 ≤ 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega
      have hs16_load : e.prog.CodeLoaded s16.mem := by
        rw [hs16_mem_eq]
        have hd := hdisj_caller 184 32 (by rw [hsf]; omega) hw184_spec
        have hs16a : e.prog.CodeLoaded (s7.mem.write64 (addr (a.store + 184 + 0)) 0#64) :=
          codeLoaded_write64_outside (a := a.store + 184) (len := 32) hfit184 (off := 0) (by omega) hs7_load _ hd
        have hs16a' : e.prog.CodeLoaded (s7.mem.write64 (addr (a.store + 184)) 0#64) := by simpa only [Nat.add_zero] using hs16a
        have hs16b : e.prog.CodeLoaded ((s7.mem.write64 (addr (a.store + 184)) 0#64).write64 (addr (a.store + 184 + 8)) 0#64) :=
          codeLoaded_write64_outside (a := a.store + 184) (len := 32) hfit184 (off := 8) (by omega) hs16a' _ hd
        simpa only [Nat.add_assoc] using hs16b
      have hs16_cload : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded s16.mem := by
        rw [hs16_mem_eq]
        have hd : ∀ q, Within (a.store + 184) 32 q →
            ¬Within calleeBase.toNat (Arm64.Program.ofWords calleeBase ucWords.toList).code.length q := fun q hq hw => by
          have hlen : (Arm64.Program.ofWords calleeBase ucWords.toList).code.length = 92 := by rw [ofWords_code_length, Array.length_toList]; decide
          exact hdisj_callee 184 32 hw184_spec q hq (by rw [hlen] at hw; exact hw)
        have hs16a : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded (s7.mem.write64 (addr (a.store + 184 + 0)) 0#64) :=
          codeLoaded_write64_outside (a := a.store + 184) (len := 32) hfit184 (off := 0) (by omega) hs7_cload _ hd
        have hs16a' : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded (s7.mem.write64 (addr (a.store + 184)) 0#64) := by
          simpa only [Nat.add_zero] using hs16a
        have hs16b : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded
            ((s7.mem.write64 (addr (a.store + 184)) 0#64).write64 (addr (a.store + 184 + 8)) 0#64) :=
          codeLoaded_write64_outside (a := a.store + 184) (len := 32) hfit184 (off := 8) (by omega) hs16a' _ hd
        simpa only [Nat.add_assoc] using hs16b
      have hs16_perm : ∀ q, s16.mem.perm q = s0.mem.perm q := fun q => by rw [hs16_mem_eq, perm_write64, perm_write64, hs7_perm]
      have hs16_lf : ∀ q, s0.mem.isLazyFree q = false → s16.mem.isLazyFree q = false := fun q h => by
        rw [hs16_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs7_lf q h))
      have hs16_run : s16.status = .Running := by rw [hs16_def, hs16_run0, hs15_run]
      have hs16_sp : s16.sp = s0.sp := by rw [hs16_def, hs16_sp0, hs15_sp]
      have hs16_x0 : s16.readReg64 (.gpr 0#5) = addr a.store := by rw [hs16_def, hs16_regs0 (.gpr 0#5), hs15_x0]
      have hs16_x3 : s16.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currSlot m a) := by rw [hs16_def, hs16_regs0 (.gpr 3#5), hs15_x3]
      have hs16_x30 : s16.readReg64 (.gpr 30#5) = ret e := by rw [hs16_def, hs16_regs0 (.gpr 30#5), hs15_x30]
      -- Step 16: stp xzr, xzr, [x0, #200]
      have hf16 : e.prog.fetchMem s16.mem s16.pc = some i16 := by
        rw [hprog, hs16_pc]; exact fetch_caller e.base a.preset _ s16.mem (by rw [← hprog]; exact hs16_load) 16 (by omega) (by omega) i16 (dec16 a.preset)
      obtain ⟨s17, hs17_def⟩ : ∃ x, x = e.prog.evalInst i16 s16 := ⟨_, rfl⟩
      obtain ⟨hs17_pc0, hs17_mem0, hs17_run0, hs17_sp0, _, hs17_regs0⟩ :=
        step_stp_off e.prog s16 .xzr .xzr 0#5 200#64 (addr (a.store + 200)) (by rw [hs16_x0, hadd200])
          (by rw [canWrite_of_perm_eq hs16_perm]; exact hcanW_pbr 200 (Or.inr (Or.inr (Or.inl rfl))))
          (by rw [hadd208, canWrite_of_perm_eq hs16_perm]; exact hcanW_pbr 208 (Or.inr (Or.inr (Or.inr rfl))))
      have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 (4 * 17) := by rw [hs17_def, hs17_pc0, hs16_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs17_mem_eq : s17.mem = (s16.mem.write64 (addr (a.store + 200)) 0#64).write64 (addr (a.store + 208)) 0#64 := by
        rw [hs17_def, hs17_mem0, hadd208]; rfl
      have hs17_load : e.prog.CodeLoaded s17.mem := by
        rw [hs17_mem_eq]
        have hd := hdisj_caller 184 32 (by rw [hsf]; omega) hw184_spec
        have hs17a : e.prog.CodeLoaded (s16.mem.write64 (addr (a.store + 184 + 16)) 0#64) :=
          codeLoaded_write64_outside (a := a.store + 184) (len := 32) hfit184 (off := 16) (by omega) hs16_load _ hd
        have hs17a' : e.prog.CodeLoaded (s16.mem.write64 (addr (a.store + 200)) 0#64) := by
          simpa only [Nat.add_assoc] using hs17a
        have hs17b : e.prog.CodeLoaded ((s16.mem.write64 (addr (a.store + 200)) 0#64).write64 (addr (a.store + 184 + 24)) 0#64) :=
          codeLoaded_write64_outside (a := a.store + 184) (len := 32) hfit184 (off := 24) (by omega) hs17a' _ hd
        simpa only [Nat.add_assoc] using hs17b
      have hs17_cload : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded s17.mem := by
        rw [hs17_mem_eq]
        have hd : ∀ q, Within (a.store + 184) 32 q →
            ¬Within calleeBase.toNat (Arm64.Program.ofWords calleeBase ucWords.toList).code.length q := fun q hq hw => by
          have hlen : (Arm64.Program.ofWords calleeBase ucWords.toList).code.length = 92 := by rw [ofWords_code_length, Array.length_toList]; decide
          exact hdisj_callee 184 32 hw184_spec q hq (by rw [hlen] at hw; exact hw)
        have hs17a : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded (s16.mem.write64 (addr (a.store + 184 + 16)) 0#64) :=
          codeLoaded_write64_outside (a := a.store + 184) (len := 32) hfit184 (off := 16) (by omega) hs16_cload _ hd
        have hs17a' : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded (s16.mem.write64 (addr (a.store + 200)) 0#64) := by
          simpa only [Nat.add_assoc] using hs17a
        have hs17b : (Arm64.Program.ofWords calleeBase ucWords.toList).CodeLoaded
            ((s16.mem.write64 (addr (a.store + 200)) 0#64).write64 (addr (a.store + 184 + 24)) 0#64) :=
          codeLoaded_write64_outside (a := a.store + 184) (len := 32) hfit184 (off := 24) (by omega) hs17a' _ hd
        simpa only [Nat.add_assoc] using hs17b
      have hs17_perm : ∀ q, s17.mem.perm q = s0.mem.perm q := fun q => by rw [hs17_mem_eq, perm_write64, perm_write64, hs16_perm]
      have hs17_lf : ∀ q, s0.mem.isLazyFree q = false → s17.mem.isLazyFree q = false := fun q h => by
        rw [hs17_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs16_lf q h))
      have hs17_run : s17.status = .Running := by rw [hs17_def, hs17_run0, hs16_run]
      have hs17_sp : s17.sp = s0.sp := by rw [hs17_def, hs17_sp0, hs16_sp]
      have hs17_unch : ∀ q, ¬Within (a.store + 8) 8 q → ¬Within (a.store + 184) 32 q → s17.mem.read8 q = m q := fun q hn8 hn32 => by
        have hn184 : ¬Within (a.store + 184) 8 q := fun h => hn32 (by unfold Within at h ⊢; omega)
        have hn192 : ¬Within (a.store + 192) 8 q := fun h => hn32 (by unfold Within at h ⊢; omega)
        have hn200 : ¬Within (a.store + 200) 8 q := fun h => hn32 (by unfold Within at h ⊢; omega)
        have hn208 : ¬Within (a.store + 208) 8 q := fun h => hn32 (by unfold Within at h ⊢; omega)
        rw [hs17_mem_eq, read8_write64_outside _ (a.store + 208) (by unfold Fits at hpbr_fit ⊢; omega) _ q hn208,
          read8_write64_outside _ (a.store + 200) (by unfold Fits at hpbr_fit ⊢; omega) _ q hn200,
          hs16_mem_eq, read8_write64_outside _ (a.store + 192) (by unfold Fits at hpbr_fit ⊢; omega) _ q hn192,
          read8_write64_outside _ (a.store + 184) (by unfold Fits at hpbr_fit ⊢; omega) _ q hn184,
          hs7_unch q hn8]
      have hs17_time : HoldsU64 (fun p => s17.mem.read8 p) (a.store + 8) (UInt64.ofNat a.timeMs).toNat := by
        have hpt : ∀ j < 8, s17.mem.read8 (addr (a.store + 8 + j)) = s7.mem.read8 (addr (a.store + 8 + j)) := fun j hj => by
          have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at htime_fit; omega
          have hn184 : ¬Within (a.store + 184) 8 (addr (a.store + 8 + j)) := by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
          have hn192 : ¬Within (a.store + 192) 8 (addr (a.store + 8 + j)) := by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
          have hn200 : ¬Within (a.store + 200) 8 (addr (a.store + 8 + j)) := by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
          have hn208 : ¬Within (a.store + 208) 8 (addr (a.store + 8 + j)) := by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
          rw [hs17_mem_eq, read8_write64_outside _ _ (by unfold Fits at hpbr_fit ⊢; omega) _ _ hn208,
            read8_write64_outside _ _ (by unfold Fits at hpbr_fit ⊢; omega) _ _ hn200,
            hs16_mem_eq, read8_write64_outside _ _ (by unfold Fits at hpbr_fit ⊢; omega) _ _ hn192,
            read8_write64_outside _ _ (by unfold Fits at hpbr_fit ⊢; omega) _ _ hn184]
        refine ⟨hs7_time.1, ?_⟩
        have hu := u64At_of_read8_eq (fun p => s17.mem.read8 p) (fun p => s7.mem.read8 p) (a.store + 8) hpt
        refine Eq.trans ?_ hs7_time.2; rw [← hu]
      have hs17_pbr : HoldsRoot (fun p => s17.mem.read8 p) (a.store + 184) (Vector.replicate 32 0) := by
        rw [holdsRoot_zero_iff]; intro i hi
        change s17.mem.read8 (addr (a.store + 184 + i)) = 0#8
        have hlt64 : a.store + 184 + i < 2 ^ 64 := by unfold Fits at hpbr_fit; omega
        by_cases h1 : i < 8
        · have hn208 : ¬Within (a.store + 208) 8 (addr (a.store + 184 + i)) := by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
          have hn200 : ¬Within (a.store + 200) 8 (addr (a.store + 184 + i)) := by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
          have hn192 : ¬Within (a.store + 192) 8 (addr (a.store + 184 + i)) := by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
          rw [hs17_mem_eq, read8_write64_outside _ _ (by unfold Fits at hpbr_fit ⊢; omega) _ _ hn208,
            read8_write64_outside _ _ (by unfold Fits at hpbr_fit ⊢; omega) _ _ hn200,
            hs16_mem_eq, read8_write64_outside _ _ (by unfold Fits at hpbr_fit ⊢; omega) _ _ hn192,
            read8_write64_byte _ _ (by unfold Fits at hpbr_fit ⊢; omega) 0#64 i h1]
          simp
        · by_cases h2 : i < 16
          · have hn208 : ¬Within (a.store + 208) 8 (addr (a.store + 184 + i)) := by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
            have hn200 : ¬Within (a.store + 200) 8 (addr (a.store + 184 + i)) := by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
            rw [hs17_mem_eq, read8_write64_outside _ _ (by unfold Fits at hpbr_fit ⊢; omega) _ _ hn208,
              read8_write64_outside _ _ (by unfold Fits at hpbr_fit ⊢; omega) _ _ hn200,
              hs16_mem_eq, show a.store + 184 + i = a.store + 192 + (i - 8) by omega,
              read8_write64_byte _ _ (by unfold Fits at hpbr_fit ⊢; omega) 0#64 (i - 8) (by omega)]
            simp
          · by_cases h3 : i < 24
            · have hn208 : ¬Within (a.store + 208) 8 (addr (a.store + 184 + i)) := by unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
              rw [hs17_mem_eq, read8_write64_outside _ _ (by unfold Fits at hpbr_fit ⊢; omega) _ _ hn208,
                show a.store + 184 + i = a.store + 200 + (i - 16) by omega,
                read8_write64_byte _ _ (by unfold Fits at hpbr_fit ⊢; omega) 0#64 (i - 16) (by omega)]
              simp
            · rw [hs17_mem_eq, show a.store + 184 + i = a.store + 208 + (i - 24) by omega,
                read8_write64_byte _ _ (by unfold Fits at hpbr_fit ⊢; omega) 0#64 (i - 24) (by omega)]
              simp
      have hs17_x0 : s17.readReg64 (.gpr 0#5) = addr a.store := by rw [hs17_def, hs17_regs0 (.gpr 0#5), hs16_x0]
      have hs17_x3 : s17.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (currSlot m a) := by rw [hs17_def, hs17_regs0 (.gpr 3#5), hs16_x3]
      have hs17_x30 : s17.readReg64 (.gpr 30#5) = ret e := by rw [hs17_def, hs17_regs0 (.gpr 30#5), hs16_x30]
      -- Step 17: tst x3, #mask
      have hf17 : e.prog.fetchMem s17.mem s17.pc = some (i17 a.preset) := by
        rw [hprog, hs17_pc]; exact fetch_caller e.base a.preset _ s17.mem (by rw [← hprog]; exact hs17_load) 17 (by omega) (by omega) (i17 a.preset) (dec17 a.preset)
      obtain ⟨s18, hs18_def⟩ : ∃ x, x = e.prog.evalInst (i17 a.preset) s17 := ⟨_, rfl⟩
      obtain ⟨hs18_pc0, hs18_mem0, hs18_run0, hs18_sp0, hs18_z0, hs18_regs0⟩ :=
        step_ands_imm_xzr e.prog s17 3#5 (if a.preset = .mainnet then 31#64 else 7#64)
      have hs18_pc : s18.pc = e.base + BitVec.ofNat 64 (4 * 18) := by rw [hs18_def, hs18_pc0, hs17_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hs18_mem : s18.mem = s17.mem := by rw [hs18_def, hs18_mem0]
      have hs18_run : s18.status = .Running := by rw [hs18_def, hs18_run0, hs17_run]
      have hs18_sp : s18.sp = s0.sp := by rw [hs18_def, hs18_sp0, hs17_sp]
      have hs18_z : s18.pstate.z = decide (currSlot m a % slotsPerEpoch a.preset = 0) := by
        rw [hs18_def, hs18_z0, hs17_x3]; exact ands_mask_eq_mod_zero (currSlot m a) a.preset hcurr_lt
      have hs18_x0 : s18.readReg64 (.gpr 0#5) = addr a.store := by rw [hs18_def, hs18_regs0 (.gpr 0#5), hs17_x0]
      have hs18_x30 : s18.readReg64 (.gpr 30#5) = ret e := by rw [hs18_def, hs18_regs0 (.gpr 30#5), hs17_x30]
      -- Step 18: b.ne +0x10
      have hf18 : e.prog.fetchMem s18.mem s18.pc = some i18 := by
        rw [hprog, hs18_pc, hs18_mem]; exact fetch_caller e.base a.preset _ s17.mem (by rw [← hprog]; exact hs17_load) 18 (by omega) (by omega) i18 (dec18 a.preset)
      obtain ⟨s19, hs19_def⟩ : ∃ x, x = e.prog.evalInst i18 s18 := ⟨_, rfl⟩
      obtain ⟨hs19_pc0, hs19_mem0, hs19_run0, hs19_sp0, _, hs19_regs0⟩ := step_bCond e.prog s18 .NE 0x10#64
      have hs19_mem : s19.mem = s17.mem := by rw [hs19_def, hs19_mem0, hs18_mem]
      have hs19_run : s19.status = .Running := by rw [hs19_def, hs19_run0, hs18_run]
      have hs19_sp : s19.sp = s0.sp := by rw [hs19_def, hs19_sp0, hs18_sp]
      have hs19_x0 : s19.readReg64 (.gpr 0#5) = addr a.store := by rw [hs19_def, hs19_regs0 (.gpr 0#5), hs18_x0]
      have hs19_x30 : s19.readReg64 (.gpr 30#5) = ret e := by rw [hs19_def, hs19_regs0 (.gpr 30#5), hs18_x30]
      have hs19_saved : ∀ k, 19 ≤ k → k ≤ 29 → s19.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk_cases : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
        have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        dsimp only [argReg]
        rw [hs19_def, hs19_regs0 _, hs18_def, hs18_regs0 _, hs17_def, hs17_regs0 _, hs16_def, hs16_regs0 _,
          hs15_def, hs15_regs0 _, hs14_def, hs14_regs0 _, hs13_def, hs13_regs0 _ hne3,
          hs12_def, hs12_regs0 _ hne16, hs11_def, hs11_regs0 _, hs10_def, hs10_regs0 _ hne3,
          hs9_def, hs9_regs0 _ hne16, hs8_def, hs8_regs0 _ hne3, hs7_def, hs7_regs0 _,
          hs6_def, hs6_regs0 _ hne2, hs5_def, hs5_regs0 _ hne16, hs4_def, hs4_regs0 _,
          hs3_def, hs3_regs0 _ hne2, hs2_def, hs2_regs0 _ hne16, hs1_def, hs1_regs0 _ hne2]
      have hs19_x18 : s19.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
        dsimp only [argReg]
        rw [hs19_def, hs19_regs0 _, hs18_def, hs18_regs0 _, hs17_def, hs17_regs0 _, hs16_def, hs16_regs0 _,
          hs15_def, hs15_regs0 _, hs14_def, hs14_regs0 _, hs13_def, hs13_regs0 _ (by decide),
          hs12_def, hs12_regs0 _ (by decide), hs11_def, hs11_regs0 _, hs10_def, hs10_regs0 _ (by decide),
          hs9_def, hs9_regs0 _ (by decide), hs8_def, hs8_regs0 _ (by decide), hs7_def, hs7_regs0 _,
          hs6_def, hs6_regs0 _ (by decide), hs5_def, hs5_regs0 _ (by decide), hs4_def, hs4_regs0 _,
          hs3_def, hs3_regs0 _ (by decide), hs2_def, hs2_regs0 _ (by decide), hs1_def, hs1_regs0 _ (by decide)]
      have hev15 : e.mkEvent i15 s15 = ⟨s15.pc, s0.sp, [⟨true, addr (a.store + 184), 8⟩, ⟨true, addr (a.store + 192), 8⟩], none⟩ := by
        rw [hmk]; simp [mkEv, callTarget, dataAccesses, evalAddrMode, hs15_sp, hs15_x0, hadd184, hadd192]
      have hev16 : e.mkEvent i16 s16 = ⟨s16.pc, s0.sp, [⟨true, addr (a.store + 200), 8⟩, ⟨true, addr (a.store + 208), 8⟩], none⟩ := by
        rw [hmk]; simp [mkEv, callTarget, dataAccesses, evalAddrMode, hs16_sp, hs16_x0, hadd200, hadd208]
      have hev17 : e.mkEvent (i17 a.preset) s17 = ⟨s17.pc, s0.sp, [], none⟩ := by
        rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs17_sp]
      have hev18 : e.mkEvent i18 s18 = ⟨s18.pc, s0.sp, [], none⟩ := by
        rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs18_sp]
      let evs19 := evs15 ++ [e.mkEvent i15 s15, e.mkEvent i16 s16, e.mkEvent (i17 a.preset) s17, e.mkEvent i18 s18]
      have hevs19_flat : evs19.flatMap Event.accesses = acc1 ++ acc2 ++ acc3 := by
        simp [evs19, evs15, acc1, acc2, acc3, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10,
          hev11, hev12, hev13, hev14, hev15, hev16, hev17, hev18]
      have hevs19_len : evs19.length = 19 := by simp [evs19, evs15]
      have hevs19_targ : ∀ ev ∈ evs19, ev.target = none := fun ev hev => by
        simp only [evs19, evs15, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          (rfl | rfl | rfl | rfl) <;>
          simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14,
            hev15, hev16, hev17, hev18]
      have hevs19_low : ∀ ev ∈ evs19, ev.low = e.state.sp := fun ev hev => by
        simp only [evs19, evs15, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          (rfl | rfl | rfl | rfl) <;>
          simp [s0, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14,
            hev15, hev16, hev17, hev18]
      have hwrap19 : ∀ f evsTail, DWalk e.prog e.mkEvent 0 s19 f evsTail →
          DWalk e.prog e.mkEvent 0 e.state f (evs19 ++ evsTail) := fun f evsTail ht => by
        dsimp only [evs19]; rw [List.append_assoc]; apply hwrap15
        refine dwalk_flat_step_eq hs15_run hf15 rfl rfl hs16_def ?_
        refine dwalk_flat_step_eq hs16_run hf16 rfl rfl hs17_def ?_
        refine dwalk_flat_step_eq hs17_run hf17 rfl rfl hs18_def ?_
        exact dwalk_flat_step_eq hs18_run hf18 rfl rfl hs19_def ht
      by_cases hmod0 : currSlot m a % slotsPerEpoch a.preset = 0
      · -- Branch 4: `prevSlot < currSlot` and `currSlot % slotsPerEpoch = 0` (`eval_fn_mod0`)
        have hne_false : ConditionHolds .NE s18.pstate = false := by simp [ConditionHolds, hs18_z, hmod0]
        have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 (4 * 19) := by
          rw [hs19_def, hs19_pc0, hne_false]; simp only [Bool.false_eq_true, ↓reduceIte, hs18_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        obtain ⟨f, evs, hwalk, hguar, hret, hflat, hlen, htarg, hlow⟩ :=
          eval_fn_mod0 e m a calleeBase hprog htext hmk heo hreach hcAlign hcFit hcLoad hcApart hadm
            hstore8 hstoreFit htimeLt hprev_le hcurrLe hdurNz hnew hmod0 s19 evs19 hs19_run hs19_pc hs19_sp
            hs19_x0 hs19_x30 hs19_saved hs19_x18 (by rw [hs19_mem]; exact hs17_load) (by rw [hs19_mem]; exact hs17_cload)
            (by rw [hs19_mem]; exact hs17_perm) (by rw [hs19_mem]; exact hs17_lf)
            (by rw [hs19_mem]; exact hs17_unch) (by rw [hs19_mem]; exact hs17_time) (by rw [hs19_mem]; exact hs17_pbr)
            (by simpa [acc1, acc2, acc3] using hevs19_flat) hevs19_len hevs19_targ hevs19_low hwrap19
        refine ⟨f, evs, hwalk, hguar, hret, ?_, ?_, htarg, hlow⟩
        · simp only [hunder, hnew, hmod0, ne_eq, not_true_eq_false, ↓reduceIte]; dsimp only [acc1, acc2, acc3] at hflat ⊢; exact hflat
        · simp only [hunder, hnew, hmod0, ne_eq, not_true_eq_false, ↓reduceIte]; exact hlen
      · -- Branch 3: `prevSlot < currSlot` and `currSlot % slotsPerEpoch ≠ 0`
        have hne_true : ConditionHolds .NE s18.pstate = true := by simp [ConditionHolds, hs18_z, hmod0]
        have hs19_pc : s19.pc = e.base + BitVec.ofNat 64 (4 * 22) := by
          rw [hs19_def, hs19_pc0, hne_true]; simp only [↓reduceIte, hs18_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
        have hf19 : e.prog.fetchMem s19.mem s19.pc = some i22 := by
          rw [hprog, hs19_pc, hs19_mem]; exact fetch_caller e.base a.preset _ s17.mem (by rw [← hprog]; exact hs17_load) 22 (by omega) (by omega) i22 (dec22 a.preset)
        obtain ⟨f, hf_def⟩ : ∃ x, x = e.prog.evalInst i22 s19 := ⟨_, rfl⟩
        obtain ⟨hf_pc0, hf_mem0, hf_run0, hf_sp0, hf_regs0⟩ := step_ret e.prog s19
        let evs := evs19 ++ [e.mkEvent i22 s19]
        have hev19 : e.mkEvent i22 s19 = ⟨s19.pc, s0.sp, [], none⟩ := by rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs19_sp]
        have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
          apply hwrap19; rw [hf_def]; exact DWalk.last hs19_run hf19 rfl (by rw [hf_run0, hs19_run])
        have hflat : evs.flatMap Event.accesses = acc1 ++ acc2 ++ acc3 := by
          dsimp only [evs]; rw [List.flatMap_append, hevs19_flat, List.flatMap_singleton, hev19]; simp
        have hlen : evs.length = 20 := by dsimp only [evs]; rw [List.length_append, hevs19_len]; rfl
        have htarg : ∀ ev ∈ evs, ev.target = none := fun ev hev => by
          rcases List.mem_append.mp hev with h1 | h1
          · exact hevs19_targ ev h1
          · simp only [List.mem_singleton] at h1; rw [h1, hev19]
        have hlow : ∀ ev ∈ evs, ev.low = e.state.sp := fun ev hev => by
          rcases List.mem_append.mp hev with h1 | h1
          · exact hevs19_low ev h1
          · simp only [List.mem_singleton] at h1; rw [h1, hev19]
        have hf_mem_eq : f.mem = s17.mem := by rw [hf_def, hf_mem0, hs19_mem]
        have hres : spec.result m a (project e f evs).status (project e f evs).after := by
          dsimp only [spec, OnTickPerSlot.spec, project]; unfold OnTickPerSlot.result
          obtain ⟨st, hst_eq, hst_t, hst_p, hst_j, hst_f⟩ := ref_ok_fields htimeLt hprev_le hcurrLe hdurNz
          rw [hst_eq]; dsimp only; rw [hst_t, hst_p, hst_j, hst_f]
          simp only [hnew, hmod0, and_false, ↓reduceIte]
          refine ⟨by rw [hf_mem_eq]; exact hs17_time, by rw [hf_mem_eq]; exact hs17_pbr, ?_, ?_⟩
          · rw [UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]; intro i hi
            have hcb : UpdateCheckpoints.CHECKPOINT_BYTES = 40 := rfl; rw [hcb] at hi
            unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET
            have hlt64 : a.store + 24 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega
            rw [hf_mem_eq]; apply hs17_unch
            · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
            · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
          · rw [UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]; intro i hi
            have hcb : UpdateCheckpoints.CHECKPOINT_BYTES = 40 := rfl; rw [hcb] at hi
            unfold STORE_FINALIZED_CHECKPOINT_OFFSET UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET
            have hlt64 : a.store + 64 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega
            rw [hf_mem_eq]; apply hs17_unch
            · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
            · unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
        have hret : Returned e f := ⟨by rw [hf_def, hf_pc0, hs19_x30], by rw [hf_def, hf_sp0, hs19_sp],
          fun k hk1 hk2 => by rw [hf_def, hf_regs0 _, hs19_saved k hk1 hk2], by rw [hf_def, hf_regs0 _, hs19_x18]⟩
        have hcalls := calls_eq_nil_of_all e evs htarg
        have hstk := stackUse_eq_zero_of_sp e evs hlow
        have hreads_in : ∀ p ∈ (project e f evs).reads, spec.readable m a p := by
          intro p hp; dsimp only [project, dataBytes] at hp
          have hm := (List.mem_filter.mp hp).1; rw [hflat] at hm
          simp only [acc1, acc2, acc3, List.mem_flatMap, List.mem_filter, List.mem_append] at hm
          rcases hm with ⟨da, hda_mem, hda_addr⟩
          have h_in8 : ∀ {off} (hoff : off + 8 ≤ STORE_FIXED), da = ⟨false, addr (a.store + off), 8⟩ → spec.readable m a p := by
            intro off hoff hda; rw [hsf] at hoff; subst hda; rcases List.mem_map.mp hda_addr with ⟨j, hj, rfl⟩
            have hj8 : j < 8 := by simpa using List.mem_range.mp hj
            have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; omega
            rw [addr_add_nat (a.store + off) j hlt64]
            change a.store ≤ (addr (a.store + off + j)).toNat ∧ (addr (a.store + off + j)).toNat < a.store + STORE_FIXED
            simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
            rw [hsf]; exact ⟨by omega, by omega⟩
          rcases hda_mem.1 with (h1 | h1) | h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl <;> exact h_in8 (by rw [hsf]; omega) rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl
            · exact h_in8 (by rw [hsf]; omega) rfl
            · cases hda_mem.2
            · exact h_in8 (by rw [hsf]; omega) rfl
            · exact h_in8 (by rw [hsf]; omega) rfl
            · exact h_in8 (by rw [hsf]; omega) rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl <;> cases hda_mem.2
        have hwrites_in : ∀ p ∈ (project e f evs).writes, spec.writable m a p := by
          intro p hp; dsimp only [project, dataBytes] at hp
          have hm := (List.mem_filter.mp hp).1; rw [hflat] at hm
          simp only [acc1, acc2, acc3, List.mem_flatMap, List.mem_filter, List.mem_append] at hm
          rcases hm with ⟨da, hda_mem, hda_addr⟩
          have h_w8 : da = ⟨true, addr (a.store + 8), 8⟩ → spec.writable m a p := by
            intro hda; subst hda; rcases List.mem_map.mp hda_addr with ⟨j, hj, rfl⟩
            have hj8 : j < 8 := by simpa using List.mem_range.mp hj
            have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at htime_fit; omega
            rw [addr_add_nat (a.store + 8) j hlt64]
            exact Or.inl (by
              change Within (a.store + STORE_TIME_MS_OFFSET) 8 (addr (a.store + 8 + j))
              unfold Within STORE_TIME_MS_OFFSET
              simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
              exact ⟨by omega, by omega⟩)
          have h_wp : ∀ {off}, (off = 184 ∨ off = 192 ∨ off = 200 ∨ off = 208) →
              da = ⟨true, addr (a.store + off), 8⟩ → spec.writable m a p := by
            intro off hoff hda; subst hda; rcases List.mem_map.mp hda_addr with ⟨j, hj, rfl⟩
            have hj8 : j < 8 := by simpa using List.mem_range.mp hj
            have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hpbr_fit; rcases hoff with rfl | rfl | rfl | rfl <;> omega
            rw [addr_add_nat (a.store + off) j hlt64]
            exact Or.inr (Or.inr (by
              change Within (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) PROPOSER_BOOST_ROOT_BYTES (addr (a.store + off + j))
              unfold Within STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES
              simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
              rcases hoff with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩))
          rcases hda_mem.1 with (h1 | h1) | h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl <;> cases hda_mem.2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl
            · cases hda_mem.2
            · exact h_w8 rfl
            · cases hda_mem.2
            · cases hda_mem.2
            · cases hda_mem.2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl
            · exact h_wp (Or.inl rfl) rfl
            · exact h_wp (Or.inr (Or.inl rfl)) rfl
            · exact h_wp (Or.inr (Or.inr (Or.inl rfl))) rfl
            · exact h_wp (Or.inr (Or.inr (Or.inr rfl))) rfl
        refine ⟨f, evs, hwalk, ⟨hres, fun p hp => Or.inl (hwrites_in p hp), fun p hp => Or.inl (hreads_in p hp),
          fun p hnw _ _ => by dsimp only [project]; rw [hf_mem_eq]; exact hs17_unch p (fun hw => hnw (Or.inl hw)) (fun hw => hnw (Or.inr (Or.inr hw))),
          fun _ p hst => False.elim hst, (fun _ => rfl),
          (fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc),
          (by dsimp only [project]; rw [hstk]; dsimp only [spec, Spec.stackBound, OnTickPerSlot.spec, stackBytes]; omega),
          (by dsimp only [project, stepBound]; rw [hlen]; omega), rfl⟩,
          hret, ?_, ?_, htarg, hlow⟩
        · simp only [hunder, hnew, hmod0, ne_eq, not_false_eq_true, ↓reduceIte]; exact hflat
        · simp only [hunder, hnew, hmod0, ne_eq, not_false_eq_true, ↓reduceIte]; exact hlen
    · -- Branch 2: `¬(prevSlot < currSlot)`
      have hls_true : ConditionHolds .LS s14.pstate = true := by rw [hs14_ls]; exact decide_eq_true (by omega)
      have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * 22) := by
        rw [hs15_def, hs15_pc0, hls_true]; simp only [↓reduceIte, hs14_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hf15 : e.prog.fetchMem s15.mem s15.pc = some i22 := by
        rw [hprog, hs15_pc, hs15_mem]; exact fetch_caller e.base a.preset _ s7.mem (by rw [← hprog]; exact hs7_load) 22 (by omega) (by omega) i22 (dec22 a.preset)
      obtain ⟨f, hf_def⟩ : ∃ x, x = e.prog.evalInst i22 s15 := ⟨_, rfl⟩
      obtain ⟨hf_pc0, hf_mem0, hf_run0, hf_sp0, hf_regs0⟩ := step_ret e.prog s15
      let evs := evs15 ++ [e.mkEvent i22 s15]
      have hev15 : e.mkEvent i22 s15 = ⟨s15.pc, s0.sp, [], none⟩ := by rw [hmk]; simp [mkEv, callTarget, dataAccesses, hs15_sp]
      have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
        apply hwrap15; rw [hf_def]; exact DWalk.last hs15_run hf15 rfl (by rw [hf_run0, hs15_run])
      have hflat : evs.flatMap Event.accesses = acc1 ++ acc2 := by
        dsimp only [evs]; rw [List.flatMap_append, List.flatMap_singleton, hev15]
        simp [evs15, acc1, acc2, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14]
      have hlen : evs.length = 16 := by dsimp only [evs]; rw [List.length_append]; simp [evs15]
      have htarg : ∀ ev ∈ evs, ev.target = none := fun ev hev => by
        simp only [evs, evs15, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
          simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15, s0]
      have hlow : ∀ ev ∈ evs, ev.low = e.state.sp := fun ev hev => by
        simp only [evs, evs15, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;>
          simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9, hev10, hev11, hev12, hev13, hev14, hev15, s0]
      have hf_mem_eq : f.mem = s7.mem := by rw [hf_def, hf_mem0, hs15_mem]
      have hres : spec.result m a (project e f evs).status (project e f evs).after := by
        dsimp only [spec, OnTickPerSlot.spec, project]; unfold OnTickPerSlot.result
        obtain ⟨st, hst_eq, hst_t, hst_p, hst_j, hst_f⟩ := ref_ok_fields htimeLt hprev_le hcurrLe hdurNz
        rw [hst_eq]; dsimp only; rw [hst_t, hst_p, hst_j, hst_f]
        simp only [hnew, false_and, ↓reduceIte]
        refine ⟨by rw [hf_mem_eq]; exact hs7_time, ?_, ?_, ?_⟩
        · rw [holdsRoot_rootAt_iff]; intro i hi
          unfold STORE_PROPOSER_BOOST_ROOT_OFFSET
          have hlt64 : a.store + 184 + i < 2 ^ 64 := by unfold Fits at hpbr_fit; omega
          rw [hf_mem_eq]; apply hs7_unch; unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
        · rw [UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]; intro i hi
          have hcb : UpdateCheckpoints.CHECKPOINT_BYTES = 40 := rfl; rw [hcb] at hi
          unfold STORE_JUSTIFIED_CHECKPOINT_OFFSET UpdateCheckpoints.STORE_JUSTIFIED_CHECKPOINT_OFFSET
          have hlt64 : a.store + 24 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega
          rw [hf_mem_eq]; apply hs7_unch; unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
        · rw [UpdateCheckpoints.holdsCheckpoint_checkpointAt_iff]; intro i hi
          have hcb : UpdateCheckpoints.CHECKPOINT_BYTES = 40 := rfl; rw [hcb] at hi
          unfold STORE_FINALIZED_CHECKPOINT_OFFSET UpdateCheckpoints.STORE_FINALIZED_CHECKPOINT_OFFSET
          have hlt64 : a.store + 64 + i < 2 ^ 64 := by unfold Fits at hstoreFit; rw [hsf] at hstoreFit; omega
          rw [hf_mem_eq]; apply hs7_unch; unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
      have hret : Returned e f := by
        refine ⟨by rw [hf_def, hf_pc0, hs15_x30], by rw [hf_def, hf_sp0, hs15_sp], fun k hk1 hk2 => ?_, ?_⟩
        · have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (2#5 : BitVec 5).toNat = 2 from rfl] at this; omega
          have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (3#5 : BitVec 5).toNat = 3 from rfl] at this; omega
          have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
            intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (16#5 : BitVec 5).toNat = 16 from rfl] at this; omega
          dsimp only [argReg]
          rw [hf_def, hf_regs0 _, hs15_def, hs15_regs0 _, hs14_def, hs14_regs0 _, hs13_def, hs13_regs0 _ hne3,
            hs12_def, hs12_regs0 _ hne16, hs11_def, hs11_regs0 _, hs10_def, hs10_regs0 _ hne3,
            hs9_def, hs9_regs0 _ hne16, hs8_def, hs8_regs0 _ hne3, hs7_def, hs7_regs0 _,
            hs6_def, hs6_regs0 _ hne2, hs5_def, hs5_regs0 _ hne16, hs4_def, hs4_regs0 _,
            hs3_def, hs3_regs0 _ hne2, hs2_def, hs2_regs0 _ hne16, hs1_def, hs1_regs0 _ hne2]
        · dsimp only [argReg]
          rw [hf_def, hf_regs0 _, hs15_def, hs15_regs0 _, hs14_def, hs14_regs0 _, hs13_def, hs13_regs0 _ (by decide),
            hs12_def, hs12_regs0 _ (by decide), hs11_def, hs11_regs0 _, hs10_def, hs10_regs0 _ (by decide),
            hs9_def, hs9_regs0 _ (by decide), hs8_def, hs8_regs0 _ (by decide), hs7_def, hs7_regs0 _,
            hs6_def, hs6_regs0 _ (by decide), hs5_def, hs5_regs0 _ (by decide), hs4_def, hs4_regs0 _,
            hs3_def, hs3_regs0 _ (by decide), hs2_def, hs2_regs0 _ (by decide), hs1_def, hs1_regs0 _ (by decide)]
      have hcalls := calls_eq_nil_of_all e evs htarg
      have hstk := stackUse_eq_zero_of_sp e evs hlow
      have hreads_in : ∀ p ∈ (project e f evs).reads, spec.readable m a p := by
        intro p hp; dsimp only [project, dataBytes] at hp
        have hm := (List.mem_filter.mp hp).1; rw [hflat] at hm
        simp only [acc1, acc2, List.mem_flatMap, List.mem_filter, List.mem_append] at hm
        rcases hm with ⟨da, hda_mem, hda_addr⟩
        have h_in8 : ∀ {off} (hoff : off + 8 ≤ STORE_FIXED), da = ⟨false, addr (a.store + off), 8⟩ → spec.readable m a p := by
          intro off hoff hda; rw [hsf] at hoff; subst hda; rcases List.mem_map.mp hda_addr with ⟨j, hj, rfl⟩
          have hj8 : j < 8 := by simpa using List.mem_range.mp hj
          have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hstoreFit; omega
          rw [addr_add_nat (a.store + off) j hlt64]
          change a.store ≤ (addr (a.store + off + j)).toNat ∧ (addr (a.store + off + j)).toNat < a.store + STORE_FIXED
          simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
          rw [hsf]; exact ⟨by omega, by omega⟩
        rcases hda_mem.1 with h1 | h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;> exact h_in8 (by rw [hsf]; omega) rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl
          · exact h_in8 (by rw [hsf]; omega) rfl
          · cases hda_mem.2
          · exact h_in8 (by rw [hsf]; omega) rfl
          · exact h_in8 (by rw [hsf]; omega) rfl
          · exact h_in8 (by rw [hsf]; omega) rfl
      have hwrites_in : ∀ p ∈ (project e f evs).writes, spec.writable m a p := by
        intro p hp; dsimp only [project, dataBytes] at hp
        have hm := (List.mem_filter.mp hp).1; rw [hflat] at hm
        simp only [acc1, acc2, List.mem_flatMap, List.mem_filter, List.mem_append] at hm
        rcases hm with ⟨da, hda_mem, hda_addr⟩
        rcases hda_mem.1 with h1 | h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;> cases hda_mem.2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl
          · cases hda_mem.2
          · rcases List.mem_map.mp hda_addr with ⟨j, hj, rfl⟩
            have hj8 : j < 8 := by simpa using List.mem_range.mp hj
            have hlt64 : a.store + 8 + j < 2 ^ 64 := by unfold Fits at htime_fit; omega
            rw [addr_add_nat (a.store + 8) j hlt64]
            exact Or.inl (by
              change Within (a.store + STORE_TIME_MS_OFFSET) 8 (addr (a.store + 8 + j))
              unfold Within STORE_TIME_MS_OFFSET
              simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
              exact ⟨by omega, by omega⟩)
          · cases hda_mem.2
          · cases hda_mem.2
          · cases hda_mem.2
      refine ⟨f, evs, hwalk, ⟨hres, fun p hp => Or.inl (hwrites_in p hp), fun p hp => Or.inl (hreads_in p hp),
        fun p hnw _ _ => by dsimp only [project]; rw [hf_mem_eq]; exact hs7_unch p (fun hw => hnw (Or.inl hw)),
        fun _ p hst => False.elim hst, (fun _ => rfl),
        (fun c hc => by dsimp only [project] at hc; rw [hcalls] at hc; cases hc),
        (by dsimp only [project]; rw [hstk]; dsimp only [spec, Spec.stackBound, OnTickPerSlot.spec, stackBytes]; omega),
        (by dsimp only [project, stepBound]; rw [hlen]; omega), rfl⟩,
        hret, ?_, ?_, htarg, hlow⟩
      · simp only [hunder, hnew, ↓reduceIte, not_false_eq_true]; exact hflat
      · simp only [hunder, hnew, ↓reduceIte, not_false_eq_true]; exact hlen

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm⟩, hcp⟩
  obtain ⟨f, evs, hdw, hguar, hret, _⟩ := eval_fn e m a hcp hent hadm
  refine ⟨⟨f, project e f evs, evs, hdw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hdw', hproj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw hdw'
  rw [hproj']
  exact ⟨hguar, hret⟩

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
  funext p
  rcases hpub with ⟨hbase, htext, _, hbound, _, hsp, _⟩
  have hstk : stack e₁ p ↔ stack e₂ p := by simp [stack, hbound, hsp]
  have himg : image e₁ p ↔ image e₂ p := by simp [image, hbase, htext]
  rw [decide_eq_decide.mpr hstk, decide_eq_decide.mpr himg]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ⟨⟨_, hadm₁⟩, hcp₁⟩ ⟨⟨_, hadm₂⟩, hcp₂⟩ hpub hnonsec
    ⟨evs₁', hdw₁', hr₁⟩ ⟨evs₂', hdw₂', hr₂⟩
  have hfit : Fits a.store STORE_FIXED := he₁.2.1
  have hsf : STORE_FIXED = 2224 := by decide
  have hm_eq_win : ∀ off, off + 8 ≤ STORE_FIXED → ∀ j < 8, m₁ (addr (a.store + off + j)) = m₂ (addr (a.store + off + j)) := by
    intro off hoff j hj
    have hlt64 : a.store + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
    have hread : spec.readable m₁ a (addr (a.store + off + j)) :=
      ⟨by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega,
       by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega⟩
    exact hnonsec _ hread (fun h => h)
  have hu64_eq : ∀ off, off + 8 ≤ STORE_FIXED → u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := fun off hoff =>
    u64At_of_read8_eq m₁ m₂ (a.store + off) (hm_eq_win off hoff)
  have hstore_eq : storeTimeMs m₁ a = storeTimeMs m₂ a := hu64_eq 8 (by rw [hsf]; omega)
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a := hu64_eq 16 (by rw [hsf]; omega)
  have hdur_eq : slotDurationMs m₁ a = slotDurationMs m₂ a := hu64_eq 416 (by rw [hsf]; omega)
  have hprev_eq : prevSlot m₁ a = prevSlot m₂ a := by simp [prevSlot, hstore_eq, hgen_eq, hdur_eq]
  have hcurr_eq : currSlot m₁ a = currSlot m₂ a := by simp [currSlot, hgen_eq, hdur_eq]
  have h24_eq : u64At m₁ (a.store + 24) = u64At m₂ (a.store + 24) := hu64_eq 24 (by rw [hsf]; omega)
  have h64_eq : u64At m₁ (a.store + 64) = u64At m₂ (a.store + 64) := hu64_eq 64 (by rw [hsf]; omega)
  have h104_eq : u64At m₁ (a.store + 104) = u64At m₂ (a.store + 104) := hu64_eq 104 (by rw [hsf]; omega)
  have h144_eq : u64At m₁ (a.store + 144) = u64At m₂ (a.store + 144) := hu64_eq 144 (by rw [hsf]; omega)
  obtain ⟨f₁', evs₁, hdw₁, _, _, hflat₁, hlen₁, htarg₁, _⟩ := eval_fn e₁ m₁ a hcp₁ he₁ hadm₁
  obtain ⟨f₂', evs₂, hdw₂, _, _, hflat₂, hlen₂, htarg₂, _⟩ := eval_fn e₂ m₂ a hcp₂ he₂ hadm₂
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₁ hdw₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hdw₂ hdw₂'
  have hfilt := pubFilter_eq hpub
  have hflat_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    rw [hflat₁, hflat₂, hstore_eq, hgen_eq, hprev_eq, hcurr_eq, h24_eq, h104_eq, h64_eq, h144_eq]
  have hlen_eq : evs₁.length = evs₂.length := by
    rw [hlen₁, hlen₂, hstore_eq, hgen_eq, hprev_eq, hcurr_eq, h24_eq, h104_eq, h64_eq, h144_eq]
  have hcalls1 : calls e₁ evs₁ = [] := calls_eq_nil_of_all e₁ evs₁ htarg₁
  have hcalls2 : calls e₂ evs₂ = [] := calls_eq_nil_of_all e₂ evs₂ htarg₂
  rw [hr₁, hr₂]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project, dataBytes]; rw [hflat_eq, hfilt]
  · dsimp only [project, dataBytes]; rw [hflat_eq, hfilt]
  · dsimp only [project]; rw [hcalls1, hcalls2]
  · dsimp only [project]; exact hlen_eq

/-! ### Non-Vacuity Witness -/

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x1000#64
  let calleeBase : BitVec 64 := 0x2000#64
  let sp : BitVec 64 := 0x40000#64
  let a : Args := ⟨.mainnet, 0x20000, 1⟩
  let imm := callImm (base + 84#64) calleeBase
  let prog := Arm64.Program.ofWords base (linkedWords .mainnet imm).toList
  let cProg := Arm64.Program.ofWords calleeBase ucWords.toList
  let codeMem := mkCodeMem base prog
  let cCodeMem := mkCodeMem calleeBase cProg
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          codeMem.cells p
        else if calleeBase.toNat ≤ p.toNat ∧ p.toNat < calleeBase.toNat + cProg.code.length then
          cCodeMem.cells p
        else if p = addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) then
          some (some Perm.rw, 1#8)
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED then
          some (some Perm.rw, 0#8)
        else none }
  let regs0 : RegFile :=
    ((((default : RegFile).write 0#5 (addr a.store)).write 1#5 (BitVec.ofNat 64 a.timeMs)).write 30#5 0x50000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := sp
      pc := base
      pstate := {}
      mem := mem
      status := .Running }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 92
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hlen : prog.code.length = 92 := by
    change (Arm64.Program.ofWords base (linkedWords .mainnet imm).toList).code.length = 92
    rw [ofWords_code_length, Array.length_toList, linkedWords_size]
  have hclen : cProg.code.length = 92 := by
    change (Arm64.Program.ofWords calleeBase ucWords.toList).code.length = 92
    rw [ofWords_code_length, Array.length_toList]; decide
  have hcm := mkCodeMem_codeLoaded base (linkedWords .mainnet imm) (by decide) (by rw [linkedWords_size]; decide)
  have hccm := mkCodeMem_codeLoaded calleeBase ucWords (by decide) (by decide)
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hcm ⊢
    rcases hcm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hi92 : i < 92 := by rw [← hlen]; exact hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      change (0x1000#64 + BitVec.ofNat 64 i).toNat = 0x1000 + i
      rw [BitVec.toNat_add, show (0x1000#64 : BitVec 64).toNat = 0x1000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub, hlen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi92 _⟩
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hcond, and_self, ↓reduceIte]
    exact ⟨by simp only [Arm64.Memory.read8, hcell]; exact hr,
      by simp only [Arm64.Memory.perm, hcell]; exact hp,
      by simp only [Arm64.Memory.isLazyFree, hcell]; exact hl⟩
  have hcloaded : cProg.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hccm ⊢
    rcases hccm with ⟨h1, h2, hcode⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    obtain ⟨hr, hp, hl⟩ := hcode i hi
    have hi92 : i < 92 := by rw [← hclen]; exact hi
    have hsub : (cProg.base + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i := by
      change (0x2000#64 + BitVec.ofNat 64 i).toNat = 0x2000 + i
      rw [BitVec.toNat_add, show (0x2000#64 : BitVec 64).toNat = 0x2000 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnot1 : ¬(base.toNat ≤ (cProg.base + BitVec.ofNat 64 i).toNat ∧
        (cProg.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length) := by
      rw [hsub, hlen]; change ¬(0x1000 ≤ 0x2000 + i ∧ 0x2000 + i < 0x1000 + 92); omega
    have hcond2 : calleeBase.toNat ≤ (cProg.base + BitVec.ofNat 64 i).toNat ∧
        (cProg.base + BitVec.ofNat 64 i).toNat < calleeBase.toNat + cProg.code.length := by
      rw [hsub, hclen]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi92 _⟩
    have hcell : mem.cells (cProg.base + BitVec.ofNat 64 i) = cCodeMem.cells (cProg.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp only [hnot1, hcond2, and_self, ↓reduceIte]
    exact ⟨by simp only [Arm64.Memory.read8, hcell]; exact hr,
      by simp only [Arm64.Memory.perm, hcell]; exact hp,
      by simp only [Arm64.Memory.isLazyFree, hcell]; exact hl⟩
  have hdur_nz : slotDurationMs (fun p => mem.read8 p) a ≠ 0 := by
    have hdur_off : STORE_SLOT_DURATION_MS_OFFSET = 416 := by decide
    have hnot1 : ¬(base.toNat ≤ (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)).toNat ∧
        (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)).toNat < base.toNat + prog.code.length) := by
      rw [hlen, hdur_off]; change ¬(0x1000 ≤ _ ∧ _ < 0x1000 + 92)
      simp only [addr, BitVec.toNat_ofNat, a]; omega
    have hnot2 : ¬(calleeBase.toNat ≤ (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)).toNat ∧
        (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)).toNat < calleeBase.toNat + cProg.code.length) := by
      rw [hclen, hdur_off]; change ¬(0x2000 ≤ _ ∧ _ < 0x2000 + 92)
      simp only [addr, BitVec.toNat_ofNat, a]; omega
    have hcell : mem.cells (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) = some (some Perm.rw, 1#8) := by
      dsimp only [mem]; rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left rfl]
    have hread : mem.read8 (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) = 1#8 := by simp [Arm64.Memory.read8, hcell]
    have hbyte0 : (byteAt (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS_OFFSET)).toNat = 1 := by simp [byteAt, hread]; rfl
    have hu : slotDurationMs (fun p => mem.read8 p) a =
        (byteAt (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS_OFFSET)).toNat +
          256 * readLE (fun p => mem.read8 p) (a.store + STORE_SLOT_DURATION_MS_OFFSET + 1) 7 := rfl
    rw [hu, hbyte0]; omega
  have hgen_zero : genesisTimeMs (fun p => mem.read8 p) a = 0 := by
    have hpt : ∀ j < 8, mem.read8 (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET + j)) = 0#8 := fun j hj => by
      have hnot1 : ¬(base.toNat ≤ (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET + j)).toNat ∧
          (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET + j)).toNat < base.toNat + prog.code.length) := by
        rw [hlen]; change ¬(0x1000 ≤ _ ∧ _ < 0x1000 + 92)
        simp only [addr, BitVec.toNat_ofNat, a, STORE_GENESIS_TIME_MS_OFFSET]; omega
      have hnot2 : ¬(calleeBase.toNat ≤ (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET + j)).toNat ∧
          (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET + j)).toNat < calleeBase.toNat + cProg.code.length) := by
        rw [hclen]; change ¬(0x2000 ≤ _ ∧ _ < 0x2000 + 92)
        simp only [addr, BitVec.toNat_ofNat, a, STORE_GENESIS_TIME_MS_OFFSET]; omega
      have hdur_off : STORE_SLOT_DURATION_MS_OFFSET = 416 := by decide
      have hsf : STORE_FIXED = 2224 := by decide
      have hne_dur : addr (a.store + STORE_GENESIS_TIME_MS_OFFSET + j) ≠ addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [hdur_off] at this
        simp only [addr, BitVec.toNat_ofNat, a, STORE_GENESIS_TIME_MS_OFFSET] at this; omega
      have hwin : 0x20000 ≤ (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET + j)).toNat ∧
          (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET + j)).toNat < 0x20000 + STORE_FIXED := by
        rw [hsf]; simp only [addr, BitVec.toNat_ofNat, a, STORE_GENESIS_TIME_MS_OFFSET]; omega
      have hcell : mem.cells (addr (a.store + STORE_GENESIS_TIME_MS_OFFSET + j)) = some (some Perm.rw, 0#8) := by
        dsimp only [mem]; rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hne_dur, ite_eq_left hwin]
      simp [Arm64.Memory.read8, hcell]
    change u64At (fun p => mem.read8 p) (a.store + STORE_GENESIS_TIME_MS_OFFSET) = 0
    have hreadLE_zero : ∀ (n baseOff : Nat), (∀ j < n, byteAt (fun p => mem.read8 p) (baseOff + j) = 0) →
        readLE (fun p => mem.read8 p) baseOff n = 0 := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro baseOff hall
        have h0 := hall 0 (Nat.zero_lt_succ n)
        rw [Nat.add_zero] at h0
        have hrest := ih (baseOff + 1) (fun j hj => by rw [Nat.add_assoc]; exact hall (1 + j) (by omega))
        simp only [readLE, h0, hrest, Nat.mul_zero, Nat.add_zero]; rfl
    exact hreadLE_zero 8 (a.store + STORE_GENESIS_TIME_MS_OFFSET) (fun j hj => by simp [byteAt, hpt j hj])
  have hcp : HasCalleePreset e .mainnet := by
    refine ⟨calleeBase, rfl, rfl, rfl, rfl, ?_, by decide, by decide, hcloaded, ?_, ?_⟩
    · unfold CallReach callImm; decide
    · intro q hq hs; unfold Lantern.Proofs.ARM64.Contract.stack at hs; dsimp only [e] at hs; unfold Within at hq; rw [show (8192#64 : BitVec 64).toNat = 8192 from rfl] at hq; omega
    · intro q hq him; unfold Within at hq; unfold image Within at him; dsimp only [e, base, calleeBase] at hq him
      rw [show (8192#64 : BitVec 64).toNat = 8192 from rfl] at hq
      rw [show (4096#64 : BitVec 64).toNat = 4096 from rfl] at him
      omega
  refine ⟨e, fun p => mem.read8 p, a, ?_, ⟨⟨⟨.mainnet, hcp⟩, ?_⟩, hcp⟩⟩
  · refine ⟨by decide, by unfold Fits a; decide, by decide,
      by rw [hgen_zero]; decide, hdur_nz⟩
  · refine
      { loaded := hloaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          dsimp only [argsList, OnTickPerSlot.argsList, List.length] at hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, s, regs0, argReg, argsList, OnTickPerSlot.argsList, a, addr, Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp only [argsList, OnTickPerSlot.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> dsimp only [a] <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by simp [stack, e, s] at hp; omega
        dataApart := fun p hw hc => by
          change Within (a.store + STORE_TIME_MS_OFFSET) 8 p ∨
            Within (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES) p ∨
            Within (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) PROPOSER_BOOST_ROOT_BYTES p at hw
          unfold image Within at hc; dsimp only [e, base] at hc
          have hj_off : STORE_JUSTIFIED_CHECKPOINT_OFFSET = 24 := by decide
          have hc_bytes : CHECKPOINT_BYTES = 40 := by decide
          rw [hj_off, hc_bytes] at hw
          unfold Within STORE_TIME_MS_OFFSET STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES at hw
          dsimp only [a] at hw
          rw [show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hc
          have hlt : p.toNat < 2 ^ 64 := p.isLt
          rcases hw with hw | hw | hw <;> omega
        stackPerm := fun p hp => by simp [stack, e, s] at hp; omega
        readPerm := fun p hp => by
          change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED at hp
          have hnot1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 92); omega
          have hnot2 : ¬(calleeBase.toNat ≤ p.toNat ∧ p.toNat < calleeBase.toNat + cProg.code.length) := by
            rw [hclen]; change ¬(0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 92); omega
          by_cases heq : p = addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)
          · have hcell : mem.cells p = some (some Perm.rw, 1#8) := by
              dsimp only [mem]; rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left heq]
            dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
              Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]; rw [hcell]; decide
          · have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
              dsimp only [mem]; rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right heq, ite_eq_left hp]
            dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
              Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]; rw [hcell]; decide
        writePerm := fun p hw => by
          have hp : 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + STORE_FIXED := by
            change Within (a.store + STORE_TIME_MS_OFFSET) 8 p ∨
              Within (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES) p ∨
              Within (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) PROPOSER_BOOST_ROOT_BYTES p at hw
            have hj_off : STORE_JUSTIFIED_CHECKPOINT_OFFSET = 24 := by decide
            have hc_bytes : CHECKPOINT_BYTES = 40 := by decide
            have hsf : STORE_FIXED = 2224 := by decide
            rw [hj_off, hc_bytes] at hw; rw [hsf]
            unfold Within STORE_TIME_MS_OFFSET STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES at hw
            dsimp only [a] at hw
            have hlt : p.toNat < 2 ^ 64 := p.isLt
            rcases hw with hw | hw | hw <;> omega
          have hnot1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 92); omega
          have hnot2 : ¬(calleeBase.toNat ≤ p.toNat ∧ p.toNat < calleeBase.toNat + cProg.code.length) := by
            rw [hclen]; change ¬(0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 92); omega
          have hne_dur : p ≠ addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) := by
            intro heq
            change Within (a.store + STORE_TIME_MS_OFFSET) 8 p ∨
              Within (a.store + STORE_JUSTIFIED_CHECKPOINT_OFFSET) (2 * CHECKPOINT_BYTES) p ∨
              Within (a.store + STORE_PROPOSER_BOOST_ROOT_OFFSET) PROPOSER_BOOST_ROOT_BYTES p at hw
            have := congrArg BitVec.toNat heq
            have hdur_off : STORE_SLOT_DURATION_MS_OFFSET = 416 := by decide
            have hj_off : STORE_JUSTIFIED_CHECKPOINT_OFFSET = 24 := by decide
            have hc_bytes : CHECKPOINT_BYTES = 40 := by decide
            rw [hdur_off] at this; rw [hj_off, hc_bytes] at hw
            simp only [addr, BitVec.toNat_ofNat, a] at this
            unfold Within STORE_TIME_MS_OFFSET STORE_PROPOSER_BOOST_ROOT_OFFSET PROPOSER_BOOST_ROOT_BYTES at hw
            dsimp only [a] at hw
            have hlt : p.toNat < 2 ^ 64 := p.isLt
            rcases hw with hw | hw | hw <;> omega
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]; rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hne_dur, ite_eq_left hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide }

end Lantern.ARM64.lantern_on_tick_per_slot
