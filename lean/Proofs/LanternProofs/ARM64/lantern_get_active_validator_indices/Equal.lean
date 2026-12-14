import LanternReference.GetActiveValidatorIndices
import LanternReference.IsActiveValidator
import LanternModels.ARM64
import LanternModels.ARM64.lantern_get_active_validator_indicesImage
import LanternModels.ARM64.lantern_is_active_validatorImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_is_active_validator.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_get_active_validator_indices` (`fork` object, presets `mainnet` 58 words / 232B and
`minimal` 54 words / 216B, all 8 forks `phase0..gloas`, all 3 OSes `linux`/`windows`/`macos`),
composing `Lantern.ARM64.lantern_is_active_validator.equal` across `bl lantern_is_active_validator`.
-/

namespace Lantern.Proofs.ARM64.lantern_get_active_validator_indices

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_active_validator_indices
open Lantern.Reference
open Lantern.Reference.GetActiveValidatorIndices
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.GetActiveValidatorIndices.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetActiveValidatorIndices.argsList a

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  40 + 21 * validatorsCount m a

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def tailStart : Preset → Nat
  | .mainnet => 16
  | .minimal => 12

def callIdx (p : Preset) : Nat :=
  tailStart p + 14

def callOff (p : Preset) : Nat :=
  4 * callIdx p

def presetTextBytes (p : Preset) : Nat :=
  4 * (presetWords p).size

def presetRelocs : Preset → List Relocation
  | .mainnet => relocations0
  | .minimal => relocations1

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  Lantern.ARM64.lantern_is_active_validator.mkEvent inst s

def blWord (imm26 : BitVec 26) : BitVec 32 :=
  0b100101#6 ++ imm26

def callImm (pc target : BitVec 64) : BitVec 26 :=
  ((target - pc) >>> 2).truncate 26

def CallReach (pc target : BitVec 64) : Prop :=
  (callImm pc target).signExtend 64 <<< 2 = target - pc

private theorem blWord_top (imm : BitVec 26) :
    blWord imm &&& 0xfc000000#32 = 0x94000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [blWord, BitVec.getLsbD_and, BitVec.getLsbD_append]
  have hsplit : k < 26 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hsplit with hlt | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf : (0xfc000000#32 : BitVec 32).getLsbD k = false := by revert hlt; revert k; decide
    have hf2 : (0x94000000#32 : BitVec 32).getLsbD k = false := by revert hlt; revert k; decide
    rw [hf, hf2, Bool.and_false]
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide

private theorem blWord_mask_ne (imm : BitVec 26) (mask val : BitVec 32)
    (h : ((0x94000000#32 &&& (mask &&& 0xfc000000#32)) == (val &&& (mask &&& 0xfc000000#32))) = false) :
    (blWord imm &&& mask == val) = false := by
  apply Bool.eq_false_iff.mpr
  intro heq
  have h1 := congrArg (· &&& (mask &&& 0xfc000000#32)) (beq_iff_eq.mp heq)
  have h2 : (blWord imm &&& mask) &&& (mask &&& 0xfc000000#32) =
      (blWord imm &&& 0xfc000000#32) &&& (mask &&& 0xfc000000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro k _
    simp [BitVec.getLsbD_and, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  rw [h2, blWord_top] at h1
  exact Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr h1))

private theorem decode_blWord (imm : BitVec 26) :
    Arm64.decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
  have hget31 : (blWord imm).getLsbD 31 = true := by
    simp only [blWord, BitVec.getLsbD_append]
    rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  have hextr : (blWord imm).extractLsb' 0 26 = imm := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [blWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hk]
  have htop : (blWord imm &&& 0x7c000000#32 == 0x14000000#32) = true := by
    apply beq_iff_eq.mpr
    have h1 := congrArg (· &&& 0x7c000000#32) (blWord_top imm)
    have h2 : (blWord imm &&& 0xfc000000#32) &&& 0x7c000000#32 = blWord imm &&& 0x7c000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and]
      have hmask : ∀ j : Nat, j < 32 →
          ((0xfc000000#32 : BitVec 32).getLsbD j && (0x7c000000#32 : BitVec 32).getLsbD j) =
            (0x7c000000#32 : BitVec 32).getLsbD j := by decide
      rw [Bool.and_assoc, hmask k hk]
    rw [h2] at h1; exact h1.trans (by decide)
  have h6 := blWord_mask_ne imm 0xffffffff#32 0xd503201f#32 (by decide)
  have h11 := blWord_mask_ne imm 0xffe0001f#32 0xd4000001#32 (by decide)
  have h12 := blWord_mask_ne imm 0xffe0001f#32 0xd4200000#32 (by decide)
  have h13 := blWord_mask_ne imm 0xfffff01f#32 0xd503201f#32 (by decide)
  have h14 : (blWord imm &&& 0xffff0000#32 == 0#32 && blWord imm != 0#32) = false := by
    rw [blWord_mask_ne imm 0xffff0000#32 0#32 (by decide), Bool.false_and]
  have h15 := blWord_mask_ne imm 0xffffffe0#32 0xd50b7420#32 (by decide)
  have h16 := blWord_mask_ne imm 0x1f000000#32 0x10000000#32 (by decide)
  have h17 := blWord_mask_ne imm 0x1f800000#32 0x11000000#32 (by decide)
  have h18 := blWord_mask_ne imm 0x1f800000#32 0x12000000#32 (by decide)
  have h19 := blWord_mask_ne imm 0x1f800000#32 0x12800000#32 (by decide)
  have h20 := blWord_mask_ne imm 0x1f800000#32 0x13000000#32 (by decide)
  have h21 := blWord_mask_ne imm 0x7f800000#32 0x13800000#32 (by decide)
  have h00 : (blWord imm == 0xd503201f#32) = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have h0' := congrArg (· &&& 0xffffffff#32) (beq_iff_eq.mp heq)
    have : (blWord imm &&& 0xffffffff#32 == 0xd503201f#32) = true := beq_iff_eq.mpr (by simpa using h0')
    rw [h6] at this; exact Bool.false_ne_true this
  unfold Arm64.decode
  simp only [htop, h00, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, Bool.false_eq_true, ↓reduceIte, hget31, hextr]

def linkedArr (p : Preset) (base calleeBase : BitVec 64) : Array (BitVec 32) :=
  (presetWords p).setIfInBounds (callIdx p) (blWord (callImm (base + BitVec.ofNat 64 (callOff p)) calleeBase))

def linkedWords (p : Preset) (base calleeBase : BitVec 64) : List (BitVec 32) :=
  (linkedArr p base calleeBase).toList

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textBytes = 4 * (presetWords p).size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ calleeBase : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base calleeBase) ∧
    CallReach (e.base + BitVec.ofNat 64 (callOff p)) calleeBase ∧
    e.calleeName calleeBase = "lantern_is_active_validator" ∧
    (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded e.state.mem ∧
    (∀ q, Within calleeBase.toNat 36 q → ¬stack e q)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧
      HasCalleePreset e a.preset ∧ StackApartState (stack e) m a }

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = tailStart p + 42 := by
  cases p <;> decide

private theorem linkedArr_size (p : Preset) (base calleeBase : BitVec 64) :
    (linkedArr p base calleeBase).size = tailStart p + 42 := by
  unfold linkedArr
  rw [Array.size_setIfInBounds, presetWords_size]

private theorem linkedWords_len (p : Preset) (base calleeBase : BitVec 64) :
    (linkedWords p base calleeBase).length = tailStart p + 42 := by
  unfold linkedWords
  rw [Array.length_toList, linkedArr_size]

private theorem linkedArr_ne_call (p : Preset) (base calleeBase : BitVec 64)
    (k : Nat) (hk : k < tailStart p + 42) (hne : k ≠ callIdx p) :
    (linkedArr p base calleeBase)[k]'(by rw [linkedArr_size]; exact hk) =
      (presetWords p)[k]'(by rw [presetWords_size]; exact hk) := by
  have hlt : k < (presetWords p).size := by rw [presetWords_size]; exact hk
  simp [linkedArr, hlt, hne.symm]

private theorem linkedArr_at_call (p : Preset) (base calleeBase : BitVec 64) :
    (linkedArr p base calleeBase)[callIdx p]'(by rw [linkedArr_size]; simp [callIdx]) =
      blWord (callImm (base + BitVec.ofNat 64 (callOff p)) calleeBase) := by
  simp [linkedArr]

/-! ### Decoded Instructions -/

private def i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-112#64))
private def i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2  : Arm64.Instr := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
private def i3  : Arm64.Instr := .stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)
private def i4  : Arm64.Instr := .stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)
private def i5  : Arm64.Instr := .stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)
private def i6  : Arm64.Instr := .stp .W64 (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)
private def i7  : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0
private def i8  : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0
private def i9  : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0

private def im10 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x128#16 0
private def im11 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
private def im12 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 22#5) (.RegOffset (.gpr 19#5) (.gpr 16#5) .UXTX 0)
private def im13 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x130#16 0
private def im14 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
private def im15 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 23#5) (.RegOffset (.gpr 19#5) (.gpr 16#5) .UXTX 0)

private def in10 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 22#5) (.Offset (.gpr 19#5) 0x1128#64)
private def in11 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.gpr 19#5) 0x1130#64)

private def it0  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 22#5) (.gpr 19#5) (.gpr 22#5) .LSL 0
private def it1  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 21#5) 0#64)
private def it2  : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 10#5) (.gpr 23#5) 61 60
private def it3  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 0x18#12 false
private def it4  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 10#5) .LSL 0
private def it5  : Arm64.Instr := .bCond .CC 0x74#64
private def it6  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 9#5) 0x18#16 0
private def it7  : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 21#5) 8#64)
private def it8  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 25#5) (.gpr 21#5) 0x18#12 false
private def it9  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 24#5) 0#16 0
private def it10 : Arm64.Instr := .cbz .W64 false (.gpr 23#5) 0x30#64
private def it11 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 22#5) .LSL 0
private def it12 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0
private def it13 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 2#5) .sp 0x60#12 false
-- it14 = bl lantern_is_active_validator (relocated)
private def it15 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 9#5) (.Offset .sp 0x60#64)
private def it16 : Arm64.Instr := .cbz .W64 false (.gpr 9#5) 8#64
private def it17 : Arm64.Instr := .str .X64 (.gpr 24#5) (.PostIndex (.gpr 25#5) 8#64)
private def it18 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5) 0x80#12 false
private def it19 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 24#5) (.gpr 24#5) 1#12 false
private def it20 : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 23#5) (.gpr 23#5) 1#12 false
private def it21 : Arm64.Instr := .b (-0x2c#64)
private def it22 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 21#5) 0x18#12 false
private def it23 : Arm64.Instr := .addSubShift .W64 .SUB (.gpr 9#5) (.gpr 25#5) (.gpr 9#5) .LSL 0
private def it24 : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 3 63
private def it25 : Arm64.Instr := .str .X64 (.gpr 9#5) (.Offset (.gpr 21#5) 0x10#64)
private def it26 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def it27 : Arm64.Instr := .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)
private def it28 : Arm64.Instr := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)
private def it29 : Arm64.Instr := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)
private def it30 : Arm64.Instr := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)
private def it31 : Arm64.Instr := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
private def it32 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 112#64)
private def it33 : Arm64.Instr := .ret (.gpr 30#5)
private def it34 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0
private def it35 : Arm64.Instr := .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)
private def it36 : Arm64.Instr := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)
private def it37 : Arm64.Instr := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)
private def it38 : Arm64.Instr := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)
private def it39 : Arm64.Instr := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
private def it40 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 112#64)
private def it41 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_0 (p : Preset) : Arm64.decode ((presetWords p)[0]!) = some i0 := by cases p <;> decide
private theorem dec_1 (p : Preset) : Arm64.decode ((presetWords p)[1]!) = some i1 := by cases p <;> decide
private theorem dec_2 (p : Preset) : Arm64.decode ((presetWords p)[2]!) = some i2 := by cases p <;> decide
private theorem dec_3 (p : Preset) : Arm64.decode ((presetWords p)[3]!) = some i3 := by cases p <;> decide
private theorem dec_4 (p : Preset) : Arm64.decode ((presetWords p)[4]!) = some i4 := by cases p <;> decide
private theorem dec_5 (p : Preset) : Arm64.decode ((presetWords p)[5]!) = some i5 := by cases p <;> decide
private theorem dec_6 (p : Preset) : Arm64.decode ((presetWords p)[6]!) = some i6 := by cases p <;> decide
private theorem dec_7 (p : Preset) : Arm64.decode ((presetWords p)[7]!) = some i7 := by cases p <;> decide
private theorem dec_8 (p : Preset) : Arm64.decode ((presetWords p)[8]!) = some i8 := by cases p <;> decide
private theorem dec_9 (p : Preset) : Arm64.decode ((presetWords p)[9]!) = some i9 := by cases p <;> decide

private theorem dec_m10 : Arm64.decode (words0[10]!) = some im10 := by decide
private theorem dec_m11 : Arm64.decode (words0[11]!) = some im11 := by decide
private theorem dec_m12 : Arm64.decode (words0[12]!) = some im12 := by decide
private theorem dec_m13 : Arm64.decode (words0[13]!) = some im13 := by decide
private theorem dec_m14 : Arm64.decode (words0[14]!) = some im14 := by decide
private theorem dec_m15 : Arm64.decode (words0[15]!) = some im15 := by decide

private theorem dec_n10 : Arm64.decode (words1[10]!) = some in10 := by decide
private theorem dec_n11 : Arm64.decode (words1[11]!) = some in11 := by decide

private theorem dec_t0 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 0]'(by rw [presetWords_size]; omega)) = some it0 := by cases p <;> decide
private theorem dec_t1 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 1]'(by rw [presetWords_size]; omega)) = some it1 := by cases p <;> decide
private theorem dec_t2 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 2]'(by rw [presetWords_size]; omega)) = some it2 := by cases p <;> decide
private theorem dec_t3 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 3]'(by rw [presetWords_size]; omega)) = some it3 := by cases p <;> decide
private theorem dec_t4 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 4]'(by rw [presetWords_size]; omega)) = some it4 := by cases p <;> decide
private theorem dec_t5 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 5]'(by rw [presetWords_size]; omega)) = some it5 := by cases p <;> decide
private theorem dec_t6 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 6]'(by rw [presetWords_size]; omega)) = some it6 := by cases p <;> decide
private theorem dec_t7 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 7]'(by rw [presetWords_size]; omega)) = some it7 := by cases p <;> decide
private theorem dec_t8 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 8]'(by rw [presetWords_size]; omega)) = some it8 := by cases p <;> decide
private theorem dec_t9 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 9]'(by rw [presetWords_size]; omega)) = some it9 := by cases p <;> decide
private theorem dec_t10 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 10]'(by rw [presetWords_size]; omega)) = some it10 := by cases p <;> decide
private theorem dec_t11 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 11]'(by rw [presetWords_size]; omega)) = some it11 := by cases p <;> decide
private theorem dec_t12 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 12]'(by rw [presetWords_size]; omega)) = some it12 := by cases p <;> decide
private theorem dec_t13 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 13]'(by rw [presetWords_size]; omega)) = some it13 := by cases p <;> decide
private theorem dec_t15 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 15]'(by rw [presetWords_size]; omega)) = some it15 := by cases p <;> decide
private theorem dec_t16 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 16]'(by rw [presetWords_size]; omega)) = some it16 := by cases p <;> decide
private theorem dec_t17 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 17]'(by rw [presetWords_size]; omega)) = some it17 := by cases p <;> decide
private theorem dec_t18 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 18]'(by rw [presetWords_size]; omega)) = some it18 := by cases p <;> decide
private theorem dec_t19 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 19]'(by rw [presetWords_size]; omega)) = some it19 := by cases p <;> decide
private theorem dec_t20 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 20]'(by rw [presetWords_size]; omega)) = some it20 := by cases p <;> decide
private theorem dec_t21 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 21]'(by rw [presetWords_size]; omega)) = some it21 := by cases p <;> decide
private theorem dec_t22 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 22]'(by rw [presetWords_size]; omega)) = some it22 := by cases p <;> decide
private theorem dec_t23 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 23]'(by rw [presetWords_size]; omega)) = some it23 := by cases p <;> decide
private theorem dec_t24 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 24]'(by rw [presetWords_size]; omega)) = some it24 := by cases p <;> decide
private theorem dec_t25 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 25]'(by rw [presetWords_size]; omega)) = some it25 := by cases p <;> decide
private theorem dec_t26 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 26]'(by rw [presetWords_size]; omega)) = some it26 := by cases p <;> decide
private theorem dec_t27 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 27]'(by rw [presetWords_size]; omega)) = some it27 := by cases p <;> decide
private theorem dec_t28 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 28]'(by rw [presetWords_size]; omega)) = some it28 := by cases p <;> decide
private theorem dec_t29 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 29]'(by rw [presetWords_size]; omega)) = some it29 := by cases p <;> decide
private theorem dec_t30 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 30]'(by rw [presetWords_size]; omega)) = some it30 := by cases p <;> decide
private theorem dec_t31 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 31]'(by rw [presetWords_size]; omega)) = some it31 := by cases p <;> decide
private theorem dec_t32 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 32]'(by rw [presetWords_size]; omega)) = some it32 := by cases p <;> decide
private theorem dec_t33 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 33]'(by rw [presetWords_size]; omega)) = some it33 := by cases p <;> decide
private theorem dec_t34 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 34]'(by rw [presetWords_size]; omega)) = some it34 := by cases p <;> decide
private theorem dec_t35 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 35]'(by rw [presetWords_size]; omega)) = some it35 := by cases p <;> decide
private theorem dec_t36 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 36]'(by rw [presetWords_size]; omega)) = some it36 := by cases p <;> decide
private theorem dec_t37 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 37]'(by rw [presetWords_size]; omega)) = some it37 := by cases p <;> decide
private theorem dec_t38 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 38]'(by rw [presetWords_size]; omega)) = some it38 := by cases p <;> decide
private theorem dec_t39 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 39]'(by rw [presetWords_size]; omega)) = some it39 := by cases p <;> decide
private theorem dec_t40 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 40]'(by rw [presetWords_size]; omega)) = some it40 := by cases p <;> decide
private theorem dec_t41 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 41]'(by rw [presetWords_size]; omega)) = some it41 := by cases p <;> decide

/-! ### DWalk Composition & Expected Traces -/

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

private theorem dwalk_compose_call_rel {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mk1 mk2 : Arm64.Instr → Arm64.State → Event}
    (hmk_acc : ∀ i s, (mk2 i s).accesses = (mk1 i s).accesses)
    (hmk_low : ∀ i s, (mk2 i s).low = (mk1 i s).low)
    (hmk_tgt : ∀ i s, (mk1 i s).target = none → (mk2 i s).target = none)
    {f_final : Arm64.State} {evs_after : List Event} :
    ∀ {d : Nat} {s t : Arm64.State} {evs : List Event} {k : Nat},
      1 ≤ k →
      DWalk (Arm64.Program.ofWords base1 w1) mk1 d s t evs →
      (∀ ev ∈ evs, ev.target = none) →
      DWalk (Arm64.Program.ofWords base2 w2) mk2 (k - 1) t f_final evs_after →
      ∃ evs',
        DWalk (Arm64.Program.ofWords base2 w2) mk2 (d + k) s f_final (evs' ++ evs_after) ∧
        evs'.length = evs.length ∧
        evs'.flatMap Event.accesses = evs.flatMap Event.accesses ∧
        (∀ ev ∈ evs', ev.target = none) ∧
        evs'.map Event.low = evs.map Event.low
  | _, s, _, _, k, hk, .last (i := inst) hrun hfetch hisret _, htgt, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    refine ⟨[mk2 inst s], ?_, rfl, ?_, ?_, ?_⟩
    · dsimp only [List.singleton_append]
      refine .step hrun hfetch2 (fun h => by omega) ?_
      rw [depthAfter_ret (0 + k) hisret, heval]
      simpa [Nat.zero_add] using hafter
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk_acc]
    · intro ev hev; simp only [List.mem_singleton] at hev; subst hev
      exact hmk_tgt _ _ (htgt _ (List.mem_singleton_self _))
    · simp only [List.map_cons, List.map_nil, hmk_low]
  | d, s, t, _, k, hk, .step (i := inst) hrun hfetch hinner hrest, htgt, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    have htgt_rest : ∀ ev : Event, ev ∈ _ → ev.target = none := fun ev hev => htgt ev (List.mem_cons_of_mem _ hev)
    obtain ⟨evs', hw', hlen', hacc', htgt', hlow'⟩ :=
      dwalk_compose_call_rel hmk_acc hmk_low hmk_tgt hk hrest htgt_rest hafter
    refine ⟨mk2 inst s :: evs', ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [List.cons_append]
      refine .step hrun hfetch2 (fun h => by omega) ?_
      rw [depthAfter_shift _ d k hinner, heval]
      exact hw'
    · simp only [List.length_cons, hlen']
    · simp only [List.flatMap_cons, hmk_acc, hacc']
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | hev'
      · exact hmk_tgt _ _ (htgt _ List.mem_cons_self)
      · exact htgt' ev hev'
    · simp only [List.map_cons, hmk_low, hlow']

private theorem dwalk_compose_call_same_mk {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event}
    {f_final : Arm64.State} {evs_after : List Event} :
    ∀ {d : Nat} {s t : Arm64.State} {evs : List Event} {k : Nat},
      1 ≤ k →
      DWalk (Arm64.Program.ofWords base1 w1) mkEv d s t evs →
      DWalk (Arm64.Program.ofWords base2 w2) mkEv (k - 1) t f_final evs_after →
      DWalk (Arm64.Program.ofWords base2 w2) mkEv (d + k) s f_final (evs ++ evs_after)
  | _, s, _, _, k, hk, .last (i := inst) hrun hfetch hisret _, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    refine .step hrun hfetch2 (fun h => by omega) ?_
    have heval : (Arm64.Program.ofWords base2 w2).evalInst inst s =
        (Arm64.Program.ofWords base1 w1).evalInst inst s := rfl
    rw [depthAfter_ret _ hisret, show (0 + k) - 1 = k - 1 from by omega, heval]
    exact hafter
  | d, s, t, _, k, hk, .step (i := inst) hrun hfetch hinner hrest, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : (Arm64.Program.ofWords base2 w2).evalInst inst s =
        (Arm64.Program.ofWords base1 w1).evalInst inst s := rfl
    refine .step hrun hfetch2 (fun h => by omega) ?_
    rw [depthAfter_shift _ d k hinner, heval]
    exact dwalk_compose_call_same_mk hk hrest hafter

private def addr8 (a : Nat) : List Lantern.Reference.Address :=
  (List.range 8).map fun j => addr a + BitVec.ofNat 64 j

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.ARM64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.ARM64.Contract.image e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
    Within, hbase, htb, hsb, hsp]

private def iterReads (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) :
    List Lantern.Reference.Address :=
  addr8 a.epoch ++
  addr8 (validatorAddr m a idx + 104) ++
  addr8 (validatorAddr m a idx + 112)

private def loopReads (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → List Lantern.Reference.Address
  | _, 0 => []
  | idx, rem + 1 => iterReads m a idx ++ loopReads m a (idx + 1) rem

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  let head :=
    addr8 (a.state + validatorsOffset a.preset) ++
    addr8 (a.state + validatorsCountOffset a.preset) ++
    addr8 a.out
  let raw :=
    if listSize m a.out < 24 + 8 * validatorsCount m a then head
    else head ++ loopReads m a 0 (validatorsCount m a)
  raw.filter (pubFilter e)

private def loopWrites (m : Lantern.Reference.Memory) (a : Args) :
    Nat → Nat → Nat → List Lantern.Reference.Address
  | _, 0, _ => []
  | idx, rem + 1, cursor =>
    if isValidatorActive a.preset m a.state a.epoch idx then
      addr8 (a.out + 24 + 8 * cursor) ++ loopWrites m a (idx + 1) rem (cursor + 1)
    else
      loopWrites m a (idx + 1) rem cursor

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  if listSize m a.out < 24 + 8 * validatorsCount m a then []
  else
    (addr8 (a.out + 8) ++
      loopWrites m a 0 (validatorsCount m a) 0 ++
      addr8 (a.out + 16)).filter (pubFilter e)

private def expectedCalls (m : Lantern.Reference.Memory) (a : Args) : List String :=
  if listSize m a.out < 24 + 8 * validatorsCount m a then []
  else List.replicate (validatorsCount m a) "lantern_is_active_validator"

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 13
  | idx, rem + 1 =>
    (if isValidatorActive a.preset m a.state a.epoch idx then 21 else 20) +
      loopSteps m a (idx + 1) rem

private def prolSteps : Preset → Nat
  | .mainnet => 22
  | .minimal => 18

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if listSize m a.out < 24 + 8 * validatorsCount m a then
    prolSteps a.preset + 8
  else
    prolSteps a.preset + 4 + loopSteps m a 0 (validatorsCount m a)

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ idx rem, loopSteps m a idx rem ≤ 13 + 21 * rem
  | _, 0 => by simp [loopSteps]
  | idx, rem + 1 => by
    have ih := loopSteps_le m a (idx + 1) rem
    simp only [loopSteps]
    split <;> omega

private theorem expectedSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    expectedSteps m a ≤ stepBound m a := by
  have hprol : prolSteps a.preset ≤ 22 := by cases a.preset <;> decide
  have hloop := loopSteps_le m a 0 (validatorsCount m a)
  unfold expectedSteps stepBound
  split <;> omega

/-! ### General Memory, Register & Arithmetic Helpers -/

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat)
    (h : ∀ j < 8, m₁ (addr (b + j)) = m₂ (addr (b + j))) :
    u64At m₁ b = u64At m₂ b := by
  have hle : ∀ n ≤ 8, ∀ off, (∀ j < n, m₁ (addr (b + off + j)) = m₂ (addr (b + off + j))) →
      readLE m₁ (b + off) n = readLE m₂ (b + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hsub' := hsub (j + 1) (by omega)
        rwa [show b + (off + 1) + j = b + off + (j + 1) from by omega])
      simp only [readLE, byteAt, h0]
      rw [show b + off + 1 = b + (off + 1) from by omega, hrest]
  exact hle 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem read64_eq_of_agree (m : Arm64.Memory) (mRef : Lantern.Reference.Memory)
    (b : Nat) (_hfit : Fits b 8)
    (h : ∀ j < 8, m.read8 (addr b + BitVec.ofNat 64 j) = mRef (addr (b + j))) :
    m.read64 (addr b) = BitVec.ofNat 64 (u64At mRef b) := by
  have hb : ∀ j < 8, m.read8 (addr b + BitVec.ofNat 64 j) = mRef (addr (b + j)) := h
  apply BitVec.eq_of_toNat_eq
  have hlt : u64At mRef b < 2 ^ 64 := GetActiveValidatorIndices.u64At_lt mRef b
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [Arm64.Memory.read64, u64At, readLE, byteAt]
  have b0 : (m.read8 (addr b + 0#64)).toNat = (mRef (addr b)).toNat :=
    congrArg BitVec.toNat (by simpa using hb 0 (by omega))
  have b1 : (m.read8 (addr b + 1#64)).toNat = (mRef (addr (b + 1))).toNat :=
    congrArg BitVec.toNat (hb 1 (by omega))
  have b2 : (m.read8 (addr b + 2#64)).toNat = (mRef (addr (b + 2))).toNat :=
    congrArg BitVec.toNat (hb 2 (by omega))
  have b3 : (m.read8 (addr b + 3#64)).toNat = (mRef (addr (b + 3))).toNat :=
    congrArg BitVec.toNat (hb 3 (by omega))
  have b4 : (m.read8 (addr b + 4#64)).toNat = (mRef (addr (b + 4))).toNat :=
    congrArg BitVec.toNat (hb 4 (by omega))
  have b5 : (m.read8 (addr b + 5#64)).toNat = (mRef (addr (b + 5))).toNat :=
    congrArg BitVec.toNat (hb 5 (by omega))
  have b6 : (m.read8 (addr b + 6#64)).toNat = (mRef (addr (b + 6))).toNat :=
    congrArg BitVec.toNat (hb 6 (by omega))
  have b7 : (m.read8 (addr b + 7#64)).toNat = (mRef (addr (b + 7))).toNat :=
    congrArg BitVec.toNat (hb 7 (by omega))
  rw [bv8_append_toNat, bv8_append_toNat, bv8_append_toNat, bv8_append_toNat,
    bv8_append_toNat, bv8_append_toNat, bv8_append_toNat]
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  simp only [show ∀ (x : BitVec 8), ({ toBitVec := x } : UInt8).toNat = x.toNat from fun _ => rfl,
    Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  have hlt : a + j < 2 ^ 64 := by unfold Fits at hfit; omega
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_addr8 {a : Nat} (hfit : Fits a 8) {q : BitVec 64} (hq : q ∈ addr8 a) :
    Within a 8 q := by
  simp only [addr8, List.mem_map, List.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  exact within_of_add hfit hj

private theorem within_mono {a na b nb : Nat} (h1 : a ≤ b) (h2 : b + nb ≤ a + na) {q : BitVec 64}
    (hq : Within b nb q) : Within a na q := by
  unfold Within at hq ⊢; omega

private theorem validatorsOffset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validatorsCountOffset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem pc_step_eq (base : BitVec 64) (a b : Nat) (h : b = a + 4) :
    base + BitVec.ofNat 64 a + 4#64 = base + BitVec.ofNat 64 b := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem evalAddSub_W64_ADD (x y : BitVec 64) :
    evalAddSub .W64 .ADD x y none = ((AddWithCarry64 x y false).1, none) := rfl

private theorem pc_writeReg64 (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).pc = s.pc := by
  cases r <;> rfl

private theorem pc_setMem (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).pc = s.pc := rfl

private theorem readReg64_setPC (s : Arm64.State) (p : BitVec 64) (r : Reg) :
    (s.setPC p).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private theorem readReg64_setPState (s : Arm64.State) (ps : PState) (r : Reg) :
    (s.setPState ps).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  unfold dataBytes
  rw [List.flatMap_append, List.filter_append, List.flatMap_append, List.filter_append]

private theorem dataBytes_nil (e : Env) (w : Bool) : dataBytes e w [] = [] := rfl

private theorem dataBytes_cons (e : Env) (w : Bool) (ev : Event) (rest : List Event) :
    dataBytes e w (ev :: rest) =
      (((ev.accesses.filter (·.write == w)).flatMap DataAccess.addresses).filter
        fun p => !(decide (stack e p)) && !(decide (image e p))) ++
      dataBytes e w rest := by
  unfold dataBytes
  rw [List.flatMap_cons, List.filter_append, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem stackUse_le_of_all (e : Env) (evs : List Event) (B : Nat)
    (h : ∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ B) :
    stackUse e evs ≤ B := by
  have hgen : ∀ (l : List Nat) (init : Nat), init ≤ B → (∀ x ∈ l, x ≤ B) →
      l.foldl max init ≤ B := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hl
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, hl x (List.mem_cons_self ..)⟩)
        (fun y hy => hl y (List.mem_cons_of_mem _ hy))
  change (evs.map (fun ev => (e.state.sp - ev.low).toNat)).foldl max 0 ≤ B
  refine hgen _ 0 (Nat.zero_le _) ?_
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨ev, hev, rfl⟩ := hx
  exact h ev hev

private theorem stackUse_append (e : Env) (l1 l2 : List Event)
    (h1 : ∀ ev ∈ l1, (e.state.sp - ev.low).toNat ≤ 112)
    (h2 : ∀ ev ∈ l2, (e.state.sp - ev.low).toNat ≤ 112) :
    stackUse e (l1 ++ l2) ≤ 112 := by
  apply stackUse_le_of_all
  intro ev hev
  rw [List.mem_append] at hev
  rcases hev with h | h
  · exact h1 ev h
  · exact h2 ev h

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) :
    m1.canRead a n = true → m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1
    induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hl base h1.1, ih (base + 1#64) h1.2⟩
  intro h1
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h1 ⊢
  exact ⟨(hall _ _ _).trans h1.1, hallL a n h1.2⟩

private theorem canWrite_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (a : BitVec 64) (n : Nat) :
    m1.canWrite a n = true → m2.canWrite a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  intro h1
  simp only [Arm64.Memory.canWrite] at h1 ⊢
  exact (hall _ _ _).trans h1

private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (h : prog.CodeLoaded m1)
    (hr : ∀ (i : Nat), i < prog.code.length →
      m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hpt := h.2.2 i hi
  exact ⟨(hr i hi).trans hpt.1, (hp _).trans hpt.2.1, hl _ hpt.2.2⟩

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (h : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  have hb : ∀ (j : Nat), j < 8 → p ≠ a + BitVec.ofNat 64 j := h
  simp only [Arm64.Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ (hb 7 (by omega)), read8_write8_ne _ _ (hb 6 (by omega)),
    read8_write8_ne _ _ (hb 5 (by omega)), read8_write8_ne _ _ (hb 4 (by omega)),
    read8_write8_ne _ _ (hb 3 (by omega)), read8_write8_ne _ _ (hb 2 (by omega)),
    read8_write8_ne _ _ (hb 1 (by omega)), read8_write8_ne _ _ (by simpa using hb 0 (by omega))]

private theorem pack_extractLsb8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  have hi64 : i < 64 := by omega
  by_cases h0 : i < 8
  · simp [h0, BitVec.getLsbD_eq_getElem, hi64]
  · by_cases h1 : i - 8 < 8
    · simp [h0, h1, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
    · by_cases h2 : i - 8 - 8 < 8
      · simp [h0, h1, h2, show 16 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
      · by_cases h3 : i - 8 - 8 - 8 < 8
        · simp [h0, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
        · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, h4, show 32 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
          · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, h5, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega,
                BitVec.getLsbD_eq_getElem, hi64]
            · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, h6, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega,
                  BitVec.getLsbD_eq_getElem, hi64]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega,
                  BitVec.getLsbD_eq_getElem, hi64]

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64; dsimp only
  have hb : ∀ (j : Nat), j < 8 →
      (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
    intro j hj
    have hneq : ∀ k : Nat, k < 8 → k ≠ j → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
      intro k hk hne heq
      have hsub : BitVec.ofNat 64 j = BitVec.ofNat 64 k := by
        rw [← BitVec.add_sub_cancel (BitVec.ofNat 64 j) a, BitVec.add_comm (BitVec.ofNat 64 j) a, heq,
          BitVec.add_comm a (BitVec.ofNat 64 k), BitVec.add_sub_cancel]
      have hnat := congrArg BitVec.toNat hsub
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hnat
      exact hne hnat.symm
    simp only [Arm64.Memory.write64, BitVec.add_zero]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [BitVec.add_zero, read8_write8_ne _ _ (by simp), read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp), read8_write8_ne _ _ (by simp), read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp), read8_write8_ne _ _ (by simp), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)), read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)), read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)), read8_write8_ne _ _ (hneq 2 (by omega) (by omega)),
        read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)), read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)), read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)), read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)), read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)), read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)), read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_eq]
  have h0 : (m.write64 a v).read8 (a + 0#64) = v.extractLsb' 0 8 := by simpa using hb 0 (by omega)
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  exact pack_extractLsb8 v

private theorem read64_write64_disjoint (m : Arm64.Memory) (a b v : BitVec 64)
    (h : ∀ j < 8, ∀ k < 8, b + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read64 b = m.read64 b := by
  unfold Arm64.Memory.read64; dsimp only
  have hb : ∀ j < 8, (m.write64 a v).read8 (b + BitVec.ofNat 64 j) = m.read8 (b + BitVec.ofNat 64 j) :=
    fun j hj => read8_write64_ne_of_forall m a v (b + BitVec.ofNat 64 j) (fun k hk => h j hj k hk)
  have h0 : (m.write64 a v).read8 (b + 0#64) = m.read8 (b + 0#64) := by simpa using hb 0 (by omega)
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

private theorem u64At_write64_same (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    u64At (fun p => (m.write64 (addr a) v).read8 p) a = v.toNat := by
  simpa [u64At] using readLE_write64 m a v hfit

private theorem u64At_write64_disjoint (m : Arm64.Memory) (a b : Nat) (v : BitVec 64)
    (hfitA : Fits a 8) (hfitB : Fits b 8)
    (hdisj : ∀ q, Within a 8 q → ¬Within b 8 q) :
    u64At (fun p => (m.write64 (addr a) v).read8 p) b = u64At (fun p => m.read8 p) b := by
  apply u64At_eq_of_agree
  intro j hj
  exact read8_write64_outside m a hfitA v (addr (b + j)) (fun hw =>
    hdisj (addr (b + j)) hw (by simpa [addr_add_nat b j (by unfold Fits at hfitB; omega)] using within_of_add hfitB hj))

private theorem spBase_toNat {sp0 : BitVec 64} (hroom : 112 ≤ sp0.toNat) :
    (sp0 - 112#64).toNat = sp0.toNat - 112 := by
  have h1 := sp0.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hroom))]
  rfl

private theorem stack_slot_within {sp0 : BitVec 64} (hroom : 112 ≤ sp0.toNat)
    {off j : Nat} (hoff : off + 8 ≤ 112) (hj : j < 8) :
    sp0.toNat - 112 ≤ (sp0 - 112#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat ∧
    (sp0 - 112#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat < sp0.toNat := by
  have h1 := sp0.isLt
  have hsp : (sp0 - 112#64).toNat = sp0.toNat - 112 := spBase_toNat hroom
  have hadd1 : (sp0 - 112#64 + BitVec.ofNat 64 off).toNat = sp0.toNat - 112 + off := by
    rw [BitVec.toNat_add, hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hadd1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stack_slot_disjoint {sp0 : BitVec 64} (hroom : 112 ≤ sp0.toNat)
    {off1 off2 : Nat} (h1 : off1 + 8 ≤ 112) (h2 : off2 + 8 ≤ 112)
    (hdiff : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    ∀ j < 8, ∀ k < 8,
      (sp0 - 112#64 + BitVec.ofNat 64 off1) + BitVec.ofNat 64 j ≠
      (sp0 - 112#64 + BitVec.ofNat 64 off2) + BitVec.ofNat 64 k := by
  intro j hj k hk heq
  have ht := congrArg BitVec.toNat heq
  have hs := sp0.isLt
  have hsp : (sp0 - 112#64).toNat = sp0.toNat - 112 := spBase_toNat hroom
  have ha1 : (sp0 - 112#64 + BitVec.ofNat 64 off1).toNat = sp0.toNat - 112 + off1 := by
    rw [BitVec.toNat_add, hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ha2 : (sp0 - 112#64 + BitVec.ofNat 64 off2).toNat = sp0.toNat - 112 + off2 := by
    rw [BitVec.toNat_add, hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, ha1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_add, ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  omega

private theorem canRead8_stack_slot {e : Env} {mem : Arm64.Memory}
    (hsb : e.stackBytes = 112) (hroom : 112 ≤ e.state.sp.toNat)
    (hperm : ∀ p, mem.perm p = e.state.mem.perm p)
    (hlazy : ∀ p, e.state.mem.isLazyFree p = false → mem.isLazyFree p = false)
    (hstk : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    {off : Nat} (hoff : off + 8 ≤ 112) :
    mem.canRead (e.state.sp - 112#64 + BitVec.ofNat 64 off) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply canRead_of_perm_mono hperm hlazy _ 1
  exact (hstk _ (by simpa [stack, hsb] using stack_slot_within hroom hoff hj)).1

private theorem canWrite8_stack_slot {e : Env} {mem : Arm64.Memory}
    (hsb : e.stackBytes = 112) (hroom : 112 ≤ e.state.sp.toNat)
    (hperm : ∀ p, mem.perm p = e.state.mem.perm p)
    (hstk : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    {off : Nat} (hoff : off + 8 ≤ 112) :
    mem.canWrite (e.state.sp - 112#64 + BitVec.ofNat 64 off) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  apply canWrite_of_perm_mono hperm _ 1
  exact (hstk _ (by simpa [stack, hsb] using stack_slot_within hroom hoff hj)).2

private theorem write64_stack_read8_nonstack {e : Env} (mem : Arm64.Memory)
    (hsb : e.stackBytes = 112) (hroom : 112 ≤ e.state.sp.toNat)
    {off : Nat} (hoff : off + 8 ≤ 112) (v : BitVec 64) {q : BitVec 64} (hns : ¬stack e q) :
    (mem.write64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) v).read8 q = mem.read8 q := by
  apply read8_write64_ne_of_forall
  intro k hk heq
  apply hns
  rw [heq]
  simpa [stack, hsb] using stack_slot_within hroom hoff hk

private theorem sub_sp_112_toNat (sp0 : BitVec 64) (hroom : 112 ≤ sp0.toNat) :
    (sp0 - (sp0 - 112#64)).toNat = 112 := by
  have hsp : (sp0 - 112#64).toNat = sp0.toNat - 112 := spBase_toNat hroom
  have h1 := sp0.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hsp]; omega)), hsp]
  omega

private theorem evalBitfield_ubfm_61_60 (dst src : BitVec 64) :
    evalBitfield .W64 .UBFM dst src 61 60 = src <<< 3 := by
  simp only [evalBitfield]
  rfl

private theorem evalBitfield_ubfm_3_63 (dst src : BitVec 64) :
    evalBitfield .W64 .UBFM dst src 3 63 = src >>> 3 := by
  simp only [evalBitfield]
  rfl

private theorem step_cmp_cc_branch_eq (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  unfold ConditionHolds AddWithCarry64
  dsimp only
  have hx := x.isLt; have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hy65 : ((~~~y).zeroExtend 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.zeroExtend 65).toNat = x.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hy65, hx65, show (1#65 : BitVec 65).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [ite_true]
  change (!(1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb) = decide (x.toNat < y.toNat)
  rw [BitVec.msb_eq_decide, hsum]
  by_cases hlt : x.toNat < y.toNat
  · simp [hlt]; omega
  · simp [hlt]; omega

/-! ### Callee `lantern_is_active_validator` DWalk Execution -/

private def ci0 : Arm64.Instr := .ldr .W64 .X64 false (Reg.gpr 3#5) (.Offset (Reg.gpr 1#5) 0#64)
private def ci1 : Arm64.Instr := .ldr .W64 .X64 false (Reg.gpr 4#5) (.Offset (Reg.gpr 0#5) 104#64)
private def ci2 : Arm64.Instr := .ldr .W64 .X64 false (Reg.gpr 5#5) (.Offset (Reg.gpr 0#5) 112#64)
private def ci3 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (Reg.gpr 4#5) (Reg.gpr 3#5) .LSL 0
private def ci4 : Arm64.Instr := .condCompareReg .W64 true (Reg.gpr 3#5) (Reg.gpr 5#5) 0x2#4 .LS
private def ci5 : Arm64.Instr := .condSelect .W64 .CSINC (Reg.gpr 6#5) .xzr .xzr .CS
private def ci6 : Arm64.Instr := .str .X64 (Reg.gpr 6#5) (.Offset (Reg.gpr 2#5) 0#64)
private def ci7 : Arm64.Instr := .moveWide .W64 .MOVZ (Reg.gpr 0#5) 0#16 0
private def ci8 : Arm64.Instr := .ret (Reg.gpr 30#5)

private theorem dec_ci0 : Arm64.decode (Lantern.Models.ARM64.lantern_is_active_validator.words0[0]!) = some ci0 := by decide
private theorem dec_ci1 : Arm64.decode (Lantern.Models.ARM64.lantern_is_active_validator.words0[1]!) = some ci1 := by decide
private theorem dec_ci2 : Arm64.decode (Lantern.Models.ARM64.lantern_is_active_validator.words0[2]!) = some ci2 := by decide
private theorem dec_ci3 : Arm64.decode (Lantern.Models.ARM64.lantern_is_active_validator.words0[3]!) = some ci3 := by decide
private theorem dec_ci4 : Arm64.decode (Lantern.Models.ARM64.lantern_is_active_validator.words0[4]!) = some ci4 := by decide
private theorem dec_ci5 : Arm64.decode (Lantern.Models.ARM64.lantern_is_active_validator.words0[5]!) = some ci5 := by decide
private theorem dec_ci6 : Arm64.decode (Lantern.Models.ARM64.lantern_is_active_validator.words0[6]!) = some ci6 := by decide
private theorem dec_ci7 : Arm64.decode (Lantern.Models.ARM64.lantern_is_active_validator.words0[7]!) = some ci7 := by decide
private theorem dec_ci8 : Arm64.decode (Lantern.Models.ARM64.lantern_is_active_validator.words0[8]!) = some ci8 := by decide

private theorem ccmp_csinc_eq (ep act ex : BitVec 64) :
    (if ConditionHolds .CS
        (if ConditionHolds .LS (AddWithCarry64 act (~~~ep) true).2 then
          (AddWithCarry64 ep (~~~ex) true).2
        else { n := false, z := false, c := true, v := false })
      then 0#64 else 1#64) =
      (if decide (act.toNat ≤ ep.toNat ∧ ep.toNat < ex.toNat) then 1#64 else 0#64) := by
  have ha := act.isLt; have he := ep.isLt; have hx := ex.isLt
  have h1 : ConditionHolds .LS (AddWithCarry64 act (~~~ep) true).2 = decide (act.toNat ≤ ep.toNat) := by
    unfold ConditionHolds AddWithCarry64; dsimp only
    have hnot : (~~~ep).toNat = 2 ^ 64 - 1 - ep.toNat := BitVec.toNat_not
    have he65 : ((~~~ep).zeroExtend 65).toNat = 2 ^ 64 - 1 - ep.toNat := by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
    have ha65 : (act.zeroExtend 65).toNat = act.toNat := by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (1#65 + ((~~~ep).zeroExtend 65 + act.zeroExtend 65)).toNat = 1 + (2 ^ 64 - 1 - ep.toNat + act.toNat) := by
      rw [BitVec.toNat_add, BitVec.toNat_add, he65, ha65, show (1#65 : BitVec 65).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have htrunc : (1#65 + ((~~~ep).zeroExtend 65 + act.zeroExtend 65)).truncate 64 = act - ep := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_setWidth, hsum, BitVec.toNat_sub]; omega
    simp only [ite_true]
    change (!((1#65 + ((~~~ep).zeroExtend 65 + act.zeroExtend 65)).msb &&
      !((1#65 + ((~~~ep).zeroExtend 65 + act.zeroExtend 65)).truncate 64 == 0#64))) = decide (act.toNat ≤ ep.toNat)
    rw [BitVec.msb_eq_decide, hsum, htrunc]
    by_cases hle : act.toNat ≤ ep.toNat
    · have : act.toNat = ep.toNat ∨ act.toNat < ep.toNat := by omega
      rcases this with heq | hlt
      · have : act = ep := BitVec.eq_of_toNat_eq heq
        subst this; simp [BitVec.sub_self]
      · simp [hle]; omega
    · have hne : act - ep ≠ 0#64 := by
        intro h0; apply hle; have ht := congrArg BitVec.toNat h0
        rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
        rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
      simp [hle, hne]; omega
  have h2 : ConditionHolds .CS (AddWithCarry64 ep (~~~ex) true).2 = decide (ex.toNat ≤ ep.toNat) := by
    unfold ConditionHolds AddWithCarry64; dsimp only
    have hnot : (~~~ex).toNat = 2 ^ 64 - 1 - ex.toNat := BitVec.toNat_not
    have hx65 : ((~~~ex).zeroExtend 65).toNat = 2 ^ 64 - 1 - ex.toNat := by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
    have he65 : (ep.zeroExtend 65).toNat = ep.toNat := by
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (1#65 + ((~~~ex).zeroExtend 65 + ep.zeroExtend 65)).toNat = 1 + (2 ^ 64 - 1 - ex.toNat + ep.toNat) := by
      rw [BitVec.toNat_add, BitVec.toNat_add, hx65, he65, show (1#65 : BitVec 65).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [ite_true]
    change (1#65 + ((~~~ex).zeroExtend 65 + ep.zeroExtend 65)).msb = decide (ex.toNat ≤ ep.toNat)
    rw [BitVec.msb_eq_decide, hsum]
    by_cases hle : ex.toNat ≤ ep.toNat <;> simp [hle] <;> omega
  rw [h1]
  by_cases hae : act.toNat ≤ ep.toNat
  · simp only [hae, decide_true, ↓reduceIte, h2, true_and]
    by_cases hex : ep.toNat < ex.toNat
    · have hnle : ¬(ex.toNat ≤ ep.toNat) := by omega
      simp [hex, hnle]
    · have hle : ex.toNat ≤ ep.toNat := by omega
      simp [hex, hle]
  · have hcs : ConditionHolds .CS { n := false, z := false, c := true, v := false } = true := rfl
    simp [hae, hcs]

private theorem callee_dwalk_exec (eC : Contract.Env) (mC : Lantern.Reference.Memory)
    (x : Lantern.Reference.IsActiveValidator.Args)
    (hProg : eC.prog = Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_is_active_validator.words0.toList)
    (hText : eC.textBytes = 36)
    (hEo : eC.entryOffset = 0)
    (hMk : eC.mkEvent = mkEvent)
    (hEnt : Lantern.Reference.IsActiveValidator.spec.entry mC x)
    (hAdm : Lantern.Proofs.ARM64.Contract.Admissible (Lantern.Reference.IsActiveValidator.argsList x)
      (Lantern.Reference.IsActiveValidator.spec.stackBound .arm64 mC x)
      (Lantern.Reference.IsActiveValidator.spec.readable mC x)
      (Lantern.Reference.IsActiveValidator.spec.writable mC x) eC mC) :
    ∃ fc0 evs0,
      DWalk eC.prog eC.mkEvent 0 eC.state fc0 evs0 ∧
      evs0.length = 9 ∧
      fc0.status = .Running ∧
      fc0.pc = eC.state.readReg64 (.gpr 30#5) ∧
      fc0.sp = eC.state.sp ∧
      fc0.mem = eC.state.mem.write64 (addr x.out)
        (if Lantern.Reference.IsActiveValidator.activeBool mC x then 1#64 else 0#64) ∧
      (∀ q : BitVec 5, q ≠ 0#5 → q ≠ 3#5 → q ≠ 4#5 → q ≠ 5#5 → q ≠ 6#5 →
        fc0.readReg64 (.gpr q) = eC.state.readReg64 (.gpr q)) ∧
      (∀ ev ∈ evs0, ev.target = none) ∧
      (∀ ev ∈ evs0, ev.low = eC.state.sp) ∧
      (evs0.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := addr x.epoch, bytes := 8 },
         { write := false, address := addr (x.validator + 104), bytes := 8 },
         { write := false, address := addr (x.validator + 112), bytes := 8 }] ∧
      (evs0.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := addr x.out, bytes := 8 }] := by
  rcases hEnt with ⟨_, hval_fit, _, he_fit, _, ho_fit, _, _⟩
  have h104_fit : Fits (x.validator + 104) 8 := by unfold Fits at hval_fit ⊢; omega
  have h112_fit : Fits (x.validator + 112) 8 := by unfold Fits at hval_fit ⊢; omega
  have hLoad : (Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded
      eC.state.mem := hProg ▸ hAdm.loaded
  have hPc0 : eC.state.pc = eC.base + BitVec.ofNat 64 (4 * 0) := by rw [hAdm.pc, hEo]
  have hX0 : eC.state.readReg64 (.gpr 0#5) = addr x.validator := by
    simpa [Lantern.Reference.IsActiveValidator.argsList, argReg] using
      hAdm.argRegs 0 (by simp [Lantern.Reference.IsActiveValidator.argsList])
  have hX1 : eC.state.readReg64 (.gpr 1#5) = addr x.epoch := by
    simpa [Lantern.Reference.IsActiveValidator.argsList, argReg] using
      hAdm.argRegs 1 (by simp [Lantern.Reference.IsActiveValidator.argsList])
  have hX2 : eC.state.readReg64 (.gpr 2#5) = addr x.out := by
    simpa [Lantern.Reference.IsActiveValidator.argsList, argReg] using
      hAdm.argRegs 2 (by simp [Lantern.Reference.IsActiveValidator.argsList])
  have hCanRe : eC.state.mem.canRead (addr x.epoch) 8 = true :=
    canRead8_of_canRead1 eC.state.mem (addr x.epoch) fun j hj =>
      hAdm.readPerm _ (Or.inr (within_of_add he_fit hj))
  have hCanRa : eC.state.mem.canRead (addr (x.validator + 104)) 8 = true :=
    canRead8_of_canRead1 eC.state.mem (addr (x.validator + 104)) fun j hj =>
      hAdm.readPerm _ (Or.inl (within_mono (a := x.validator) (na := 128) (b := x.validator + 104) (nb := 8)
        (by omega) (by omega) (within_of_add h104_fit hj)))
  have hCanRx : eC.state.mem.canRead (addr (x.validator + 112)) 8 = true :=
    canRead8_of_canRead1 eC.state.mem (addr (x.validator + 112)) fun j hj =>
      hAdm.readPerm _ (Or.inl (within_mono (a := x.validator) (na := 128) (b := x.validator + 112) (nb := 8)
        (by omega) (by omega) (within_of_add h112_fit hj)))
  have hCanWout : eC.state.mem.canWrite (addr x.out) 8 = true :=
    canWrite8_of_canWrite1 eC.state.mem (addr x.out) fun j hj =>
      (hAdm.writePerm _ (within_of_add ho_fit hj)).2
  have hRe : eC.state.mem.read64 (addr x.epoch) = BitVec.ofNat 64 (u64At mC x.epoch) :=
    read64_eq_of_agree eC.state.mem mC x.epoch he_fit (fun j _ => by
      rw [addr_add_nat _ j (by unfold Fits at he_fit; omega), hAdm.memory])
  have hRa : eC.state.mem.read64 (addr (x.validator + 104)) = BitVec.ofNat 64 (u64At mC (x.validator + 104)) :=
    read64_eq_of_agree eC.state.mem mC (x.validator + 104) h104_fit (fun j _ => by
      rw [addr_add_nat _ j (by unfold Fits at h104_fit; omega), hAdm.memory])
  have hRx : eC.state.mem.read64 (addr (x.validator + 112)) = BitVec.ofNat 64 (u64At mC (x.validator + 112)) :=
    read64_eq_of_agree eC.state.mem mC (x.validator + 112) h112_fit (fun j _ => by
      rw [addr_add_nat _ j (by unfold Fits at h112_fit; omega), hAdm.memory])
  have hfetchAt : ∀ (k : Fin 9) (mem : Arm64.Memory),
      (Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded mem →
      eC.prog.fetchMem mem (eC.base + BitVec.ofNat 64 (4 * k.val)) =
        Arm64.decode (Lantern.Models.ARM64.lantern_is_active_validator.words0[k.val]) := by
    intro k mem hl; rw [hProg]
    exact fetch_word_at eC.base Lantern.Models.ARM64.lantern_is_active_validator.words0 mem hl ⟨k.val, k.isLt⟩
  -- ci0: ldr x3, [x1]
  have hf0 : eC.prog.fetchMem eC.state.mem eC.state.pc = some ci0 := by
    rw [hPc0, hfetchAt ⟨0, by decide⟩ eC.state.mem hLoad]; exact dec_ci0
  obtain ⟨sc1, hsc1⟩ : ∃ sc1, sc1 = eC.prog.evalInst ci0 eC.state := ⟨_, rfl⟩
  have hEa0 : evalAddrMode eC.state (.Offset (.gpr 1#5) 0#64) = (addr x.epoch, none) := by
    simp [evalAddrMode, hX1]
  have sc1_eq : sc1 = (eC.state.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 (u64At mC x.epoch))).setPC
      (eC.base + BitVec.ofNat 64 4) := by
    rw [hsc1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [ci0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa0, MemWidth.bytes, hCanRe, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, hRe, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hPc0, pc_step_eq eC.base 0 4 rfl]
    rfl
  have hsc1_run : sc1.status = .Running := by rw [sc1_eq]; exact hAdm.running
  have hsc1_mem : sc1.mem = eC.state.mem := by rw [sc1_eq]; rfl
  have hsc1_sp : sc1.sp = eC.state.sp := by rw [sc1_eq]; rfl
  have hsc1_x0 : sc1.readReg64 (.gpr 0#5) = addr x.validator := by
    rw [sc1_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 3#5 0#5 _ (by decide)).trans hX0
  have hsc1_x2 : sc1.readReg64 (.gpr 2#5) = addr x.out := by
    rw [sc1_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 3#5 2#5 _ (by decide)).trans hX2
  have hsc1_x3 : sc1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At mC x.epoch) := by
    rw [sc1_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 3#5 (by decide) _
  -- ci1: ldr x4, [x0, #104]
  have hf1 : eC.prog.fetchMem sc1.mem sc1.pc = some ci1 := by
    rw [hsc1_mem, show sc1.pc = eC.base + BitVec.ofNat 64 4 by rw [sc1_eq]; rfl]
    exact (hfetchAt ⟨1, by decide⟩ eC.state.mem hLoad).trans dec_ci1
  obtain ⟨sc2, hsc2⟩ : ∃ sc2, sc2 = eC.prog.evalInst ci1 sc1 := ⟨_, rfl⟩
  have hEa1 : evalAddrMode sc1 (.Offset (.gpr 0#5) 104#64) = (addr (x.validator + 104), none) := by
    simp only [evalAddrMode, hsc1_x0, addr]
    refine congrArg (·, none) ?_
    apply BitVec.eq_of_toNat_eq
    have hlt1 : x.validator < 2 ^ 64 := by unfold Fits at hval_fit; omega
    have hlt2 : x.validator + 104 < 2 ^ 64 := by unfold Fits at hval_fit; omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1,
      show (104#64 : BitVec 64).toNat = 104 from rfl, Nat.mod_eq_of_lt hlt2]
  have sc2_eq : sc2 = (sc1.writeReg64 (.gpr 4#5) (BitVec.ofNat 64 (u64At mC (x.validator + 104)))).setPC
      (eC.base + BitVec.ofNat 64 8) := by
    rw [hsc2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [ci1, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa1, MemWidth.bytes, hsc1_mem, hCanRa, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, hRa, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64,
      show sc1.pc = eC.base + BitVec.ofNat 64 4 by rw [sc1_eq]; rfl, pc_step_eq eC.base 4 8 rfl]
    rfl
  have hsc2_run : sc2.status = .Running := by rw [sc2_eq]; exact hsc1_run
  have hsc2_mem : sc2.mem = eC.state.mem := by rw [sc2_eq]; exact hsc1_mem
  have hsc2_sp : sc2.sp = eC.state.sp := by rw [sc2_eq]; exact hsc1_sp
  have hsc2_x0 : sc2.readReg64 (.gpr 0#5) = addr x.validator := by
    rw [sc2_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 4#5 0#5 _ (by decide)).trans hsc1_x0
  have hsc2_x2 : sc2.readReg64 (.gpr 2#5) = addr x.out := by
    rw [sc2_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 4#5 2#5 _ (by decide)).trans hsc1_x2
  have hsc2_x3 : sc2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At mC x.epoch) := by
    rw [sc2_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 4#5 3#5 _ (by decide)).trans hsc1_x3
  have hsc2_x4 : sc2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC (x.validator + 104)) := by
    rw [sc2_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 4#5 (by decide) _
  -- ci2: ldr x5, [x0, #112]
  have hf2 : eC.prog.fetchMem sc2.mem sc2.pc = some ci2 := by
    rw [hsc2_mem, show sc2.pc = eC.base + BitVec.ofNat 64 8 by rw [sc2_eq]; rfl]
    exact (hfetchAt ⟨2, by decide⟩ eC.state.mem hLoad).trans dec_ci2
  obtain ⟨sc3, hsc3⟩ : ∃ sc3, sc3 = eC.prog.evalInst ci2 sc2 := ⟨_, rfl⟩
  have hEa2 : evalAddrMode sc2 (.Offset (.gpr 0#5) 112#64) = (addr (x.validator + 112), none) := by
    simp only [evalAddrMode, hsc2_x0, addr]
    refine congrArg (·, none) ?_
    apply BitVec.eq_of_toNat_eq
    have hlt1 : x.validator < 2 ^ 64 := by unfold Fits at hval_fit; omega
    have hlt2 : x.validator + 112 < 2 ^ 64 := by unfold Fits at hval_fit; omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1,
      show (112#64 : BitVec 64).toNat = 112 from rfl, Nat.mod_eq_of_lt hlt2]
  have sc3_eq : sc3 = (sc2.writeReg64 (.gpr 5#5) (BitVec.ofNat 64 (u64At mC (x.validator + 112)))).setPC
      (eC.base + BitVec.ofNat 64 12) := by
    rw [hsc3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [ci2, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa2, MemWidth.bytes, hsc2_mem, hCanRx, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, hRx, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64,
      show sc2.pc = eC.base + BitVec.ofNat 64 8 by rw [sc2_eq]; rfl, pc_step_eq eC.base 8 12 rfl]
    rfl
  have hsc3_run : sc3.status = .Running := by rw [sc3_eq]; exact hsc2_run
  have hsc3_mem : sc3.mem = eC.state.mem := by rw [sc3_eq]; exact hsc2_mem
  have hsc3_sp : sc3.sp = eC.state.sp := by rw [sc3_eq]; exact hsc2_sp
  have hsc3_x2 : sc3.readReg64 (.gpr 2#5) = addr x.out := by
    rw [sc3_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 5#5 2#5 _ (by decide)).trans hsc2_x2
  have hsc3_x3 : sc3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At mC x.epoch) := by
    rw [sc3_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 5#5 3#5 _ (by decide)).trans hsc2_x3
  have hsc3_x4 : sc3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC (x.validator + 104)) := by
    rw [sc3_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 5#5 4#5 _ (by decide)).trans hsc2_x4
  have hsc3_x5 : sc3.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (u64At mC (x.validator + 112)) := by
    rw [sc3_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 5#5 (by decide) _
  -- ci3: subs xzr, x4, x3
  have hf3 : eC.prog.fetchMem sc3.mem sc3.pc = some ci3 := by
    rw [hsc3_mem, show sc3.pc = eC.base + BitVec.ofNat 64 12 by rw [sc3_eq]; rfl]
    exact (hfetchAt ⟨3, by decide⟩ eC.state.mem hLoad).trans dec_ci3
  obtain ⟨sc4, hsc4⟩ : ∃ sc4, sc4 = eC.prog.evalInst ci3 sc3 := ⟨_, rfl⟩
  have sc4_eq : sc4 = (sc3.setPState (AddWithCarry64 (BitVec.ofNat 64 (u64At mC (x.validator + 104)))
        (~~~(BitVec.ofNat 64 (u64At mC x.epoch))) true).2).setPC (eC.base + BitVec.ofNat 64 16) := by
    rw [hsc4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [ci3, execAddSubShift, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero,
      Arm64.State.readReg, hsc3_x4, hsc3_x3, evalAddSub, Arm64.State.writeReg]
    change ((sc3.setPState (AddWithCarry64 (BitVec.ofNat 64 (u64At mC (x.validator + 104)))
      (~~~BitVec.ofNat 64 (u64At mC x.epoch)) true).2).advancePC) = _
    simp only [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.setPC,
      show sc3.pc = eC.base + BitVec.ofNat 64 12 by rw [sc3_eq]; rfl]
    rw [pc_step_eq eC.base 12 16 rfl]
  have hsc4_run : sc4.status = .Running := by rw [sc4_eq]; exact hsc3_run
  have hsc4_mem : sc4.mem = eC.state.mem := by rw [sc4_eq]; exact hsc3_mem
  have hsc4_sp : sc4.sp = eC.state.sp := by rw [sc4_eq]; exact hsc3_sp
  have hsc4_x2 : sc4.readReg64 (.gpr 2#5) = addr x.out := by rw [sc4_eq]; exact hsc3_x2
  have hsc4_x3 : sc4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At mC x.epoch) := by rw [sc4_eq]; exact hsc3_x3
  have hsc4_x5 : sc4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (u64At mC (x.validator + 112)) := by rw [sc4_eq]; exact hsc3_x5
  -- ci4: ccmp x3, x5, #2, ls
  have hf4 : eC.prog.fetchMem sc4.mem sc4.pc = some ci4 := by
    rw [hsc4_mem, show sc4.pc = eC.base + BitVec.ofNat 64 16 by rw [sc4_eq]; rfl]
    exact (hfetchAt ⟨4, by decide⟩ eC.state.mem hLoad).trans dec_ci4
  obtain ⟨sc5, hsc5⟩ : ∃ sc5, sc5 = eC.prog.evalInst ci4 sc4 := ⟨_, rfl⟩
  let ps5 := if ConditionHolds .LS sc4.pstate then
      (AddWithCarry64 (BitVec.ofNat 64 (u64At mC x.epoch))
        (~~~(BitVec.ofNat 64 (u64At mC (x.validator + 112)))) true).2
    else { n := false, z := false, c := true, v := false }
  have sc5_eq : sc5 = (sc4.setPState ps5).setPC (eC.base + BitVec.ofNat 64 20) := by
    rw [hsc5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, ci4, execCondCompare]
    by_cases hls : ConditionHolds .LS sc4.pstate = true
    · simp only [hls, ↓reduceIte, Arm64.State.readReg, hsc4_x3, hsc4_x5, evalAddSub,
        Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.setPC,
        show sc4.pc = eC.base + BitVec.ofNat 64 16 by rw [sc4_eq]; rfl]
      simp only [ps5, hls, ↓reduceIte, pc_step_eq eC.base 16 20 rfl]
      rfl
    · simp only [hls, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, Arm64.State.setPState,
        Arm64.State.setPC, show sc4.pc = eC.base + BitVec.ofNat 64 16 by rw [sc4_eq]; rfl]
      simp only [ps5, hls, Bool.false_eq_true, ↓reduceIte, pc_step_eq eC.base 16 20 rfl]
      rfl
  have hsc5_run : sc5.status = .Running := by rw [sc5_eq]; exact hsc4_run
  have hsc5_mem : sc5.mem = eC.state.mem := by rw [sc5_eq]; exact hsc4_mem
  have hsc5_sp : sc5.sp = eC.state.sp := by rw [sc5_eq]; exact hsc4_sp
  have hsc5_x2 : sc5.readReg64 (.gpr 2#5) = addr x.out := by rw [sc5_eq]; exact hsc4_x2
  -- ci5: csinc x6, xzr, xzr, cs
  have hf5 : eC.prog.fetchMem sc5.mem sc5.pc = some ci5 := by
    rw [hsc5_mem, show sc5.pc = eC.base + BitVec.ofNat 64 20 by rw [sc5_eq]; rfl]
    exact (hfetchAt ⟨5, by decide⟩ eC.state.mem hLoad).trans dec_ci5
  obtain ⟨sc6, hsc6⟩ : ∃ sc6, sc6 = eC.prog.evalInst ci5 sc5 := ⟨_, rfl⟩
  let actBv := if Lantern.Reference.IsActiveValidator.activeBool mC x then 1#64 else 0#64
  have hsc4_pstate : sc4.pstate = (AddWithCarry64 (BitVec.ofNat 64 (u64At mC (x.validator + 104)))
      (~~~BitVec.ofNat 64 (u64At mC x.epoch)) true).2 := by rw [sc4_eq]; rfl
  have hsc5_csinc : (if ConditionHolds .CS sc5.pstate then 0#64 else 1#64) = actBv := by
    rw [sc5_eq]; dsimp only [Arm64.State.setPC, Arm64.State.setPState, ps5, actBv]
    simp only [hsc4_pstate]
    rw [ccmp_csinc_eq, Lantern.Reference.IsActiveValidator.activeBool_eq]
    have hltE : u64At mC x.epoch < 2 ^ 64 := GetActiveValidatorIndices.u64At_lt mC x.epoch
    have hltA : u64At mC (x.validator + 104) < 2 ^ 64 := GetActiveValidatorIndices.u64At_lt mC (x.validator + 104)
    have hltX : u64At mC (x.validator + 112) < 2 ^ 64 := GetActiveValidatorIndices.u64At_lt mC (x.validator + 112)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltE, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltX]
  have sc6_eq : sc6 = (sc5.writeReg64 (.gpr 6#5) actBv).setPC (eC.base + BitVec.ofNat 64 24) := by
    rw [hsc6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, ci5, execCondSelect]
    simp only [Arm64.State.readReg, show sc5.readReg64 .xzr = 0#64 from rfl,
      BitVec.zero_add, hsc5_csinc, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64,
      show sc5.pc = eC.base + BitVec.ofNat 64 20 by rw [sc5_eq]; rfl, pc_step_eq eC.base 20 24 rfl]
    rfl
  have hsc6_run : sc6.status = .Running := by rw [sc6_eq]; exact hsc5_run
  have hsc6_mem : sc6.mem = eC.state.mem := by rw [sc6_eq]; exact hsc5_mem
  have hsc6_sp : sc6.sp = eC.state.sp := by rw [sc6_eq]; exact hsc5_sp
  have hsc6_x2 : sc6.readReg64 (.gpr 2#5) = addr x.out := by
    rw [sc6_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 6#5 2#5 _ (by decide)).trans hsc5_x2
  have hsc6_x6 : sc6.readReg64 (.gpr 6#5) = actBv := by
    rw [sc6_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 6#5 (by decide) _
  -- ci6: str x6, [x2]
  have hf6 : eC.prog.fetchMem sc6.mem sc6.pc = some ci6 := by
    rw [hsc6_mem, show sc6.pc = eC.base + BitVec.ofNat 64 24 by rw [sc6_eq]; rfl]
    exact (hfetchAt ⟨6, by decide⟩ eC.state.mem hLoad).trans dec_ci6
  obtain ⟨sc7, hsc7⟩ : ∃ sc7, sc7 = eC.prog.evalInst ci6 sc6 := ⟨_, rfl⟩
  have hEa6 : evalAddrMode sc6 (.Offset (.gpr 2#5) 0#64) = (addr x.out, none) := by
    simp [evalAddrMode, hsc6_x2]
  have sc7_eq : sc7 = (sc6.setMem (eC.state.mem.write64 (addr x.out) actBv)).setPC
      (eC.base + BitVec.ofNat 64 28) := by
    rw [hsc7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [ci6, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa6, MemWidth.bytes, hsc6_mem, hCanWout, Bool.not_true, Bool.false_eq_true, ite_false,
      hsc6_x6, Arm64.Memory.writeSized,
      Arm64.State.advancePC, pc_setMem, show sc6.pc = eC.base + BitVec.ofNat 64 24 by rw [sc6_eq]; rfl,
      pc_step_eq eC.base 24 28 rfl]
    rfl
  have hsc7_run : sc7.status = .Running := by rw [sc7_eq]; exact hsc6_run
  have hsc7_mem : sc7.mem = eC.state.mem.write64 (addr x.out) actBv := by rw [sc7_eq]; rfl
  have hsc7_sp : sc7.sp = eC.state.sp := by rw [sc7_eq]; exact hsc6_sp
  have hLoad7 : (Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded sc7.mem := by
    refine codeLoaded_of_mem_eq hLoad ?_ (fun p => by rw [hsc7_mem, perm_write64])
      (fun p hp => by rw [hsc7_mem]; exact isLazyFree_write64_false _ _ _ _ hp)
    intro i hi
    have hlen : (Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).code.length = 36 := by
      rw [ofWords_code_length]; decide
    rw [hlen] at hi
    rw [hsc7_mem]
    apply read8_write64_outside eC.state.mem x.out ho_fit actBv
    intro hw
    have himg : image eC (eC.base + BitVec.ofNat 64 i) := by
      unfold image Within; rw [hText]
      have hp : eC.base.toNat + 36 ≤ 2 ^ 64 := by simpa [hText] using hAdm.placed
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact hAdm.dataApart _ hw (by simpa [Arm64.Program.ofWords] using himg)
  -- ci7: movz x0, #0
  have hf7 : eC.prog.fetchMem sc7.mem sc7.pc = some ci7 := by
    rw [show sc7.pc = eC.base + BitVec.ofNat 64 28 by rw [sc7_eq]; rfl]
    exact (hfetchAt ⟨7, by decide⟩ sc7.mem hLoad7).trans dec_ci7
  obtain ⟨sc8, hsc8⟩ : ∃ sc8, sc8 = eC.prog.evalInst ci7 sc7 := ⟨_, rfl⟩
  have sc8_eq : sc8 = (sc7.writeReg64 (.gpr 0#5) 0#64).setPC (eC.base + BitVec.ofNat 64 32) := by
    rw [hsc8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [ci7, execMoveWide, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64,
      show sc7.pc = eC.base + BitVec.ofNat 64 28 by rw [sc7_eq]; rfl, pc_step_eq eC.base 28 32 rfl]
    rfl
  have hsc8_run : sc8.status = .Running := by rw [sc8_eq]; exact hsc7_run
  have hsc8_mem : sc8.mem = eC.state.mem.write64 (addr x.out) actBv := by rw [sc8_eq]; exact hsc7_mem
  have hsc8_sp : sc8.sp = eC.state.sp := by rw [sc8_eq]; exact hsc7_sp
  have hLoad8 : (Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded sc8.mem :=
    hsc8_mem ▸ (hsc7_mem ▸ hLoad7)
  -- ci8: ret x30
  have hf8 : eC.prog.fetchMem sc8.mem sc8.pc = some ci8 := by
    rw [show sc8.pc = eC.base + BitVec.ofNat 64 32 by rw [sc8_eq]; rfl]
    exact (hfetchAt ⟨8, by decide⟩ sc8.mem hLoad8).trans dec_ci8
  let fc0 := eC.prog.evalInst ci8 sc8
  have hfc0_run : fc0.status = .Running := by
    dsimp only [fc0, Arm64.Program.evalInst, execInstWithSvc, ci8]
    exact hsc8_run
  have hfc0_mem : fc0.mem = eC.state.mem.write64 (addr x.out) actBv := by
    dsimp only [fc0, Arm64.Program.evalInst, execInstWithSvc, ci8, Arm64.State.setPC]
    exact hsc8_mem
  have hWalk : DWalk eC.prog eC.mkEvent 0 eC.state fc0
      [eC.mkEvent ci0 eC.state, eC.mkEvent ci1 sc1, eC.mkEvent ci2 sc2,
       eC.mkEvent ci3 sc3, eC.mkEvent ci4 sc4, eC.mkEvent ci5 sc5,
       eC.mkEvent ci6 sc6, eC.mkEvent ci7 sc7, eC.mkEvent ci8 sc8] := by
    refine .step hAdm.running hf0 (by decide) ?_
    rw [depthAfter_flat 0 rfl rfl, ← hsc1]
    refine .step hsc1_run hf1 (by decide) ?_
    rw [depthAfter_flat 0 rfl rfl, ← hsc2]
    refine .step hsc2_run hf2 (by decide) ?_
    rw [depthAfter_flat 0 rfl rfl, ← hsc3]
    refine .step hsc3_run hf3 (by decide) ?_
    rw [depthAfter_flat 0 rfl rfl, ← hsc4]
    refine .step hsc4_run hf4 (by decide) ?_
    rw [depthAfter_flat 0 rfl rfl, ← hsc5]
    refine .step hsc5_run hf5 (by decide) ?_
    rw [depthAfter_flat 0 rfl rfl, ← hsc6]
    refine .step hsc6_run hf6 (by decide) ?_
    rw [depthAfter_flat 0 rfl rfl, ← hsc7]
    refine .step hsc7_run hf7 (by decide) ?_
    rw [depthAfter_flat 0 rfl rfl, ← hsc8]
    exact .last hsc8_run hf8 rfl hfc0_run
  have hfc0_pc : fc0.pc = eC.state.readReg64 (.gpr 30#5) := by
    have hreg : ∀ q : BitVec 5, q ≠ 0#5 → q ≠ 3#5 → q ≠ 4#5 → q ≠ 5#5 → q ≠ 6#5 →
        sc8.readReg64 (.gpr q) = eC.state.readReg64 (.gpr q) := by
      intro q h0 h3 h4 h5 h6
      have h7 : sc7.readReg64 (.gpr q) = sc6.readReg64 (.gpr q) := by rw [sc7_eq]; rfl
      have h6' : sc6.readReg64 (.gpr q) = sc5.readReg64 (.gpr q) := by
        rw [sc6_eq, readReg64_setPC]; exact writeReg64_readReg64_diff _ 6#5 q _ h6
      have h5' : sc5.readReg64 (.gpr q) = sc4.readReg64 (.gpr q) := by rw [sc5_eq]; rfl
      have h4' : sc4.readReg64 (.gpr q) = sc3.readReg64 (.gpr q) := by rw [sc4_eq]; rfl
      have h3' : sc3.readReg64 (.gpr q) = sc2.readReg64 (.gpr q) := by
        rw [sc3_eq, readReg64_setPC]; exact writeReg64_readReg64_diff _ 5#5 q _ h5
      have h2' : sc2.readReg64 (.gpr q) = sc1.readReg64 (.gpr q) := by
        rw [sc2_eq, readReg64_setPC]; exact writeReg64_readReg64_diff _ 4#5 q _ h4
      have h1' : sc1.readReg64 (.gpr q) = eC.state.readReg64 (.gpr q) := by
        rw [sc1_eq, readReg64_setPC]; exact writeReg64_readReg64_diff _ 3#5 q _ h3
      rw [sc8_eq, readReg64_setPC, writeReg64_readReg64_diff _ 0#5 q _ h0,
        h7, h6', h5', h4', h3', h2', h1']
    dsimp only [fc0, Arm64.Program.evalInst, execInstWithSvc, ci8, Arm64.State.setPC]
    exact hreg 30#5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfc0_sp : fc0.sp = eC.state.sp := by
    dsimp only [fc0, Arm64.Program.evalInst, execInstWithSvc, ci8, Arm64.State.setPC]
    exact hsc8_sp
  have hfc0_regs : ∀ q : BitVec 5, q ≠ 0#5 → q ≠ 3#5 → q ≠ 4#5 → q ≠ 5#5 → q ≠ 6#5 →
      fc0.readReg64 (.gpr q) = eC.state.readReg64 (.gpr q) := by
    intro q h0 h3 h4 h5 h6
    have h7 : sc7.readReg64 (.gpr q) = sc6.readReg64 (.gpr q) := by rw [sc7_eq]; rfl
    have h6' : sc6.readReg64 (.gpr q) = sc5.readReg64 (.gpr q) := by
      rw [sc6_eq, readReg64_setPC]; exact writeReg64_readReg64_diff _ 6#5 q _ h6
    have h5' : sc5.readReg64 (.gpr q) = sc4.readReg64 (.gpr q) := by rw [sc5_eq]; rfl
    have h4' : sc4.readReg64 (.gpr q) = sc3.readReg64 (.gpr q) := by rw [sc4_eq]; rfl
    have h3' : sc3.readReg64 (.gpr q) = sc2.readReg64 (.gpr q) := by
      rw [sc3_eq, readReg64_setPC]; exact writeReg64_readReg64_diff _ 5#5 q _ h5
    have h2' : sc2.readReg64 (.gpr q) = sc1.readReg64 (.gpr q) := by
      rw [sc2_eq, readReg64_setPC]; exact writeReg64_readReg64_diff _ 4#5 q _ h4
    have h1' : sc1.readReg64 (.gpr q) = eC.state.readReg64 (.gpr q) := by
      rw [sc1_eq, readReg64_setPC]; exact writeReg64_readReg64_diff _ 3#5 q _ h3
    dsimp only [fc0, Arm64.Program.evalInst, execInstWithSvc, ci8]
    rw [readReg64_setPC, sc8_eq, readReg64_setPC, writeReg64_readReg64_diff _ 0#5 q _ h0,
      h7, h6', h5', h4', h3', h2', h1']
  refine ⟨fc0, _, hWalk, rfl, hfc0_run, hfc0_pc, hfc0_sp, hfc0_mem, hfc0_regs, ?_, ?_, ?_, ?_⟩
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hMk] <;> rfl
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hMk]; rfl
    · rw [hMk]; exact hsc1_sp
    · rw [hMk]; exact hsc2_sp
    · rw [hMk]; exact hsc3_sp
    · rw [hMk]; exact hsc4_sp
    · rw [hMk]; exact hsc5_sp
    · rw [hMk]; exact hsc6_sp
    · rw [hMk]; exact hsc7_sp
    · rw [hMk]; exact hsc8_sp
  · rw [hMk]
    simp [mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, evalAddrMode,
      ci0, ci1, ci2, ci3, ci4, ci5, ci6, ci7, ci8, hX1, hsc1_x0, hsc2_x0, hsc6_x2, MemWidth.bytes]
    rw [show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl,
      show (112#64 : BitVec 64) = BitVec.ofNat 64 112 from rfl,
      addr_add_nat _ 104 (by unfold Fits at hval_fit; omega),
      addr_add_nat _ 112 (by unfold Fits at hval_fit; omega)]
    exact ⟨rfl, rfl⟩
  · rw [hMk]
    simp [mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, evalAddrMode,
      ci0, ci1, ci2, ci3, ci4, ci5, ci6, ci7, ci8, hX1, hsc1_x0, hsc2_x0, hsc6_x2, MemWidth.bytes]


/-! ### Stack, Alignment, Memory & CodeLoaded Preservation Helpers -/

private theorem spAligned_of_mod16 {s : Arm64.State} (h : s.sp.toNat % 16 = 0) :
    s.spAligned = true := by
  unfold Arm64.State.spAligned
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact h

private theorem spBase_mod16 {sp0 : BitVec 64} (h16 : sp0.toNat % 16 = 0)
    (hroom : 112 ≤ sp0.toNat) : (sp0 - 112#64).toNat % 16 = 0 := by
  rw [spBase_toNat hroom]; omega

private theorem canWrite_perm_not_rx {m : Arm64.Memory} {a : BitVec 64} {n j : Nat}
    (hcw : m.canWrite a n = true) (hj : j < n) :
    m.perm (a + BitVec.ofNat 64 j) ≠ some Arm64.Perm.rx := by
  have hall : ∀ (k : Nat) (base : BitVec 64), m.allPerm (fun p => p.w && !p.x) base k = true →
      ∀ idx < k, m.perm (base + BitVec.ofNat 64 idx) ≠ some Arm64.Perm.rx := by
    intro k
    induction k with
    | zero => intro _ _ idx hidx; omega
    | succ k ih =>
      intro base h idx hidx
      simp only [Arm64.Memory.allPerm, Bool.and_eq_true] at h
      cases idx with
      | zero =>
        rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
        intro heq; rw [heq] at h; exact absurd h.1.2 (by decide)
      | succ idx' =>
        have hstep : base + BitVec.ofNat 64 (idx' + 1) = (base + 1#64) + BitVec.ofNat 64 idx' := by
          rw [show (BitVec.ofNat 64 (idx' + 1) : BitVec 64) = 1#64 + BitVec.ofNat 64 idx' from by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_comm]]
          rw [← BitVec.add_assoc]
        rw [hstep]
        exact ih (base + 1#64) h.2 idx' (by omega)
  exact hall n a hcw j hj

private theorem codeLoaded_write64_of_canWrite {prog : Arm64.Program} {m : Arm64.Memory}
    (hload : prog.CodeLoaded m) {a : BitVec 64} (hcw : m.canWrite a 8 = true) (v : BitVec 64) :
    prog.CodeLoaded (m.write64 a v) := by
  refine codeLoaded_of_mem_eq hload ?_ (fun p => perm_write64 m a p v)
    (fun p hp => isLazyFree_write64_false m a p v hp)
  intro i hi
  have hcl := hload
  rw [Arm64.Program.CodeLoaded] at hcl
  have hperm := hcl.2.2 i hi
  apply read8_write64_ne_of_forall
  intro j hj heq
  have hnrx := canWrite_perm_not_rx hcw hj
  rw [← heq, hperm.2.1] at hnrx
  exact hnrx rfl

private theorem canWrite_write64 {m m' : Arm64.Memory}
    (hperm : ∀ p, m'.perm p = m.perm p) {a : BitVec 64} {n : Nat}
    (h : m.canWrite a n = true) : m'.canWrite a n = true :=
  canWrite_of_perm_mono hperm a n h

private theorem canRead_write64 {m m' : Arm64.Memory}
    (hperm : ∀ p, m'.perm p = m.perm p)
    (hlazy : ∀ p, m.isLazyFree p = false → m'.isLazyFree p = false)
    {a : BitVec 64} {n : Nat} (h : m.canRead a n = true) : m'.canRead a n = true :=
  canRead_of_perm_mono hperm hlazy a n h

private theorem codeLoaded_placed_iff {base : BitVec 64} {w : List (BitVec 32)} {m : Arm64.Memory}
    (h : (Arm64.Program.ofWords base w).CodeLoaded m) :
    base.toNat % 4 = 0 ∧ base.toNat + w.length * 4 ≤ 2 ^ 64 := by
  have hc := h
  rw [Arm64.Program.CodeLoaded] at hc
  obtain ⟨h1, h2, _⟩ := hc
  have hlen : (Arm64.Program.ofWords base w).code.length = w.length * 4 := by
    rw [ofWords_code_length]; omega
  rw [hlen] at h2
  exact ⟨h1, h2⟩

private def SavedSlots (e : Contract.Env) (mem : Arm64.Memory) : Prop :=
  mem.read64 (e.state.sp - 112#64 + 0#64) = e.state.readReg64 (.gpr 29#5) ∧
  mem.read64 (e.state.sp - 112#64 + 8#64) = e.state.readReg64 (.gpr 30#5) ∧
  mem.read64 (e.state.sp - 112#64 + 16#64) = e.state.readReg64 (.gpr 19#5) ∧
  mem.read64 (e.state.sp - 112#64 + 24#64) = e.state.readReg64 (.gpr 20#5) ∧
  mem.read64 (e.state.sp - 112#64 + 32#64) = e.state.readReg64 (.gpr 21#5) ∧
  mem.read64 (e.state.sp - 112#64 + 40#64) = e.state.readReg64 (.gpr 22#5) ∧
  mem.read64 (e.state.sp - 112#64 + 48#64) = e.state.readReg64 (.gpr 23#5) ∧
  mem.read64 (e.state.sp - 112#64 + 56#64) = e.state.readReg64 (.gpr 24#5) ∧
  mem.read64 (e.state.sp - 112#64 + 64#64) = e.state.readReg64 (.gpr 25#5) ∧
  mem.read64 (e.state.sp - 112#64 + 72#64) = e.state.readReg64 (.gpr 26#5) ∧
  mem.read64 (e.state.sp - 112#64 + 80#64) = e.state.readReg64 (.gpr 27#5) ∧
  mem.read64 (e.state.sp - 112#64 + 88#64) = e.state.readReg64 (.gpr 28#5)

private theorem savedSlot_write64_disjoint {sp0 : BitVec 64} (hroom : 112 ≤ sp0.toNat)
    (mem : Arm64.Memory) {off1 off2 : Nat} (h1 : off1 + 8 ≤ 112) (h2 : off2 + 8 ≤ 112)
    (hne : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) (v : BitVec 64) :
    (mem.write64 (sp0 - 112#64 + BitVec.ofNat 64 off1) v).read64
      (sp0 - 112#64 + BitVec.ofNat 64 off2) =
      mem.read64 (sp0 - 112#64 + BitVec.ofNat 64 off2) := by
  exact read64_write64_disjoint mem _ _ v (stack_slot_disjoint hroom h2 h1 (Or.symm hne))

private theorem savedSlot_write64_nonstack {e : Contract.Env} (hsb : e.stackBytes = 112)
    (hroom : 112 ≤ e.state.sp.toNat) (mem : Arm64.Memory)
    {off : Nat} (hoff : off + 8 ≤ 112) (a : Nat) (hfit : Fits a 8)
    (hns : ∀ q, Within a 8 q → ¬stack e q) (v : BitVec 64) :
    (mem.write64 (addr a) v).read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) =
      mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) := by
  apply read64_write64_disjoint
  intro j hj k hk heq
  apply hns (addr a + BitVec.ofNat 64 k) (within_of_add hfit hk)
  rw [← heq]
  simpa [stack, hsb] using stack_slot_within hroom hoff hj

private theorem savedSlots_write64_slot96 {sp0 : BitVec 64} (hroom : 112 ≤ sp0.toNat)
    (e : Contract.Env) (hsp : e.state.sp = sp0) (mem : Arm64.Memory) (v : BitVec 64)
    (hs : SavedSlots e mem) :
    SavedSlots e (mem.write64 (sp0 - 112#64 + BitVec.ofNat 64 96) v) := by
  subst hsp
  rcases hs with ⟨s0, s8, s16, s24, s32, s40, s48, s56, s64, s72, s80, s88⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s0
  · simpa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s8
  · simpa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s16
  · simpa [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s24
  · simpa [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s32
  · simpa [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s40
  · simpa [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s48
  · simpa [show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s56
  · simpa [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s64
  · simpa [show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s72
  · simpa [show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s80
  · simpa [show (88#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl] using
      (savedSlot_write64_disjoint hroom mem (by omega) (by omega) (Or.inr (by omega)) v).trans s88

private theorem savedSlots_write64_nonstack {e : Contract.Env} (hsb : e.stackBytes = 112)
    (hroom : 112 ≤ e.state.sp.toNat) (mem : Arm64.Memory)
    (a : Nat) (hfit : Fits a 8) (hns : ∀ q, Within a 8 q → ¬stack e q) (v : BitVec 64)
    (hs : SavedSlots e mem) :
    SavedSlots e (mem.write64 (addr a) v) := by
  rcases hs with ⟨s0, s8, s16, s24, s32, s40, s48, s56, s64, s72, s80, s88⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s0
  · simpa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s8
  · simpa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s16
  · simpa [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s24
  · simpa [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s32
  · simpa [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s40
  · simpa [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s48
  · simpa [show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s56
  · simpa [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s64
  · simpa [show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s72
  · simpa [show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s80
  · simpa [show (88#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl] using
      (savedSlot_write64_nonstack hsb hroom mem (by omega) a hfit hns v).trans s88

private theorem fetch_linked_word (e : Contract.Env) (p : Preset) (calleeBase : BitVec 64)
    (_hText : e.textBytes = 4 * (presetWords p).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base calleeBase))
    (_hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (k : Nat) (hk : k < (presetWords p).size) (mem : Arm64.Memory)
    (hload : e.prog.CodeLoaded mem) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) =
      Arm64.decode ((linkedArr p e.base calleeBase)[k]'(by rw [linkedArr_size, ← presetWords_size]; exact hk)) := by
  have hk' : k < (linkedArr p e.base calleeBase).size := by rw [linkedArr_size, ← presetWords_size]; exact hk
  rw [hProg]
  have hload' : (Arm64.Program.ofWords e.base (linkedWords p e.base calleeBase)).CodeLoaded mem :=
    hProg ▸ hload
  have hf := fetch_word_at e.base (linkedArr p e.base calleeBase) mem hload' ⟨k, hk'⟩
  simpa [linkedWords] using hf

private theorem collectActive_elem_lt_pow64 (p : Preset) (m : Lantern.Reference.Memory)
    (state epoch n idx : Nat) (hn : n < 2 ^ 64)
    (hle : idx ≤ n) :
    ∀ k ∈ collectActive p m state epoch 0 idx, k < 2 ^ 64 := by
  intro k hk
  have hb := collectActive_mem_bounds p m state epoch 0 idx k hk
  omega

private theorem read8_preserves_active (m : Lantern.Reference.Memory) (mem : Arm64.Memory)
    (a : Args) (idx : Nat)
    (hEp : ∀ j < 8, mem.read8 (addr (a.epoch + j)) = m (addr (a.epoch + j)))
    (hA : ∀ j < 8, mem.read8 (addr (validatorAddr m a idx + 104 + j)) = m (addr (validatorAddr m a idx + 104 + j)))
    (hX : ∀ j < 8, mem.read8 (addr (validatorAddr m a idx + 112 + j)) = m (addr (validatorAddr m a idx + 112 + j))) :
    Lantern.Reference.IsActiveValidator.activeBool (fun p => mem.read8 p)
        ⟨validatorAddr m a idx, a.epoch, 0⟩ =
      isValidatorActive a.preset m a.state a.epoch idx := by
  rw [Lantern.Reference.IsActiveValidator.activeBool_eq]
  unfold isValidatorActive
  rw [Lantern.Reference.IsActiveValidator.activeBool_eq]
  have he : u64At (fun p => mem.read8 p) a.epoch = u64At m a.epoch := u64At_eq_of_agree _ m a.epoch hEp
  have ha : u64At (fun p => mem.read8 p) (validatorAddr m a idx + 104) = u64At m (validatorAddr m a idx + 104) :=
    u64At_eq_of_agree _ m (validatorAddr m a idx + 104) hA
  have hx : u64At (fun p => mem.read8 p) (validatorAddr m a idx + 112) = u64At m (validatorAddr m a idx + 112) :=
    u64At_eq_of_agree _ m (validatorAddr m a idx + 112) hX
  unfold validatorAddr validatorAddrAt at ha hx ⊢
  rw [he, ha, hx]

/-! ### Trace Filtering Helpers for Stack Slots & Raw Addresses -/

private theorem stack_slot_addresses_in_stack (e : Contract.Env) (hsb : e.stackBytes = 112)
    (hroom : 112 ≤ e.state.sp.toNat) (w : Bool) {off : Nat} (hoff : off + 8 ≤ 112) :
    ∀ p ∈ DataAccess.addresses { write := w, address := e.state.sp - 112#64 + BitVec.ofNat 64 off, bytes := 8 },
      stack e p := by
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  simpa [stack, hsb] using stack_slot_within hroom hoff hj

private theorem dataBytes_eq_filter (e : Contract.Env) (w : Bool) (evs : List Event) :
    dataBytes e w evs =
      (((evs.flatMap Event.accesses).filter (fun da => da.write == w)).flatMap DataAccess.addresses).filter
        (pubFilter e) := rfl

private theorem dataBytes_filter_eq_nil_of_all (e : Contract.Env) (w : Bool) (evs : List Event)
    (h : ∀ ev ∈ evs, ∀ da ∈ ev.accesses, da.write = w → ∀ p ∈ da.addresses, stack e p) :
    dataBytes e w evs = [] := by
  rw [dataBytes_eq_filter, List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, List.mem_filter] at hp
  obtain ⟨da, ⟨⟨ev, hev, hda⟩, hw⟩, hp_mem⟩ := hp
  have hw' : da.write = w := beq_iff_eq.mp hw
  simp [pubFilter, h ev hev da hda hw' p hp_mem]

private theorem addr8_of_dataAccess (w : Bool) (a : Nat) :
    DataAccess.addresses { write := w, address := addr a, bytes := 8 } = addr8 a := rfl

private theorem sub_sp_112_add_0 (sp0 : BitVec 64) : sp0 - 112#64 + 0#64 = sp0 - 112#64 := by
  rw [BitVec.add_zero]

/-! ### Common Epilogue (`it27..it33` and `it35..it41`) -/

private def epilInstrs : List Arm64.Instr :=
  [it27, it28, it29, it30, it31, it32, it33]

private theorem eval_restore_epil (e : Contract.Env) (p : Preset) (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords p).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat) (hSp16 : e.state.sp.toNat % 16 = 0)
    (hStkPerm : ∀ q, stack e q → e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true)
    (hMk : e.mkEvent = mkEvent)
    (k : Nat) (hk0 : k = 27 ∨ k = 35)
    (s : Arm64.State)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * (tailStart p + k)))
    (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_load : e.prog.CodeLoaded s.mem)
    (hs_perm : ∀ q, s.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false)
    (hs_slots : SavedSlots e s.mem)
    (retVal : BitVec 64) (hs_x0 : s.readReg64 (.gpr 0#5) = retVal) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 7 ∧
      f.status = .Running ∧
      f.mem = s.mem ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      f.readReg64 (argReg 0) = retVal ∧
      (∀ r, 19 ≤ r → r ≤ 29 → f.readReg64 (argReg r) = e.state.readReg64 (argReg r)) ∧
      f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      stackUse e evs ≤ 112 := by
  have hk_bound : ∀ off, off < 7 → tailStart p + k + off < (presetWords p).size := by
    intro off hoff; rw [presetWords_size]; rcases hk0 with rfl | rfl <;> omega
  have hne_call : ∀ off, off < 7 → tailStart p + k + off ≠ callIdx p := by
    intro off hoff; simp only [callIdx]; rcases hk0 with rfl | rfl <;> omega
  have hdec : ∀ off (h : off < 7),
      e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * (tailStart p + k + off))) =
        some (epilInstrs[off]'(by simp [epilInstrs]; omega)) := by
    intro off hoff
    have hf := fetch_linked_word e p calleeBase hText hProg hPlaced (tailStart p + k + off)
      (hk_bound off hoff) s.mem hs_load
    rw [linkedArr_ne_call p e.base calleeBase _ (by rw [← presetWords_size]; exact hk_bound off hoff) (hne_call off hoff)] at hf
    rw [hf]
    rcases hk0 with rfl | rfl
    · match off with
      | 0 => simpa [epilInstrs] using dec_t27 p
      | 1 => simpa [epilInstrs] using dec_t28 p
      | 2 => simpa [epilInstrs] using dec_t29 p
      | 3 => simpa [epilInstrs] using dec_t30 p
      | 4 => simpa [epilInstrs] using dec_t31 p
      | 5 => simpa [epilInstrs] using dec_t32 p
      | 6 => simpa [epilInstrs] using dec_t33 p
      | _ + 7 => omega
    · match off with
      | 0 => simpa [epilInstrs, it35, it27] using dec_t35 p
      | 1 => simpa [epilInstrs, it36, it28] using dec_t36 p
      | 2 => simpa [epilInstrs, it37, it29] using dec_t37 p
      | 3 => simpa [epilInstrs, it38, it30] using dec_t38 p
      | 4 => simpa [epilInstrs, it39, it31] using dec_t39 p
      | 5 => simpa [epilInstrs, it40, it32] using dec_t40 p
      | 6 => simpa [epilInstrs, it41, it33] using dec_t41 p
      | _ + 7 => omega
  have hSpBaseAligned : s.spAligned = true := by
    apply spAligned_of_mod16; rw [hs_sp]; exact spBase_mod16 hSp16 hRoom
  have hCanR : ∀ off, off + 8 ≤ 112 →
      s.mem.canRead (s.sp + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff; rw [hs_sp]
    exact canRead8_stack_slot hSb hRoom hs_perm hs_lazy hStkPerm hoff
  rcases hs_slots with ⟨hs0, hs8, hs16, hs24, hs32, hs40, hs48, hs56, hs64, hs72, hs80, hs88⟩
  have hEa27 : evalAddrMode s (.Offset .sp 80#64) = (s.sp + 80#64, none) := by
    simp [evalAddrMode, Arm64.State.readReg64]
  have hf0 : e.prog.fetchMem s.mem s.pc = some it27 := by
    rw [hs_pc, show 4 * (tailStart p + k) = 4 * (tailStart p + k + 0) from by omega]
    simpa [epilInstrs] using hdec 0 (by omega)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst it27 s := ⟨_, rfl⟩
  have hEa27_addr : s.sp + 80#64 = e.state.sp - 112#64 + 80#64 := by rw [hs_sp]
  have hEa27_addr8 : s.sp + 80#64 + 8#64 = e.state.sp - 112#64 + 88#64 := by
    rw [hs_sp, BitVec.add_assoc]; rfl
  have s1_eq : s1 = ((s.writeReg64 (.gpr 27#5) (e.state.readReg64 (.gpr 27#5))).writeReg64
      (.gpr 28#5) (e.state.readReg64 (.gpr 28#5))).setPC (e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 1))) := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it27, execLdp]
    have hc1 := hCanR 80 (by omega); have hc2 := hCanR 88 (by omega)
    have hc2' : s.mem.canRead (s.sp + 80#64 + 8#64) 8 = true := by
      simpa [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
        show (80#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 88 from rfl] using hc2
    have hr1 : s.mem.read64 (s.sp + 80#64) = e.state.readReg64 (.gpr 27#5) := by rw [hEa27_addr]; exact hs80
    have hr2 : s.mem.read64 (s.sp + 80#64 + 8#64) = e.state.readReg64 (.gpr 28#5) := by rw [hEa27_addr8]; exact hs88
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hSpBaseAligned, hEa27,
      show MemWidth.X64.bytes = 8 from rfl, hc1, hc2', Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.readSized, hr1, hr2,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs_pc]
    rw [pc_step_eq e.base (4 * (tailStart p + k)) (4 * (tailStart p + k + 1)) (by omega)]
    rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hs_run
  have hs1_mem : s1.mem = s.mem := by rw [s1_eq]; rfl
  have hs1_sp : s1.sp = e.state.sp - 112#64 := by rw [s1_eq]; exact hs_sp
  have hs1_aligned : s1.spAligned = true := by
    apply spAligned_of_mod16; rw [hs1_sp]; exact spBase_mod16 hSp16 hRoom
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 1)) := by rw [s1_eq]; rfl
  -- step 1: it28 ldp x25, x26, [sp, #64]
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some it28 := by
    rw [hs1_mem, hs1_pc]; simpa [epilInstrs] using hdec 1 (by omega)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst it28 s1 := ⟨_, rfl⟩
  have hEa28 : evalAddrMode s1 (.Offset .sp 64#64) = (s1.sp + 64#64, none) := by
    simp [evalAddrMode, Arm64.State.readReg64]
  have s2_eq : s2 = ((s1.writeReg64 (.gpr 25#5) (e.state.readReg64 (.gpr 25#5))).writeReg64
      (.gpr 26#5) (e.state.readReg64 (.gpr 26#5))).setPC (e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 2))) := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it28, execLdp]
    have hc1 := hCanR 64 (by omega); have hc2 := hCanR 72 (by omega)
    have hsp_eq : s1.sp = s.sp := hs1_sp.trans hs_sp.symm
    have hEa1 : s1.sp + 64#64 = e.state.sp - 112#64 + 64#64 := by rw [hs1_sp]
    have hEa2 : s1.sp + 64#64 + 8#64 = e.state.sp - 112#64 + 72#64 := by
      rw [hs1_sp, BitVec.add_assoc]; rfl
    have hc1' : s1.mem.canRead (s1.sp + 64#64) 8 = true := by rw [hs1_mem, hsp_eq]; exact hc1
    have hc2' : s1.mem.canRead (s1.sp + 64#64 + 8#64) 8 = true := by
      rw [hs1_mem, hsp_eq, BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 72 from rfl]; exact hc2
    have hr1 : s1.mem.read64 (s1.sp + 64#64) = e.state.readReg64 (.gpr 25#5) := by
      rw [hs1_mem, hEa1]; exact hs64
    have hr2 : s1.mem.read64 (s1.sp + 64#64 + 8#64) = e.state.readReg64 (.gpr 26#5) := by
      rw [hs1_mem, hEa2]; exact hs72
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hs1_aligned, hEa28,
      show MemWidth.X64.bytes = 8 from rfl, hc1', hc2', Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.readSized, hr1, hr2,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs1_pc]
    rw [pc_step_eq e.base (4 * (tailStart p + k + 1)) (4 * (tailStart p + k + 2)) (by omega)]
    rfl
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_mem : s2.mem = s.mem := by rw [s2_eq]; exact hs1_mem
  have hs2_sp : s2.sp = e.state.sp - 112#64 := by rw [s2_eq]; exact hs1_sp
  have hs2_aligned : s2.spAligned = true := by
    apply spAligned_of_mod16; rw [hs2_sp]; exact spBase_mod16 hSp16 hRoom
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 2)) := by rw [s2_eq]; rfl
  -- step 2: it29 ldp x23, x24, [sp, #48]
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some it29 := by
    rw [hs2_mem, hs2_pc]; simpa [epilInstrs] using hdec 2 (by omega)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst it29 s2 := ⟨_, rfl⟩
  have hEa29 : evalAddrMode s2 (.Offset .sp 48#64) = (s2.sp + 48#64, none) := by
    simp [evalAddrMode, Arm64.State.readReg64]
  have s3_eq : s3 = ((s2.writeReg64 (.gpr 23#5) (e.state.readReg64 (.gpr 23#5))).writeReg64
      (.gpr 24#5) (e.state.readReg64 (.gpr 24#5))).setPC (e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 3))) := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it29, execLdp]
    have hc1 := hCanR 48 (by omega); have hc2 := hCanR 56 (by omega)
    have hsp_eq : s2.sp = s.sp := hs2_sp.trans hs_sp.symm
    have hEa1 : s2.sp + 48#64 = e.state.sp - 112#64 + 48#64 := by rw [hs2_sp]
    have hEa2 : s2.sp + 48#64 + 8#64 = e.state.sp - 112#64 + 56#64 := by
      rw [hs2_sp, BitVec.add_assoc]; rfl
    have hc1' : s2.mem.canRead (s2.sp + 48#64) 8 = true := by rw [hs2_mem, hsp_eq]; exact hc1
    have hc2' : s2.mem.canRead (s2.sp + 48#64 + 8#64) 8 = true := by
      rw [hs2_mem, hsp_eq, BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 56 from rfl]; exact hc2
    have hr1 : s2.mem.read64 (s2.sp + 48#64) = e.state.readReg64 (.gpr 23#5) := by
      rw [hs2_mem, hEa1]; exact hs48
    have hr2 : s2.mem.read64 (s2.sp + 48#64 + 8#64) = e.state.readReg64 (.gpr 24#5) := by
      rw [hs2_mem, hEa2]; exact hs56
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hs2_aligned, hEa29,
      show MemWidth.X64.bytes = 8 from rfl, hc1', hc2', Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.readSized, hr1, hr2,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs2_pc]
    rw [pc_step_eq e.base (4 * (tailStart p + k + 2)) (4 * (tailStart p + k + 3)) (by omega)]
    rfl
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs3_mem : s3.mem = s.mem := by rw [s3_eq]; exact hs2_mem
  have hs3_sp : s3.sp = e.state.sp - 112#64 := by rw [s3_eq]; exact hs2_sp
  have hs3_aligned : s3.spAligned = true := by
    apply spAligned_of_mod16; rw [hs3_sp]; exact spBase_mod16 hSp16 hRoom
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 3)) := by rw [s3_eq]; rfl
  -- step 3: it30 ldp x21, x22, [sp, #32]
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some it30 := by
    rw [hs3_mem, hs3_pc]; simpa [epilInstrs] using hdec 3 (by omega)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst it30 s3 := ⟨_, rfl⟩
  have hEa30 : evalAddrMode s3 (.Offset .sp 32#64) = (s3.sp + 32#64, none) := by
    simp [evalAddrMode, Arm64.State.readReg64]
  have s4_eq : s4 = ((s3.writeReg64 (.gpr 21#5) (e.state.readReg64 (.gpr 21#5))).writeReg64
      (.gpr 22#5) (e.state.readReg64 (.gpr 22#5))).setPC (e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 4))) := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it30, execLdp]
    have hc1 := hCanR 32 (by omega); have hc2 := hCanR 40 (by omega)
    have hsp_eq : s3.sp = s.sp := hs3_sp.trans hs_sp.symm
    have hEa1 : s3.sp + 32#64 = e.state.sp - 112#64 + 32#64 := by rw [hs3_sp]
    have hEa2 : s3.sp + 32#64 + 8#64 = e.state.sp - 112#64 + 40#64 := by
      rw [hs3_sp, BitVec.add_assoc]; rfl
    have hc1' : s3.mem.canRead (s3.sp + 32#64) 8 = true := by rw [hs3_mem, hsp_eq]; exact hc1
    have hc2' : s3.mem.canRead (s3.sp + 32#64 + 8#64) 8 = true := by
      rw [hs3_mem, hsp_eq, BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 40 from rfl]; exact hc2
    have hr1 : s3.mem.read64 (s3.sp + 32#64) = e.state.readReg64 (.gpr 21#5) := by
      rw [hs3_mem, hEa1]; exact hs32
    have hr2 : s3.mem.read64 (s3.sp + 32#64 + 8#64) = e.state.readReg64 (.gpr 22#5) := by
      rw [hs3_mem, hEa2]; exact hs40
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hs3_aligned, hEa30,
      show MemWidth.X64.bytes = 8 from rfl, hc1', hc2', Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.readSized, hr1, hr2,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs3_pc]
    rw [pc_step_eq e.base (4 * (tailStart p + k + 3)) (4 * (tailStart p + k + 4)) (by omega)]
    rfl
  have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
  have hs4_mem : s4.mem = s.mem := by rw [s4_eq]; exact hs3_mem
  have hs4_sp : s4.sp = e.state.sp - 112#64 := by rw [s4_eq]; exact hs3_sp
  have hs4_aligned : s4.spAligned = true := by
    apply spAligned_of_mod16; rw [hs4_sp]; exact spBase_mod16 hSp16 hRoom
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 4)) := by rw [s4_eq]; rfl
  -- step 4: it31 ldp x19, x20, [sp, #16]
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some it31 := by
    rw [hs4_mem, hs4_pc]; simpa [epilInstrs] using hdec 4 (by omega)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst it31 s4 := ⟨_, rfl⟩
  have hEa31 : evalAddrMode s4 (.Offset .sp 16#64) = (s4.sp + 16#64, none) := by
    simp [evalAddrMode, Arm64.State.readReg64]
  have s5_eq : s5 = ((s4.writeReg64 (.gpr 19#5) (e.state.readReg64 (.gpr 19#5))).writeReg64
      (.gpr 20#5) (e.state.readReg64 (.gpr 20#5))).setPC (e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 5))) := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it31, execLdp]
    have hc1 := hCanR 16 (by omega); have hc2 := hCanR 24 (by omega)
    have hsp_eq : s4.sp = s.sp := hs4_sp.trans hs_sp.symm
    have hEa1 : s4.sp + 16#64 = e.state.sp - 112#64 + 16#64 := by rw [hs4_sp]
    have hEa2 : s4.sp + 16#64 + 8#64 = e.state.sp - 112#64 + 24#64 := by
      rw [hs4_sp, BitVec.add_assoc]; rfl
    have hc1' : s4.mem.canRead (s4.sp + 16#64) 8 = true := by rw [hs4_mem, hsp_eq]; exact hc1
    have hc2' : s4.mem.canRead (s4.sp + 16#64 + 8#64) 8 = true := by
      rw [hs4_mem, hsp_eq, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 24 from rfl]; exact hc2
    have hr1 : s4.mem.read64 (s4.sp + 16#64) = e.state.readReg64 (.gpr 19#5) := by
      rw [hs4_mem, hEa1]; exact hs16
    have hr2 : s4.mem.read64 (s4.sp + 16#64 + 8#64) = e.state.readReg64 (.gpr 20#5) := by
      rw [hs4_mem, hEa2]; exact hs24
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hs4_aligned, hEa31,
      show MemWidth.X64.bytes = 8 from rfl, hc1', hc2', Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.readSized, hr1, hr2,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs4_pc]
    rw [pc_step_eq e.base (4 * (tailStart p + k + 4)) (4 * (tailStart p + k + 5)) (by omega)]
    rfl
  have hs5_run : s5.status = .Running := by rw [s5_eq]; exact hs4_run
  have hs5_mem : s5.mem = s.mem := by rw [s5_eq]; exact hs4_mem
  have hs5_sp : s5.sp = e.state.sp - 112#64 := by rw [s5_eq]; exact hs4_sp
  have hs5_aligned : s5.spAligned = true := by
    apply spAligned_of_mod16; rw [hs5_sp]; exact spBase_mod16 hSp16 hRoom
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 5)) := by rw [s5_eq]; rfl
  -- step 5: it32 ldp x29, x30, [sp], #112
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some it32 := by
    rw [hs5_mem, hs5_pc]; simpa [epilInstrs] using hdec 5 (by omega)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst it32 s5 := ⟨_, rfl⟩
  have hEa32 : evalAddrMode s5 (.PostIndex .sp 112#64) = (s5.sp, some (.sp, e.state.sp)) := by
    simp [evalAddrMode, Arm64.State.readReg64, hs5_sp, BitVec.sub_add_cancel]
  have s6_eq : s6 = (((s5.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5)
      (e.state.readReg64 (.gpr 29#5))).writeReg64 (.gpr 30#5)
      (e.state.readReg64 (.gpr 30#5))).setPC (e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 6))) := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it32, execLdp]
    have hc1 := hCanR 0 (by omega); have hc2 := hCanR 8 (by omega)
    have hsp_eq : s5.sp = s.sp := hs5_sp.trans hs_sp.symm
    have hEa1 : s5.sp = e.state.sp - 112#64 + 0#64 := by rw [hs5_sp, BitVec.add_zero]
    have hEa2 : s5.sp + 8#64 = e.state.sp - 112#64 + 8#64 := by rw [hs5_sp]
    have hc1' : s5.mem.canRead s5.sp 8 = true := by
      rw [hs5_mem, hsp_eq]; simpa [BitVec.add_zero] using hc1
    have hc2' : s5.mem.canRead (s5.sp + 8#64) 8 = true := by
      rw [hs5_mem, hsp_eq]; exact hc2
    have hr1 : s5.mem.read64 s5.sp = e.state.readReg64 (.gpr 29#5) := by rw [hs5_mem, hEa1]; exact hs0
    have hr2 : s5.mem.read64 (s5.sp + 8#64) = e.state.readReg64 (.gpr 30#5) := by rw [hs5_mem, hEa2]; exact hs8
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hs5_aligned, hEa32,
      show MemWidth.X64.bytes = 8 from rfl, hc1', hc2', Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.readSized, hr1, hr2,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs5_pc]
    rw [pc_step_eq e.base (4 * (tailStart p + k + 5)) (4 * (tailStart p + k + 6)) (by omega)]
    rfl
  have hs6_run : s6.status = .Running := by rw [s6_eq]; exact hs5_run
  have hs6_mem : s6.mem = s.mem := by rw [s6_eq]; exact hs5_mem
  have hs6_sp : s6.sp = e.state.sp := by rw [s6_eq]; rfl
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (tailStart p + k + 6)) := by rw [s6_eq]; rfl
  have hs6_x30 : s6.readReg64 (.gpr 30#5) = ret e := by
    rw [s6_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  -- step 6: it33 ret x30
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some it33 := by
    rw [hs6_mem, hs6_pc]; simpa [epilInstrs] using hdec 6 (by omega)
  let f := e.prog.evalInst it33 s6
  have hf_eq : f = s6.setPC (ret e) := by
    dsimp only [f, Arm64.Program.evalInst, execInstWithSvc, it33]
    rw [hs6_x30]
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hs6_run
  have hf_mem : f.mem = s.mem := by rw [hf_eq]; exact hs6_mem
  have hf_pc : f.pc = ret e := by rw [hf_eq]; rfl
  have hf_sp : f.sp = e.state.sp := by rw [hf_eq]; exact hs6_sp
  have hwalk : DWalk e.prog e.mkEvent 0 s f
      [e.mkEvent it27 s, e.mkEvent it28 s1, e.mkEvent it29 s2,
       e.mkEvent it30 s3, e.mkEvent it31 s4, e.mkEvent it32 s5, e.mkEvent it33 s6] := by
    refine dwalk_flat_step hs_run hf0 (by decide) (by decide) ?_
    rw [← hs1]
    refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_
    rw [← hs2]
    refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_
    rw [← hs3]
    refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_
    rw [← hs4]
    refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_
    rw [← hs5]
    refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_
    rw [← hs6]
    exact .last hs6_run hf6 rfl hf_run
  have hkeep_non : ∀ (st : Arm64.State) (r₁ r₂ : BitVec 5) (v₁ v₂ : BitVec 64) (q : BitVec 5),
      q ≠ r₁ → q ≠ r₂ → q ≠ 31#5 →
      ((st.writeReg64 (.gpr r₁) v₁).writeReg64 (.gpr r₂) v₂).readReg64 (.gpr q) = st.readReg64 (.gpr q) := by
    intro st r₁ r₂ v₁ v₂ q h1 h2 _
    rw [writeReg64_readReg64_diff _ r₂ q _ h2, writeReg64_readReg64_diff _ r₁ q _ h1]
  have hs1_other : ∀ q : BitVec 5, q ≠ 27#5 → q ≠ 28#5 → q ≠ 31#5 →
      s1.readReg64 (.gpr q) = s.readReg64 (.gpr q) := by
    intro q h1 h2 h31; rw [s1_eq, readReg64_setPC]; exact hkeep_non s 27#5 28#5 _ _ q h1 h2 h31
  have hs2_other : ∀ q : BitVec 5, q ≠ 25#5 → q ≠ 26#5 → q ≠ 27#5 → q ≠ 28#5 → q ≠ 31#5 →
      s2.readReg64 (.gpr q) = s.readReg64 (.gpr q) := by
    intro q h1 h2 h3 h4 h31; rw [s2_eq, readReg64_setPC, hkeep_non s1 25#5 26#5 _ _ q h1 h2 h31]
    exact hs1_other q h3 h4 h31
  have hs3_other : ∀ q : BitVec 5, q ≠ 23#5 → q ≠ 24#5 → q ≠ 25#5 → q ≠ 26#5 → q ≠ 27#5 → q ≠ 28#5 → q ≠ 31#5 →
      s3.readReg64 (.gpr q) = s.readReg64 (.gpr q) := by
    intro q h1 h2 h3 h4 h5 h6 h31; rw [s3_eq, readReg64_setPC, hkeep_non s2 23#5 24#5 _ _ q h1 h2 h31]
    exact hs2_other q h3 h4 h5 h6 h31
  have hs4_other : ∀ q : BitVec 5, q ≠ 21#5 → q ≠ 22#5 → q ≠ 23#5 → q ≠ 24#5 → q ≠ 25#5 → q ≠ 26#5 → q ≠ 27#5 → q ≠ 28#5 → q ≠ 31#5 →
      s4.readReg64 (.gpr q) = s.readReg64 (.gpr q) := by
    intro q h1 h2 h3 h4 h5 h6 h7 h8 h31; rw [s4_eq, readReg64_setPC, hkeep_non s3 21#5 22#5 _ _ q h1 h2 h31]
    exact hs3_other q h3 h4 h5 h6 h7 h8 h31
  have hs5_other : ∀ q : BitVec 5, q ≠ 19#5 → q ≠ 20#5 → q ≠ 21#5 → q ≠ 22#5 → q ≠ 23#5 → q ≠ 24#5 → q ≠ 25#5 → q ≠ 26#5 → q ≠ 27#5 → q ≠ 28#5 → q ≠ 31#5 →
      s5.readReg64 (.gpr q) = s.readReg64 (.gpr q) := by
    intro q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h31; rw [s5_eq, readReg64_setPC, hkeep_non s4 19#5 20#5 _ _ q h1 h2 h31]
    exact hs4_other q h3 h4 h5 h6 h7 h8 h9 h10 h31
  have hs6_gpr_sp : ∀ q : BitVec 5, q ≠ 29#5 → q ≠ 30#5 → q ≠ 31#5 →
      (((s5.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5) (e.state.readReg64 (.gpr 29#5))).writeReg64
        (.gpr 30#5) (e.state.readReg64 (.gpr 30#5))).readReg64 (.gpr q) = s5.readReg64 (.gpr q) := by
    intro q h29 h30 h31
    rw [writeReg64_readReg64_diff _ 30#5 q _ h30, writeReg64_readReg64_diff _ 29#5 q _ h29]
    rfl
  refine ⟨f, _, hwalk, rfl, hf_run, hf_mem, hf_pc, hf_sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_eq, readReg64_setPC, s6_eq, readReg64_setPC]
    dsimp only [argReg]
    rw [hs6_gpr_sp 0#5 (by decide) (by decide) (by decide)]
    rw [hs5_other 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hs_x0
  · intro r hr1 hr2
    rw [hf_eq, readReg64_setPC, s6_eq, readReg64_setPC]
    have hr_cases : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [argReg]
      rw [hs6_gpr_sp 19#5 (by decide) (by decide) (by decide), s5_eq, readReg64_setPC,
        writeReg64_readReg64_diff _ 20#5 19#5 _ (by decide), writeReg64_readReg64_same _ 19#5 (by decide)]
    · dsimp only [argReg]
      rw [hs6_gpr_sp 20#5 (by decide) (by decide) (by decide), s5_eq, readReg64_setPC,
        writeReg64_readReg64_same _ 20#5 (by decide)]
    · dsimp only [argReg]
      rw [hs6_gpr_sp 21#5 (by decide) (by decide) (by decide), s5_eq, readReg64_setPC,
        hkeep_non s4 19#5 20#5 _ _ 21#5 (by decide) (by decide) (by decide), s4_eq, readReg64_setPC,
        writeReg64_readReg64_diff _ 22#5 21#5 _ (by decide), writeReg64_readReg64_same _ 21#5 (by decide)]
    · dsimp only [argReg]
      rw [hs6_gpr_sp 22#5 (by decide) (by decide) (by decide), s5_eq, readReg64_setPC,
        hkeep_non s4 19#5 20#5 _ _ 22#5 (by decide) (by decide) (by decide), s4_eq, readReg64_setPC,
        writeReg64_readReg64_same _ 22#5 (by decide)]
    · dsimp only [argReg]
      rw [hs6_gpr_sp 23#5 (by decide) (by decide) (by decide), s5_eq, readReg64_setPC,
        hkeep_non s4 19#5 20#5 _ _ 23#5 (by decide) (by decide) (by decide), s4_eq, readReg64_setPC,
        hkeep_non s3 21#5 22#5 _ _ 23#5 (by decide) (by decide) (by decide), s3_eq, readReg64_setPC,
        writeReg64_readReg64_diff _ 24#5 23#5 _ (by decide), writeReg64_readReg64_same _ 23#5 (by decide)]
    · dsimp only [argReg]
      rw [hs6_gpr_sp 24#5 (by decide) (by decide) (by decide), s5_eq, readReg64_setPC,
        hkeep_non s4 19#5 20#5 _ _ 24#5 (by decide) (by decide) (by decide), s4_eq, readReg64_setPC,
        hkeep_non s3 21#5 22#5 _ _ 24#5 (by decide) (by decide) (by decide), s3_eq, readReg64_setPC,
        writeReg64_readReg64_same _ 24#5 (by decide)]
    · dsimp only [argReg]
      rw [hs6_gpr_sp 25#5 (by decide) (by decide) (by decide), s5_eq, readReg64_setPC,
        hkeep_non s4 19#5 20#5 _ _ 25#5 (by decide) (by decide) (by decide), s4_eq, readReg64_setPC,
        hkeep_non s3 21#5 22#5 _ _ 25#5 (by decide) (by decide) (by decide), s3_eq, readReg64_setPC,
        hkeep_non s2 23#5 24#5 _ _ 25#5 (by decide) (by decide) (by decide), s2_eq, readReg64_setPC,
        writeReg64_readReg64_diff _ 26#5 25#5 _ (by decide), writeReg64_readReg64_same _ 25#5 (by decide)]
    · dsimp only [argReg]
      rw [hs6_gpr_sp 26#5 (by decide) (by decide) (by decide), s5_eq, readReg64_setPC,
        hkeep_non s4 19#5 20#5 _ _ 26#5 (by decide) (by decide) (by decide), s4_eq, readReg64_setPC,
        hkeep_non s3 21#5 22#5 _ _ 26#5 (by decide) (by decide) (by decide), s3_eq, readReg64_setPC,
        hkeep_non s2 23#5 24#5 _ _ 26#5 (by decide) (by decide) (by decide), s2_eq, readReg64_setPC,
        writeReg64_readReg64_same _ 26#5 (by decide)]
    · dsimp only [argReg]
      rw [hs6_gpr_sp 27#5 (by decide) (by decide) (by decide), s5_eq, readReg64_setPC,
        hkeep_non s4 19#5 20#5 _ _ 27#5 (by decide) (by decide) (by decide), s4_eq, readReg64_setPC,
        hkeep_non s3 21#5 22#5 _ _ 27#5 (by decide) (by decide) (by decide), s3_eq, readReg64_setPC,
        hkeep_non s2 23#5 24#5 _ _ 27#5 (by decide) (by decide) (by decide), s2_eq, readReg64_setPC,
        hkeep_non s1 25#5 26#5 _ _ 27#5 (by decide) (by decide) (by decide), s1_eq, readReg64_setPC,
        writeReg64_readReg64_diff _ 28#5 27#5 _ (by decide), writeReg64_readReg64_same _ 27#5 (by decide)]
    · dsimp only [argReg]
      rw [hs6_gpr_sp 28#5 (by decide) (by decide) (by decide), s5_eq, readReg64_setPC,
        hkeep_non s4 19#5 20#5 _ _ 28#5 (by decide) (by decide) (by decide), s4_eq, readReg64_setPC,
        hkeep_non s3 21#5 22#5 _ _ 28#5 (by decide) (by decide) (by decide), s3_eq, readReg64_setPC,
        hkeep_non s2 23#5 24#5 _ _ 28#5 (by decide) (by decide) (by decide), s2_eq, readReg64_setPC,
        hkeep_non s1 25#5 26#5 _ _ 28#5 (by decide) (by decide) (by decide), s1_eq, readReg64_setPC,
        writeReg64_readReg64_same _ 28#5 (by decide)]
    · dsimp only [argReg]
      rw [writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide), writeReg64_readReg64_same _ 29#5 (by decide)]
  · rw [hf_eq, readReg64_setPC, s6_eq, readReg64_setPC]
    dsimp only [argReg]
    rw [hs6_gpr_sp 18#5 (by decide) (by decide) (by decide)]
    exact hs5_other 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · apply dataBytes_filter_eq_nil_of_all
    intro ev hev da hda _ q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it27,
        hEa27, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 80) (by omega) q (by simpa [hs_sp] using hq)
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 88) (by omega) q (by simpa [hs_sp, BitVec.add_assoc, show (80#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 88 from rfl] using hq)
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it28,
        hEa28, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 64) (by omega) q (by simpa [hs1_sp] using hq)
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 72) (by omega) q (by simpa [hs1_sp, BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 72 from rfl] using hq)
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it29,
        hEa29, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 48) (by omega) q (by simpa [hs2_sp] using hq)
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 56) (by omega) q (by simpa [hs2_sp, BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 56 from rfl] using hq)
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it30,
        hEa30, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 32) (by omega) q (by simpa [hs3_sp] using hq)
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 40) (by omega) q (by simpa [hs3_sp, BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 40 from rfl] using hq)
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it31,
        hEa31, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 16) (by omega) q (by simpa [hs4_sp] using hq)
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 24) (by omega) q (by simpa [hs4_sp, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 24 from rfl] using hq)
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it32,
        hEa32, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 0) (by omega) q (by simpa [hs5_sp, BitVec.add_zero] using hq)
      · exact stack_slot_addresses_in_stack e hSb hRoom false (off := 8) (by omega) q (by simpa [hs5_sp] using hq)
    · simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it33] at hda
  · apply dataBytes_filter_eq_nil_of_all
    intro ev hev da hda hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses,
        it27, it28, it29, it30, it31, it32, it33, hEa27, hEa28, hEa29, hEa30, hEa31, hEa32] at hda
    all_goals (rcases hda with rfl | rfl <;> simp_all)
  · apply calls_eq_nil_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it27, it28, it29, it30, it31, it32, it33]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs_sp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, BitVec.sub_self, sub_sp_112_toNat _ hRoom,
        show (0#64 : BitVec 64).toNat = 0 from rfl] <;> omega
  · apply stackUse_le_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs_sp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, BitVec.sub_self, sub_sp_112_toNat _ hRoom,
        show (0#64 : BitVec 64).toNat = 0 from rfl] <;> omega


/-! ### Prologue, Preset Load, Capacity Check & Too-Small Return -/

private theorem bv_movk16_128_8 :
    ((0x128#16 : BitVec 16).zeroExtend 64 &&& ~~~(0xffff#64 <<< 16)) |||
      ((0x8#16 : BitVec 16).zeroExtend 64 <<< 16) = 0x80128#64 := by
  have h1 : (0x128#16 : BitVec 16).zeroExtend 64 = 0x128#64 := rfl
  have h2 : (0x8#16 : BitVec 16).zeroExtend 64 <<< 16 = 0x80000#64 := rfl
  have h3 : (0xffff#64 <<< 16 : BitVec 64) = 0xffff0000#64 := rfl
  rw [h1, h2, h3]
  have hnot : ~~~(0xffff0000#64 : BitVec 64) = 0xffffffff0000ffff#64 := by
    apply BitVec.eq_of_toNat_eq
    have : (~~~(0xffff0000#64 : BitVec 64)).toNat = 2 ^ 64 - 1 - 0xffff0000 := BitVec.toNat_not
    rw [this]; decide
  rw [hnot]; decide

private theorem bv_movk16_130_8 :
    ((0x130#16 : BitVec 16).zeroExtend 64 &&& ~~~(0xffff#64 <<< 16)) |||
      ((0x8#16 : BitVec 16).zeroExtend 64 <<< 16) = 0x80130#64 := by
  have h1 : (0x130#16 : BitVec 16).zeroExtend 64 = 0x130#64 := rfl
  have h2 : (0x8#16 : BitVec 16).zeroExtend 64 <<< 16 = 0x80000#64 := rfl
  have h3 : (0xffff#64 <<< 16 : BitVec 64) = 0xffff0000#64 := rfl
  rw [h1, h2, h3]
  have hnot : ~~~(0xffff0000#64 : BitVec 64) = 0xffffffff0000ffff#64 := by
    apply BitVec.eq_of_toNat_eq
    have : (~~~(0xffff0000#64 : BitVec 64)).toNat = 2 ^ 64 - 1 - 0xffff0000 := BitVec.toNat_not
    rw [this]; decide
  rw [hnot]; decide

private theorem addr_add_mul8_step (base off : Nat) :
    addr (base + 24 + 8 * off) + 8#64 = addr (base + 24 + 8 * (off + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.add_assoc, Nat.mul_add]

private theorem addr_add_128_step (base : Nat) :
    addr base + 0x80#64 = addr (base + 128) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add]

private theorem pc_branch_step (base : BitVec 64) (a b : Nat) (disp : BitVec 64)
    (h : BitVec.ofNat 64 (4 * a) + disp = BitVec.ofNat 64 (4 * b)) :
    (base + BitVec.ofNat 64 (4 * a)) + disp = base + BitVec.ofNat 64 (4 * b) := by
  rw [BitVec.add_assoc, h]

private theorem evalLogical_W64_ORR (x y : BitVec 64) (ps : PState) :
    evalLogical .W64 .ORR x y ps = (x ||| y, none) := rfl

private theorem sub_sp_112_eq_add_neg (sp0 : BitVec 64) :
    sp0 + (-112#64) = sp0 - 112#64 := by
  apply BitVec.eq_of_toNat_eq
  have hlt := sp0.isLt
  have hneg : (-112#64 : BitVec 64).toNat = 2 ^ 64 - 112 := rfl
  rw [BitVec.toNat_add, hneg, BitVec.toNat_sub]
  simp only [show (112#64 : BitVec 64).toNat = 112 from rfl]
  omega

private theorem step_stp_offset (e : Contract.Env) (m : Lantern.Reference.Memory)
    (calleeBase : BitVec 64)
    (hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat) (hSp16 : e.state.sp.toNat % 16 = 0)
    (hStkPerm : ∀ q, stack e q → e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true)
    (s : Arm64.State) (r₁ r₂ : BitVec 5) (off₁ off₂ : Nat) (hoff₁ : off₁ + 8 ≤ 112) (hoff₂ : off₂ + 8 ≤ 112)
    (hoff_eq : off₂ = off₁ + 8) (k : Nat)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * k))
    (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_load : e.prog.CodeLoaded s.mem)
    (hs_cload : (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded s.mem)
    (hs_perm : ∀ q, s.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false)
    (hs_ns : ∀ q, ¬stack e q → s.mem.read8 q = m q) :
    let inst := Arm64.Instr.stp .W64 (.gpr r₁) (.gpr r₂) (.Offset .sp (BitVec.ofNat 64 off₁))
    let s' := e.prog.evalInst inst s
    let mem' := (s.mem.write64 (e.state.sp - 112#64 + BitVec.ofNat 64 off₁) (s.readReg64 (.gpr r₁))).write64
      (e.state.sp - 112#64 + BitVec.ofNat 64 off₂) (s.readReg64 (.gpr r₂))
    s' = (s.setMem mem').setPC (e.base + BitVec.ofNat 64 (4 * (k + 1))) ∧
    s'.status = .Running ∧
    s'.pc = e.base + BitVec.ofNat 64 (4 * (k + 1)) ∧
    s'.sp = e.state.sp - 112#64 ∧
    (∀ q, s'.readReg64 (.gpr q) = s.readReg64 (.gpr q)) ∧
    e.prog.CodeLoaded s'.mem ∧
    (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded s'.mem ∧
    (∀ q, s'.mem.perm q = e.state.mem.perm q) ∧
    (∀ q, e.state.mem.isLazyFree q = false → s'.mem.isLazyFree q = false) ∧
    (∀ q, ¬stack e q → s'.mem.read8 q = m q) ∧
    s'.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off₁) = s.readReg64 (.gpr r₁) ∧
    s'.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off₂) = s.readReg64 (.gpr r₂) ∧
    (∀ off, off + 8 ≤ 112 → (off + 8 ≤ off₁ ∨ off₂ + 8 ≤ off) →
      s'.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off) =
        s.mem.read64 (e.state.sp - 112#64 + BitVec.ofNat 64 off)) := by
  intro inst s' mem'
  have hAl : s.spAligned = true := by apply spAligned_of_mod16; rw [hs_sp]; exact spBase_mod16 hSp16 hRoom
  have hc1 : s.mem.canWrite (s.sp + BitVec.ofNat 64 off₁) 8 = true := by
    rw [hs_sp]; exact canWrite8_stack_slot hSb hRoom hs_perm hStkPerm hoff₁
  have hc2 : s.mem.canWrite (s.sp + BitVec.ofNat 64 off₁ + 8#64) 8 = true := by
    rw [hs_sp, BitVec.add_assoc, show BitVec.ofNat 64 off₁ + 8#64 = BitVec.ofNat 64 off₂ from by
      subst hoff_eq; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
    exact canWrite8_stack_slot hSb hRoom hs_perm hStkPerm hoff₂
  have hEa : evalAddrMode s (.Offset .sp (BitVec.ofNat 64 off₁)) = (s.sp + BitVec.ofNat 64 off₁, none) := by
    simp [evalAddrMode, Arm64.State.readReg64]
  have hs'_eq : s' = (s.setMem mem').setPC (e.base + BitVec.ofNat 64 (4 * (k + 1))) := by
    dsimp only [s', Arm64.Program.evalInst, execInstWithSvc, inst, execStp]
    have hsp1 : s.sp + BitVec.ofNat 64 off₁ = e.state.sp - 112#64 + BitVec.ofNat 64 off₁ := by rw [hs_sp]
    have hsp2 : s.sp + BitVec.ofNat 64 off₁ + 8#64 = e.state.sp - 112#64 + BitVec.ofNat 64 off₂ := by
      rw [hs_sp, BitVec.add_assoc]
      subst hoff_eq
      exact congrArg _ (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hAl, hEa,
      show MemWidth.X64.bytes = 8 from rfl, hc1, hc2, Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.writeSized,
      Arm64.State.advancePC, pc_setMem, hs_pc]
    rw [hsp2, hsp1, pc_step_eq e.base (4 * k) (4 * (k + 1)) (by omega)]
    rfl
  have hs'_mem : s'.mem = mem' := by rw [hs'_eq]; rfl
  have hc1' : s.mem.canWrite (e.state.sp - 112#64 + BitVec.ofNat 64 off₁) 8 = true := by rw [← hs_sp]; exact hc1
  have hc2' : (s.mem.write64 (e.state.sp - 112#64 + BitVec.ofNat 64 off₁) (s.readReg64 (.gpr r₁))).canWrite
      (e.state.sp - 112#64 + BitVec.ofNat 64 off₂) 8 = true := by
    refine canWrite_write64 (fun p => perm_write64 _ _ p _) ?_
    exact canWrite8_stack_slot hSb hRoom hs_perm hStkPerm hoff₂
  refine ⟨hs'_eq, by rw [hs'_eq]; exact hs_run, by rw [hs'_eq]; rfl, by rw [hs'_eq]; exact hs_sp,
    fun q => by rw [hs'_eq]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs'_mem]; exact codeLoaded_write64_of_canWrite (codeLoaded_write64_of_canWrite hs_load hc1' _) hc2' _
  · rw [hs'_mem]; exact codeLoaded_write64_of_canWrite (codeLoaded_write64_of_canWrite hs_cload hc1' _) hc2' _
  · intro q; rw [hs'_mem]; dsimp only [mem']; rw [perm_write64, perm_write64, hs_perm]
  · intro q hq; rw [hs'_mem]; dsimp only [mem']; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs_lazy q hq))
  · intro q hns
    rw [hs'_mem]; dsimp only [mem']
    rw [write64_stack_read8_nonstack _ hSb hRoom hoff₂ _ hns,
      write64_stack_read8_nonstack _ hSb hRoom hoff₁ _ hns, hs_ns q hns]
  · rw [hs'_mem]; dsimp only [mem']
    rw [read64_write64_disjoint _ _ _ _ (stack_slot_disjoint hRoom hoff₁ hoff₂ (Or.inl (by omega)))]
    exact read64_write64 _ _ _
  · rw [hs'_mem]; dsimp only [mem']; exact read64_write64 _ _ _
  · intro off hoff hdisj
    rw [hs'_mem]; dsimp only [mem']
    rw [read64_write64_disjoint _ _ _ _ (stack_slot_disjoint hRoom hoff hoff₂ (by rcases hdisj with h | h <;> omega)),
      read64_write64_disjoint _ _ _ _ (stack_slot_disjoint hRoom hoff hoff₁ (by rcases hdisj with h | h <;> omega))]

private theorem eval_prol (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hEo : e.entryOffset = 0)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hCalleeLoad : (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded e.state.mem)
    (hMk : e.mkEvent = mkEvent)
    (_hent : entryFootprint m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ s10 evs,
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 s10 f evs_tail →
        DWalk e.prog e.mkEvent 0 e.state f (evs ++ evs_tail)) ∧
      evs.length = 10 ∧
      s10.status = .Running ∧
      s10.pc = e.base + BitVec.ofNat 64 (4 * 10) ∧
      s10.sp = e.state.sp - 112#64 ∧
      s10.readReg64 (.gpr 19#5) = addr a.state ∧
      s10.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s10.readReg64 (.gpr 21#5) = addr a.out ∧
      s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      e.prog.CodeLoaded s10.mem ∧
      (Arm64.Program.ofWords calleeBase
        Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded s10.mem ∧
      (∀ q, s10.mem.perm q = e.state.mem.perm q) ∧
      (∀ q, e.state.mem.isLazyFree q = false → s10.mem.isLazyFree q = false) ∧
      SavedSlots e s10.mem ∧
      (∀ q, ¬stack e q → s10.mem.read8 q = m q) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      stackUse e evs ≤ 112 := by
  have hSb : e.stackBytes = 112 := hAdm.stackBytes
  have hRoom : 112 ≤ e.state.sp.toNat := hAdm.stackRoom
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hAdm.pc, hEo]
  have hSp16 : e.state.sp.toNat % 16 = 0 := hAdm.spAligned
  have hStkPerm : ∀ q, stack e q → e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true :=
    hAdm.stackPerm
  have hSpAligned0 : e.state.spAligned = true := spAligned_of_mod16 hSp16
  have hfetch : ∀ (k : Nat) (hk : k < 10) (mem : Arm64.Memory), e.prog.CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode ((presetWords a.preset)[k]!) := by
    intro k hk mem hcl
    have hk' : k < (presetWords a.preset).size := by rw [presetWords_size]; cases a.preset <;> simp [tailStart] <;> omega
    have hf := fetch_linked_word e a.preset calleeBase hText hProg hPlaced k hk' mem hcl
    rw [linkedArr_ne_call a.preset e.base calleeBase k (by rw [← presetWords_size]; exact hk')
      (by simp [callIdx]; cases a.preset <;> omega)] at hf
    rwa [getElem!_pos (presetWords a.preset) k hk']
  have hCanW0 : ∀ off, off + 8 ≤ 112 →
      e.state.mem.canWrite (e.state.sp - 112#64 + BitVec.ofNat 64 off) 8 = true :=
    fun off hoff => canWrite8_stack_slot hSb hRoom (fun _ => rfl) hStkPerm hoff
  -- i0: stp x29, x30, [sp, #-112]!
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPc0]; exact (hfetch 0 (by omega) _ hAdm.loaded).trans (dec_0 a.preset)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hEa0 : evalAddrMode e.state (.PreIndex .sp (-112#64)) =
      (e.state.sp - 112#64, some (.sp, e.state.sp - 112#64)) := by
    dsimp only [evalAddrMode, Arm64.State.readReg64]; rw [sub_sp_112_eq_add_neg]
  have s1_eq : s1 = ((e.state.setMem
      ((e.state.mem.write64 (e.state.sp - 112#64) (e.state.readReg64 (.gpr 29#5))).write64
        (e.state.sp - 112#64 + 8#64) (e.state.readReg64 (.gpr 30#5)))).writeReg64
      .sp (e.state.sp - 112#64)).setPC (e.base + BitVec.ofNat 64 (4 * 1)) := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hc1 : e.state.mem.canWrite (e.state.sp - 112#64) 8 = true := by
      simpa [BitVec.add_zero] using hCanW0 0 (by omega)
    have hc2 : e.state.mem.canWrite (e.state.sp - 112#64 + 8#64) 8 = true := hCanW0 8 (by omega)
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hSpAligned0, hEa0,
      show MemWidth.X64.bytes = 8 from rfl, hc1, hc2, Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.writeSized, Arm64.State.advancePC,
      pc_writeReg64, pc_setMem, hPc0]
    rw [pc_step_eq e.base (4 * 0) (4 * 1) (by omega)]
    rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [s1_eq]; rfl
  have hs1_sp : s1.sp = e.state.sp - 112#64 := by rw [s1_eq]; rfl
  have hs1_mem_eq : s1.mem =
      (e.state.mem.write64 (e.state.sp - 112#64) (e.state.readReg64 (.gpr 29#5))).write64
        (e.state.sp - 112#64 + 8#64) (e.state.readReg64 (.gpr 30#5)) := by rw [s1_eq]; rfl
  have hs1_perm : ∀ q, s1.mem.perm q = e.state.mem.perm q := fun q => by
    rw [hs1_mem_eq, perm_write64, perm_write64]
  have hs1_lazy : ∀ q, e.state.mem.isLazyFree q = false → s1.mem.isLazyFree q = false := fun q hq => by
    rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq)
  have hs1_load : e.prog.CodeLoaded s1.mem := by
    rw [hs1_mem_eq]
    refine codeLoaded_write64_of_canWrite (codeLoaded_write64_of_canWrite hAdm.loaded
      (by simpa [BitVec.add_zero] using hCanW0 0 (by omega)) _) ?_ _
    exact canWrite_write64 (fun _ => perm_write64 _ _ _ _) (hCanW0 8 (by omega))
  have hs1_cload : (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded s1.mem := by
    rw [hs1_mem_eq]
    refine codeLoaded_write64_of_canWrite (codeLoaded_write64_of_canWrite hCalleeLoad
      (by simpa [BitVec.add_zero] using hCanW0 0 (by omega)) _) ?_ _
    exact canWrite_write64 (fun _ => perm_write64 _ _ _ _) (hCanW0 8 (by omega))
  have hs1_ns : ∀ q, ¬stack e q → s1.mem.read8 q = m q := fun q hns => by
    rw [hs1_mem_eq,
      show e.state.sp - 112#64 + 8#64 = e.state.sp - 112#64 + BitVec.ofNat 64 8 from rfl,
      write64_stack_read8_nonstack _ hSb hRoom (off := 8) (by omega) _ hns,
      show e.state.sp - 112#64 = e.state.sp - 112#64 + BitVec.ofNat 64 0 from by
        rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero],
      write64_stack_read8_nonstack _ hSb hRoom (off := 0) (by omega) _ hns,
      hAdm.memory]
  have hs1_s0 : s1.mem.read64 (e.state.sp - 112#64 + 0#64) = e.state.readReg64 (.gpr 29#5) := by
    rw [hs1_mem_eq, BitVec.add_zero]
    have hd := stack_slot_disjoint hRoom (off1 := 0) (off2 := 8) (by omega) (by omega) (Or.inl (by omega))
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at hd
    rw [read64_write64_disjoint _ _ _ _ hd]
    exact read64_write64 _ _ _
  have hs1_s8 : s1.mem.read64 (e.state.sp - 112#64 + 8#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [hs1_mem_eq]; exact read64_write64 _ _ _
  have hs1_gpr : ∀ q : BitVec 5, s1.readReg64 (.gpr q) = e.state.readReg64 (.gpr q) := fun q => by
    rw [s1_eq, readReg64_setPC]; rfl
  -- i1: add x29, sp, #0
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc]; exact (hfetch 1 (by omega) _ hs1_load).trans (dec_1 a.preset)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have s2_eq : s2 = (s1.writeReg64 (.gpr 29#5) (e.state.sp - 112#64)).setPC (e.base + BitVec.ofNat 64 (4 * 2)) := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp only [Arm64.State.readReg, show s1.readReg64 .sp = e.state.sp - 112#64 from hs1_sp,
      show (0#12 : BitVec 12).zeroExtend 64 = 0#64 from rfl, Bool.false_eq_true, ↓reduceIte,
      evalAddSub_W64_ADD, addWithCarry64_false_res, BitVec.add_zero, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hs1_pc]
    rw [pc_step_eq e.base (4 * 1) (4 * 2) (by omega)]
    rfl
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [s2_eq]; rfl
  have hs2_sp : s2.sp = e.state.sp - 112#64 := by rw [s2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [s2_eq]; rfl
  have hs2_gpr : ∀ q : BitVec 5, q ≠ 29#5 → s2.readReg64 (.gpr q) = e.state.readReg64 (.gpr q) := by
    intro q hq; rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 29#5 q _ hq]; exact hs1_gpr q
  -- i2..i6: stp pairs
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_mem, hs2_pc]; exact (hfetch 2 (by omega) _ (hs2_mem ▸ hs1_load)).trans (dec_2 a.preset)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  obtain ⟨s3_eq, hs3_run, hs3_pc, hs3_sp, hs3_gpr, hs3_load, hs3_cload, hs3_perm, hs3_lazy, hs3_ns, hs3_s16, hs3_s24, hs3_keep⟩ :=
    step_stp_offset e m calleeBase hSb hRoom hSp16 hStkPerm s2 19#5 20#5 16 24 (by omega) (by omega) rfl 2
      hs2_run hs2_pc hs2_sp (hs2_mem ▸ hs1_load) (hs2_mem ▸ hs1_cload)
      (fun q => by rw [hs2_mem]; exact hs1_perm q) (fun q hq => by rw [hs2_mem]; exact hs1_lazy q hq)
      (fun q hns => by rw [hs2_mem]; exact hs1_ns q hns)
  have hs3_raw : s3 = e.prog.evalInst i2 s2 := hs3
  dsimp only [i2] at hs3
  rw [← hs3] at s3_eq hs3_run hs3_pc hs3_sp hs3_gpr hs3_load hs3_cload hs3_perm hs3_lazy hs3_ns hs3_s16 hs3_s24 hs3_keep

  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hs3_pc]; exact (hfetch 3 (by omega) _ hs3_load).trans (dec_3 a.preset)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  obtain ⟨s4_eq, hs4_run, hs4_pc, hs4_sp, hs4_gpr, hs4_load, hs4_cload, hs4_perm, hs4_lazy, hs4_ns, hs4_s32, hs4_s40, hs4_keep⟩ :=
    step_stp_offset e m calleeBase hSb hRoom hSp16 hStkPerm s3 21#5 22#5 32 40 (by omega) (by omega) rfl 3
      hs3_run hs3_pc hs3_sp hs3_load hs3_cload hs3_perm hs3_lazy hs3_ns
  have hs4_raw : s4 = e.prog.evalInst i3 s3 := hs4
  dsimp only [i3] at hs4
  rw [← hs4] at s4_eq hs4_run hs4_pc hs4_sp hs4_gpr hs4_load hs4_cload hs4_perm hs4_lazy hs4_ns hs4_s32 hs4_s40 hs4_keep

  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hs4_pc]; exact (hfetch 4 (by omega) _ hs4_load).trans (dec_4 a.preset)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  obtain ⟨s5_eq, hs5_run, hs5_pc, hs5_sp, hs5_gpr, hs5_load, hs5_cload, hs5_perm, hs5_lazy, hs5_ns, hs5_s48, hs5_s56, hs5_keep⟩ :=
    step_stp_offset e m calleeBase hSb hRoom hSp16 hStkPerm s4 23#5 24#5 48 56 (by omega) (by omega) rfl 4
      hs4_run hs4_pc hs4_sp hs4_load hs4_cload hs4_perm hs4_lazy hs4_ns
  have hs5_raw : s5 = e.prog.evalInst i4 s4 := hs5
  dsimp only [i4] at hs5
  rw [← hs5] at s5_eq hs5_run hs5_pc hs5_sp hs5_gpr hs5_load hs5_cload hs5_perm hs5_lazy hs5_ns hs5_s48 hs5_s56 hs5_keep

  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hs5_pc]; exact (hfetch 5 (by omega) _ hs5_load).trans (dec_5 a.preset)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  obtain ⟨s6_eq, hs6_run, hs6_pc, hs6_sp, hs6_gpr, hs6_load, hs6_cload, hs6_perm, hs6_lazy, hs6_ns, hs6_s64, hs6_s72, hs6_keep⟩ :=
    step_stp_offset e m calleeBase hSb hRoom hSp16 hStkPerm s5 25#5 26#5 64 72 (by omega) (by omega) rfl 5
      hs5_run hs5_pc hs5_sp hs5_load hs5_cload hs5_perm hs5_lazy hs5_ns
  have hs6_raw : s6 = e.prog.evalInst i5 s5 := hs6
  dsimp only [i5] at hs6
  rw [← hs6] at s6_eq hs6_run hs6_pc hs6_sp hs6_gpr hs6_load hs6_cload hs6_perm hs6_lazy hs6_ns hs6_s64 hs6_s72 hs6_keep

  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hs6_pc]; exact (hfetch 6 (by omega) _ hs6_load).trans (dec_6 a.preset)
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  obtain ⟨s7_eq, hs7_run, hs7_pc, hs7_sp, hs7_gpr, hs7_load, hs7_cload, hs7_perm, hs7_lazy, hs7_ns, hs7_s80, hs7_s88, hs7_keep⟩ :=
    step_stp_offset e m calleeBase hSb hRoom hSp16 hStkPerm s6 27#5 28#5 80 88 (by omega) (by omega) rfl 6
      hs6_run hs6_pc hs6_sp hs6_load hs6_cload hs6_perm hs6_lazy hs6_ns
  have hs7_raw : s7 = e.prog.evalInst i6 s6 := hs7
  dsimp only [i6] at hs7
  rw [← hs7] at s7_eq hs7_run hs7_pc hs7_sp hs7_gpr hs7_load hs7_cload hs7_perm hs7_lazy hs7_ns hs7_s80 hs7_s88 hs7_keep

  have hs7_slots : SavedSlots e s7.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs7_keep 0 (by omega) (Or.inl (by omega)), hs6_keep 0 (by omega) (Or.inl (by omega)),
        hs5_keep 0 (by omega) (Or.inl (by omega)), hs4_keep 0 (by omega) (Or.inl (by omega)),
        hs3_keep 0 (by omega) (Or.inl (by omega)), hs2_mem]; exact hs1_s0
    · rw [hs7_keep 8 (by omega) (Or.inl (by omega)), hs6_keep 8 (by omega) (Or.inl (by omega)),
        hs5_keep 8 (by omega) (Or.inl (by omega)), hs4_keep 8 (by omega) (Or.inl (by omega)),
        hs3_keep 8 (by omega) (Or.inl (by omega)), hs2_mem]; exact hs1_s8
    · rw [hs7_keep 16 (by omega) (Or.inl (by omega)), hs6_keep 16 (by omega) (Or.inl (by omega)),
        hs5_keep 16 (by omega) (Or.inl (by omega)), hs4_keep 16 (by omega) (Or.inl (by omega)),
        hs3_s16, hs2_gpr 19#5 (by decide)]
    · rw [hs7_keep 24 (by omega) (Or.inl (by omega)), hs6_keep 24 (by omega) (Or.inl (by omega)),
        hs5_keep 24 (by omega) (Or.inl (by omega)), hs4_keep 24 (by omega) (Or.inl (by omega)),
        hs3_s24, hs2_gpr 20#5 (by decide)]
    · rw [hs7_keep 32 (by omega) (Or.inl (by omega)), hs6_keep 32 (by omega) (Or.inl (by omega)),
        hs5_keep 32 (by omega) (Or.inl (by omega)), hs4_s32, hs3_gpr, hs2_gpr 21#5 (by decide)]
    · rw [hs7_keep 40 (by omega) (Or.inl (by omega)), hs6_keep 40 (by omega) (Or.inl (by omega)),
        hs5_keep 40 (by omega) (Or.inl (by omega)), hs4_s40, hs3_gpr, hs2_gpr 22#5 (by decide)]
    · rw [hs7_keep 48 (by omega) (Or.inl (by omega)), hs6_keep 48 (by omega) (Or.inl (by omega)),
        hs5_s48, hs4_gpr, hs3_gpr, hs2_gpr 23#5 (by decide)]
    · rw [hs7_keep 56 (by omega) (Or.inl (by omega)), hs6_keep 56 (by omega) (Or.inl (by omega)),
        hs5_s56, hs4_gpr, hs3_gpr, hs2_gpr 24#5 (by decide)]
    · rw [hs7_keep 64 (by omega) (Or.inl (by omega)), hs6_s64, hs5_gpr, hs4_gpr, hs3_gpr, hs2_gpr 25#5 (by decide)]
    · rw [hs7_keep 72 (by omega) (Or.inl (by omega)), hs6_s72, hs5_gpr, hs4_gpr, hs3_gpr, hs2_gpr 26#5 (by decide)]
    · rw [hs7_s80, hs6_gpr, hs5_gpr, hs4_gpr, hs3_gpr, hs2_gpr 27#5 (by decide)]
    · rw [hs7_s88, hs6_gpr, hs5_gpr, hs4_gpr, hs3_gpr, hs2_gpr 28#5 (by decide)]

  have hArg0 := hAdm.argRegs 0 (by dsimp [argsList, GetActiveValidatorIndices.argsList]; decide)
  have hArg1 := hAdm.argRegs 1 (by dsimp [argsList, GetActiveValidatorIndices.argsList]; decide)
  have hArg2 := hAdm.argRegs 2 (by dsimp [argsList, GetActiveValidatorIndices.argsList]; decide)
  dsimp only [argsList, GetActiveValidatorIndices.argsList, argReg, List.getElem_cons_zero,
    List.getElem_cons_succ] at hArg0 hArg1 hArg2
  have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hs7_gpr, hs6_gpr, hs5_gpr, hs4_gpr, hs3_gpr, hs2_gpr 0#5 (by decide)]; exact hArg0
  have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.epoch := by
    rw [hs7_gpr, hs6_gpr, hs5_gpr, hs4_gpr, hs3_gpr, hs2_gpr 1#5 (by decide)]; exact hArg1
  have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs7_gpr, hs6_gpr, hs5_gpr, hs4_gpr, hs3_gpr, hs2_gpr 2#5 (by decide)]; exact hArg2

  -- i7: mov x19, x0
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hs7_pc]; exact (hfetch 7 (by omega) _ hs7_load).trans (dec_7 a.preset)
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have s8_eq : s8 = (s7.writeReg64 (.gpr 19#5) (addr a.state)).setPC (e.base + BitVec.ofNat 64 (4 * 8)) := by
    rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i7, execLogicalShift]
    simp only [Arm64.State.readReg, show s7.readReg64 .xzr = 0#64 from rfl, hs7_x0,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, evalLogical_W64_ORR, BitVec.zero_or,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs7_pc]
    rw [pc_step_eq e.base (4 * 7) (4 * 8) (by omega)]; rfl
  have hs8_run : s8.status = .Running := by rw [s8_eq]; exact hs7_run
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [s8_eq]; rfl
  have hs8_mem : s8.mem = s7.mem := by rw [s8_eq]; rfl
  have hs8_sp : s8.sp = e.state.sp - 112#64 := by rw [s8_eq]; exact hs7_sp
  have hs8_x1 : s8.readReg64 (.gpr 1#5) = addr a.epoch := by
    rw [s8_eq, readReg64_setPC, writeReg64_readReg64_diff _ 19#5 1#5 _ (by decide)]; exact hs7_x1
  have hs8_x2 : s8.readReg64 (.gpr 2#5) = addr a.out := by
    rw [s8_eq, readReg64_setPC, writeReg64_readReg64_diff _ 19#5 2#5 _ (by decide)]; exact hs7_x2
  have hs8_x19 : s8.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s8_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 19#5 (by decide) _

  -- i8: mov x20, x1
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hs8_mem, hs8_pc]; exact (hfetch 8 (by omega) _ (hs8_mem ▸ hs7_load)).trans (dec_8 a.preset)
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have s9_eq : s9 = (s8.writeReg64 (.gpr 20#5) (addr a.epoch)).setPC (e.base + BitVec.ofNat 64 (4 * 9)) := by
    rw [hs9]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i8, execLogicalShift]
    simp only [Arm64.State.readReg, show s8.readReg64 .xzr = 0#64 from rfl, hs8_x1,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, evalLogical_W64_ORR, BitVec.zero_or,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs8_pc]
    rw [pc_step_eq e.base (4 * 8) (4 * 9) (by omega)]; rfl
  have hs9_run : s9.status = .Running := by rw [s9_eq]; exact hs8_run
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [s9_eq]; rfl
  have hs9_mem : s9.mem = s7.mem := by rw [s9_eq]; exact hs8_mem
  have hs9_sp : s9.sp = e.state.sp - 112#64 := by rw [s9_eq]; exact hs8_sp
  have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.out := by
    rw [s9_eq, readReg64_setPC, writeReg64_readReg64_diff _ 20#5 2#5 _ (by decide)]; exact hs8_x2
  have hs9_x19 : s9.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s9_eq, readReg64_setPC, writeReg64_readReg64_diff _ 20#5 19#5 _ (by decide)]; exact hs8_x19
  have hs9_x20 : s9.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s9_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 20#5 (by decide) _

  -- i9: mov x21, x2
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hs9_mem, hs9_pc]; exact (hfetch 9 (by omega) _ (hs9_mem ▸ hs7_load)).trans (dec_9 a.preset)
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have s10_eq : s10 = (s9.writeReg64 (.gpr 21#5) (addr a.out)).setPC (e.base + BitVec.ofNat 64 (4 * 10)) := by
    rw [hs10]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i9, execLogicalShift]
    simp only [Arm64.State.readReg, show s9.readReg64 .xzr = 0#64 from rfl, hs9_x2,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, evalLogical_W64_ORR, BitVec.zero_or,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs9_pc]
    rw [pc_step_eq e.base (4 * 9) (4 * 10) (by omega)]; rfl
  have hs10_run : s10.status = .Running := by rw [s10_eq]; exact hs9_run
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by rw [s10_eq]; rfl
  have hs10_mem : s10.mem = s7.mem := by rw [s10_eq]; exact hs9_mem
  have hs10_sp : s10.sp = e.state.sp - 112#64 := by rw [s10_eq]; exact hs9_sp
  have hs10_x19 : s10.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s10_eq, readReg64_setPC, writeReg64_readReg64_diff _ 21#5 19#5 _ (by decide)]; exact hs9_x19
  have hs10_x20 : s10.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s10_eq, readReg64_setPC, writeReg64_readReg64_diff _ 21#5 20#5 _ (by decide)]; exact hs9_x20
  have hs10_x21 : s10.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s10_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 21#5 (by decide) _

  have hs10_x18 : s10.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      dsimp only [argReg]
      rw [hs7_gpr, hs6_gpr, hs5_gpr, hs4_gpr, hs3_gpr, hs2_gpr 18#5 (by decide)]
    have hs8_x18 : s8.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      rw [s8_eq, readReg64_setPC]; dsimp only [argReg]
      rw [writeReg64_readReg64_diff _ 19#5 18#5 _ (by decide)]; exact hs7_x18
    have hs9_x18 : s9.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      rw [s9_eq, readReg64_setPC]; dsimp only [argReg]
      rw [writeReg64_readReg64_diff _ 20#5 18#5 _ (by decide)]; exact hs8_x18
    rw [s10_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 21#5 18#5 _ (by decide)]; exact hs9_x18
  refine ⟨s10, [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3, e.mkEvent i4 s4,
      e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7, e.mkEvent i8 s8, e.mkEvent i9 s9],
    ?_, rfl, hs10_run, hs10_pc, hs10_sp, hs10_x19, hs10_x20, hs10_x21, hs10_x18,
    hs10_mem ▸ hs7_load, hs10_mem ▸ hs7_cload,
    fun q => by rw [hs10_mem]; exact hs7_perm q,
    fun q hq => by rw [hs10_mem]; exact hs7_lazy q hq,
    hs10_mem ▸ hs7_slots,
    fun q hns => by rw [hs10_mem]; exact hs7_ns q hns,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro f evs_tail htail
    refine dwalk_flat_step hAdm.running hf0 (by decide) (by decide) ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3_raw]
    refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4_raw]
    refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_; rw [← hs5_raw]
    refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_; rw [← hs6_raw]
    refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_; rw [← hs7_raw]
    refine dwalk_flat_step hs7_run hf7 (by decide) (by decide) ?_; rw [← hs8]
    refine dwalk_flat_step hs8_run hf8 (by decide) (by decide) ?_; rw [← hs9]
    refine dwalk_flat_step hs9_run hf9 (by decide) (by decide) ?_; rw [← hs10]
    exact htail
  · apply dataBytes_filter_eq_nil_of_all
    intro ev hev da hda hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses,
        i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, List.mem_cons, List.not_mem_nil, or_false] at hda
    all_goals (rcases hda with rfl | rfl <;> exact absurd hw (by intro h; cases h))
  · apply dataBytes_filter_eq_nil_of_all
    intro ev hev da hda _ q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, i0,
        hEa0, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 0) (by omega) q (by simpa [BitVec.add_zero] using hq)
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 8) (by omega) q hq
    · simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, i1] at hda
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, i2,
        evalAddrMode, Arm64.State.readReg64, hs2_sp, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 16) (by omega) q hq
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 24) (by omega) q (by
          simpa [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            show (16#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 24 from rfl] using hq)
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, i3,
        evalAddrMode, Arm64.State.readReg64, hs3_sp, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 32) (by omega) q hq
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 40) (by omega) q (by
          simpa [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
            show (32#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 40 from rfl] using hq)
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, i4,
        evalAddrMode, Arm64.State.readReg64, hs4_sp, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 48) (by omega) q hq
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 56) (by omega) q (by
          simpa [BitVec.add_assoc, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl,
            show (48#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 56 from rfl] using hq)
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, i5,
        evalAddrMode, Arm64.State.readReg64, hs5_sp, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 64) (by omega) q hq
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 72) (by omega) q (by
          simpa [BitVec.add_assoc, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
            show (64#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 72 from rfl] using hq)
    · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, i6,
        evalAddrMode, Arm64.State.readReg64, hs6_sp, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with rfl | rfl
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 80) (by omega) q hq
      · exact stack_slot_addresses_in_stack e hSb hRoom true (off := 88) (by omega) q (by
          simpa [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
            show (80#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 88 from rfl] using hq)
    · simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, i7] at hda
    · simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, i8] at hda
    · simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, i9] at hda
  · apply calls_eq_nil_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp,
        BitVec.sub_self, sub_sp_112_toNat _ hRoom, show (0#64 : BitVec 64).toNat = 0 from rfl] <;> omega
  · apply stackUse_le_of_all
    intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, hs6_sp, hs7_sp, hs8_sp, hs9_sp,
        BitVec.sub_self, sub_sp_112_toNat _ hRoom, show (0#64 : BitVec 64).toNat = 0 from rfl] <;> omega


private theorem validatorsOffset_lt64 (p : Preset) : validatorsOffset p < 2 ^ 64 := by
  cases p <;> decide

private theorem validatorsCountOffset_lt64 (p : Preset) : validatorsCountOffset p < 2 ^ 64 := by
  cases p <;> decide

private theorem eval_preset_mainnet (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64) (hpr : a.preset = .mainnet)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (_hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat)
    (hMk : e.mkEvent = mkEvent)
    (hent : entryFootprint m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (s : Arm64.State)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * 10))
    (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_x19 : s.readReg64 (.gpr 19#5) = addr a.state)
    (hs_x20 : s.readReg64 (.gpr 20#5) = addr a.epoch)
    (hs_x21 : s.readReg64 (.gpr 21#5) = addr a.out)
    (hs_load : e.prog.CodeLoaded s.mem)
    (hs_perm : ∀ q, s.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false)
    (hs_ns : ∀ q, ¬stack e q → s.mem.read8 q = m q) :
    ∃ s' evs,
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 s' f evs_tail →
        DWalk e.prog e.mkEvent 0 s f (evs ++ evs_tail)) ∧
      evs.length = prolSteps a.preset - 16 ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) ∧
      s'.sp = e.state.sp - 112#64 ∧
      s'.readReg64 (.gpr 19#5) = addr a.state ∧
      s'.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s'.readReg64 (.gpr 21#5) = addr a.out ∧
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (validatorsPartOffset m a) ∧
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) ∧
      s'.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      s'.mem = s.mem ∧
      dataBytes e false evs =
        (addr8 (a.state + validatorsOffset a.preset) ++
          addr8 (a.state + validatorsCountOffset a.preset)).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      stackUse e evs ≤ 112 := by
  have hst_fit : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hvo_sub : validatorsOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := validatorsOffset_fits a.preset
  have hvc_sub : validatorsCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := validatorsCountOffset_fits a.preset
  have hvo_fit : Fits (a.state + validatorsOffset a.preset) 8 := by unfold Fits at hst_fit ⊢; omega
  have hvc_fit : Fits (a.state + validatorsCountOffset a.preset) 8 := by unfold Fits at hst_fit ⊢; omega
  have hCanR_vo : s.mem.canRead (addr (a.state + validatorsOffset a.preset)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply canRead_of_perm_mono hs_perm hs_lazy
    exact hAdm.readPerm _ (Or.inl (within_mono (Nat.le_add_right _ _) (by omega) (within_of_add hvo_fit hj)))
  have hCanR_vc : s.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply canRead_of_perm_mono hs_perm hs_lazy
    exact hAdm.readPerm _ (Or.inl (within_mono (Nat.le_add_right _ _) (by omega) (within_of_add hvc_fit hj)))
  have hRead_vo : s.mem.read64 (addr (a.state + validatorsOffset a.preset)) =
      BitVec.ofNat 64 (validatorsPartOffset m a) := by
    apply read64_eq_of_agree s.mem m _ hvo_fit
    intro j hj
    have hw : Within a.state (beaconStateMinBytes a.preset)
        (addr (a.state + validatorsOffset a.preset) + BitVec.ofNat 64 j) :=
      within_mono (Nat.le_add_right _ _) (by omega) (within_of_add hvo_fit hj)
    rw [addr_add_nat _ j (by unfold Fits at hvo_fit; omega)] at hw ⊢
    exact hs_ns _ (fun hst => (hAdm.stackApart _ hst).2.1 (Or.inl hw))
  have hRead_vc : s.mem.read64 (addr (a.state + validatorsCountOffset a.preset)) =
      BitVec.ofNat 64 (validatorsCount m a) := by
    apply read64_eq_of_agree s.mem m _ hvc_fit
    intro j hj
    have hw : Within a.state (beaconStateMinBytes a.preset)
        (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) :=
      within_mono (Nat.le_add_right _ _) (by omega) (within_of_add hvc_fit hj)
    rw [addr_add_nat _ j (by unfold Fits at hvc_fit; omega)] at hw ⊢
    exact hs_ns _ (fun hst => (hAdm.stackApart _ hst).2.1 (Or.inl hw))
  have hfetch : ∀ (k : Nat) (_hk : 10 ≤ k ∧ k < 16),
      e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode (words0[k]!) := by
    intro k _hk
    have hk' : k < (presetWords .mainnet).size := by rw [presetWords_size]; dsimp [tailStart]; omega
    have hf := fetch_linked_word e .mainnet calleeBase (by simpa [hpr] using hText)
      (by simpa [hpr] using hProg) (by simpa [hpr] using hPlaced) k hk' s.mem hs_load
    rw [linkedArr_ne_call .mainnet e.base calleeBase k (by rw [← presetWords_size]; exact hk')
      (by simp [callIdx, tailStart]; omega)] at hf
    have hf' : e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode ((presetWords .mainnet)[k]!) := by
      rwa [getElem!_pos (presetWords .mainnet) k hk']
    exact hf'
  -- im10
  have hf0 : e.prog.fetchMem s.mem s.pc = some im10 := by
    rw [hs_pc]; exact (hfetch 10 (by omega)).trans dec_m10
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst im10 s := ⟨_, rfl⟩
  have s1_eq : s1 = (s.writeReg64 (.gpr 16#5) 0x128#64).setPC (e.base + BitVec.ofNat 64 (4 * 11)) := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, im10, execMoveWide]
    simp only [Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs_pc]
    rw [pc_step_eq e.base (4 * 10) (4 * 11) (by omega)]; rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hs_run
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 11) := by rw [s1_eq]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [s1_eq]; rfl
  have hs1_sp : s1.sp = e.state.sp - 112#64 := by rw [s1_eq]; exact hs_sp
  have hs1_x16 : s1.readReg64 (.gpr 16#5) = 0x128#64 := by
    rw [s1_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _
  have hs1_x19 : s1.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 19#5 _ (by decide)]; exact hs_x19
  have hs1_x20 : s1.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 20#5 _ (by decide)]; exact hs_x20
  have hs1_x21 : s1.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 21#5 _ (by decide)]; exact hs_x21
  -- im11
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some im11 := by
    rw [hs1_mem, hs1_pc]; exact (hfetch 11 (by omega)).trans dec_m11
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst im11 s1 := ⟨_, rfl⟩
  have s2_eq : s2 = (s1.writeReg64 (.gpr 16#5) 0x80128#64).setPC (e.base + BitVec.ofNat 64 (4 * 12)) := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, im11, execMoveWide]
    simp only [Arm64.State.readReg, hs1_x16, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hs1_pc]
    rw [show (0x128#64 : BitVec 64) = (0x128#16 : BitVec 16).zeroExtend 64 from rfl,
      bv_movk16_128_8, pc_step_eq e.base (4 * 11) (4 * 12) (by omega)]; rfl
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 12) := by rw [s2_eq]; rfl
  have hs2_mem : s2.mem = s.mem := by rw [s2_eq]; exact hs1_mem
  have hs2_sp : s2.sp = e.state.sp - 112#64 := by rw [s2_eq]; exact hs1_sp
  have hs2_x16 : s2.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (validatorsOffset .mainnet) := by
    rw [s2_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _
  have hs2_x19 : s2.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 19#5 _ (by decide)]; exact hs1_x19
  have hs2_x20 : s2.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 20#5 _ (by decide)]; exact hs1_x20
  have hs2_x21 : s2.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 21#5 _ (by decide)]; exact hs1_x21
  -- im12
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some im12 := by
    rw [hs2_mem, hs2_pc]; exact (hfetch 12 (by omega)).trans dec_m12
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst im12 s2 := ⟨_, rfl⟩
  have hEa2 : evalAddrMode s2 (.RegOffset (.gpr 19#5) (.gpr 16#5) .UXTX 0) =
      (addr (a.state + validatorsOffset .mainnet), none) := by
    simp only [evalAddrMode, hs2_x19, hs2_x16, extendVal, BitVec.shiftLeft_zero]
    rw [addr_add_nat _ _ (by unfold Fits at hvo_fit; rw [hpr] at hvo_fit; omega)]
  have s3_eq : s3 = (s2.writeReg64 (.gpr 22#5) (BitVec.ofNat 64 (validatorsPartOffset m a))).setPC
      (e.base + BitVec.ofNat 64 (4 * 13)) := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, im12, execLdr]
    have hcr : s2.mem.canRead (addr (a.state + validatorsOffset .mainnet)) 8 = true := by
      rw [hs2_mem, ← hpr]; exact hCanR_vo
    have hrd : s2.mem.read64 (addr (a.state + validatorsOffset .mainnet)) =
        BitVec.ofNat 64 (validatorsPartOffset m a) := by rw [hs2_mem, ← hpr]; exact hRead_vo
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hEa2,
      show MemWidth.X64.bytes = 8 from rfl, hcr, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, hrd, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs2_pc]
    rw [pc_step_eq e.base (4 * 12) (4 * 13) (by omega)]; rfl
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 13) := by rw [s3_eq]; rfl
  have hs3_mem : s3.mem = s.mem := by rw [s3_eq]; exact hs2_mem
  have hs3_sp : s3.sp = e.state.sp - 112#64 := by rw [s3_eq]; exact hs2_sp
  have hs3_x19 : s3.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 19#5 _ (by decide)]; exact hs2_x19
  have hs3_x20 : s3.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 20#5 _ (by decide)]; exact hs2_x20
  have hs3_x21 : s3.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 21#5 _ (by decide)]; exact hs2_x21
  have hs3_x22 : s3.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [s3_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 22#5 (by decide) _
  -- im13
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some im13 := by
    rw [hs3_mem, hs3_pc]; exact (hfetch 13 (by omega)).trans dec_m13
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst im13 s3 := ⟨_, rfl⟩
  have s4_eq : s4 = (s3.writeReg64 (.gpr 16#5) 0x130#64).setPC (e.base + BitVec.ofNat 64 (4 * 14)) := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, im13, execMoveWide]
    simp only [Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs3_pc]
    rw [pc_step_eq e.base (4 * 13) (4 * 14) (by omega)]; rfl
  have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 14) := by rw [s4_eq]; rfl
  have hs4_mem : s4.mem = s.mem := by rw [s4_eq]; exact hs3_mem
  have hs4_sp : s4.sp = e.state.sp - 112#64 := by rw [s4_eq]; exact hs3_sp
  have hs4_x16 : s4.readReg64 (.gpr 16#5) = 0x130#64 := by
    rw [s4_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _
  have hs4_x19 : s4.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 19#5 _ (by decide)]; exact hs3_x19
  have hs4_x20 : s4.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 20#5 _ (by decide)]; exact hs3_x20
  have hs4_x21 : s4.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 21#5 _ (by decide)]; exact hs3_x21
  have hs4_x22 : s4.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 22#5 _ (by decide)]; exact hs3_x22
  -- im14
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some im14 := by
    rw [hs4_mem, hs4_pc]; exact (hfetch 14 (by omega)).trans dec_m14
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst im14 s4 := ⟨_, rfl⟩
  have s5_eq : s5 = (s4.writeReg64 (.gpr 16#5) 0x80130#64).setPC (e.base + BitVec.ofNat 64 (4 * 15)) := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, im14, execMoveWide]
    simp only [Arm64.State.readReg, hs4_x16, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hs4_pc]
    rw [show (0x130#64 : BitVec 64) = (0x130#16 : BitVec 16).zeroExtend 64 from rfl,
      bv_movk16_130_8, pc_step_eq e.base (4 * 14) (4 * 15) (by omega)]; rfl
  have hs5_run : s5.status = .Running := by rw [s5_eq]; exact hs4_run
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 15) := by rw [s5_eq]; rfl
  have hs5_mem : s5.mem = s.mem := by rw [s5_eq]; exact hs4_mem
  have hs5_sp : s5.sp = e.state.sp - 112#64 := by rw [s5_eq]; exact hs4_sp
  have hs5_x16 : s5.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (validatorsCountOffset .mainnet) := by
    rw [s5_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 16#5 (by decide) _
  have hs5_x19 : s5.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s5_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 19#5 _ (by decide)]; exact hs4_x19
  have hs5_x20 : s5.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s5_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 20#5 _ (by decide)]; exact hs4_x20
  have hs5_x21 : s5.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s5_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 21#5 _ (by decide)]; exact hs4_x21
  have hs5_x22 : s5.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [s5_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 22#5 _ (by decide)]; exact hs4_x22
  -- im15
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some im15 := by
    rw [hs5_mem, hs5_pc]; exact (hfetch 15 (by omega)).trans dec_m15
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst im15 s5 := ⟨_, rfl⟩
  have hEa5 : evalAddrMode s5 (.RegOffset (.gpr 19#5) (.gpr 16#5) .UXTX 0) =
      (addr (a.state + validatorsCountOffset .mainnet), none) := by
    simp only [evalAddrMode, hs5_x19, hs5_x16, extendVal, BitVec.shiftLeft_zero]
    rw [addr_add_nat _ _ (by unfold Fits at hvc_fit; rw [hpr] at hvc_fit; omega)]
  have s6_eq : s6 = (s5.writeReg64 (.gpr 23#5) (BitVec.ofNat 64 (validatorsCount m a))).setPC
      (e.base + BitVec.ofNat 64 (4 * 16)) := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, im15, execLdr]
    have hcr : s5.mem.canRead (addr (a.state + validatorsCountOffset .mainnet)) 8 = true := by
      rw [hs5_mem, ← hpr]; exact hCanR_vc
    have hrd : s5.mem.read64 (addr (a.state + validatorsCountOffset .mainnet)) =
        BitVec.ofNat 64 (validatorsCount m a) := by rw [hs5_mem, ← hpr]; exact hRead_vc
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hEa5,
      show MemWidth.X64.bytes = 8 from rfl, hcr, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, hrd, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs5_pc]
    rw [pc_step_eq e.base (4 * 15) (4 * 16) (by omega)]; rfl
  have hs6_run : s6.status = .Running := by rw [s6_eq]; exact hs5_run
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) := by rw [s6_eq, hpr]; rfl
  have hs6_mem : s6.mem = s.mem := by rw [s6_eq]; exact hs5_mem
  have hs6_sp : s6.sp = e.state.sp - 112#64 := by rw [s6_eq]; exact hs5_sp
  have hs6_x19 : s6.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 19#5 _ (by decide)]; exact hs5_x19
  have hs6_x20 : s6.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 20#5 _ (by decide)]; exact hs5_x20
  have hs6_x21 : s6.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 21#5 _ (by decide)]; exact hs5_x21
  have hs6_x22 : s6.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 22#5 _ (by decide)]; exact hs5_x22
  have hs6_x23 : s6.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [s6_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 23#5 (by decide) _
  have hs6_x18 : s6.readReg64 (argReg 18) = s.readReg64 (argReg 18) := by
    dsimp only [argReg]
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 18#5 _ (by decide),
      s5_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 18#5 _ (by decide),
      s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 18#5 _ (by decide),
      s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 18#5 _ (by decide),
      s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 18#5 _ (by decide),
      s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 16#5 18#5 _ (by decide)]
  refine ⟨s6, [e.mkEvent im10 s, e.mkEvent im11 s1, e.mkEvent im12 s2,
      e.mkEvent im13 s3, e.mkEvent im14 s4, e.mkEvent im15 s5],
    ?_, by rw [hpr]; rfl, hs6_run, hs6_pc, hs6_sp, hs6_x19, hs6_x20, hs6_x21, hs6_x22, hs6_x23,
    hs6_x18, hs6_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro f evs_tail htail
    refine dwalk_flat_step hs_run hf0 (by decide) (by decide) ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3]
    refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4]
    refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_; rw [← hs5]
    refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_; rw [← hs6]
    exact htail
  · rw [hpr, dataBytes_eq_filter]
    apply congrArg (List.filter (pubFilter e))
    simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
      dataAccesses, im10, im11, im12, im13, im14, im15, hEa2, hEa5, MemWidth.bytes,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.cons_append, List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
      DataAccess.addresses, addr8]
  · apply dataBytes_filter_eq_nil_of_all
    intro ev hev da hda hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses,
        im10, im11, im12, im13, im14, im15, List.mem_cons, List.not_mem_nil, or_false] at hda
    all_goals (rcases hda with rfl; exact absurd hw (by intro h; cases h))
  · apply calls_eq_nil_of_all
    intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, im10, im11, im12, im13, im14, im15]
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs_sp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, sub_sp_112_toNat _ hRoom] <;> omega
  · apply stackUse_le_of_all
    intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs_sp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, sub_sp_112_toNat _ hRoom] <;> omega

private theorem eval_preset_minimal (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64) (hpr : a.preset = .minimal)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (_hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat)
    (hMk : e.mkEvent = mkEvent)
    (hent : entryFootprint m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (s : Arm64.State)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * 10))
    (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_x19 : s.readReg64 (.gpr 19#5) = addr a.state)
    (hs_x20 : s.readReg64 (.gpr 20#5) = addr a.epoch)
    (hs_x21 : s.readReg64 (.gpr 21#5) = addr a.out)
    (hs_load : e.prog.CodeLoaded s.mem)
    (hs_perm : ∀ q, s.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false)
    (hs_ns : ∀ q, ¬stack e q → s.mem.read8 q = m q) :
    ∃ s' evs,
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 s' f evs_tail →
        DWalk e.prog e.mkEvent 0 s f (evs ++ evs_tail)) ∧
      evs.length = prolSteps a.preset - 16 ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) ∧
      s'.sp = e.state.sp - 112#64 ∧
      s'.readReg64 (.gpr 19#5) = addr a.state ∧
      s'.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s'.readReg64 (.gpr 21#5) = addr a.out ∧
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (validatorsPartOffset m a) ∧
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) ∧
      s'.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      s'.mem = s.mem ∧
      dataBytes e false evs =
        (addr8 (a.state + validatorsOffset a.preset) ++
          addr8 (a.state + validatorsCountOffset a.preset)).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      stackUse e evs ≤ 112 := by
  have hst_fit : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hvo_sub : validatorsOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := validatorsOffset_fits a.preset
  have hvc_sub : validatorsCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := validatorsCountOffset_fits a.preset
  have hvo_fit : Fits (a.state + validatorsOffset a.preset) 8 := by unfold Fits at hst_fit ⊢; omega
  have hvc_fit : Fits (a.state + validatorsCountOffset a.preset) 8 := by unfold Fits at hst_fit ⊢; omega
  have hCanR_vo : s.mem.canRead (addr (a.state + validatorsOffset a.preset)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply canRead_of_perm_mono hs_perm hs_lazy
    exact hAdm.readPerm _ (Or.inl (within_mono (Nat.le_add_right _ _) (by omega) (within_of_add hvo_fit hj)))
  have hCanR_vc : s.mem.canRead (addr (a.state + validatorsCountOffset a.preset)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply canRead_of_perm_mono hs_perm hs_lazy
    exact hAdm.readPerm _ (Or.inl (within_mono (Nat.le_add_right _ _) (by omega) (within_of_add hvc_fit hj)))
  have hRead_vo : s.mem.read64 (addr (a.state + validatorsOffset a.preset)) =
      BitVec.ofNat 64 (validatorsPartOffset m a) := by
    apply read64_eq_of_agree s.mem m _ hvo_fit
    intro j hj
    have hw : Within a.state (beaconStateMinBytes a.preset)
        (addr (a.state + validatorsOffset a.preset) + BitVec.ofNat 64 j) :=
      within_mono (Nat.le_add_right _ _) (by omega) (within_of_add hvo_fit hj)
    rw [addr_add_nat _ j (by unfold Fits at hvo_fit; omega)] at hw ⊢
    exact hs_ns _ (fun hst => (hAdm.stackApart _ hst).2.1 (Or.inl hw))
  have hRead_vc : s.mem.read64 (addr (a.state + validatorsCountOffset a.preset)) =
      BitVec.ofNat 64 (validatorsCount m a) := by
    apply read64_eq_of_agree s.mem m _ hvc_fit
    intro j hj
    have hw : Within a.state (beaconStateMinBytes a.preset)
        (addr (a.state + validatorsCountOffset a.preset) + BitVec.ofNat 64 j) :=
      within_mono (Nat.le_add_right _ _) (by omega) (within_of_add hvc_fit hj)
    rw [addr_add_nat _ j (by unfold Fits at hvc_fit; omega)] at hw ⊢
    exact hs_ns _ (fun hst => (hAdm.stackApart _ hst).2.1 (Or.inl hw))
  have hfetch : ∀ (k : Nat) (_hk : 10 ≤ k ∧ k < 12),
      e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode (words1[k]!) := by
    intro k _hk
    have hk' : k < (presetWords .minimal).size := by rw [presetWords_size]; dsimp [tailStart]; omega
    have hf := fetch_linked_word e .minimal calleeBase (by simpa [hpr] using hText)
      (by simpa [hpr] using hProg) (by simpa [hpr] using hPlaced) k hk' s.mem hs_load
    rw [linkedArr_ne_call .minimal e.base calleeBase k (by rw [← presetWords_size]; exact hk')
      (by simp [callIdx, tailStart]; omega)] at hf
    have hf' : e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * k)) =
        Arm64.decode ((presetWords .minimal)[k]!) := by
      rwa [getElem!_pos (presetWords .minimal) k hk']
    exact hf'
  -- in10
  have hf0 : e.prog.fetchMem s.mem s.pc = some in10 := by
    rw [hs_pc]; exact (hfetch 10 (by omega)).trans dec_n10
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst in10 s := ⟨_, rfl⟩
  have hEa0 : evalAddrMode s (.Offset (.gpr 19#5) 0x1128#64) =
      (addr (a.state + validatorsOffset .minimal), none) := by
    simp only [evalAddrMode, hs_x19]
    rw [show (0x1128#64 : BitVec 64) = BitVec.ofNat 64 (validatorsOffset .minimal) from rfl,
      addr_add_nat _ _ (by unfold Fits at hvo_fit; rw [hpr] at hvo_fit; omega)]
  have s1_eq : s1 = (s.writeReg64 (.gpr 22#5) (BitVec.ofNat 64 (validatorsPartOffset m a))).setPC
      (e.base + BitVec.ofNat 64 (4 * 11)) := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, in10, execLdr]
    have hcr : s.mem.canRead (addr (a.state + validatorsOffset .minimal)) 8 = true := by rw [← hpr]; exact hCanR_vo
    have hrd : s.mem.read64 (addr (a.state + validatorsOffset .minimal)) =
        BitVec.ofNat 64 (validatorsPartOffset m a) := by rw [← hpr]; exact hRead_vo
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hEa0,
      show MemWidth.X64.bytes = 8 from rfl, hcr, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, hrd, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs_pc]
    rw [pc_step_eq e.base (4 * 10) (4 * 11) (by omega)]; rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hs_run
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 11) := by rw [s1_eq]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [s1_eq]; rfl
  have hs1_sp : s1.sp = e.state.sp - 112#64 := by rw [s1_eq]; exact hs_sp
  have hs1_x19 : s1.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 19#5 _ (by decide)]; exact hs_x19
  have hs1_x20 : s1.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 20#5 _ (by decide)]; exact hs_x20
  have hs1_x21 : s1.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 21#5 _ (by decide)]; exact hs_x21
  have hs1_x22 : s1.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [s1_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 22#5 (by decide) _
  -- in11
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some in11 := by
    rw [hs1_mem, hs1_pc]; exact (hfetch 11 (by omega)).trans dec_n11
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst in11 s1 := ⟨_, rfl⟩
  have hEa1 : evalAddrMode s1 (.Offset (.gpr 19#5) 0x1130#64) =
      (addr (a.state + validatorsCountOffset .minimal), none) := by
    simp only [evalAddrMode, hs1_x19]
    rw [show (0x1130#64 : BitVec 64) = BitVec.ofNat 64 (validatorsCountOffset .minimal) from rfl,
      addr_add_nat _ _ (by unfold Fits at hvc_fit; rw [hpr] at hvc_fit; omega)]
  have s2_eq : s2 = (s1.writeReg64 (.gpr 23#5) (BitVec.ofNat 64 (validatorsCount m a))).setPC
      (e.base + BitVec.ofNat 64 (4 * 12)) := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, in11, execLdr]
    have hcr : s1.mem.canRead (addr (a.state + validatorsCountOffset .minimal)) 8 = true := by
      rw [hs1_mem, ← hpr]; exact hCanR_vc
    have hrd : s1.mem.read64 (addr (a.state + validatorsCountOffset .minimal)) =
        BitVec.ofNat 64 (validatorsCount m a) := by rw [hs1_mem, ← hpr]; exact hRead_vc
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hEa1,
      show MemWidth.X64.bytes = 8 from rfl, hcr, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, hrd, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs1_pc]
    rw [pc_step_eq e.base (4 * 11) (4 * 12) (by omega)]; rfl
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) := by rw [s2_eq, hpr]; rfl
  have hs2_mem : s2.mem = s.mem := by rw [s2_eq]; exact hs1_mem
  have hs2_sp : s2.sp = e.state.sp - 112#64 := by rw [s2_eq]; exact hs1_sp
  have hs2_x19 : s2.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 19#5 _ (by decide)]; exact hs1_x19
  have hs2_x20 : s2.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 20#5 _ (by decide)]; exact hs1_x20
  have hs2_x21 : s2.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 21#5 _ (by decide)]; exact hs1_x21
  have hs2_x22 : s2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 22#5 _ (by decide)]; exact hs1_x22
  have hs2_x23 : s2.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [s2_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 23#5 (by decide) _
  have hs2_x18 : s2.readReg64 (argReg 18) = s.readReg64 (argReg 18) := by
    dsimp only [argReg]
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 18#5 _ (by decide),
      s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 18#5 _ (by decide)]
  refine ⟨s2, [e.mkEvent in10 s, e.mkEvent in11 s1],
    ?_, by rw [hpr]; rfl, hs2_run, hs2_pc, hs2_sp, hs2_x19, hs2_x20, hs2_x21, hs2_x22, hs2_x23,
    hs2_x18, hs2_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro f evs_tail htail
    refine dwalk_flat_step hs_run hf0 (by decide) (by decide) ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
    exact htail
  · rw [hpr, dataBytes_eq_filter]
    apply congrArg (List.filter (pubFilter e))
    simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
      dataAccesses, in10, in11, hEa0, hEa1, MemWidth.bytes,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.cons_append, List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
      DataAccess.addresses, addr8]
  · apply dataBytes_filter_eq_nil_of_all
    intro ev hev da hda hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses,
        in10, in11, List.mem_cons, List.not_mem_nil, or_false] at hda
    all_goals (rcases hda with rfl; exact absurd hw (by intro h; cases h))
  · apply calls_eq_nil_of_all
    intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, in10, in11]
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs_sp, hs1_sp, sub_sp_112_toNat _ hRoom] <;> omega
  · apply stackUse_le_of_all
    intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs_sp, hs1_sp, sub_sp_112_toNat _ hRoom] <;> omega


private theorem eval_preset_load (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat)
    (hMk : e.mkEvent = mkEvent)
    (hent : entryFootprint m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (s : Arm64.State)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * 10))
    (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_x19 : s.readReg64 (.gpr 19#5) = addr a.state)
    (hs_x20 : s.readReg64 (.gpr 20#5) = addr a.epoch)
    (hs_x21 : s.readReg64 (.gpr 21#5) = addr a.out)
    (hs_load : e.prog.CodeLoaded s.mem)
    (hs_perm : ∀ q, s.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false)
    (hs_ns : ∀ q, ¬stack e q → s.mem.read8 q = m q) :
    ∃ s' evs,
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 s' f evs_tail →
        DWalk e.prog e.mkEvent 0 s f (evs ++ evs_tail)) ∧
      evs.length = prolSteps a.preset - 16 ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) ∧
      s'.sp = e.state.sp - 112#64 ∧
      s'.readReg64 (.gpr 19#5) = addr a.state ∧
      s'.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s'.readReg64 (.gpr 21#5) = addr a.out ∧
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (validatorsPartOffset m a) ∧
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) ∧
      s'.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      s'.mem = s.mem ∧
      dataBytes e false evs =
        (addr8 (a.state + validatorsOffset a.preset) ++
          addr8 (a.state + validatorsCountOffset a.preset)).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      stackUse e evs ≤ 112 := by
  cases hpr : a.preset
  · have hres := eval_preset_mainnet e m a calleeBase hpr hText hProg hPlaced hSb hRoom hMk hent hAdm s
      hs_run hs_pc hs_sp hs_x19 hs_x20 hs_x21 hs_load hs_perm hs_lazy hs_ns
    rwa [hpr] at hres
  · have hres := eval_preset_minimal e m a calleeBase hpr hText hProg hPlaced hSb hRoom hMk hent hAdm s
      hs_run hs_pc hs_sp hs_x19 hs_x20 hs_x21 hs_load hs_perm hs_lazy hs_ns
    rwa [hpr] at hres

private theorem addr_add_nat_mod (a b : Nat) :
    addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem eval_tail_head (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (_hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat)
    (hMk : e.mkEvent = mkEvent)
    (hent : entryFootprint m a)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (s : Arm64.State)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset))
    (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_x19 : s.readReg64 (.gpr 19#5) = addr a.state)
    (hs_x20 : s.readReg64 (.gpr 20#5) = addr a.epoch)
    (hs_x21 : s.readReg64 (.gpr 21#5) = addr a.out)
    (hs_x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (validatorsPartOffset m a))
    (hs_x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a))
    (hs_load : e.prog.CodeLoaded s.mem)
    (hs_perm : ∀ q, s.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false)
    (hs_ns : ∀ q, ¬stack e q → s.mem.read8 q = m q) :
    ∃ s' evs,
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 s' f evs_tail →
        DWalk e.prog e.mkEvent 0 s f (evs ++ evs_tail)) ∧
      evs.length = 6 ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset +
        (if listSize m a.out < 24 + 8 * validatorsCount m a then 34 else 6))) ∧
      s'.sp = e.state.sp - 112#64 ∧
      s'.readReg64 (.gpr 19#5) = addr a.state ∧
      s'.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s'.readReg64 (.gpr 21#5) = addr a.out ∧
      s'.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) ∧
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) ∧
      s'.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      s'.mem = s.mem ∧
      dataBytes e false evs = (addr8 a.out).filter (pubFilter e) ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      stackUse e evs ≤ 112 := by
  have hout_8 : 8 ≤ listSize m a.out := hent.2.2.2.2.2.2.2.2.1
  have hout_fit_all : Fits a.out (listSize m a.out) := hent.2.2.2.2.2.2.2.2.2.1
  have hout_fit : Fits a.out 8 := by unfold Fits at hout_fit_all ⊢; omega
  have hCanR_out : s.mem.canRead (addr a.out) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply canRead_of_perm_mono hs_perm hs_lazy
    exact hAdm.readPerm _ (Or.inr (Or.inr (Or.inr (within_of_add hout_fit hj))))
  have hRead_out : s.mem.read64 (addr a.out) = BitVec.ofNat 64 (listSize m a.out) := by
    apply read64_eq_of_agree s.mem m _ hout_fit
    intro j hj
    have hns : ¬stack e (addr (a.out + j)) := by
      intro hst
      exact (hAdm.stackApart _ hst).2.1 (Or.inr (Or.inr (Or.inr (by
        rw [← addr_add_nat a.out j (by unfold Fits at hout_fit; omega)]
        exact within_of_add hout_fit hj))))
    rw [addr_add_nat _ j (by unfold Fits at hout_fit; omega)]
    exact hs_ns _ hns
  have hfetch : ∀ (k : Nat) (hk : k ≤ 5),
      e.prog.fetchMem s.mem (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + k))) =
        Arm64.decode ((presetWords a.preset)[tailStart a.preset + k]'(by rw [presetWords_size]; omega)) := by
    intro k hk
    have hk' : tailStart a.preset + k < (presetWords a.preset).size := by
      rw [presetWords_size]; omega
    have hf := fetch_linked_word e a.preset calleeBase hText hProg hPlaced
      (tailStart a.preset + k) hk' s.mem hs_load
    rw [linkedArr_ne_call a.preset e.base calleeBase (tailStart a.preset + k)
      (by rw [← presetWords_size]; exact hk') (by simp [callIdx]; omega)] at hf
    exact hf
  -- it0: add x22, x19, x22
  have hf0 : e.prog.fetchMem s.mem s.pc = some it0 := by
    rw [hs_pc, show 4 * tailStart a.preset = 4 * (tailStart a.preset + 0) from by omega]
    exact (hfetch 0 (by omega)).trans (dec_t0 a.preset)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst it0 s := ⟨_, rfl⟩
  have s1_eq : s1 = (s.writeReg64 (.gpr 22#5) (addr (validatorAddr m a 0))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1))) := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it0, execAddSubShift]
    have hadd : addr a.state + BitVec.ofNat 64 (validatorsPartOffset m a) = addr (validatorAddr m a 0) := by
      rw [addr_add_nat_mod]
      simp [validatorAddr, validatorAddrAt, validatorsPartOffset, validatorsPartOffsetAt]
    simp only [Arm64.State.readReg, hs_x19, hs_x22, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero,
      evalAddSub_W64_ADD, addWithCarry64_false_res, hadd, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hs_pc]
    rw [pc_step_eq e.base (4 * tailStart a.preset) (4 * (tailStart a.preset + 1)) (by omega)]; rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hs_run
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) := by rw [s1_eq]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [s1_eq]; rfl
  have hs1_sp : s1.sp = e.state.sp - 112#64 := by rw [s1_eq]; exact hs_sp
  have hs1_x19 : s1.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 19#5 _ (by decide)]; exact hs_x19
  have hs1_x20 : s1.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 20#5 _ (by decide)]; exact hs_x20
  have hs1_x21 : s1.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 21#5 _ (by decide)]; exact hs_x21
  have hs1_x22 : s1.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) := by
    rw [s1_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 22#5 (by decide) _
  have hs1_x23 : s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 23#5 _ (by decide)]; exact hs_x23
  -- it1: ldr x9, [x21]
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some it1 := by
    rw [hs1_mem, hs1_pc]; exact (hfetch 1 (by omega)).trans (dec_t1 a.preset)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst it1 s1 := ⟨_, rfl⟩
  have hEa1 : evalAddrMode s1 (.Offset (.gpr 21#5) 0#64) = (addr a.out, none) := by
    simp [evalAddrMode, hs1_x21]
  have s2_eq : s2 = (s1.writeReg64 (.gpr 9#5) (BitVec.ofNat 64 (listSize m a.out))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2))) := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it1, execLdr]
    have hcr : s1.mem.canRead (addr a.out) 8 = true := by rw [hs1_mem]; exact hCanR_out
    have hrd : s1.mem.read64 (addr a.out) = BitVec.ofNat 64 (listSize m a.out) := by
      rw [hs1_mem]; exact hRead_out
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hEa1,
      show MemWidth.X64.bytes = 8 from rfl, hcr, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, hrd, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs1_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 1)) (4 * (tailStart a.preset + 2)) (by omega)]; rfl
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) := by rw [s2_eq]; rfl
  have hs2_mem : s2.mem = s.mem := by rw [s2_eq]; exact hs1_mem
  have hs2_sp : s2.sp = e.state.sp - 112#64 := by rw [s2_eq]; exact hs1_sp
  have hs2_x9 : s2.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (listSize m a.out) := by
    rw [s2_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 9#5 (by decide) _
  have hs2_x19 : s2.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 19#5 _ (by decide)]; exact hs1_x19
  have hs2_x20 : s2.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 20#5 _ (by decide)]; exact hs1_x20
  have hs2_x21 : s2.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 21#5 _ (by decide)]; exact hs1_x21
  have hs2_x22 : s2.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 22#5 _ (by decide)]; exact hs1_x22
  have hs2_x23 : s2.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 23#5 _ (by decide)]; exact hs1_x23
  -- it2: ubfm x10, x23, #61, #60 (lsl x10, x23, #3)
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some it2 := by
    rw [hs2_mem, hs2_pc]; exact (hfetch 2 (by omega)).trans (dec_t2 a.preset)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst it2 s2 := ⟨_, rfl⟩
  have hvc_lt : validatorsCount m a < 2 ^ 57 := validatorsCount_lt_pow57 hent
  have hsh3 : BitVec.ofNat 64 (validatorsCount m a) <<< 3 = BitVec.ofNat 64 (8 * validatorsCount m a) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have s3_eq : s3 = (s2.writeReg64 (.gpr 10#5) (BitVec.ofNat 64 (8 * validatorsCount m a))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3))) := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it2, execBitfield]
    simp only [Arm64.State.readReg, hs2_x23, evalBitfield_ubfm_61_60, hsh3,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs2_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 2)) (4 * (tailStart a.preset + 3)) (by omega)]; rfl
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) := by rw [s3_eq]; rfl
  have hs3_mem : s3.mem = s.mem := by rw [s3_eq]; exact hs2_mem
  have hs3_sp : s3.sp = e.state.sp - 112#64 := by rw [s3_eq]; exact hs2_sp
  have hs3_x9 : s3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (listSize m a.out) := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 9#5 _ (by decide)]; exact hs2_x9
  have hs3_x10 : s3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (8 * validatorsCount m a) := by
    rw [s3_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 10#5 (by decide) _
  have hs3_x19 : s3.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 19#5 _ (by decide)]; exact hs2_x19
  have hs3_x20 : s3.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 20#5 _ (by decide)]; exact hs2_x20
  have hs3_x21 : s3.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 21#5 _ (by decide)]; exact hs2_x21
  have hs3_x22 : s3.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 22#5 _ (by decide)]; exact hs2_x22
  have hs3_x23 : s3.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 23#5 _ (by decide)]; exact hs2_x23
  -- it3: add x10, x10, #0x18
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some it3 := by
    rw [hs3_mem, hs3_pc]; exact (hfetch 3 (by omega)).trans (dec_t3 a.preset)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst it3 s3 := ⟨_, rfl⟩
  have hadd24 : BitVec.ofNat 64 (8 * validatorsCount m a) + 24#64 =
      BitVec.ofNat 64 (24 + 8 * validatorsCount m a) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.add_comm]
  have s4_eq : s4 = (s3.writeReg64 (.gpr 10#5) (BitVec.ofNat 64 (24 + 8 * validatorsCount m a))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4))) := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it3, execAddSubImm]
    simp only [Arm64.State.readReg, hs3_x10, Bool.false_eq_true, ↓reduceIte,
      show (0x18#12 : BitVec 12).zeroExtend 64 = 24#64 from rfl,
      evalAddSub_W64_ADD, addWithCarry64_false_res, hadd24, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hs3_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 3)) (4 * (tailStart a.preset + 4)) (by omega)]; rfl
  have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) := by rw [s4_eq]; rfl
  have hs4_mem : s4.mem = s.mem := by rw [s4_eq]; exact hs3_mem
  have hs4_sp : s4.sp = e.state.sp - 112#64 := by rw [s4_eq]; exact hs3_sp
  have hs4_x9 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (listSize m a.out) := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 9#5 _ (by decide)]; exact hs3_x9
  have hs4_x10 : s4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (24 + 8 * validatorsCount m a) := by
    rw [s4_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 10#5 (by decide) _
  have hs4_x19 : s4.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 19#5 _ (by decide)]; exact hs3_x19
  have hs4_x20 : s4.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 20#5 _ (by decide)]; exact hs3_x20
  have hs4_x21 : s4.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 21#5 _ (by decide)]; exact hs3_x21
  have hs4_x22 : s4.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 22#5 _ (by decide)]; exact hs3_x22
  have hs4_x23 : s4.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 23#5 _ (by decide)]; exact hs3_x23
  -- it4: cmp x9, x10 (subs xzr, x9, x10)
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some it4 := by
    rw [hs4_mem, hs4_pc]; exact (hfetch 4 (by omega)).trans (dec_t4 a.preset)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst it4 s4 := ⟨_, rfl⟩
  let ps5 := (AddWithCarry64 (BitVec.ofNat 64 (listSize m a.out))
    (~~~BitVec.ofNat 64 (24 + 8 * validatorsCount m a)) true).2
  have s5_eq : s5 = (s4.setPState ps5).setPC (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5))) := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it4, execAddSubShift]
    simp only [Arm64.State.readReg, hs4_x9, hs4_x10, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero,
      evalAddSub, Arm64.State.writeReg, show s4.writeReg64 .xzr _ = s4 from rfl]
    change ((s4.setPState ps5).advancePC) = _
    simp only [Arm64.State.advancePC, Arm64.State.setPState, Arm64.State.setPC, hs4_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 4)) (4 * (tailStart a.preset + 5)) (by omega)]
  have hs5_run : s5.status = .Running := by rw [s5_eq]; exact hs4_run
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) := by rw [s5_eq]; rfl
  have hs5_mem : s5.mem = s.mem := by rw [s5_eq]; exact hs4_mem
  have hs5_sp : s5.sp = e.state.sp - 112#64 := by rw [s5_eq]; exact hs4_sp
  have hs5_pstate : s5.pstate = ps5 := by rw [s5_eq]; rfl
  have hs5_x19 : s5.readReg64 (.gpr 19#5) = addr a.state := by rw [s5_eq]; exact hs4_x19
  have hs5_x20 : s5.readReg64 (.gpr 20#5) = addr a.epoch := by rw [s5_eq]; exact hs4_x20
  have hs5_x21 : s5.readReg64 (.gpr 21#5) = addr a.out := by rw [s5_eq]; exact hs4_x21
  have hs5_x22 : s5.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) := by rw [s5_eq]; exact hs4_x22
  have hs5_x23 : s5.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by rw [s5_eq]; exact hs4_x23
  -- it5: b.cc +0x74
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some it5 := by
    rw [hs5_mem, hs5_pc]; exact (hfetch 5 (by omega)).trans (dec_t5 a.preset)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst it5 s5 := ⟨_, rfl⟩
  have hcond : ConditionHolds .CC s5.pstate = decide (listSize m a.out < 24 + 8 * validatorsCount m a) := by
    rw [hs5_pstate]; dsimp only [ps5]; rw [step_cmp_cc_branch_eq]
    have hlt1 : listSize m a.out < 2 ^ 64 := GetActiveValidatorIndices.u64At_lt m a.out
    have hlt2 : 24 + 8 * validatorsCount m a < 2 ^ 64 := outReq_lt_2p64 hent
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have s6_eq : s6 = s5.setPC (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset +
      (if listSize m a.out < 24 + 8 * validatorsCount m a then 34 else 6)))) := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it5]
    rw [hcond]
    by_cases hlt : listSize m a.out < 24 + 8 * validatorsCount m a
    · simp only [hlt, decide_true, ↓reduceIte, hs5_pc]
      rw [pc_branch_step e.base (tailStart a.preset + 5) (tailStart a.preset + 34) 0x74#64 (by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC,
        Arm64.State.setPC, hs5_pc]
      rw [pc_step_eq e.base (4 * (tailStart a.preset + 5)) (4 * (tailStart a.preset + 6)) (by omega)]
  have hs6_run : s6.status = .Running := by rw [s6_eq]; dsimp only [Arm64.State.setPC]; exact hs5_run
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset +
      (if listSize m a.out < 24 + 8 * validatorsCount m a then 34 else 6))) := by rw [s6_eq]; rfl
  have hs6_sp : s6.sp = e.state.sp - 112#64 := by rw [s6_eq]; dsimp only [Arm64.State.setPC]; exact hs5_sp
  have hs6_x19 : s6.readReg64 (.gpr 19#5) = addr a.state := by rw [s6_eq, readReg64_setPC]; exact hs5_x19
  have hs6_x20 : s6.readReg64 (.gpr 20#5) = addr a.epoch := by rw [s6_eq, readReg64_setPC]; exact hs5_x20
  have hs6_x21 : s6.readReg64 (.gpr 21#5) = addr a.out := by rw [s6_eq, readReg64_setPC]; exact hs5_x21
  have hs6_x22 : s6.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) := by rw [s6_eq, readReg64_setPC]; exact hs5_x22
  have hs6_x23 : s6.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by rw [s6_eq, readReg64_setPC]; exact hs5_x23
  have hs6_x18 : s6.readReg64 (argReg 18) = s.readReg64 (argReg 18) := by
    dsimp only [argReg]
    rw [s6_eq, readReg64_setPC, s5_eq, readReg64_setPC, readReg64_setPState,
      s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 18#5 _ (by decide),
      s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 10#5 18#5 _ (by decide),
      s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 18#5 _ (by decide),
      s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 18#5 _ (by decide)]
  have hs6_mem : s6.mem = s.mem := by rw [s6_eq]; dsimp only [Arm64.State.setPC]; exact hs5_mem
  refine ⟨s6, [e.mkEvent it0 s, e.mkEvent it1 s1, e.mkEvent it2 s2,
      e.mkEvent it3 s3, e.mkEvent it4 s4, e.mkEvent it5 s5],
    ?_, rfl, hs6_run, hs6_pc, hs6_sp, hs6_x19, hs6_x20, hs6_x21, hs6_x22, hs6_x23, hs6_x18, hs6_mem,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro f evs_tail htail
    refine dwalk_flat_step hs_run hf0 (by decide) (by decide) ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3]
    refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4]
    refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_; rw [← hs5]
    refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_; rw [← hs6]
    exact htail
  · simp only [dataBytes_eq_filter, hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
      dataAccesses, it0, it1, it2, it3, it4, it5, hEa1, MemWidth.bytes,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte]
    rfl
  · apply dataBytes_filter_eq_nil_of_all
    intro ev hev da hda hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses,
        it0, it1, it2, it3, it4, it5, List.mem_cons, List.not_mem_nil, or_false] at hda
    all_goals (rcases hda with rfl; exact absurd hw (by intro h; cases h))
  · apply calls_eq_nil_of_all
    intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it0, it1, it2, it3, it4, it5]
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs_sp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, sub_sp_112_toNat _ hRoom] <;> omega
  · apply stackUse_le_of_all
    intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs_sp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, sub_sp_112_toNat _ hRoom] <;> omega

private theorem eval_tooSmall (e : Contract.Env) (p : Preset) (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords p).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat) (hSp16 : e.state.sp.toNat % 16 = 0)
    (hStkPerm : ∀ q, stack e q → e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true)
    (hMk : e.mkEvent = mkEvent)
    (s : Arm64.State)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * (tailStart p + 34)))
    (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_load : e.prog.CodeLoaded s.mem)
    (hs_perm : ∀ q, s.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false)
    (hs_slots : SavedSlots e s.mem)
    (hs_x18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 8 ∧
      f.status = .Running ∧
      f.mem = s.mem ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      f.readReg64 (argReg 0) = 1#64 ∧
      (∀ r, 19 ≤ r → r ≤ 29 → f.readReg64 (argReg r) = e.state.readReg64 (argReg r)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      stackUse e evs ≤ 112 := by
  have hk' : tailStart p + 34 < (presetWords p).size := by rw [presetWords_size]; omega
  have hf34 : e.prog.fetchMem s.mem s.pc = some it34 := by
    rw [hs_pc]
    have hf := fetch_linked_word e p calleeBase hText hProg hPlaced (tailStart p + 34) hk' s.mem hs_load
    rw [linkedArr_ne_call p e.base calleeBase _ (by rw [← presetWords_size]; exact hk')
      (by simp [callIdx])] at hf
    exact hf.trans (dec_t34 p)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst it34 s := ⟨_, rfl⟩
  have s1_eq : s1 = (s.writeReg64 (.gpr 0#5) 1#64).setPC (e.base + BitVec.ofNat 64 (4 * (tailStart p + 35))) := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it34, execMoveWide]
    simp only [Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs_pc]
    rw [pc_step_eq e.base (4 * (tailStart p + 34)) (4 * (tailStart p + 35)) (by omega)]; rfl
  have hs1_x18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s1_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 0#5 18#5 _ (by decide)]; exact hs_x18
  obtain ⟨f, evsR, hwR, hLenR, hRunR, hMemR, hPcR, hSpR, hX0R, hSavedR, hX18R, hRdR, hWrR, hCallsR, hStkPt, hStkR⟩ :=
    eval_restore_epil e p calleeBase hText hProg hPlaced hSb hRoom hSp16 hStkPerm hMk 35 (Or.inr rfl) s1
      (by rw [s1_eq]; exact hs_run) (by rw [s1_eq]; rfl) (by rw [s1_eq]; exact hs_sp)
      (by rw [s1_eq]; exact hs_load) (fun q => by rw [s1_eq]; exact hs_perm q)
      (fun q hq => by rw [s1_eq]; exact hs_lazy q hq) (by rw [s1_eq]; exact hs_slots)
      1#64 (by rw [s1_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 0#5 (by decide) _)
  refine ⟨f, [e.mkEvent it34 s] ++ evsR, ?_, by simp [hLenR], hRunR, by rw [hMemR, s1_eq]; rfl,
    hPcR, hSpR, hX0R, hSavedR, hX18R.trans hs1_x18, ?_, ?_, ?_, ?_, ?_⟩
  · exact dwalk_flat_step hs_run hf34 (by decide) (by decide) (hs1 ▸ hwR)
  · rw [dataBytes_append, ← hRdR]; simp [dataBytes, hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it34]
  · rw [dataBytes_append, ← hWrR]; simp [dataBytes, hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it34]
  · rw [calls_append, hCallsR]; simp [calls, hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it34]
  · intro ev hev
    rw [List.mem_append] at hev
    rcases hev with hev1 | hev2
    · simp only [List.mem_singleton] at hev1; subst hev1
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs_sp, sub_sp_112_toNat _ hRoom]
    · exact hStkPt ev hev2
  · exact stackUse_le_of_all e ([e.mkEvent it34 s] ++ evsR) 112 (fun ev hev => by
      rw [List.mem_append] at hev
      rcases hev with hev1 | hev2
      · simp only [List.mem_singleton] at hev1; subst hev1
        simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs_sp, sub_sp_112_toNat _ hRoom]
      · exact hStkPt ev hev2)


/-! ### Setup (`it6..it9`), Loop Invariant, Epilogue (`it10` taken + `it22..it33`) & Loop Body -/

private theorem out_slot_within_total (m : Lantern.Reference.Memory) (a : Args)
    (hsuf : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    {off : Nat} (hoff : off + 8 ≤ 24 + 8 * validatorsCount m a) :
    ∀ q, Within (a.out + off) 8 q → Within a.out (listSize m a.out) q := by
  intro q hq
  exact within_mono (Nat.le_add_right _ _) (by omega) hq

private theorem out_slot_fits (m : Lantern.Reference.Memory) (a : Args)
    (hent : entryFootprint m a) (hsuf : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    {off : Nat} (hoff : off + 8 ≤ 24 + 8 * validatorsCount m a) :
    Fits (a.out + off) 8 := by
  have hfit := hent.2.2.2.2.2.2.2.2.2.1
  unfold Fits at hfit ⊢; omega

private theorem apart_of_disjoint {a na b nb : Nat} (ha : Fits a na) (_hb : Fits b nb)
    (hna : 0 < na) (hnb : 0 < nb) (hdisj : ∀ q, Within a na q → ¬Within b nb q) :
    Apart a na b nb := by
  by_cases h1 : a + na ≤ b
  · exact Or.inl h1
  · by_cases h2 : b + nb ≤ a
    · exact Or.inr h2
    · exfalso
      let qNat := max a b
      have hq_lt : qNat < 2 ^ 64 := by unfold Fits at ha _hb; omega
      have hwa : Within a na (addr qNat) := by
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt]; omega
      have hwb : Within b nb (addr qNat) := by
        unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt]; omega
      exact hdisj (addr qNat) hwa hwb

private theorem evalAddSub_W64_SUB (x y : BitVec 64) :
    evalAddSub .W64 .SUB x y none = (x - y, none) := by
  simp only [evalAddSub]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hy65 : ((~~~y).zeroExtend 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.zeroExtend 65).toNat = x.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hy65, hx65, show (1#65 : BitVec 65).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  change (BitVec.setWidth 64 (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65))).toNat = (x - y).toNat
  rw [BitVec.toNat_setWidth, hsum, BitVec.toNat_sub]
  by_cases hle : y.toNat ≤ x.toNat <;> omega

private theorem step_sub_lsr3 (base count : Nat) (hcnt : count < 2 ^ 61) :
    (addr (base + 24 + 8 * count) - addr (base + 24)) >>> 3 = BitVec.ofNat 64 count := by
  have hsub : addr (base + 24 + 8 * count) - addr (base + 24) = BitVec.ofNat 64 (8 * count) := by
    rw [← addr_add_nat_mod (base + 24) (8 * count), BitVec.add_comm (addr (base + 24)), BitVec.add_sub_cancel]
  rw [hsub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * count < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : count < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  omega

private def LoopMem (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64) (idx : Nat) (mem : Arm64.Memory) : Prop :=
  e.prog.CodeLoaded mem ∧
  (Arm64.Program.ofWords calleeBase
    Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded mem ∧
  (∀ q, mem.perm q = e.state.mem.perm q) ∧
  (∀ q, e.state.mem.isLazyFree q = false → mem.isLazyFree q = false) ∧
  SavedSlots e mem ∧
  u64At (fun p => mem.read8 p) (a.out + 8) = 24 ∧
  (∀ k (hk : k < (collectActive a.preset m a.state a.epoch 0 idx).length),
    u64At (fun p => mem.read8 p) (a.out + 24 + 8 * k) =
      (collectActive a.preset m a.state a.epoch 0 idx)[k]) ∧
  (∀ q, ¬stack e q → ¬Within (a.out + 8) 8 q →
    ¬Within (a.out + 24) (8 * (collectActive a.preset m a.state a.epoch 0 idx).length) q →
    mem.read8 q = m q)

private theorem eval_setup (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat)
    (hMk : e.mkEvent = mkEvent)
    (hent : entryFootprint m a)
    (hsuf : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (s : Arm64.State)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)))
    (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_x19 : s.readReg64 (.gpr 19#5) = addr a.state)
    (hs_x20 : s.readReg64 (.gpr 20#5) = addr a.epoch)
    (hs_x21 : s.readReg64 (.gpr 21#5) = addr a.out)
    (hs_x22 : s.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0))
    (hs_x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a))
    (hs_x18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hs_load : e.prog.CodeLoaded s.mem)
    (hs_cload : (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded s.mem)
    (hs_perm : ∀ q, s.mem.perm q = e.state.mem.perm q)
    (hs_lazy : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false)
    (hs_slots : SavedSlots e s.mem)
    (hs_ns : ∀ q, ¬stack e q → s.mem.read8 q = m q) :
    ∃ s' evs,
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 s' f evs_tail →
        DWalk e.prog e.mkEvent 0 s f (evs ++ evs_tail)) ∧
      evs.length = 4 ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 10)) ∧
      s'.sp = e.state.sp - 112#64 ∧
      s'.readReg64 (.gpr 19#5) = addr a.state ∧
      s'.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s'.readReg64 (.gpr 21#5) = addr a.out ∧
      s'.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) ∧
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) ∧
      s'.readReg64 (.gpr 24#5) = 0#64 ∧
      s'.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * 0) ∧
      s'.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      LoopMem e m a calleeBase 0 s'.mem ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = (addr8 (a.out + 8)).filter (pubFilter e) ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      stackUse e evs ≤ 112 := by
  have hfit8 : Fits (a.out + 8) 8 := out_slot_fits m a hent hsuf (off := 8) (by omega)
  have hout_fit_all : Fits a.out (listSize m a.out) := hent.2.2.2.2.2.2.2.2.2.1
  have hCanW8 : s.mem.canWrite (addr (a.out + 8)) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    apply canWrite_of_perm_mono hs_perm
    exact (hAdm.writePerm _ (out_slot_within_total m a hsuf (by omega) _ (within_of_add hfit8 hj))).2
  have hfetch : ∀ (k : Nat) (hk : 6 ≤ k ∧ k ≤ 9) (mem : Arm64.Memory), e.prog.CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + k))) =
        Arm64.decode ((presetWords a.preset)[tailStart a.preset + k]'(by rw [presetWords_size]; omega)) := by
    intro k hk mem hcl
    have hk' : tailStart a.preset + k < (presetWords a.preset).size := by rw [presetWords_size]; omega
    have hf := fetch_linked_word e a.preset calleeBase hText hProg hPlaced
      (tailStart a.preset + k) hk' mem hcl
    rw [linkedArr_ne_call a.preset e.base calleeBase (tailStart a.preset + k)
      (by rw [← presetWords_size]; exact hk') (by simp [callIdx]; omega)] at hf
    exact hf
  -- it6: movz x9, #0x18
  have hf6 : e.prog.fetchMem s.mem s.pc = some it6 := by
    rw [hs_pc]; exact (hfetch 6 (by omega) _ hs_load).trans (dec_t6 a.preset)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst it6 s := ⟨_, rfl⟩
  have s1_eq : s1 = (s.writeReg64 (.gpr 9#5) 24#64).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 7))) := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it6, execMoveWide]
    simp only [Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 6)) (4 * (tailStart a.preset + 7)) (by omega)]; rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hs_run
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 7)) := by rw [s1_eq]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [s1_eq]; rfl
  have hs1_sp : s1.sp = e.state.sp - 112#64 := by rw [s1_eq]; exact hs_sp
  have hs1_x9 : s1.readReg64 (.gpr 9#5) = 24#64 := by
    rw [s1_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 9#5 (by decide) _
  have hs1_x18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s1_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 9#5 18#5 _ (by decide)]; exact hs_x18
  have hs1_x19 : s1.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 19#5 _ (by decide)]; exact hs_x19
  have hs1_x20 : s1.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 20#5 _ (by decide)]; exact hs_x20
  have hs1_x21 : s1.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 21#5 _ (by decide)]; exact hs_x21
  have hs1_x22 : s1.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 22#5 _ (by decide)]; exact hs_x22
  have hs1_x23 : s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [s1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 23#5 _ (by decide)]; exact hs_x23
  -- it7: str x9, [x21, #8]
  have hf7 : e.prog.fetchMem s1.mem s1.pc = some it7 := by
    rw [hs1_mem, hs1_pc]; exact (hfetch 7 (by omega) _ hs_load).trans (dec_t7 a.preset)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst it7 s1 := ⟨_, rfl⟩
  have hEa7 : evalAddrMode s1 (.Offset (.gpr 21#5) 8#64) = (addr (a.out + 8), none) := by
    simp only [evalAddrMode, hs1_x21]
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      addr_add_nat a.out 8 (by unfold Fits at hfit8; omega)]
  have s2_eq : s2 = (s1.setMem (s.mem.write64 (addr (a.out + 8)) 24#64)).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 8))) := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it7, execStr]
    have hcw : s1.mem.canWrite (addr (a.out + 8)) 8 = true := by rw [hs1_mem]; exact hCanW8
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hEa7,
      show MemWidth.X64.bytes = 8 from rfl, hcw, Bool.not_true, Bool.false_eq_true, ite_false,
      hs1_x9, Arm64.Memory.writeSized, Arm64.State.advancePC, pc_setMem, hs1_pc]
    rw [hs1_mem]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 7)) (4 * (tailStart a.preset + 8)) (by omega)]; rfl
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 8)) := by rw [s2_eq]; rfl
  have hs2_mem : s2.mem = s.mem.write64 (addr (a.out + 8)) 24#64 := by rw [s2_eq]; rfl
  have hs2_sp : s2.sp = e.state.sp - 112#64 := by rw [s2_eq]; exact hs1_sp
  have hs2_x18 : s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by rw [s2_eq]; exact hs1_x18
  have hs2_x19 : s2.readReg64 (.gpr 19#5) = addr a.state := by rw [s2_eq]; exact hs1_x19
  have hs2_x20 : s2.readReg64 (.gpr 20#5) = addr a.epoch := by rw [s2_eq]; exact hs1_x20
  have hs2_x21 : s2.readReg64 (.gpr 21#5) = addr a.out := by rw [s2_eq]; exact hs1_x21
  have hs2_x22 : s2.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) := by rw [s2_eq]; exact hs1_x22
  have hs2_x23 : s2.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by rw [s2_eq]; exact hs1_x23
  have hs2_load : e.prog.CodeLoaded s2.mem := by
    rw [hs2_mem]; exact codeLoaded_write64_of_canWrite hs_load hCanW8 _
  have hs2_cload : (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded s2.mem := by
    rw [hs2_mem]; exact codeLoaded_write64_of_canWrite hs_cload hCanW8 _
  have hs2_perm : ∀ q, s2.mem.perm q = e.state.mem.perm q := fun q => by
    rw [hs2_mem, perm_write64, hs_perm]
  have hs2_lazy : ∀ q, e.state.mem.isLazyFree q = false → s2.mem.isLazyFree q = false := fun q hq => by
    rw [hs2_mem]; exact isLazyFree_write64_false _ _ _ _ (hs_lazy q hq)
  have hs2_slots : SavedSlots e s2.mem := by
    rw [hs2_mem]
    exact savedSlots_write64_nonstack hSb hRoom s.mem (a.out + 8) hfit8 (fun q hq hst =>
      (hAdm.stackApart q hst).2.2 (out_slot_within_total m a hsuf (by omega) q hq)) 24#64 hs_slots
  -- it8: add x25, x21, #0x18
  have hf8 : e.prog.fetchMem s2.mem s2.pc = some it8 := by
    rw [hs2_pc]; exact (hfetch 8 (by omega) _ hs2_load).trans (dec_t8 a.preset)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst it8 s2 := ⟨_, rfl⟩
  have hadd24_out : addr a.out + 24#64 = addr (a.out + 24 + 8 * 0) := by
    rw [Nat.mul_zero, Nat.add_zero, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
      addr_add_nat_mod a.out 24]
  have s3_eq : s3 = (s2.writeReg64 (.gpr 25#5) (addr (a.out + 24 + 8 * 0))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 9))) := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it8, execAddSubImm]
    simp only [Arm64.State.readReg, hs2_x21, Bool.false_eq_true, ↓reduceIte,
      show (0x18#12 : BitVec 12).zeroExtend 64 = 24#64 from rfl,
      evalAddSub_W64_ADD, addWithCarry64_false_res, hadd24_out, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hs2_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 8)) (4 * (tailStart a.preset + 9)) (by omega)]; rfl
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 9)) := by rw [s3_eq]; rfl
  have hs3_mem : s3.mem = s2.mem := by rw [s3_eq]; rfl
  have hs3_sp : s3.sp = e.state.sp - 112#64 := by rw [s3_eq]; exact hs2_sp
  have hs3_x18 : s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s3_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 25#5 18#5 _ (by decide)]; exact hs2_x18
  have hs3_x19 : s3.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 19#5 _ (by decide)]; exact hs2_x19
  have hs3_x20 : s3.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 20#5 _ (by decide)]; exact hs2_x20
  have hs3_x21 : s3.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 21#5 _ (by decide)]; exact hs2_x21
  have hs3_x22 : s3.readReg64 (.gpr 22#5) = addr (validatorAddr m a 0) := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 22#5 _ (by decide)]; exact hs2_x22
  have hs3_x23 : s3.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 23#5 _ (by decide)]; exact hs2_x23
  have hs3_x25 : s3.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * 0) := by
    rw [s3_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 25#5 (by decide) _
  -- it9: movz x24, #0
  have hf9 : e.prog.fetchMem s3.mem s3.pc = some it9 := by
    rw [hs3_mem, hs3_pc]; exact (hfetch 9 (by omega) _ (hs3_mem ▸ hs2_load)).trans (dec_t9 a.preset)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst it9 s3 := ⟨_, rfl⟩
  have s4_eq : s4 = (s3.writeReg64 (.gpr 24#5) 0#64).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 10))) := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it9, execMoveWide]
    simp only [Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs3_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 9)) (4 * (tailStart a.preset + 10)) (by omega)]; rfl
  have hs4_mem : s4.mem = s2.mem := by rw [s4_eq]; exact hs3_mem
  have hLoop : LoopMem e m a calleeBase 0 s4.mem := by
    rw [hs4_mem]
    refine ⟨hs2_load, hs2_cload, hs2_perm, hs2_lazy, hs2_slots, ?_, ?_, ?_⟩
    · rw [hs2_mem, u64At_write64_same _ _ _ hfit8]; rfl
    · intro k hk; simp [collectActive] at hk
    · intro q hns hno8 _
      rw [hs2_mem, read8_write64_outside _ _ hfit8 _ _ hno8, hs_ns q hns]
  refine ⟨s4, [e.mkEvent it6 s, e.mkEvent it7 s1, e.mkEvent it8 s2, e.mkEvent it9 s3],
    ?_, rfl, by rw [s4_eq]; exact hs3_run, by rw [s4_eq]; rfl, by rw [s4_eq]; exact hs3_sp,
    by rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 19#5 _ (by decide)]; exact hs3_x19,
    by rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 20#5 _ (by decide)]; exact hs3_x20,
    by rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 21#5 _ (by decide)]; exact hs3_x21,
    by rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 22#5 _ (by decide)]; exact hs3_x22,
    by rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 23#5 _ (by decide)]; exact hs3_x23,
    by rw [s4_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 24#5 (by decide) _,
    by rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 25#5 _ (by decide)]; exact hs3_x25,
    by rw [s4_eq, readReg64_setPC]; dsimp only [argReg]; rw [writeReg64_readReg64_diff _ 24#5 18#5 _ (by decide)]; exact hs3_x18,
    hLoop, ?_, ?_, ?_, ?_, ?_⟩
  · intro f evs_tail htail
    refine dwalk_flat_step hs_run hf6 (by decide) (by decide) ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run hf7 (by decide) (by decide) ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run hf8 (by decide) (by decide) ?_; rw [← hs3]
    refine dwalk_flat_step hs3_run hf9 (by decide) (by decide) ?_; rw [← hs4]
    exact htail
  · apply dataBytes_filter_eq_nil_of_all
    intro ev hev da hda hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses,
        it6, it7, it8, it9, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl; exact absurd hw (by intro h; cases h)
  · rw [dataBytes_eq_filter]
    apply congrArg (List.filter (pubFilter e))
    simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
      dataAccesses, it6, it7, it8, it9, hEa7, MemWidth.bytes,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
      DataAccess.addresses, addr8]
  · apply calls_eq_nil_of_all
    intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it6, it7, it8, it9]
  · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs_sp, hs1_sp, hs2_sp, hs3_sp, sub_sp_112_toNat _ hRoom] <;> omega
  · apply stackUse_le_of_all
    intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        hs_sp, hs1_sp, hs2_sp, hs3_sp, sub_sp_112_toNat _ hRoom] <;> omega

private theorem eval_epil (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat) (hSp16 : e.state.sp.toNat % 16 = 0)
    (hStkPerm : ∀ q, stack e q → e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true)
    (hMk : e.mkEvent = mkEvent)
    (hent : entryFootprint m a)
    (hsuf : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (idx : Nat) (hidx : idx ≤ validatorsCount m a)
    (s : Arm64.State)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 10)))
    (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_x21 : s.readReg64 (.gpr 21#5) = addr a.out)
    (hs_x23 : s.readReg64 (.gpr 23#5) = 0#64)
    (hs_x25 : s.readReg64 (.gpr 25#5) =
      addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length))
    (hs_x18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hs_loop : LoopMem e m a calleeBase idx s.mem) :
    let pref := collectActive a.preset m a.state a.epoch 0 idx
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 13 ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      (∀ r, 19 ≤ r → r ≤ 29 → f.readReg64 (argReg r) = e.state.readReg64 (argReg r)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      u64At (fun q => f.mem.read8 q) (a.out + 8) = 24 ∧
      u64At (fun q => f.mem.read8 q) (a.out + 16) = pref.length ∧
      (∀ k (hk : k < pref.length), u64At (fun q => f.mem.read8 q) (a.out + 24 + 8 * k) = pref[k]) ∧
      (∀ q, ¬stack e q → ¬Within (a.out + 8) 8 q → ¬Within (a.out + 16) 8 q →
        ¬Within (a.out + 24) (8 * pref.length) q → f.mem.read8 q = m q) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = (addr8 (a.out + 16)).filter (pubFilter e) ∧
      calls e evs = [] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      stackUse e evs ≤ 112 := by
  intro pref
  rcases hs_loop with ⟨hs_load, _hs_cload, hs_perm, hs_lazy, hs_slots, hs_off, hs_elems, hs_ns⟩
  have hfit16 : Fits (a.out + 16) 8 := out_slot_fits m a hent hsuf (by omega)
  have hCanW16 : s.mem.canWrite (addr (a.out + 16)) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    apply canWrite_of_perm_mono hs_perm
    exact (hAdm.writePerm _ (out_slot_within_total m a hsuf (off := 16) (by omega) _ (within_of_add hfit16 hj))).2
  have hfetch : ∀ (k : Nat) (hk : 10 ≤ k ∧ k ≤ 26) (hne : k ≠ 14)
      (mem : Arm64.Memory), e.prog.CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + k))) =
        Arm64.decode ((presetWords a.preset)[tailStart a.preset + k]'(by rw [presetWords_size]; omega)) := by
    intro k hk hne mem hcl
    have hk' : tailStart a.preset + k < (presetWords a.preset).size := by rw [presetWords_size]; omega
    have hf := fetch_linked_word e a.preset calleeBase hText hProg hPlaced
      (tailStart a.preset + k) hk' mem hcl
    rw [linkedArr_ne_call a.preset e.base calleeBase (tailStart a.preset + k)
      (by rw [← presetWords_size]; exact hk') (by simp [callIdx]; exact hne)] at hf
    exact hf
  -- it10: cbz x23, +0x30 (taken)
  have hf10 : e.prog.fetchMem s.mem s.pc = some it10 := by
    rw [hs_pc]; exact (hfetch 10 (by omega) (by omega) s.mem hs_load).trans (dec_t10 a.preset)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst it10 s := ⟨_, rfl⟩
  have s1_eq : s1 = s.setPC (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 22))) := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it10]
    simp only [Arm64.State.readReg, hs_x23, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hs_pc]
    congr 1
    exact pc_branch_step e.base (tailStart a.preset + 10) (tailStart a.preset + 22) 0x30#64 (by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hs_run
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 22)) := by rw [s1_eq]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [s1_eq]; rfl
  have hs1_sp : s1.sp = e.state.sp - 112#64 := by rw [s1_eq]; exact hs_sp
  have hs1_x21 : s1.readReg64 (.gpr 21#5) = addr a.out := by rw [s1_eq, readReg64_setPC]; exact hs_x21
  have hs1_x25 : s1.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * pref.length) := by
    rw [s1_eq, readReg64_setPC]; exact hs_x25
  have hs1_x18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s1_eq, readReg64_setPC]; exact hs_x18
  -- it22: add x9, x21, #0x18
  have hf22 : e.prog.fetchMem s1.mem s1.pc = some it22 := by
    rw [hs1_mem, hs1_pc]; exact (hfetch 22 (by omega) (by omega) s.mem hs_load).trans (dec_t22 a.preset)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst it22 s1 := ⟨_, rfl⟩
  have hadd24 : addr a.out + 24#64 = addr (a.out + 24) := by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_add_nat_mod]
  have s2_eq : s2 = (s1.writeReg64 (.gpr 9#5) (addr (a.out + 24))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 23))) := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it22, execAddSubImm]
    simp only [Arm64.State.readReg, hs1_x21, Bool.false_eq_true, ↓reduceIte,
      show (0x18#12 : BitVec 12).zeroExtend 64 = 24#64 from rfl,
      evalAddSub_W64_ADD, addWithCarry64_false_res, hadd24, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hs1_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 22)) (4 * (tailStart a.preset + 23)) (by omega)]; rfl
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 23)) := by rw [s2_eq]; rfl
  have hs2_mem : s2.mem = s.mem := by rw [s2_eq]; exact hs1_mem
  have hs2_sp : s2.sp = e.state.sp - 112#64 := by rw [s2_eq]; exact hs1_sp
  have hs2_x9 : s2.readReg64 (.gpr 9#5) = addr (a.out + 24) := by
    rw [s2_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 9#5 (by decide) _
  have hs2_x21 : s2.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 21#5 _ (by decide)]; exact hs1_x21
  have hs2_x25 : s2.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * pref.length) := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 25#5 _ (by decide)]; exact hs1_x25
  have hs2_x18 : s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s2_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 9#5 18#5 _ (by decide)]; exact hs1_x18
  -- it23: sub x9, x25, x9
  have hf23 : e.prog.fetchMem s2.mem s2.pc = some it23 := by
    rw [hs2_mem, hs2_pc]; exact (hfetch 23 (by omega) (by omega) s.mem hs_load).trans (dec_t23 a.preset)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst it23 s2 := ⟨_, rfl⟩
  have s3_eq : s3 = (s2.writeReg64 (.gpr 9#5)
      (addr (a.out + 24 + 8 * pref.length) - addr (a.out + 24))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 24))) := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it23, execAddSubShift]
    simp only [Arm64.State.readReg, hs2_x25, hs2_x9, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero,
      evalAddSub_W64_SUB, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs2_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 23)) (4 * (tailStart a.preset + 24)) (by omega)]; rfl
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 24)) := by rw [s3_eq]; rfl
  have hs3_mem : s3.mem = s.mem := by rw [s3_eq]; exact hs2_mem
  have hs3_sp : s3.sp = e.state.sp - 112#64 := by rw [s3_eq]; exact hs2_sp
  have hs3_x9 : s3.readReg64 (.gpr 9#5) = addr (a.out + 24 + 8 * pref.length) - addr (a.out + 24) := by
    rw [s3_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 9#5 (by decide) _
  have hs3_x21 : s3.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 21#5 _ (by decide)]; exact hs2_x21
  have hs3_x18 : s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s3_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 9#5 18#5 _ (by decide)]; exact hs2_x18
  -- it24: lsr x9, x9, #3
  have hf24 : e.prog.fetchMem s3.mem s3.pc = some it24 := by
    rw [hs3_mem, hs3_pc]; exact (hfetch 24 (by omega) (by omega) s.mem hs_load).trans (dec_t24 a.preset)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst it24 s3 := ⟨_, rfl⟩
  have hpref_lt : pref.length < 2 ^ 61 := by
    have hle1 : pref.length ≤ idx := collectActive_length_le a.preset m a.state a.epoch 0 idx
    have hlt57 : validatorsCount m a < 2 ^ 57 := validatorsCount_lt_pow57 hent
    omega
  have s4_eq : s4 = (s3.writeReg64 (.gpr 9#5) (BitVec.ofNat 64 pref.length)).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 25))) := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it24, execBitfield]
    simp only [Arm64.State.readReg, hs3_x9, evalBitfield_ubfm_3_63,
      step_sub_lsr3 a.out pref.length hpref_lt, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hs3_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 24)) (4 * (tailStart a.preset + 25)) (by omega)]; rfl
  have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 25)) := by rw [s4_eq]; rfl
  have hs4_mem : s4.mem = s.mem := by rw [s4_eq]; exact hs3_mem
  have hs4_sp : s4.sp = e.state.sp - 112#64 := by rw [s4_eq]; exact hs3_sp
  have hs4_x9 : s4.readReg64 (.gpr 9#5) = BitVec.ofNat 64 pref.length := by
    rw [s4_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 9#5 (by decide) _
  have hs4_x21 : s4.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 21#5 _ (by decide)]; exact hs3_x21
  have hs4_x18 : s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s4_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 9#5 18#5 _ (by decide)]; exact hs3_x18
  -- it25: str x9, [x21, #0x10]
  have hf25 : e.prog.fetchMem s4.mem s4.pc = some it25 := by
    rw [hs4_mem, hs4_pc]; exact (hfetch 25 (by omega) (by omega) s.mem hs_load).trans (dec_t25 a.preset)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst it25 s4 := ⟨_, rfl⟩
  have hEa25 : evalAddrMode s4 (.Offset (.gpr 21#5) 0x10#64) = (addr (a.out + 16), none) := by
    simp only [evalAddrMode, hs4_x21]
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      addr_add_nat a.out 16 (by unfold Fits at hfit16; omega)]
  have s5_eq : s5 = (s4.setMem (s.mem.write64 (addr (a.out + 16)) (BitVec.ofNat 64 pref.length))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 26))) := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it25, execStr]
    have hcw : s4.mem.canWrite (addr (a.out + 16)) 8 = true := by rw [hs4_mem]; exact hCanW16
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hEa25,
      show MemWidth.X64.bytes = 8 from rfl, hcw, Bool.not_true, Bool.false_eq_true, ite_false,
      hs4_x9, Arm64.Memory.writeSized, Arm64.State.advancePC, pc_setMem, hs4_pc]
    rw [hs4_mem]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 25)) (4 * (tailStart a.preset + 26)) (by omega)]; rfl
  have hs5_run : s5.status = .Running := by rw [s5_eq]; exact hs4_run
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 26)) := by rw [s5_eq]; rfl
  have hs5_mem : s5.mem = s.mem.write64 (addr (a.out + 16)) (BitVec.ofNat 64 pref.length) := by
    rw [s5_eq]; rfl
  have hs5_sp : s5.sp = e.state.sp - 112#64 := by rw [s5_eq]; exact hs4_sp
  have hs5_x18 : s5.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by rw [s5_eq]; exact hs4_x18
  have hs5_load : e.prog.CodeLoaded s5.mem := by
    rw [hs5_mem]; exact codeLoaded_write64_of_canWrite hs_load hCanW16 _
  have hs5_perm : ∀ q, s5.mem.perm q = e.state.mem.perm q := fun q => by
    rw [hs5_mem, perm_write64, hs_perm]
  have hs5_lazy : ∀ q, e.state.mem.isLazyFree q = false → s5.mem.isLazyFree q = false := fun q hq => by
    rw [hs5_mem]; exact isLazyFree_write64_false _ _ _ _ (hs_lazy q hq)
  have hs5_slots : SavedSlots e s5.mem := by
    rw [hs5_mem]
    exact savedSlots_write64_nonstack hSb hRoom s.mem (a.out + 16) hfit16 (fun q hq hst =>
      (hAdm.stackApart q hst).2.2 (out_slot_within_total m a hsuf (off := 16) (by omega) q hq)) _ hs_slots
  -- it26: movz x0, #0
  have hf26 : e.prog.fetchMem s5.mem s5.pc = some it26 := by
    rw [hs5_pc]; exact (hfetch 26 (by omega) (by omega) s5.mem hs5_load).trans (dec_t26 a.preset)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst it26 s5 := ⟨_, rfl⟩
  have s6_eq : s6 = (s5.writeReg64 (.gpr 0#5) 0#64).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 27))) := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it26, execMoveWide]
    simp only [Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs5_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 26)) (4 * (tailStart a.preset + 27)) (by omega)]; rfl
  have hs6_mem : s6.mem = s5.mem := by rw [s6_eq]; rfl
  have hs6_x18 : s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s6_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 0#5 18#5 _ (by decide)]; exact hs5_x18
  obtain ⟨f, evsR, hwR, hLenR, hRunR, hMemR, hPcR, hSpR, hX0R, hSavedR, hX18R, hRdR, hWrR, hCallsR, hStkPt, _⟩ :=
    eval_restore_epil e a.preset calleeBase hText hProg hPlaced hSb hRoom hSp16 hStkPerm hMk 27 (Or.inl rfl) s6
      (by rw [s6_eq]; exact hs5_run) (by rw [s6_eq]; rfl) (by rw [s6_eq]; exact hs5_sp)
      (hs6_mem ▸ hs5_load) (fun q => by rw [hs6_mem]; exact hs5_perm q)
      (fun q hq => by rw [hs6_mem]; exact hs5_lazy q hq) (hs6_mem ▸ hs5_slots)
      0#64 (by rw [s6_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 0#5 (by decide) _)
  have hf_mem : f.mem = s.mem.write64 (addr (a.out + 16)) (BitVec.ofNat 64 pref.length) := by
    rw [hMemR, hs6_mem, hs5_mem]
  have hfit8 : Fits (a.out + 8) 8 := out_slot_fits m a hent hsuf (off := 8) (by omega)
  refine ⟨f, [e.mkEvent it10 s, e.mkEvent it22 s1, e.mkEvent it23 s2,
      e.mkEvent it24 s3, e.mkEvent it25 s4, e.mkEvent it26 s5] ++ evsR,
    ?_, by simp [hLenR], hRunR, hPcR, hSpR, hX0R, hSavedR, hX18R.trans hs6_x18, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine dwalk_flat_step hs_run hf10 (by decide) (by decide) ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run hf22 (by decide) (by decide) ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run hf23 (by decide) (by decide) ?_; rw [← hs3]
    refine dwalk_flat_step hs3_run hf24 (by decide) (by decide) ?_; rw [← hs4]
    refine dwalk_flat_step hs4_run hf25 (by decide) (by decide) ?_; rw [← hs5]
    refine dwalk_flat_step hs5_run hf26 (by decide) (by decide) ?_; rw [← hs6]
    exact hwR
  · rw [hf_mem, u64At_write64_disjoint _ _ _ _ hfit16 hfit8 (fun q hq h8 => by unfold Within at hq h8; omega)]
    exact hs_off
  · rw [hf_mem, u64At_write64_same _ _ _ hfit16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · intro k hk
    have hfitK : Fits (a.out + 24 + 8 * k) 8 := by
      have hpref_len : pref.length = (collectActive a.preset m a.state a.epoch 0 idx).length := rfl
      have hle := collectActive_length_le a.preset m a.state a.epoch 0 idx
      have hk' : k < validatorsCount m a := by rw [hpref_len] at hk; omega
      have := out_slot_fits m a hent hsuf (off := 24 + 8 * k) (by omega)
      simpa [Nat.add_assoc] using this
    rw [hf_mem, u64At_write64_disjoint _ _ _ _ hfit16 hfitK (fun q hq hk' => by unfold Within at hq hk'; omega)]
    exact hs_elems k hk
  · intro q hns hno8 hno16 hno24
    rw [hf_mem, read8_write64_outside _ _ hfit16 _ q hno16]
    exact hs_ns q hns hno8 hno24
  · rw [dataBytes_append, hRdR, List.append_nil]
    apply dataBytes_filter_eq_nil_of_all
    intro ev hev da hda hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses,
        it10, it22, it23, it24, it25, it26, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl; exact absurd hw (by intro h; cases h)
  · rw [dataBytes_append, hWrR, List.append_nil, dataBytes_eq_filter]
    apply congrArg (List.filter (pubFilter e))
    simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
      dataAccesses, it10, it22, it23, it24, it25, it26, hEa25, MemWidth.bytes,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
      DataAccess.addresses, addr8]
  · rw [calls_append, hCallsR, List.append_nil]
    apply calls_eq_nil_of_all
    intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it10, it22, it23, it24, it25, it26]
  · intro ev hev; rw [List.mem_append] at hev
    rcases hev with hev | hev
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
          hs_sp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, sub_sp_112_toNat _ hRoom] <;> omega
    · exact hStkPt ev hev
  · apply stackUse_append
    · intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
          hs_sp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp, sub_sp_112_toNat _ hRoom] <;> omega
    · exact hStkPt

private theorem validatorAddr_step (p : Preset) (m : Lantern.Reference.Memory)
    (state : Nat) (idx : Nat) :
    validatorAddrAt p m state idx + 128 = validatorAddrAt p m state (idx + 1) := by
  simp [validatorAddrAt, validatorMemBytes, Nat.mul_add, Nat.add_assoc]

set_option maxRecDepth 800000 in
private theorem eval_loop_tail21 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hRoom : 112 ≤ e.state.sp.toNat) (hMk : e.mkEvent = mkEvent)
    (idx r kLen : Nat) (t3 : Arm64.State)
    (ht3_run : t3.status = .Running)
    (ht3_pc : t3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 21)))
    (ht3_sp : t3.sp = e.state.sp - 112#64)
    (ht3_x19 : t3.readReg64 (.gpr 19#5) = addr a.state)
    (ht3_x20 : t3.readReg64 (.gpr 20#5) = addr a.epoch)
    (ht3_x21 : t3.readReg64 (.gpr 21#5) = addr a.out)
    (ht3_x22 : t3.readReg64 (.gpr 22#5) = addr (validatorAddr m a (idx + 1)))
    (ht3_x23 : t3.readReg64 (.gpr 23#5) = BitVec.ofNat 64 r)
    (ht3_x24 : t3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (idx + 1))
    (ht3_x25 : t3.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * kLen))
    (ht3_x18 : t3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (ht3_load : e.prog.CodeLoaded t3.mem) :
    ∃ s' evsT,
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 s' f evs_tail →
        DWalk e.prog e.mkEvent 0 t3 f (evsT ++ evs_tail)) ∧
      evsT.length = 1 ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 10)) ∧
      s'.sp = e.state.sp - 112#64 ∧
      s'.readReg64 (.gpr 19#5) = addr a.state ∧
      s'.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s'.readReg64 (.gpr 21#5) = addr a.out ∧
      s'.readReg64 (.gpr 22#5) = addr (validatorAddr m a (idx + 1)) ∧
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 r ∧
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (idx + 1) ∧
      s'.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * kLen) ∧
      s'.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s'.mem = t3.mem ∧
      dataBytes e false evsT = [] ∧
      dataBytes e true evsT = [] ∧
      calls e evsT = [] ∧
      (∀ ev ∈ evsT, (e.state.sp - ev.low).toNat ≤ 112) := by
  have hk' : tailStart a.preset + 21 < (presetWords a.preset).size := by rw [presetWords_size]; omega
  have hf21 : e.prog.fetchMem t3.mem t3.pc = some it21 := by
    rw [ht3_pc]
    have hf := fetch_linked_word e a.preset calleeBase hText hProg hPlaced (tailStart a.preset + 21) hk' t3.mem ht3_load
    rw [linkedArr_ne_call a.preset e.base calleeBase (tailStart a.preset + 21)
      (by rw [← presetWords_size]; exact hk') (by simp [callIdx])] at hf
    exact hf.trans (dec_t21 a.preset)
  obtain ⟨t4, ht4⟩ : ∃ t4, t4 = e.prog.evalInst it21 t3 := ⟨_, rfl⟩
  have t4_eq : t4 = t3.setPC (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 10))) := by
    rw [ht4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it21]; rw [ht3_pc]
    exact congrArg t3.setPC (pc_branch_step e.base (tailStart a.preset + 21) (tailStart a.preset + 10) (-0x2c#64) (by
      cases a.preset <;> decide))
  refine ⟨t4, [e.mkEvent it21 t3],
    fun f evs_tail htail => dwalk_flat_step ht3_run hf21 (by decide) (by decide) (ht4 ▸ htail),
    rfl, by rw [t4_eq]; exact ht3_run, by rw [t4_eq]; rfl, by rw [t4_eq]; exact ht3_sp,
    by rw [t4_eq, readReg64_setPC]; exact ht3_x19,
    by rw [t4_eq, readReg64_setPC]; exact ht3_x20,
    by rw [t4_eq, readReg64_setPC]; exact ht3_x21,
    by rw [t4_eq, readReg64_setPC]; exact ht3_x22,
    by rw [t4_eq, readReg64_setPC]; exact ht3_x23,
    by rw [t4_eq, readReg64_setPC]; exact ht3_x24,
    by rw [t4_eq, readReg64_setPC]; exact ht3_x25,
    by rw [t4_eq, readReg64_setPC]; exact ht3_x18,
    by rw [t4_eq]; rfl,
    ?_, ?_, ?_, ?_⟩
  · apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda _
    simp only [List.mem_singleton] at hev; subst hev
    simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it21] at hda
  · apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda _
    simp only [List.mem_singleton] at hev; subst hev
    simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it21] at hda
  · apply calls_eq_nil_of_all; intro ev hev
    simp only [List.mem_singleton] at hev; subst hev
    simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it21]
  · intro ev hev; simp only [List.mem_singleton] at hev; subst hev
    simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
      ht3_sp, sub_sp_112_toNat _ hRoom]; omega

private theorem eval_loop_tail20 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hRoom : 112 ≤ e.state.sp.toNat) (hMk : e.mkEvent = mkEvent)
    (idx r kLen : Nat) (t2 : Arm64.State)
    (ht2_run : t2.status = .Running)
    (ht2_pc : t2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 20)))
    (ht2_sp : t2.sp = e.state.sp - 112#64)
    (ht2_x19 : t2.readReg64 (.gpr 19#5) = addr a.state)
    (ht2_x20 : t2.readReg64 (.gpr 20#5) = addr a.epoch)
    (ht2_x21 : t2.readReg64 (.gpr 21#5) = addr a.out)
    (ht2_x22 : t2.readReg64 (.gpr 22#5) = addr (validatorAddr m a (idx + 1)))
    (ht2_x23 : t2.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1))
    (ht2_x24 : t2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (idx + 1))
    (ht2_x25 : t2.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * kLen))
    (ht2_x18 : t2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (ht2_load : e.prog.CodeLoaded t2.mem) :
    ∃ s' evsT,
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 s' f evs_tail →
        DWalk e.prog e.mkEvent 0 t2 f (evsT ++ evs_tail)) ∧
      evsT.length = 2 ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 10)) ∧
      s'.sp = e.state.sp - 112#64 ∧
      s'.readReg64 (.gpr 19#5) = addr a.state ∧
      s'.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s'.readReg64 (.gpr 21#5) = addr a.out ∧
      s'.readReg64 (.gpr 22#5) = addr (validatorAddr m a (idx + 1)) ∧
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 r ∧
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (idx + 1) ∧
      s'.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * kLen) ∧
      s'.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s'.mem = t2.mem ∧
      dataBytes e false evsT = [] ∧
      dataBytes e true evsT = [] ∧
      calls e evsT = [] ∧
      (∀ ev ∈ evsT, (e.state.sp - ev.low).toNat ≤ 112) := by
  have hk' : tailStart a.preset + 20 < (presetWords a.preset).size := by rw [presetWords_size]; omega
  have hf20 : e.prog.fetchMem t2.mem t2.pc = some it20 := by
    rw [ht2_pc]
    have hf := fetch_linked_word e a.preset calleeBase hText hProg hPlaced (tailStart a.preset + 20) hk' t2.mem ht2_load
    rw [linkedArr_ne_call a.preset e.base calleeBase (tailStart a.preset + 20)
      (by rw [← presetWords_size]; exact hk') (by simp [callIdx])] at hf
    exact hf.trans (dec_t20 a.preset)
  obtain ⟨t3, ht3⟩ : ∃ t3, t3 = e.prog.evalInst it20 t2 := ⟨_, rfl⟩
  have hsub1 : BitVec.ofNat 64 (r + 1) - 1#64 = BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have t3_eq : t3 = (t2.writeReg64 (.gpr 23#5) (BitVec.ofNat 64 r)).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 21))) := by
    rw [ht3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it20, execAddSubImm]
    simp only [Arm64.State.readReg, ht2_x23, Bool.false_eq_true, ↓reduceIte,
      show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl,
      evalAddSub_W64_SUB, hsub1, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, ht2_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 20)) (4 * (tailStart a.preset + 21)) (by omega)]; rfl
  have ht3_run : t3.status = .Running := by rw [t3_eq]; exact ht2_run
  have ht3_pc : t3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 21)) := by rw [t3_eq]; rfl
  have ht3_mem : t3.mem = t2.mem := by rw [t3_eq]; rfl
  have ht3_sp : t3.sp = e.state.sp - 112#64 := by rw [t3_eq]; exact ht2_sp
  have ht3_x19 : t3.readReg64 (.gpr 19#5) = addr a.state := by
    rw [t3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 19#5 _ (by decide)]; exact ht2_x19
  have ht3_x20 : t3.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [t3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 20#5 _ (by decide)]; exact ht2_x20
  have ht3_x21 : t3.readReg64 (.gpr 21#5) = addr a.out := by
    rw [t3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 21#5 _ (by decide)]; exact ht2_x21
  have ht3_x22 : t3.readReg64 (.gpr 22#5) = addr (validatorAddr m a (idx + 1)) := by
    rw [t3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 22#5 _ (by decide)]; exact ht2_x22
  have ht3_x23 : t3.readReg64 (.gpr 23#5) = BitVec.ofNat 64 r := by
    rw [t3_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 23#5 (by decide) _
  have ht3_x24 : t3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (idx + 1) := by
    rw [t3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 24#5 _ (by decide)]; exact ht2_x24
  have ht3_x25 : t3.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * kLen) := by
    rw [t3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 23#5 25#5 _ (by decide)]; exact ht2_x25
  have ht3_x18 : t3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [t3_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 23#5 18#5 _ (by decide)]; exact ht2_x18
  obtain ⟨s', evs1, h1w, h1len, h1run, h1pc, h1sp, h1x19, h1x20, h1x21, h1x22, h1x23, h1x24, h1x25, h1x18, h1mem,
      h1rd, h1wr, h1cl, h1stk⟩ :=
    eval_loop_tail21 e m a calleeBase hText hProg hPlaced hRoom hMk idx r kLen t3
      ht3_run ht3_pc ht3_sp ht3_x19 ht3_x20 ht3_x21 ht3_x22 ht3_x23 ht3_x24 ht3_x25 ht3_x18 (ht3_mem ▸ ht2_load)
  refine ⟨s', [e.mkEvent it20 t2] ++ evs1,
    fun f evs_tail htail => by simp only [List.append_assoc]; exact dwalk_flat_step ht2_run hf20 (by decide) (by decide) (ht3 ▸ h1w f evs_tail htail),
    by simp [h1len], h1run, h1pc, h1sp, h1x19, h1x20, h1x21, h1x22, h1x23, h1x24, h1x25, h1x18, h1mem.trans ht3_mem,
    ?_, ?_, ?_, ?_⟩
  · rw [dataBytes_append, h1rd, List.append_nil]
    apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda _
    simp only [List.mem_singleton] at hev; subst hev
    simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it20] at hda
  · rw [dataBytes_append, h1wr, List.append_nil]
    apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda _
    simp only [List.mem_singleton] at hev; subst hev
    simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it20] at hda
  · rw [calls_append, h1cl, List.append_nil]
    apply calls_eq_nil_of_all; intro ev hev
    simp only [List.mem_singleton] at hev; subst hev
    simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it20]
  · intro ev hev; rw [List.mem_append] at hev
    rcases hev with hev1 | hev2
    · simp only [List.mem_singleton] at hev1; subst hev1
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        ht2_sp, sub_sp_112_toNat _ hRoom]; omega
    · exact h1stk ev hev2

private theorem eval_loop_tail18 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hRoom : 112 ≤ e.state.sp.toNat) (hMk : e.mkEvent = mkEvent)
    (idx r kLen : Nat) (sA : Arm64.State)
    (hA_run : sA.status = .Running)
    (hA_pc : sA.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 18)))
    (hA_sp : sA.sp = e.state.sp - 112#64)
    (hA_x19 : sA.readReg64 (.gpr 19#5) = addr a.state)
    (hA_x20 : sA.readReg64 (.gpr 20#5) = addr a.epoch)
    (hA_x21 : sA.readReg64 (.gpr 21#5) = addr a.out)
    (hA_x22 : sA.readReg64 (.gpr 22#5) = addr (validatorAddr m a idx))
    (hA_x23 : sA.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1))
    (hA_x24 : sA.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx)
    (hA_x25 : sA.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * kLen))
    (hA_x18 : sA.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hA_load : e.prog.CodeLoaded sA.mem) :    ∃ s' evsT,
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 s' f evs_tail →
        DWalk e.prog e.mkEvent 0 sA f (evsT ++ evs_tail)) ∧
      evsT.length = 4 ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 10)) ∧
      s'.sp = e.state.sp - 112#64 ∧
      s'.readReg64 (.gpr 19#5) = addr a.state ∧
      s'.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s'.readReg64 (.gpr 21#5) = addr a.out ∧
      s'.readReg64 (.gpr 22#5) = addr (validatorAddr m a (idx + 1)) ∧
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 r ∧
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (idx + 1) ∧
      s'.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * kLen) ∧
      s'.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      s'.mem = sA.mem ∧
      dataBytes e false evsT = [] ∧
      dataBytes e true evsT = [] ∧
      calls e evsT = [] ∧
      (∀ ev ∈ evsT, (e.state.sp - ev.low).toNat ≤ 112) := by
  have hfetch : ∀ (k : Nat) (hk : 18 ≤ k ∧ k ≤ 19) (mem : Arm64.Memory),
      e.prog.CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + k))) =
        Arm64.decode ((presetWords a.preset)[tailStart a.preset + k]'(by rw [presetWords_size]; omega)) := by
    intro k hk mem hcl
    have hk' : tailStart a.preset + k < (presetWords a.preset).size := by rw [presetWords_size]; omega
    have hf := fetch_linked_word e a.preset calleeBase hText hProg hPlaced (tailStart a.preset + k) hk' mem hcl
    rw [linkedArr_ne_call a.preset e.base calleeBase (tailStart a.preset + k)
      (by rw [← presetWords_size]; exact hk') (by simp [callIdx]; omega)] at hf
    exact hf
  -- it18: add x22, x22, #0x80
  have hf18 : e.prog.fetchMem sA.mem sA.pc = some it18 := by
    rw [hA_pc]; exact (hfetch 18 (by omega) sA.mem hA_load).trans (dec_t18 a.preset)
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = e.prog.evalInst it18 sA := ⟨_, rfl⟩
  have hadd128 : addr (validatorAddr m a idx) + 0x80#64 = addr (validatorAddr m a (idx + 1)) := by
    rw [show (0x80#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, addr_add_nat_mod]
    simp [validatorAddr, validatorAddr_step]
  have t1_eq : t1 = (sA.writeReg64 (.gpr 22#5) (addr (validatorAddr m a (idx + 1)))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 19))) := by
    rw [ht1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it18, execAddSubImm]
    simp only [Arm64.State.readReg, hA_x22, Bool.false_eq_true, ↓reduceIte,
      show (0x80#12 : BitVec 12).zeroExtend 64 = 0x80#64 from rfl,
      evalAddSub_W64_ADD, addWithCarry64_false_res, hadd128, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hA_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 18)) (4 * (tailStart a.preset + 19)) (by omega)]; rfl
  have ht1_run : t1.status = .Running := by rw [t1_eq]; exact hA_run
  have ht1_pc : t1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 19)) := by rw [t1_eq]; rfl
  have ht1_mem : t1.mem = sA.mem := by rw [t1_eq]; rfl
  have ht1_sp : t1.sp = e.state.sp - 112#64 := by rw [t1_eq]; exact hA_sp
  have ht1_x19 : t1.readReg64 (.gpr 19#5) = addr a.state := by
    rw [t1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 19#5 _ (by decide)]; exact hA_x19
  have ht1_x20 : t1.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [t1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 20#5 _ (by decide)]; exact hA_x20
  have ht1_x21 : t1.readReg64 (.gpr 21#5) = addr a.out := by
    rw [t1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 21#5 _ (by decide)]; exact hA_x21
  have ht1_x22 : t1.readReg64 (.gpr 22#5) = addr (validatorAddr m a (idx + 1)) := by
    rw [t1_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 22#5 (by decide) _
  have ht1_x23 : t1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1) := by
    rw [t1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 23#5 _ (by decide)]; exact hA_x23
  have ht1_x24 : t1.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx := by
    rw [t1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 24#5 _ (by decide)]; exact hA_x24
  have ht1_x25 : t1.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * kLen) := by
    rw [t1_eq, readReg64_setPC, writeReg64_readReg64_diff _ 22#5 25#5 _ (by decide)]; exact hA_x25
  have ht1_x18 : t1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [t1_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 22#5 18#5 _ (by decide)]; exact hA_x18
  -- it19: add x24, x24, #1
  have hf19 : e.prog.fetchMem t1.mem t1.pc = some it19 := by
    rw [ht1_mem, ht1_pc]; exact (hfetch 19 (by omega) sA.mem hA_load).trans (dec_t19 a.preset)
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = e.prog.evalInst it19 t1 := ⟨_, rfl⟩
  have hadd1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.mod_add_mod]
  have t2_eq : t2 = (t1.writeReg64 (.gpr 24#5) (BitVec.ofNat 64 (idx + 1))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 20))) := by
    rw [ht2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it19, execAddSubImm]
    simp only [Arm64.State.readReg, ht1_x24, Bool.false_eq_true, ↓reduceIte,
      show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl,
      evalAddSub_W64_ADD, addWithCarry64_false_res, hadd1, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, ht1_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 19)) (4 * (tailStart a.preset + 20)) (by omega)]; rfl
  have ht2_run : t2.status = .Running := by rw [t2_eq]; exact ht1_run
  have ht2_pc : t2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 20)) := by rw [t2_eq]; rfl
  have ht2_mem : t2.mem = sA.mem := by rw [t2_eq]; exact ht1_mem
  have ht2_sp : t2.sp = e.state.sp - 112#64 := by rw [t2_eq]; exact ht1_sp
  have ht2_x19 : t2.readReg64 (.gpr 19#5) = addr a.state := by
    rw [t2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 19#5 _ (by decide)]; exact ht1_x19
  have ht2_x20 : t2.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [t2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 20#5 _ (by decide)]; exact ht1_x20
  have ht2_x21 : t2.readReg64 (.gpr 21#5) = addr a.out := by
    rw [t2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 21#5 _ (by decide)]; exact ht1_x21
  have ht2_x22 : t2.readReg64 (.gpr 22#5) = addr (validatorAddr m a (idx + 1)) := by
    rw [t2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 22#5 _ (by decide)]; exact ht1_x22
  have ht2_x23 : t2.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1) := by
    rw [t2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 23#5 _ (by decide)]; exact ht1_x23
  have ht2_x24 : t2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (idx + 1) := by
    rw [t2_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 24#5 (by decide) _
  have ht2_x25 : t2.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * kLen) := by
    rw [t2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 24#5 25#5 _ (by decide)]; exact ht1_x25
  have ht2_x18 : t2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [t2_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 24#5 18#5 _ (by decide)]; exact ht1_x18
  obtain ⟨s', evs2, h2w, h2len, h2run, h2pc, h2sp, h2x19, h2x20, h2x21, h2x22, h2x23, h2x24, h2x25, h2x18, h2mem,
      h2rd, h2wr, h2cl, h2stk⟩ :=
    eval_loop_tail20 e m a calleeBase hText hProg hPlaced hRoom hMk idx r kLen t2
      ht2_run ht2_pc ht2_sp ht2_x19 ht2_x20 ht2_x21 ht2_x22 ht2_x23 ht2_x24 ht2_x25 ht2_x18 (ht2_mem ▸ hA_load)
  refine ⟨s', [e.mkEvent it18 sA, e.mkEvent it19 t1] ++ evs2, ?_, by simp [h2len],
    h2run, h2pc, h2sp, h2x19, h2x20, h2x21, h2x22, h2x23, h2x24, h2x25, h2x18, h2mem.trans ht2_mem, ?_, ?_, ?_, ?_⟩
  · intro f evs_tail htail
    simp only [List.append_assoc]
    refine dwalk_flat_step hA_run hf18 (by decide) (by decide) ?_; rw [← ht1]
    refine dwalk_flat_step ht1_run hf19 (by decide) (by decide) ?_; rw [← ht2]
    exact h2w f evs_tail htail
  · rw [dataBytes_append, h2rd, List.append_nil]
    apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it18, it19] at hda
  · rw [dataBytes_append, h2wr, List.append_nil]
    apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it18, it19] at hda
  · rw [calls_append, h2cl, List.append_nil]
    apply calls_eq_nil_of_all; intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it18, it19]
  · intro ev hev; rw [List.mem_append] at hev
    rcases hev with hev1 | hev2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hev1
      rcases hev1 with rfl | rfl <;>
        simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
          hA_sp, ht1_sp, sub_sp_112_toNat _ hRoom] <;> omega
    · exact h2stk ev hev2

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
private theorem eval_loop_step (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hReach : CallReach (e.base + BitVec.ofNat 64 (callOff a.preset)) calleeBase)
    (hCName : e.calleeName calleeBase = "lantern_is_active_validator")
    (hCns : ∀ q, Within calleeBase.toNat 36 q → ¬stack e q)
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat) (hSp16 : e.state.sp.toNat % 16 = 0)
    (hStkPerm : ∀ q, stack e q → e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true)
    (hMk : e.mkEvent = mkEvent)
    (hent : entryFootprint m a)
    (hsuf : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (idx r : Nat) (hbound : idx + (r + 1) = validatorsCount m a)
    (s : Arm64.State)
    (hs_run : s.status = .Running)
    (hs_pc : s.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 10)))
    (hs_sp : s.sp = e.state.sp - 112#64)
    (hs_x19 : s.readReg64 (.gpr 19#5) = addr a.state)
    (hs_x20 : s.readReg64 (.gpr 20#5) = addr a.epoch)
    (hs_x21 : s.readReg64 (.gpr 21#5) = addr a.out)
    (hs_x22 : s.readReg64 (.gpr 22#5) = addr (validatorAddr m a idx))
    (hs_x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1))
    (hs_x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx)
    (hs_x25 : s.readReg64 (.gpr 25#5) =
      addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length))
    (hs_x18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hs_loop : LoopMem e m a calleeBase idx s.mem) :
    let act := isValidatorActive a.preset m a.state a.epoch idx
    let pref1 := collectActive a.preset m a.state a.epoch 0 (idx + 1)
    ∃ s' evs,
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 s' f evs_tail →
        DWalk e.prog e.mkEvent 0 s f (evs ++ evs_tail)) ∧
      evs.length = (if act then 21 else 20) ∧
      s'.status = .Running ∧
      s'.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 10)) ∧
      s'.sp = e.state.sp - 112#64 ∧
      s'.readReg64 (.gpr 19#5) = addr a.state ∧
      s'.readReg64 (.gpr 20#5) = addr a.epoch ∧
      s'.readReg64 (.gpr 21#5) = addr a.out ∧
      s'.readReg64 (.gpr 22#5) = addr (validatorAddr m a (idx + 1)) ∧
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 r ∧
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (idx + 1) ∧
      s'.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * pref1.length) ∧
      s'.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      LoopMem e m a calleeBase (idx + 1) s'.mem ∧
      dataBytes e false evs = (iterReads m a idx).filter (pubFilter e) ∧
      dataBytes e true evs =
        (if act then (addr8 (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length)).filter (pubFilter e)
         else []) ∧
      calls e evs = ["lantern_is_active_validator"] ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
      stackUse e evs ≤ 112 := by
  intro act pref1
  rcases hs_loop with ⟨hs_load, hs_cload, hs_perm, hs_lazy, hs_slots, hs_off, hs_elems, hs_ns⟩
  have hvc_lt : validatorsCount m a < 2 ^ 57 := validatorsCount_lt_pow57 hent
  have hfetch : ∀ (k : Nat) (hk : 10 ≤ k ∧ k ≤ 21) (hne : k ≠ 14)
      (mem : Arm64.Memory), e.prog.CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + k))) =
        Arm64.decode ((presetWords a.preset)[tailStart a.preset + k]'(by rw [presetWords_size]; omega)) := by
    intro k hk hne mem hcl
    have hk' : tailStart a.preset + k < (presetWords a.preset).size := by rw [presetWords_size]; omega
    have hf := fetch_linked_word e a.preset calleeBase hText hProg hPlaced
      (tailStart a.preset + k) hk' mem hcl
    rw [linkedArr_ne_call a.preset e.base calleeBase (tailStart a.preset + k)
      (by rw [← presetWords_size]; exact hk') (by simp [callIdx]; exact hne)] at hf
    exact hf
  -- it10: cbz x23, +0x30 (not taken)
  have hf10 : e.prog.fetchMem s.mem s.pc = some it10 := by
    rw [hs_pc]; exact (hfetch 10 (by omega) (by omega) s.mem hs_load).trans (dec_t10 a.preset)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst it10 s := ⟨_, rfl⟩
  have hr1_nz : (BitVec.ofNat 64 (r + 1) == 0#64) = false := by
    have hlt57 := validatorsCount_lt_pow57 hent
    apply Bool.eq_false_iff.mpr; intro heq
    have hn := congrArg BitVec.toNat (beq_iff_eq.mp heq)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at hn
    exact absurd hn (by omega)
  have s1_eq : s1 = s.setPC (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 11))) := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it10]
    simp only [Arm64.State.readReg, hs_x23, hr1_nz, Bool.false_eq_true, ↓reduceIte,
      Arm64.State.advancePC, hs_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 10)) (4 * (tailStart a.preset + 11)) (by omega)]; rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hs_run
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 11)) := by rw [s1_eq]; rfl
  have hs1_mem : s1.mem = s.mem := by rw [s1_eq]; rfl
  have hs1_sp : s1.sp = e.state.sp - 112#64 := by rw [s1_eq]; exact hs_sp
  have hs1_x19 : s1.readReg64 (.gpr 19#5) = addr a.state := by rw [s1_eq, readReg64_setPC]; exact hs_x19
  have hs1_x20 : s1.readReg64 (.gpr 20#5) = addr a.epoch := by rw [s1_eq, readReg64_setPC]; exact hs_x20
  have hs1_x21 : s1.readReg64 (.gpr 21#5) = addr a.out := by rw [s1_eq, readReg64_setPC]; exact hs_x21
  have hs1_x22 : s1.readReg64 (.gpr 22#5) = addr (validatorAddr m a idx) := by rw [s1_eq, readReg64_setPC]; exact hs_x22
  have hs1_x23 : s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1) := by rw [s1_eq, readReg64_setPC]; exact hs_x23
  have hs1_x24 : s1.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx := by rw [s1_eq, readReg64_setPC]; exact hs_x24
  have hs1_x25 : s1.readReg64 (.gpr 25#5) =
      addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length) := by
    rw [s1_eq, readReg64_setPC]; exact hs_x25
  have hs1_x18 : s1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s1_eq, readReg64_setPC]; exact hs_x18
  -- it11: orr x0, xzr, x22
  have hf11 : e.prog.fetchMem s1.mem s1.pc = some it11 := by
    rw [hs1_mem, hs1_pc]; exact (hfetch 11 (by omega) (by omega) s.mem hs_load).trans (dec_t11 a.preset)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst it11 s1 := ⟨_, rfl⟩
  have s2_eq : s2 = (s1.writeReg64 (.gpr 0#5) (addr (validatorAddr m a idx))).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 12))) := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it11, execLogicalShift]
    simp only [Arm64.State.readReg, show s1.readReg64 .xzr = 0#64 from rfl, hs1_x22,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, evalLogical_W64_ORR, BitVec.zero_or,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs1_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 11)) (4 * (tailStart a.preset + 12)) (by omega)]; rfl
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 12)) := by rw [s2_eq]; rfl
  have hs2_mem : s2.mem = s.mem := by rw [s2_eq]; exact hs1_mem
  have hs2_sp : s2.sp = e.state.sp - 112#64 := by rw [s2_eq]; exact hs1_sp
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr (validatorAddr m a idx) := by
    rw [s2_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 0#5 (by decide) _
  have hs2_x19 : s2.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 0#5 19#5 _ (by decide)]; exact hs1_x19
  have hs2_x20 : s2.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 0#5 20#5 _ (by decide)]; exact hs1_x20
  have hs2_x21 : s2.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 0#5 21#5 _ (by decide)]; exact hs1_x21
  have hs2_x22 : s2.readReg64 (.gpr 22#5) = addr (validatorAddr m a idx) := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 0#5 22#5 _ (by decide)]; exact hs1_x22
  have hs2_x23 : s2.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1) := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 0#5 23#5 _ (by decide)]; exact hs1_x23
  have hs2_x24 : s2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 0#5 24#5 _ (by decide)]; exact hs1_x24
  have hs2_x25 : s2.readReg64 (.gpr 25#5) =
      addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length) := by
    rw [s2_eq, readReg64_setPC, writeReg64_readReg64_diff _ 0#5 25#5 _ (by decide)]; exact hs1_x25
  have hs2_x18 : s2.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s2_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 0#5 18#5 _ (by decide)]; exact hs1_x18
  -- it12: orr x1, xzr, x20
  have hf12 : e.prog.fetchMem s2.mem s2.pc = some it12 := by
    rw [hs2_mem, hs2_pc]; exact (hfetch 12 (by omega) (by omega) s.mem hs_load).trans (dec_t12 a.preset)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst it12 s2 := ⟨_, rfl⟩
  have s3_eq : s3 = (s2.writeReg64 (.gpr 1#5) (addr a.epoch)).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 13))) := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it12, execLogicalShift]
    simp only [Arm64.State.readReg, show s2.readReg64 .xzr = 0#64 from rfl, hs2_x20,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, evalLogical_W64_ORR, BitVec.zero_or,
      Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hs2_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 12)) (4 * (tailStart a.preset + 13)) (by omega)]; rfl
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 13)) := by rw [s3_eq]; rfl
  have hs3_mem : s3.mem = s.mem := by rw [s3_eq]; exact hs2_mem
  have hs3_sp : s3.sp = e.state.sp - 112#64 := by rw [s3_eq]; exact hs2_sp
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr (validatorAddr m a idx) := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 1#5 0#5 _ (by decide)]; exact hs2_x0
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.epoch := by
    rw [s3_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 1#5 (by decide) _
  have hs3_x19 : s3.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 1#5 19#5 _ (by decide)]; exact hs2_x19
  have hs3_x20 : s3.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 1#5 20#5 _ (by decide)]; exact hs2_x20
  have hs3_x21 : s3.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 1#5 21#5 _ (by decide)]; exact hs2_x21
  have hs3_x22 : s3.readReg64 (.gpr 22#5) = addr (validatorAddr m a idx) := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 1#5 22#5 _ (by decide)]; exact hs2_x22
  have hs3_x23 : s3.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1) := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 1#5 23#5 _ (by decide)]; exact hs2_x23
  have hs3_x24 : s3.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 1#5 24#5 _ (by decide)]; exact hs2_x24
  have hs3_x25 : s3.readReg64 (.gpr 25#5) =
      addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length) := by
    rw [s3_eq, readReg64_setPC, writeReg64_readReg64_diff _ 1#5 25#5 _ (by decide)]; exact hs2_x25
  have hs3_x18 : s3.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s3_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 1#5 18#5 _ (by decide)]; exact hs2_x18
  -- it13: add x2, sp, #0x60
  have hf13 : e.prog.fetchMem s3.mem s3.pc = some it13 := by
    rw [hs3_mem, hs3_pc]; exact (hfetch 13 (by omega) (by omega) s.mem hs_load).trans (dec_t13 a.preset)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst it13 s3 := ⟨_, rfl⟩
  have s4_eq : s4 = (s3.writeReg64 (.gpr 2#5) (e.state.sp - 112#64 + 96#64)).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 14))) := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it13, execAddSubImm]
    simp only [Arm64.State.readReg, show s3.readReg64 .sp = e.state.sp - 112#64 from hs3_sp,
      Bool.false_eq_true, ↓reduceIte,
      show (0x60#12 : BitVec 12).zeroExtend 64 = 96#64 from rfl,
      evalAddSub_W64_ADD, addWithCarry64_false_res, Arm64.State.writeReg,
      Arm64.State.advancePC, pc_writeReg64, hs3_pc]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 13)) (4 * (tailStart a.preset + 14)) (by omega)]; rfl
  have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 14)) := by rw [s4_eq]; rfl
  have hs4_mem : s4.mem = s.mem := by rw [s4_eq]; exact hs3_mem
  have hs4_sp : s4.sp = e.state.sp - 112#64 := by rw [s4_eq]; exact hs3_sp
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr (validatorAddr m a idx) := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 2#5 0#5 _ (by decide)]; exact hs3_x0
  have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.epoch := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 2#5 1#5 _ (by decide)]; exact hs3_x1
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = e.state.sp - 112#64 + 96#64 := by
    rw [s4_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 2#5 (by decide) _
  have hs4_x19 : s4.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 2#5 19#5 _ (by decide)]; exact hs3_x19
  have hs4_x20 : s4.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 2#5 20#5 _ (by decide)]; exact hs3_x20
  have hs4_x21 : s4.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 2#5 21#5 _ (by decide)]; exact hs3_x21
  have hs4_x22 : s4.readReg64 (.gpr 22#5) = addr (validatorAddr m a idx) := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 2#5 22#5 _ (by decide)]; exact hs3_x22
  have hs4_x23 : s4.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1) := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 2#5 23#5 _ (by decide)]; exact hs3_x23
  have hs4_x24 : s4.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 2#5 24#5 _ (by decide)]; exact hs3_x24
  have hs4_x25 : s4.readReg64 (.gpr 25#5) =
      addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length) := by
    rw [s4_eq, readReg64_setPC, writeReg64_readReg64_diff _ 2#5 25#5 _ (by decide)]; exact hs3_x25
  have hs4_x18 : s4.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s4_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 2#5 18#5 _ (by decide)]; exact hs3_x18
  -- it14: bl lantern_is_active_validator
  let blOff : BitVec 64 := calleeBase - (e.base + BitVec.ofNat 64 (callOff a.preset))
  let blInst : Arm64.Instr := .bl blOff
  have hpc4_eq : s4.pc = e.base + BitVec.ofNat 64 (callOff a.preset) := by
    rw [hs4_pc]; rfl
  have hf14 : e.prog.fetchMem s4.mem s4.pc = some blInst := by
    rw [hs4_mem, hpc4_eq]
    have hfl := fetch_linked_word e a.preset calleeBase hText hProg hPlaced
      (callIdx a.preset) (by rw [presetWords_size]; simp [callIdx]) s.mem hs_load
    rw [show 4 * callIdx a.preset = callOff a.preset from rfl, linkedArr_at_call] at hfl
    have hdec := decode_blWord (callImm (e.base + BitVec.ofNat 64 (callOff a.preset)) calleeBase)
    rw [hReach] at hdec
    exact hfl.trans hdec
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst blInst s4 := ⟨_, rfl⟩
  have s5_eq : s5 = (s4.writeReg64 (.gpr 30#5) (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 15)))).setPC
      calleeBase := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, blInst]
    have hretPC : s4.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 15)) := by
      rw [hs4_pc, pc_step_eq e.base (4 * (tailStart a.preset + 14)) (4 * (tailStart a.preset + 15)) (by omega)]
    have htgtPC : s4.pc + blOff = calleeBase := by
      rw [hpc4_eq]; dsimp only [blOff]
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have hlr_eq : Reg.lr = Reg.gpr 30#5 := rfl
    rw [hlr_eq, hretPC, htgtPC]
  -- Call callee_dwalk_exec
  let sp96 : BitVec 64 := e.state.sp - 112#64 + 96#64
  have hsp96_toNat : sp96.toNat = e.state.sp.toNat - 16 := by
    have hs := e.state.sp.isLt
    dsimp only [sp96]
    rw [BitVec.toNat_add, spBase_toNat hRoom, show (96#64 : BitVec 64).toNat = 96 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hsp96_addr : addr sp96.toNat = sp96 := by
    apply BitVec.eq_of_toNat_eq; simp [addr]
  have hsp96_mod8 : sp96.toNat % 8 = 0 := by rw [hsp96_toNat]; omega
  have hsp96_fit : Fits sp96.toNat 8 := by unfold Fits; omega
  let mC : Lantern.Reference.Memory := fun q => s.mem.read8 q
  let xC : Lantern.Reference.IsActiveValidator.Args :=
    ⟨validatorAddr m a idx, a.epoch, sp96.toNat⟩
  let eC : Contract.Env :=
    { base := calleeBase
      textBytes := 36
      entryOffset := 0
      stackBytes := 0
      prog := Arm64.Program.ofWords calleeBase Lantern.Models.ARM64.lantern_is_active_validator.words0.toList
      mkEvent := mkEvent
      state := s5
      calleeName := e.calleeName }
  have hval_mod8 : validatorAddr m a idx % 8 = 0 := by
    simpa [validatorAddr] using validatorAddr_mod8 hent idx
  have hval_fit : Fits (validatorAddr m a idx) 128 := by
    simpa [validatorAddr] using validatorAddr_fits hent (by omega : idx < validatorsCount m a)
  have hEntC : Lantern.Reference.IsActiveValidator.spec.entry mC xC := by
    refine ⟨hval_mod8, hval_fit, hent.2.2.2.2.2.1, hent.2.2.2.2.2.2.1,
      hsp96_mod8, hsp96_fit, ?_, ?_⟩
    · apply apart_of_disjoint hsp96_fit hval_fit (by omega) (by omega)
      intro q h1 h2
      have hq1 : e.state.sp.toNat - 112 ≤ q.toNat ∧ q.toNat < e.state.sp.toNat := by
        unfold Within at h1; omega
      have h2' : Within (validatorAddr m a idx) 128 q := h2
      have hq2 : Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a) q :=
        within_validator_of_lt (i := idx) (by omega) h2'
      exact (hAdm.stackApart q (by simpa [stack, hSb] using hq1)).2.1 (Or.inr (Or.inl hq2))
    · apply apart_of_disjoint hsp96_fit hent.2.2.2.2.2.2.1 (by omega) (by omega)
      intro q h1 h2
      have hq1 : e.state.sp.toNat - 112 ≤ q.toNat ∧ q.toNat < e.state.sp.toNat := by
        unfold Within at h1; omega
      exact (hAdm.stackApart q (by simpa [stack, hSb] using hq1)).2.1 (Or.inr (Or.inr (Or.inl h2)))
  have hAdmC : Lantern.Proofs.ARM64.Contract.Admissible (Lantern.Reference.IsActiveValidator.argsList xC)
      (Lantern.Reference.IsActiveValidator.spec.stackBound .arm64 mC xC)
      (Lantern.Reference.IsActiveValidator.spec.readable mC xC)
      (Lantern.Reference.IsActiveValidator.spec.writable mC xC) eC mC := by
    have hs5_mem : s5.mem = s.mem := by rw [s5_eq]; exact hs4_mem
    refine
      { loaded := by simpa [eC, hs5_mem] using hs_cload
        placed := by
          have hpl := (codeLoaded_placed_iff hs_cload).2
          have hlenC : Lantern.Models.ARM64.lantern_is_active_validator.words0.toList.length = 9 := by decide
          rw [hlenC] at hpl
          dsimp only [eC]; omega
        running := by dsimp only [eC]; rw [s5_eq]; exact hs4_run
        pc := by dsimp only [eC]; rw [s5_eq]; exact (BitVec.add_zero calleeBase).symm
        memory := fun p => by dsimp only [eC, mC]; rw [hs5_mem]
        argCount := by simp [Lantern.Reference.IsActiveValidator.argsList]
        argRegs := fun i hi => by
          simp only [Lantern.Reference.IsActiveValidator.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · dsimp only [eC, argReg, Lantern.Reference.IsActiveValidator.argsList, xC]
            rw [s5_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide)]
            exact hs4_x0
          · dsimp only [eC, argReg, Lantern.Reference.IsActiveValidator.argsList, xC]
            rw [s5_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide)]
            exact hs4_x1
          · dsimp only [eC, argReg, Lantern.Reference.IsActiveValidator.argsList, xC]
            rw [s5_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 2#5 _ (by decide), hs4_x2]
            dsimp only [sp96] at hsp96_addr; rw [← hsp96_addr]; rfl
        argFit := fun v hv => by
          simp only [Lantern.Reference.IsActiveValidator.argsList, List.mem_cons, List.not_mem_nil, or_false] at hv
          dsimp only [xC] at hv
          rcases hv with rfl | rfl | rfl
          · unfold Fits at hval_fit; omega
          · have := hent.2.2.2.2.2.2.1; unfold Fits at this; omega
          · unfold Fits at hsp96_fit; omega
        spAligned := by
          dsimp only [eC]
          rw [show s5.sp = e.state.sp - 112#64 by rw [s5_eq]; exact hs4_sp]
          exact spBase_mod16 hSp16 hRoom
        stackBytes := rfl
        stackRoom := Nat.zero_le _
        stackApart := fun _ h => by dsimp only [stack, eC] at h; omega
        dataApart := fun q hq him => by
          change Within xC.out 8 q at hq
          have hqw : Within sp96.toNat 8 q := hq
          have hqs : stack e q := by
            have h1 : e.state.sp.toNat - 112 ≤ q.toNat ∧ q.toNat < e.state.sp.toNat := by
              unfold Within at hqw; omega
            simpa [stack, hSb] using h1
          exact hCns q (by simpa [image, eC] using him) hqs
        stackPerm := fun _ h => by dsimp only [stack, eC] at h; omega
        readPerm := fun q hq => by
          dsimp only [eC]; rw [hs5_mem]
          apply canRead_of_perm_mono hs_perm hs_lazy
          change Within xC.validator 128 q ∨ Within xC.epoch 8 q at hq
          rcases hq with hq | hq
          · exact hAdm.readPerm q (Or.inr (Or.inl (within_validator_of_lt (i := idx) (by omega) hq)))
          · exact hAdm.readPerm q (Or.inr (Or.inr (Or.inl hq)))
        writePerm := fun q hq => by
          dsimp only [eC]; rw [hs5_mem]
          change Within xC.out 8 q at hq
          have hqw : Within sp96.toNat 8 q := hq
          have hqs : stack e q := by
            have h1 : e.state.sp.toNat - 112 ≤ q.toNat ∧ q.toNat < e.state.sp.toNat := by
              unfold Within at hqw; omega
            simpa [stack, hSb] using h1
          have hsp := hStkPerm q hqs
          exact ⟨canRead_of_perm_mono hs_perm hs_lazy q 1 hsp.1,
            canWrite_of_perm_mono hs_perm q 1 hsp.2⟩ }
  obtain ⟨fc, evsC, hwC, hLenC, hfc_run, _, _, hfc_mem, hfc_regs, hfc_tgt, hfc_low, hfc_rd, hfc_wr⟩ :=
    callee_dwalk_exec eC mC xC rfl rfl rfl rfl hEntC hAdmC
  have hCAdmissible : Lantern.ARM64.lantern_is_active_validator.machine.admissible eC mC xC :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, hAdmC⟩
  obtain ⟨hCalleeSpec, hCalleeReturned⟩ :=
    (Lantern.ARM64.lantern_is_active_validator.equal eC mC xC hEntC hCAdmissible).2
      fc (project eC fc evsC) ⟨evsC, hwC, rfl⟩
  have hmC_agree : Lantern.Reference.IsActiveValidator.activeBool mC xC = act := by
    dsimp only [act, isValidatorActive]
    rw [Lantern.Reference.IsActiveValidator.activeBool_eq, Lantern.Reference.IsActiveValidator.activeBool_eq]
    have hApOutVal : Apart a.out (listSize m a.out) (a.state + validatorsPartOffset m a)
        (validatorMemBytes * validatorsCount m a) := hent.2.2.2.2.2.2.2.2.2.2.2.1
    have hApOutEp : Apart a.out (listSize m a.out) a.epoch 8 := hent.2.2.2.2.2.2.2.2.2.2.2.2
    have hE_eq : u64At mC a.epoch = u64At m a.epoch := by
      apply u64At_eq_of_agree
      intro j hj
      have hfitE : Fits a.epoch 8 := hent.2.2.2.2.2.2.1
      have hwE : Within a.epoch 8 (addr (a.epoch + j)) := by
        rw [← addr_add_nat a.epoch j (by unfold Fits at hfitE; omega)]
        exact within_of_add hfitE hj
      exact hs_ns _
        (fun hst => (hAdm.stackApart _ hst).2.1 (Or.inr (Or.inr (Or.inl hwE))))
        (fun h8 => by
          have ho := out_slot_within_total m a hsuf (off := 8) (by omega) _ h8
          unfold Apart at hApOutEp; unfold Within at ho hwE; omega)
        (fun h24 => by
          have hle := collectActive_length_le a.preset m a.state a.epoch 0 idx
          have ho : Within a.out (listSize m a.out) (addr (a.epoch + j)) := by
            unfold Within at h24 ⊢; exact ⟨by omega, by omega⟩
          unfold Apart at hApOutEp; unfold Within at ho hwE; omega)
    have h104_eq : u64At mC (validatorAddr m a idx + 104) = u64At m (validatorAddr m a idx + 104) := by
      apply u64At_eq_of_agree
      intro j hj
      have h104_fit : Fits (validatorAddr m a idx + 104) 8 := by unfold Fits at hval_fit ⊢; omega
      have h104_within : Within (validatorAddr m a idx) 128
          (addr (validatorAddr m a idx + 104 + j)) := by
        have h1 := within_of_add h104_fit hj
        rw [addr_add_nat (validatorAddr m a idx + 104) j (by unfold Fits at h104_fit; omega)] at h1
        unfold Within at h1 ⊢; omega
      have hwV : Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
          (addr (validatorAddr m a idx + 104 + j)) :=
        within_validator_of_lt (by omega) h104_within
      exact hs_ns _
        (fun hst => (hAdm.stackApart _ hst).2.1 (Or.inr (Or.inl hwV)))
        (fun h8 => by
          have ho := out_slot_within_total m a hsuf (off := 8) (by omega) _ h8
          unfold Apart at hApOutVal; unfold Within at ho hwV; omega)
        (fun h24 => by
          have hle := collectActive_length_le a.preset m a.state a.epoch 0 idx
          have ho : Within a.out (listSize m a.out) (addr (validatorAddr m a idx + 104 + j)) := by
            unfold Within at h24 ⊢; exact ⟨by omega, by omega⟩
          unfold Apart at hApOutVal; unfold Within at ho hwV; omega)
    have h112_eq : u64At mC (validatorAddr m a idx + 112) = u64At m (validatorAddr m a idx + 112) := by
      apply u64At_eq_of_agree
      intro j hj
      have h112_fit : Fits (validatorAddr m a idx + 112) 8 := by unfold Fits at hval_fit ⊢; omega
      have h112_within : Within (validatorAddr m a idx) 128
          (addr (validatorAddr m a idx + 112 + j)) := by
        have h1 := within_of_add h112_fit hj
        rw [addr_add_nat (validatorAddr m a idx + 112) j (by unfold Fits at h112_fit; omega)] at h1
        unfold Within at h1 ⊢; omega
      have hwV : Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
          (addr (validatorAddr m a idx + 112 + j)) :=
        within_validator_of_lt (by omega) h112_within
      exact hs_ns _
        (fun hst => (hAdm.stackApart _ hst).2.1 (Or.inr (Or.inl hwV)))
        (fun h8 => by
          have ho := out_slot_within_total m a hsuf (off := 8) (by omega) _ h8
          unfold Apart at hApOutVal; unfold Within at ho hwV; omega)
        (fun h24 => by
          have hle := collectActive_length_le a.preset m a.state a.epoch 0 idx
          have ho : Within a.out (listSize m a.out) (addr (validatorAddr m a idx + 112 + j)) := by
            unfold Within at h24 ⊢; exact ⟨by omega, by omega⟩
          unfold Apart at hApOutVal; unfold Within at ho hwV; omega)
    dsimp only [xC]
    rw [show validatorAddrAt a.preset m a.state idx = validatorAddr m a idx from rfl]
    rw [hE_eq, h104_eq, h112_eq]
  let actBv : BitVec 64 := if act then 1#64 else 0#64
  have hfc_pc' : fc.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 15)) := by
    rw [hCalleeReturned.1]; dsimp only [ret, eC]; rw [s5_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hfc_sp' : fc.sp = e.state.sp - 112#64 := by
    rw [hCalleeReturned.2.1]; dsimp only [eC]; rw [s5_eq]; exact hs4_sp
  have hfc_mem' : fc.mem = s.mem.write64 (e.state.sp - 112#64 + 96#64) actBv := by
    rw [hfc_mem]; dsimp only [eC, xC]
    rw [s5_eq]; dsimp only [Arm64.State.setPC, Arm64.State.writeReg64]
    rw [hs4_mem, hsp96_addr]; dsimp only [actBv]; rw [hmC_agree]
  have hfc_reg_save : ∀ (q : BitVec 5), q ≠ 0#5 → q ≠ 3#5 → q ≠ 4#5 → q ≠ 5#5 → q ≠ 6#5 → q ≠ 30#5 →
      fc.readReg64 (.gpr q) = s4.readReg64 (.gpr q) := by
    intro q h0 h3 h4 h5 h6 h30
    rw [hfc_regs q h0 h3 h4 h5 h6]; dsimp only [eC]
    rw [s5_eq, readReg64_setPC, writeReg64_readReg64_diff _ 30#5 q _ h30]
  have hfc_x19 : fc.readReg64 (.gpr 19#5) = addr a.state :=
    (hfc_reg_save 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x19
  have hfc_x20 : fc.readReg64 (.gpr 20#5) = addr a.epoch :=
    (hfc_reg_save 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x20
  have hfc_x21 : fc.readReg64 (.gpr 21#5) = addr a.out :=
    (hfc_reg_save 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x21
  have hfc_x22 : fc.readReg64 (.gpr 22#5) = addr (validatorAddr m a idx) :=
    (hfc_reg_save 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x22
  have hfc_x23 : fc.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1) :=
    (hfc_reg_save 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x23
  have hfc_x24 : fc.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx :=
    (hfc_reg_save 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x24
  have hfc_x25 : fc.readReg64 (.gpr 25#5) =
      addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length) :=
    (hfc_reg_save 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x25
  have hfc_x18 : fc.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hfc_reg_save 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_x18
  have hCanW96 : s.mem.canWrite (e.state.sp - 112#64 + 96#64) 8 = true :=
    canWrite8_stack_slot hSb hRoom hs_perm hStkPerm (off := 96) (by omega)
  have hCanR96 : fc.mem.canRead (e.state.sp - 112#64 + 96#64) 8 = true := by
    rw [hfc_mem']
    exact canRead8_stack_slot hSb hRoom (fun q => by rw [perm_write64, hs_perm])
      (fun q hq => isLazyFree_write64_false _ _ _ _ (hs_lazy q hq)) hStkPerm (off := 96) (by omega)
  have hfc_load : e.prog.CodeLoaded fc.mem := by
    rw [hfc_mem']; exact codeLoaded_write64_of_canWrite hs_load hCanW96 _
  have hfc_cload : (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded fc.mem := by
    rw [hfc_mem']; exact codeLoaded_write64_of_canWrite hs_cload hCanW96 _
  have hfc_perm : ∀ q, fc.mem.perm q = e.state.mem.perm q := fun q => by
    rw [hfc_mem', perm_write64, hs_perm]
  have hfc_lazy : ∀ q, e.state.mem.isLazyFree q = false → fc.mem.isLazyFree q = false := fun q hq => by
    rw [hfc_mem']; exact isLazyFree_write64_false _ _ _ _ (hs_lazy q hq)
  have hfc_slots : SavedSlots e fc.mem := by
    rw [hfc_mem']
    exact savedSlots_write64_slot96 hRoom e rfl s.mem actBv hs_slots
  have hfc_off : u64At (fun p => fc.mem.read8 p) (a.out + 8) = 24 := by
    have hfit8 : Fits (a.out + 8) 8 := out_slot_fits m a hent hsuf (by omega)
    rw [hfc_mem']
    have hagree : ∀ j < 8, (s.mem.write64 (e.state.sp - 112#64 + 96#64) actBv).read8 (addr (a.out + 8 + j)) =
        s.mem.read8 (addr (a.out + 8 + j)) := by
      intro j hj
      apply read8_write64_ne_of_forall
      intro k hk heq
      have hst : stack e (e.state.sp - 112#64 + 96#64 + BitVec.ofNat 64 k) := by
        simpa [stack, hSb] using stack_slot_within hRoom (off := 96) (by omega) hk
      rw [← heq] at hst
      have hw : Within a.out (listSize m a.out) (addr (a.out + 8 + j)) := by
        have h1 := within_of_add hfit8 hj
        rw [addr_add_nat (a.out + 8) j (by unfold Fits at hfit8; omega)] at h1
        exact out_slot_within_total m a hsuf (off := 8) (by omega) _ h1
      exact (hAdm.stackApart _ hst).2.2 hw
    exact (u64At_eq_of_agree _ _ _ hagree).trans hs_off
  have hfc_elems : ∀ k (hk : k < (collectActive a.preset m a.state a.epoch 0 idx).length),
      u64At (fun p => fc.mem.read8 p) (a.out + 24 + 8 * k) =
        (collectActive a.preset m a.state a.epoch 0 idx)[k] := by
    intro k hk
    have hk_vc : k < validatorsCount m a := by
      have := collectActive_length_le a.preset m a.state a.epoch 0 idx; omega
    have hfitK : Fits (a.out + 24 + 8 * k) 8 := by
      have := out_slot_fits m a hent hsuf (off := 24 + 8 * k) (by omega)
      simpa [Nat.add_assoc] using this
    rw [hfc_mem']
    have hagree : ∀ j < 8, (s.mem.write64 (e.state.sp - 112#64 + 96#64) actBv).read8
        (addr (a.out + 24 + 8 * k + j)) = s.mem.read8 (addr (a.out + 24 + 8 * k + j)) := by
      intro j hj
      apply read8_write64_ne_of_forall
      intro l hl heq
      have hst : stack e (e.state.sp - 112#64 + 96#64 + BitVec.ofNat 64 l) := by
        simpa [stack, hSb] using stack_slot_within hRoom (off := 96) (by omega) hl
      rw [← heq] at hst
      have hw : Within a.out (listSize m a.out) (addr (a.out + 24 + 8 * k + j)) := by
        have h1 := within_of_add hfitK hj
        rw [addr_add_nat (a.out + 24 + 8 * k) j (by unfold Fits at hfitK; omega)] at h1
        have h1' : Within (a.out + (24 + 8 * k)) 8 (addr (a.out + 24 + 8 * k + j)) := by
          unfold Within at h1 ⊢; omega
        exact out_slot_within_total m a hsuf (off := 24 + 8 * k) (by omega) _ h1'
      exact (hAdm.stackApart _ hst).2.2 hw
    exact (u64At_eq_of_agree _ _ _ hagree).trans (hs_elems k hk)
  have hfc_ns : ∀ q, ¬stack e q → ¬Within (a.out + 8) 8 q →
      ¬Within (a.out + 24) (8 * (collectActive a.preset m a.state a.epoch 0 idx).length) q →
      fc.mem.read8 q = m q := by
    intro q hns hno8 hno24
    rw [hfc_mem', show (e.state.sp - 112#64 + 96#64 : BitVec 64) = e.state.sp - 112#64 + BitVec.ofNat 64 96 from rfl,
      write64_stack_read8_nonstack s.mem hSb hRoom (off := 96) (by omega) actBv hns]
    exact hs_ns q hns hno8 hno24
  -- it15: ldr x9, [sp, #0x60]
  have hf15 : e.prog.fetchMem fc.mem fc.pc = some it15 := by
    rw [hfc_pc']; exact (hfetch 15 (by omega) (by omega) fc.mem hfc_load).trans (dec_t15 a.preset)
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst it15 fc := ⟨_, rfl⟩
  have hfc_aligned : fc.spAligned = true := by
    apply spAligned_of_mod16; rw [hfc_sp']; exact spBase_mod16 hSp16 hRoom
  have hEa15 : evalAddrMode fc (.Offset .sp 0x60#64) = (e.state.sp - 112#64 + 96#64, none) := by
    simp [evalAddrMode, Arm64.State.readReg64, hfc_sp']
  have s6_eq : s6 = (fc.writeReg64 (.gpr 9#5) actBv).setPC
      (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 16))) := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it15, execLdr]
    have hrd : fc.mem.read64 (e.state.sp - 112#64 + 96#64) = actBv := by
      have hResult := hCalleeSpec.result.2.2
      change u64At (fun q => fc.mem.read8 q) sp96.toNat =
        (if Lantern.Reference.IsActiveValidator.activeBool mC xC then 1 else 0) at hResult
      have hRead := read64_toNat_eq_u64At fc.mem (fun q => fc.mem.read8 q) (fun _ => rfl) sp96.toNat
      rw [hsp96_addr, hResult, hmC_agree] at hRead
      apply BitVec.eq_of_toNat_eq
      change (fc.mem.read64 sp96).toNat = _
      rw [hRead]
      by_cases h : act = true <;> simp [actBv, h]
    simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hfc_aligned, hEa15,
      show MemWidth.X64.bytes = 8 from rfl, hCanR96, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.readSized, hrd, Arm64.State.writeReg, Arm64.State.advancePC, pc_writeReg64, hfc_pc']
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 15)) (4 * (tailStart a.preset + 16)) (by omega)]; rfl
  have hs6_run : s6.status = .Running := by rw [s6_eq]; exact hfc_run
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 16)) := by rw [s6_eq]; rfl
  have hs6_mem : s6.mem = fc.mem := by rw [s6_eq]; rfl
  have hs6_sp : s6.sp = e.state.sp - 112#64 := by rw [s6_eq]; exact hfc_sp'
  have hs6_x9 : s6.readReg64 (.gpr 9#5) = actBv := by
    rw [s6_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 9#5 (by decide) _
  have hs6_x19 : s6.readReg64 (.gpr 19#5) = addr a.state := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 19#5 _ (by decide)]; exact hfc_x19
  have hs6_x20 : s6.readReg64 (.gpr 20#5) = addr a.epoch := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 20#5 _ (by decide)]; exact hfc_x20
  have hs6_x21 : s6.readReg64 (.gpr 21#5) = addr a.out := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 21#5 _ (by decide)]; exact hfc_x21
  have hs6_x22 : s6.readReg64 (.gpr 22#5) = addr (validatorAddr m a idx) := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 22#5 _ (by decide)]; exact hfc_x22
  have hs6_x23 : s6.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1) := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 23#5 _ (by decide)]; exact hfc_x23
  have hs6_x24 : s6.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 24#5 _ (by decide)]; exact hfc_x24
  have hs6_x25 : s6.readReg64 (.gpr 25#5) =
      addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length) := by
    rw [s6_eq, readReg64_setPC, writeReg64_readReg64_diff _ 9#5 25#5 _ (by decide)]; exact hfc_x25
  have hs6_x18 : s6.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    rw [s6_eq, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 9#5 18#5 _ (by decide)]; exact hfc_x18
  -- Shared callee trace facts
  have hPre_reads : dataBytes e false
      [e.mkEvent it10 s, e.mkEvent it11 s1, e.mkEvent it12 s2, e.mkEvent it13 s3, e.mkEvent blInst s4] = [] := by
    apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it10, it11, it12, it13, blInst] at hda
  have hPre_writes : dataBytes e true
      [e.mkEvent it10 s, e.mkEvent it11 s1, e.mkEvent it12 s2, e.mkEvent it13 s3, e.mkEvent blInst s4] = [] := by
    apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl <;>
      simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it10, it11, it12, it13, blInst] at hda
  have hPre_calls : calls e
      [e.mkEvent it10 s, e.mkEvent it11 s1, e.mkEvent it12 s2, e.mkEvent it13 s3, e.mkEvent blInst s4] =
      ["lantern_is_active_validator"] := by
    have hblt : s4.pc + blOff = calleeBase := by
      rw [hpc4_eq]; dsimp only [blOff]; rw [BitVec.add_comm, BitVec.sub_add_cancel]
    simp only [calls, List.filterMap_cons, List.filterMap_nil,
      hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it10, it11, it12, it13, blInst,
      Option.map_none, Option.map_some, hblt, hCName]
  have hC_reads : dataBytes e false evsC = (iterReads m a idx).filter (pubFilter e) := by
    rw [dataBytes_eq_filter, hfc_rd]
    apply congrArg (List.filter (pubFilter e))
    simp only [xC, validatorAddr, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      DataAccess.addresses, iterReads, addr8, List.append_assoc]
  have hC_writes : dataBytes e true evsC = [] := by
    rw [dataBytes_eq_filter, hfc_wr]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
      List.filter_eq_nil_iff]
    intro q hq
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    have hw := stack_slot_within hRoom (off := 96) (by omega) hj
    have hst : stack e (addr sp96.toNat + BitVec.ofNat 64 j) := by
      rw [hsp96_addr]; dsimp only [sp96]
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl]
      unfold stack; rw [hSb]; exact hw
    dsimp only [xC, pubFilter]
    intro hns; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hns
    exact hns.1 hst
  have hC_calls : calls e evsC = [] := by
    apply calls_eq_nil_of_all
    intro ev hev; exact hfc_tgt ev hev
  have h15_reads : dataBytes e false [e.mkEvent it15 fc] = [] := by
    rw [dataBytes_eq_filter]
    simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it15,
      hEa15, MemWidth.bytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte, DataAccess.addresses,
      List.filter_eq_nil_iff]
    intro q hq
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    have hw := stack_slot_within hRoom (off := 96) (by omega) hj
    have hst : stack e (e.state.sp - 112#64 + 96#64 + BitVec.ofNat 64 j) := by
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl]
      unfold stack; rw [hSb]; exact hw
    simp [pubFilter, hst]
  have h15_writes : dataBytes e true [e.mkEvent it15 fc] = [] := by
    apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; subst hev
    simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it15,
      List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with rfl; exact absurd hw (by intro h; cases h)
  have h15_calls : calls e [e.mkEvent it15 fc] = [] := by
    apply calls_eq_nil_of_all; intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; subst hev
    simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it15]
  by_cases hact : act = true
  · have hact' : isValidatorActive a.preset m a.state a.epoch idx = true := hact
    have hactBv : actBv = 1#64 := by dsimp only [actBv]; simp only [hact, ↓reduceIte]
    have hact_sn : (if isValidatorActive a.preset m a.state a.epoch idx = true then [idx] else []) = [idx] := by
      simp only [hact', ↓reduceIte]
    have hpref1 : pref1 = collectActive a.preset m a.state a.epoch 0 idx ++ [idx] := by
      dsimp only [pref1]; rw [collectActive_succ, hact_sn]
    have hpref1_len : pref1.length = (collectActive a.preset m a.state a.epoch 0 idx).length + 1 := by
      rw [hpref1, List.length_append, List.length_singleton]
    have hf16 : e.prog.fetchMem s6.mem s6.pc = some it16 := by
      rw [hs6_mem, hs6_pc]; exact (hfetch 16 (by omega) (by omega) fc.mem hfc_load).trans (dec_t16 a.preset)
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst it16 s6 := ⟨_, rfl⟩
    have s7_eq : s7 = s6.setPC (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 17))) := by
      rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it16]
      simp only [Arm64.State.readReg, hs6_x9, hactBv, show ((1#64 : BitVec 64) == 0#64) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC, hs6_pc]
      rw [pc_step_eq e.base (4 * (tailStart a.preset + 16)) (4 * (tailStart a.preset + 17)) (by omega)]; rfl
    have hs7_run : s7.status = .Running := by rw [s7_eq]; exact hs6_run
    have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 17)) := by rw [s7_eq]; rfl
    have hs7_mem : s7.mem = fc.mem := by rw [s7_eq]; exact hs6_mem
    have hs7_sp : s7.sp = e.state.sp - 112#64 := by rw [s7_eq]; exact hs6_sp
    have hs7_x19 : s7.readReg64 (.gpr 19#5) = addr a.state := by rw [s7_eq, readReg64_setPC]; exact hs6_x19
    have hs7_x20 : s7.readReg64 (.gpr 20#5) = addr a.epoch := by rw [s7_eq, readReg64_setPC]; exact hs6_x20
    have hs7_x21 : s7.readReg64 (.gpr 21#5) = addr a.out := by rw [s7_eq, readReg64_setPC]; exact hs6_x21
    have hs7_x22 : s7.readReg64 (.gpr 22#5) = addr (validatorAddr m a idx) := by rw [s7_eq, readReg64_setPC]; exact hs6_x22
    have hs7_x23 : s7.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (r + 1) := by rw [s7_eq, readReg64_setPC]; exact hs6_x23
    have hs7_x24 : s7.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx := by rw [s7_eq, readReg64_setPC]; exact hs6_x24
    have hs7_x25 : s7.readReg64 (.gpr 25#5) =
        addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length) := by
      rw [s7_eq, readReg64_setPC]; exact hs6_x25
    have hs7_x18 : s7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
      rw [s7_eq, readReg64_setPC]; exact hs6_x18
    -- it17: str x24, [x25], #8
    have hf17 : e.prog.fetchMem s7.mem s7.pc = some it17 := by
      rw [hs7_mem, hs7_pc]; exact (hfetch 17 (by omega) (by omega) fc.mem hfc_load).trans (dec_t17 a.preset)
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst it17 s7 := ⟨_, rfl⟩
    let slotOff := 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length
    have hpref1_le : pref1.length ≤ validatorsCount m a := by
      rw [hpref1_len]
      have := collectActive_length_le a.preset m a.state a.epoch 0 (idx + 1)
      rw [collectActive_succ, hact_sn, List.length_append, List.length_singleton] at this
      omega
    have hfitSlot : Fits (a.out + slotOff) 8 := by
      have := out_slot_fits m a hent hsuf (off := slotOff) (by dsimp only [slotOff]; omega)
      simpa [slotOff, Nat.add_assoc] using this
    have hCanWSlot : fc.mem.canWrite (addr (a.out + slotOff)) 8 = true := by
      apply canWrite8_of_canWrite1
      intro j hj
      apply canWrite_of_perm_mono hfc_perm
      have h1 := within_of_add hfitSlot hj
      rw [addr_add_nat (a.out + slotOff) j (by unfold Fits at hfitSlot; omega)] at h1 ⊢
      have hw := out_slot_within_total m a hsuf (off := slotOff) (by dsimp only [slotOff]; omega) _ h1
      exact (hAdm.writePerm _ hw).2
    have hEa17 : evalAddrMode s7 (.PostIndex (.gpr 25#5) 8#64) =
        (addr (a.out + slotOff),
          some (.gpr 25#5, addr (a.out + 24 + 8 * pref1.length))) := by
      simp only [evalAddrMode, hs7_x25, hpref1_len]
      refine Prod.ext (by dsimp only [slotOff]; rw [Nat.add_assoc]) (congrArg some (Prod.ext rfl ?_))
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add_nat_mod]
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have s8_eq : s8 = ((s7.setMem (fc.mem.write64 (addr (a.out + slotOff)) (BitVec.ofNat 64 idx))).writeReg64
        (.gpr 25#5) (addr (a.out + 24 + 8 * pref1.length))).setPC
        (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 18))) := by
      rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it17, execStr]
      have hcw : s7.mem.canWrite (addr (a.out + slotOff)) 8 = true := by rw [hs7_mem]; exact hCanWSlot
      simp only [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hEa17,
        show MemWidth.X64.bytes = 8 from rfl, hcw, Bool.not_true, Bool.false_eq_true, ite_false,
        hs7_x24, Arm64.Memory.writeSized, Arm64.State.advancePC, pc_writeReg64, pc_setMem, hs7_pc]
      rw [hs7_mem, pc_step_eq e.base (4 * (tailStart a.preset + 17)) (4 * (tailStart a.preset + 18)) (by omega)]; rfl
    have hs8_mem : s8.mem = fc.mem.write64 (addr (a.out + slotOff)) (BitVec.ofNat 64 idx) := by
      rw [s8_eq]; rfl
    have hs8_load : e.prog.CodeLoaded s8.mem := by
      rw [hs8_mem]; exact codeLoaded_write64_of_canWrite hfc_load hCanWSlot _
    have hs8_cload : (Arm64.Program.ofWords calleeBase
        Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded s8.mem := by
      rw [hs8_mem]; exact codeLoaded_write64_of_canWrite hfc_cload hCanWSlot _
    obtain ⟨f, evsT, hTw, hTlen, hTrun, hTpc, hTsp, hTx19, hTx20, hTx21, hTx22, hTx23, hTx24, hTx25, hTx18,
        hTmem, hTrd, hTwr, hTcalls, hTstk⟩ :=
      eval_loop_tail18 e m a calleeBase hText hProg hPlaced hRoom hMk idx r pref1.length s8
        (by rw [s8_eq]; exact hs7_run) (by rw [s8_eq]; rfl) (by rw [s8_eq]; exact hs7_sp)
        (by rw [s8_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 19#5 _ (by decide)]; exact hs7_x19)
        (by rw [s8_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 20#5 _ (by decide)]; exact hs7_x20)
        (by rw [s8_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 21#5 _ (by decide)]; exact hs7_x21)
        (by rw [s8_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 22#5 _ (by decide)]; exact hs7_x22)
        (by rw [s8_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 23#5 _ (by decide)]; exact hs7_x23)
        (by rw [s8_eq, readReg64_setPC, writeReg64_readReg64_diff _ 25#5 24#5 _ (by decide)]; exact hs7_x24)
        (by rw [s8_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 25#5 (by decide) _)
        (by rw [s8_eq, readReg64_setPC]; dsimp only [argReg]
            rw [writeReg64_readReg64_diff _ 25#5 18#5 _ (by decide)]; exact hs7_x18)
        hs8_load
    have hf_mem : f.mem = fc.mem.write64 (addr (a.out + slotOff)) (BitVec.ofNat 64 idx) := by
      rw [hTmem, hs8_mem]
    have hload' : e.prog.CodeLoaded (fc.mem.write64 (addr (a.out + slotOff)) (BitVec.ofNat 64 idx)) := by
      rw [← hs8_mem]; exact hs8_load
    have hcload' : (Arm64.Program.ofWords calleeBase
        Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded
        (fc.mem.write64 (addr (a.out + slotOff)) (BitVec.ofNat 64 idx)) := by
      rw [← hs8_mem]; exact hs8_cload
    have hca_succ : collectActive a.preset m a.state a.epoch 0 (idx + 1) =
        collectActive a.preset m a.state a.epoch 0 idx ++ [idx] := hpref1
    have hLoop' : LoopMem e m a calleeBase (idx + 1) f.mem := by
      rw [hf_mem]
      refine ⟨hload', hcload',
        fun q => by rw [perm_write64, hfc_perm],
        fun q hq => isLazyFree_write64_false _ _ _ _ (hfc_lazy q hq),
        ?_, ?_, ?_, ?_⟩
      · exact savedSlots_write64_nonstack hSb hRoom fc.mem (a.out + slotOff) hfitSlot
          (fun q hq hst => (hAdm.stackApart q hst).2.2
            (out_slot_within_total m a hsuf (off := slotOff) (by dsimp only [slotOff]; omega) q hq))
          _ hfc_slots
      · have hfit8 : Fits (a.out + 8) 8 := out_slot_fits m a hent hsuf (off := 8) (by omega)
        rw [u64At_write64_disjoint _ _ _ _ hfitSlot hfit8 (fun q hq h8 => by unfold Within at hq h8; omega)]
        exact hfc_off
      · intro k hk
        have hk_app : k < (collectActive a.preset m a.state a.epoch 0 idx ++ [idx]).length := by
          rwa [← hca_succ]
        have hlt_len : k < (collectActive a.preset m a.state a.epoch 0 idx).length ∨
            k = (collectActive a.preset m a.state a.epoch 0 idx).length := by
          rw [List.length_append, List.length_singleton] at hk_app; omega
        have hget : ∀ (l₁ l₂ : List Nat) (heq : l₁ = l₂) (h1 : k < l₁.length),
            l₁[k]'h1 = l₂[k]'(heq ▸ h1) := by intro l₁ l₂ rfl h1; rfl
        rw [hget _ _ hca_succ hk]
        rcases hlt_len with hk0 | rfl
        · have hfitK : Fits (a.out + 24 + 8 * k) 8 := by
            have := out_slot_fits m a hent hsuf (off := 24 + 8 * k) (by omega)
            simpa [Nat.add_assoc] using this
          rw [u64At_write64_disjoint _ _ _ _ hfitSlot hfitK
              (fun q hq hk' => by unfold Within at hq hk'; dsimp only [slotOff] at hq; omega),
            hfc_elems k hk0, List.getElem_append_left hk0]
        · rw [show a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length = a.out + slotOff from by
              dsimp only [slotOff]; omega,
            u64At_write64_same _ _ _ hfitSlot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      · intro q hns hno8 hno24
        have hnoS : ¬Within (a.out + slotOff) 8 q := fun hq =>
          hno24 (within_mono (a := a.out + 24) (na := 8 * pref1.length) (b := a.out + slotOff) (nb := 8)
            (by dsimp only [slotOff]; omega) (by dsimp only [slotOff]; rw [hpref1_len]; omega) hq)
        have hno24' : ¬Within (a.out + 24) (8 * (collectActive a.preset m a.state a.epoch 0 idx).length) q := fun hq =>
          hno24 (within_mono (Nat.le_refl _) (by rw [hpref1_len]; omega) hq)
        rw [read8_write64_outside _ _ hfitSlot _ q hnoS]
        exact hfc_ns q hns hno8 hno24'
    let full := [e.mkEvent it10 s, e.mkEvent it11 s1, e.mkEvent it12 s2, e.mkEvent it13 s3, e.mkEvent blInst s4] ++
      (evsC ++ [e.mkEvent it15 fc, e.mkEvent it16 s6, e.mkEvent it17 s7] ++ evsT)
    refine ⟨f, full, ?_, by simp [full, hact, hLenC, hTlen],
      hTrun, hTpc, hTsp, hTx19, hTx20, hTx21, hTx22, hTx23, hTx24, hTx25, hTx18, hLoop', ?_, ?_, ?_, ?_, ?_⟩
    · intro f_end evs_tail htail
      have hmid : DWalk e.prog e.mkEvent 0 s6 f_end
          ([e.mkEvent it16 s6, e.mkEvent it17 s7] ++ (evsT ++ evs_tail)) := by
        refine dwalk_flat_step hs6_run hf16 (by decide) (by decide) ?_; rw [← hs7]
        refine dwalk_flat_step hs7_run hf17 (by decide) (by decide) ?_; rw [← hs8]
        exact hTw f_end evs_tail htail
      have h15 : DWalk e.prog e.mkEvent 0 fc f_end
          ([e.mkEvent it15 fc, e.mkEvent it16 s6, e.mkEvent it17 s7] ++ (evsT ++ evs_tail)) := by
        refine dwalk_flat_step hfc_run hf15 (by decide) (by decide) ?_; rw [← hs6]
        exact hmid
      have hcomp : DWalk e.prog e.mkEvent 1 s5 f_end
          (evsC ++ ([e.mkEvent it15 fc, e.mkEvent it16 s6, e.mkEvent it17 s7] ++ (evsT ++ evs_tail))) := by
        have hC' : DWalk (Arm64.Program.ofWords calleeBase
            Lantern.Models.ARM64.lantern_is_active_validator.words0.toList) mkEvent 0 s5 fc evsC := by
          simpa [eC] using hwC
        rw [hProg, hMk]
        exact dwalk_compose_call_same_mk (Nat.le_refl 1) hC' (by simpa [hProg, hMk] using h15)
      dsimp only [full]
      simp only [List.append_assoc]
      refine dwalk_flat_step hs_run hf10 (by decide) (by decide) ?_; rw [← hs1]
      refine dwalk_flat_step hs1_run hf11 (by decide) (by decide) ?_; rw [← hs2]
      refine dwalk_flat_step hs2_run hf12 (by decide) (by decide) ?_; rw [← hs3]
      refine dwalk_flat_step hs3_run hf13 (by decide) (by decide) ?_; rw [← hs4]
      refine .step hs4_run hf14 (by simp [blInst, isReturn]) ?_
      have hda : depthAfter blInst 0 = 1 := depthAfter_call (i := blInst) 0 (by simp [blInst, isCall])
      rw [hda, ← hs5]
      exact hcomp
    · dsimp only [full]
      have h1617_rd : dataBytes e false [e.mkEvent it16 s6, e.mkEvent it17 s7] = [] := by
        apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;>
          simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses,
            it16, it17, List.mem_cons, List.not_mem_nil, or_false] at hda
        rcases hda with rfl; exact absurd hw (by intro h; cases h)
      rw [dataBytes_append, hPre_reads, List.nil_append, dataBytes_append, dataBytes_append, hC_reads,
        show [e.mkEvent it15 fc, e.mkEvent it16 s6, e.mkEvent it17 s7] =
          [e.mkEvent it15 fc] ++ [e.mkEvent it16 s6, e.mkEvent it17 s7] from rfl,
        dataBytes_append, h15_reads, h1617_rd, List.append_nil, hTrd, List.append_nil, List.append_nil]
    · dsimp only [full]
      rw [show (if act then
          (addr8 (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length)).filter (pubFilter e) else []) =
          (addr8 (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length)).filter (pubFilter e) from by
        simp only [hact, ↓reduceIte]]
      rw [dataBytes_append, hPre_writes, List.nil_append,
        dataBytes_append, dataBytes_append, hC_writes, List.nil_append,
        show [e.mkEvent it15 fc, e.mkEvent it16 s6, e.mkEvent it17 s7] =
          [e.mkEvent it15 fc] ++ [e.mkEvent it16 s6, e.mkEvent it17 s7] from rfl,
        dataBytes_append, h15_writes, List.nil_append, hTwr, List.append_nil, dataBytes_eq_filter]
      apply congrArg (List.filter (pubFilter e))
      simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent,
        dataAccesses, it16, it17, hEa17, MemWidth.bytes,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
        List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
        DataAccess.addresses, addr8]
      dsimp only [slotOff]; simp only [Nat.add_assoc]
    · dsimp only [full]
      have h151617 : calls e [e.mkEvent it15 fc, e.mkEvent it16 s6, e.mkEvent it17 s7] = [] := by
        apply calls_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl <;>
          simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it15, it16, it17]
      rw [calls_append, hPre_calls, calls_append, calls_append, hC_calls, List.nil_append,
        h151617, List.nil_append, hTcalls, List.append_nil]
    · intro ev hev; dsimp only [full] at hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | (hev | (rfl | rfl | rfl)) | hev
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs1_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs2_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs3_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs4_sp, sub_sp_112_toNat _ hRoom]; omega
      · rw [hfc_low ev hev]; dsimp only [eC]; rw [show s5.sp = e.state.sp - 112#64 by rw [s5_eq]; exact hs4_sp,
          sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hfc_sp', sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs6_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs7_sp, sub_sp_112_toNat _ hRoom]; omega
      · exact hTstk ev hev
    · apply stackUse_le_of_all
      intro ev hev; dsimp only [full] at hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | (hev | (rfl | rfl | rfl)) | hev
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs1_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs2_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs3_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs4_sp, sub_sp_112_toNat _ hRoom]; omega
      · rw [hfc_low ev hev]; dsimp only [eC]; rw [show s5.sp = e.state.sp - 112#64 by rw [s5_eq]; exact hs4_sp,
          sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hfc_sp', sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs6_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs7_sp, sub_sp_112_toNat _ hRoom]; omega
      · exact hTstk ev hev
  · -- Inactive branch: it16 taken (+8 -> tailStart + 18)
    have hactF : isValidatorActive a.preset m a.state a.epoch idx = false := Bool.eq_false_iff.mpr hact
    have hactBv : actBv = 0#64 := by dsimp only [actBv, act]; simp only [hactF, Bool.false_eq_true, ↓reduceIte]
    have hact_sn : (if isValidatorActive a.preset m a.state a.epoch idx = true then [idx] else []) = [] := by
      simp only [hactF, Bool.false_eq_true, ↓reduceIte]
    have hpref1 : pref1 = collectActive a.preset m a.state a.epoch 0 idx := by
      dsimp only [pref1]; rw [collectActive_succ, hact_sn, List.append_nil]
    have hf16 : e.prog.fetchMem s6.mem s6.pc = some it16 := by
      rw [hs6_mem, hs6_pc]; exact (hfetch 16 (by omega) (by omega) fc.mem hfc_load).trans (dec_t16 a.preset)
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst it16 s6 := ⟨_, rfl⟩
    have s7_eq : s7 = s6.setPC (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 18))) := by
      rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it16]
      simp only [Arm64.State.readReg, hs6_x9, hactBv, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hs6_pc]
      exact congrArg s6.setPC (pc_branch_step e.base (tailStart a.preset + 16) (tailStart a.preset + 18) 8#64 (by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    have hs7_x25 : s7.readReg64 (.gpr 25#5) = addr (a.out + 24 + 8 * pref1.length) := by
      rw [s7_eq, readReg64_setPC, hpref1]; exact hs6_x25
    obtain ⟨f, evsT, hTw, hTlen, hTrun, hTpc, hTsp, hTx19, hTx20, hTx21, hTx22, hTx23, hTx24, hTx25, hTx18,
        hTmem, hTrd, hTwr, hTcalls, hTstk⟩ :=
      eval_loop_tail18 e m a calleeBase hText hProg hPlaced hRoom hMk idx r pref1.length s7
        (by rw [s7_eq]; exact hs6_run) (by rw [s7_eq]; rfl) (by rw [s7_eq]; exact hs6_sp)
        (by rw [s7_eq, readReg64_setPC]; exact hs6_x19)
        (by rw [s7_eq, readReg64_setPC]; exact hs6_x20)
        (by rw [s7_eq, readReg64_setPC]; exact hs6_x21)
        (by rw [s7_eq, readReg64_setPC]; exact hs6_x22)
        (by rw [s7_eq, readReg64_setPC]; exact hs6_x23)
        (by rw [s7_eq, readReg64_setPC]; exact hs6_x24)
        hs7_x25
        (by rw [s7_eq, readReg64_setPC]; exact hs6_x18)
        (by rw [s7_eq]; exact hs6_mem ▸ hfc_load)
    have hf_mem : f.mem = fc.mem := by rw [hTmem, s7_eq]; exact hs6_mem
    have hca_succ : collectActive a.preset m a.state a.epoch 0 (idx + 1) =
        collectActive a.preset m a.state a.epoch 0 idx := hpref1
    have hLoop' : LoopMem e m a calleeBase (idx + 1) f.mem := by
      rw [hf_mem]
      refine ⟨hfc_load, hfc_cload, hfc_perm, hfc_lazy, hfc_slots, hfc_off, ?_, ?_⟩
      · intro k hk
        have hk' : k < (collectActive a.preset m a.state a.epoch 0 idx).length := by rwa [← hca_succ]
        have hget : ∀ (l₁ l₂ : List Nat) (heq : l₁ = l₂) (h1 : k < l₁.length),
            l₁[k]'h1 = l₂[k]'(heq ▸ h1) := by intro l₁ l₂ rfl h1; rfl
        rw [hget _ _ hca_succ hk]; exact hfc_elems k hk'
      · intro q hns hno8 hno24
        rw [hca_succ] at hno24
        exact hfc_ns q hns hno8 hno24
    let full := [e.mkEvent it10 s, e.mkEvent it11 s1, e.mkEvent it12 s2, e.mkEvent it13 s3, e.mkEvent blInst s4] ++
      (evsC ++ [e.mkEvent it15 fc, e.mkEvent it16 s6] ++ evsT)
    refine ⟨f, full, ?_, by simp [full, hact, hLenC, hTlen],
      hTrun, hTpc, hTsp, hTx19, hTx20, hTx21, hTx22, hTx23, hTx24, hTx25, hTx18, hLoop', ?_, ?_, ?_, ?_, ?_⟩
    · intro f_end evs_tail htail
      have hmid : DWalk e.prog e.mkEvent 0 s6 f_end (e.mkEvent it16 s6 :: (evsT ++ evs_tail)) := by
        refine dwalk_flat_step hs6_run hf16 (by decide) (by decide) ?_; rw [← hs7]
        exact hTw f_end evs_tail htail
      have h15 : DWalk e.prog e.mkEvent 0 fc f_end
          ([e.mkEvent it15 fc, e.mkEvent it16 s6] ++ (evsT ++ evs_tail)) := by
        refine dwalk_flat_step hfc_run hf15 (by decide) (by decide) ?_; rw [← hs6]
        exact hmid
      have hcomp : DWalk e.prog e.mkEvent 1 s5 f_end
          (evsC ++ ([e.mkEvent it15 fc, e.mkEvent it16 s6] ++ (evsT ++ evs_tail))) := by
        have hC' : DWalk (Arm64.Program.ofWords calleeBase
            Lantern.Models.ARM64.lantern_is_active_validator.words0.toList) mkEvent 0 s5 fc evsC := by
          simpa [eC] using hwC
        rw [hProg, hMk]
        exact dwalk_compose_call_same_mk (Nat.le_refl 1) hC' (by simpa [hProg, hMk] using h15)
      dsimp only [full]
      simp only [List.append_assoc]
      refine dwalk_flat_step hs_run hf10 (by decide) (by decide) ?_; rw [← hs1]
      refine dwalk_flat_step hs1_run hf11 (by decide) (by decide) ?_; rw [← hs2]
      refine dwalk_flat_step hs2_run hf12 (by decide) (by decide) ?_; rw [← hs3]
      refine dwalk_flat_step hs3_run hf13 (by decide) (by decide) ?_; rw [← hs4]
      refine .step hs4_run hf14 (by simp [blInst, isReturn]) ?_
      have hda : depthAfter blInst 0 = 1 := depthAfter_call (i := blInst) 0 (by simp [blInst, isCall])
      rw [hda, ← hs5]
      exact hcomp
    · dsimp only [full]
      have h16_rd : dataBytes e false [e.mkEvent it16 s6] = [] := by
        apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; subst hev
        simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it16] at hda
      rw [dataBytes_append, hPre_reads, List.nil_append, dataBytes_append, dataBytes_append,
        hC_reads, show [e.mkEvent it15 fc, e.mkEvent it16 s6] =
          [e.mkEvent it15 fc] ++ [e.mkEvent it16 s6] from rfl,
        dataBytes_append, h15_reads, h16_rd, List.append_nil, hTrd, List.append_nil, List.append_nil]
    · dsimp only [full]
      have h16_wr : dataBytes e true [e.mkEvent it16 s6] = [] := by
        apply dataBytes_filter_eq_nil_of_all; intro ev hev da hda _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; subst hev
        simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, dataAccesses, it16] at hda
      have hact_f : (if act then (addr8 (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length)).filter (pubFilter e)
          else []) = [] := by
        dsimp only [act]; simp only [hactF, Bool.false_eq_true, ↓reduceIte]
      rw [hact_f, dataBytes_append, hPre_writes, List.nil_append,
        dataBytes_append, dataBytes_append, hC_writes, List.nil_append,
        show [e.mkEvent it15 fc, e.mkEvent it16 s6] =
          [e.mkEvent it15 fc] ++ [e.mkEvent it16 s6] from rfl,
        dataBytes_append, h15_writes, h16_wr, List.nil_append, hTwr, List.append_nil]
    · dsimp only [full]
      have h1516 : calls e [e.mkEvent it15 fc, e.mkEvent it16 s6] = [] := by
        apply calls_eq_nil_of_all; intro ev hev
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;>
          simp [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, it15, it16]
      rw [calls_append, hPre_calls, calls_append, calls_append, hC_calls, List.nil_append,
        h1516, List.nil_append, hTcalls, List.append_nil]
    · intro ev hev; dsimp only [full] at hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | (hev | (rfl | rfl)) | hev
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs1_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs2_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs3_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs4_sp, sub_sp_112_toNat _ hRoom]; omega
      · rw [hfc_low ev hev]; dsimp only [eC]; rw [show s5.sp = e.state.sp - 112#64 by rw [s5_eq]; exact hs4_sp,
          sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hfc_sp', sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs6_sp, sub_sp_112_toNat _ hRoom]; omega
      · exact hTstk ev hev
    · apply stackUse_le_of_all
      intro ev hev; dsimp only [full] at hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl) | (hev | (rfl | rfl)) | hev
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs1_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs2_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs3_sp, sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs4_sp, sub_sp_112_toNat _ hRoom]; omega
      · rw [hfc_low ev hev]; dsimp only [eC]; rw [show s5.sp = e.state.sp - 112#64 by rw [s5_eq]; exact hs4_sp,
          sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hfc_sp', sub_sp_112_toNat _ hRoom]; omega
      · simp only [hMk, mkEvent, Lantern.ARM64.lantern_is_active_validator.mkEvent, hs6_sp, sub_sp_112_toNat _ hRoom]; omega
      · exact hTstk ev hev

private theorem eval_loop (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : BitVec 64)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hReach : CallReach (e.base + BitVec.ofNat 64 (callOff a.preset)) calleeBase)
    (hCName : e.calleeName calleeBase = "lantern_is_active_validator")
    (hCns : ∀ q, Within calleeBase.toNat 36 q → ¬stack e q)
    (hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hSb : e.stackBytes = 112) (hRoom : 112 ≤ e.state.sp.toNat) (hSp16 : e.state.sp.toNat % 16 = 0)
    (hStkPerm : ∀ q, stack e q → e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true)
    (hMk : e.mkEvent = mkEvent)
    (hent : entryFootprint m a)
    (hsuf : 24 + 8 * validatorsCount m a ≤ listSize m a.out)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∀ (rem idx : Nat) (hbound : idx + rem = validatorsCount m a) (s : Arm64.State),
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 10)) →
      s.sp = e.state.sp - 112#64 →
      s.readReg64 (.gpr 19#5) = addr a.state →
      s.readReg64 (.gpr 20#5) = addr a.epoch →
      s.readReg64 (.gpr 21#5) = addr a.out →
      s.readReg64 (.gpr 22#5) = addr (validatorAddr m a idx) →
      s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx →
      s.readReg64 (.gpr 25#5) =
        addr (a.out + 24 + 8 * (collectActive a.preset m a.state a.epoch 0 idx).length) →
      s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) →
      LoopMem e m a calleeBase idx s.mem →
      let fin := collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)
      ∃ f evs,
        DWalk e.prog e.mkEvent 0 s f evs ∧
        evs.length = loopSteps m a idx rem ∧
        f.status = .Running ∧
        f.pc = ret e ∧
        f.sp = e.state.sp ∧
        f.readReg64 (argReg 0) = 0#64 ∧
        (∀ r, 19 ≤ r → r ≤ 29 → f.readReg64 (argReg r) = e.state.readReg64 (argReg r)) ∧
        f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
        u64At (fun q => f.mem.read8 q) (a.out + 8) = 24 ∧
        u64At (fun q => f.mem.read8 q) (a.out + 16) = fin.length ∧
        (∀ k (hk : k < fin.length), u64At (fun q => f.mem.read8 q) (a.out + 24 + 8 * k) = fin[k]) ∧
        (∀ q, ¬stack e q → ¬Within (a.out + 8) 8 q → ¬Within (a.out + 16) 8 q →
          ¬Within (a.out + 24) (8 * fin.length) q → f.mem.read8 q = m q) ∧
        dataBytes e false evs = (loopReads m a idx rem).filter (pubFilter e) ∧
        dataBytes e true evs =
          (loopWrites m a idx rem (collectActive a.preset m a.state a.epoch 0 idx).length ++
            addr8 (a.out + 16)).filter (pubFilter e) ∧
        calls e evs = List.replicate rem "lantern_is_active_validator" ∧
        (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 112) ∧
        stackUse e evs ≤ 112 := by
  intro rem
  induction rem with
  | zero =>
    intro idx hbound s hs_run hs_pc hs_sp _ _ hs_x21 _ hs_x23 _ hs_x25 hs_x18 hs_loop
    have hidx : idx = validatorsCount m a := by omega
    subst hidx
    obtain ⟨f, evs, hw, hlen, hrun, hpc, hsp, hx0, hsaved, hx18, hoff, hcnt, helem, hns,
        hrd, hwr, hcalls, hstkPt, hstk⟩ :=
      eval_epil e m a calleeBase hText hProg hPlaced hSb hRoom hSp16 hStkPerm hMk hent hsuf hAdm
        (validatorsCount m a) (Nat.le_refl _) s hs_run hs_pc hs_sp hs_x21 hs_x23 hs_x25 hs_x18 hs_loop
    refine ⟨f, evs, hw, by simpa [loopSteps] using hlen, hrun, hpc, hsp, hx0, hsaved, hx18,
      hoff, hcnt, helem, hns, by simpa [loopReads] using hrd, by simpa [loopWrites] using hwr,
      by simpa using hcalls, hstkPt, hstk⟩
  | succ r ih =>
    intro idx hbound s hs_run hs_pc hs_sp hs_x19 hs_x20 hs_x21 hs_x22 hs_x23 hs_x24 hs_x25 hs_x18 hs_loop
    obtain ⟨s', evsS, hSw, hSlen, hSrun, hSpc, hSsp, hSx19, hSx20, hSx21, hSx22, hSx23, hSx24, hSx25, hSx18,
        hSloop, hSrd, hSwr, hScalls, hSstkPt, _hSstk⟩ :=
      eval_loop_step e m a calleeBase hText hProg hReach hCName hCns hPlaced hSb hRoom hSp16 hStkPerm hMk
        hent hsuf hAdm idx r hbound s hs_run hs_pc hs_sp hs_x19 hs_x20 hs_x21 hs_x22 hs_x23 hs_x24 hs_x25 hs_x18 hs_loop
    obtain ⟨f, evsT, hTw, hTlen, hTrun, hTpc, hTsp, hTx0, hTsaved, hTx18, hToff, hTcnt, hTelem, hTns,
        hTrd, hTwr, hTcalls, hTstkPt, _hTstk⟩ :=
      ih (idx + 1) (by omega) s' hSrun hSpc hSsp hSx19 hSx20 hSx21 hSx22 hSx23 hSx24 hSx25 hSx18 hSloop
    refine ⟨f, evsS ++ evsT, hSw f evsT hTw, ?_, hTrun, hTpc, hTsp, hTx0, hTsaved, hTx18,
      hToff, hTcnt, hTelem, hTns, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hSlen, hTlen, loopSteps]
    · rw [dataBytes_append, hSrd, hTrd, loopReads, List.filter_append]
    · rw [dataBytes_append, hSwr, hTwr]
      dsimp only [loopWrites]
      by_cases hact : isValidatorActive a.preset m a.state a.epoch idx = true
      · simp only [hact, ↓reduceIte]
        have h2 : (if isValidatorActive a.preset m a.state a.epoch idx = true then [idx] else []) = [idx] := by
          simp only [hact, ↓reduceIte]
        have hlen1 : (collectActive a.preset m a.state a.epoch 0 (idx + 1)).length =
            (collectActive a.preset m a.state a.epoch 0 idx).length + 1 := by
          rw [collectActive_succ, h2, List.length_append, List.length_singleton]
        rw [hlen1, ← List.filter_append, List.append_assoc]
      · have hactF : isValidatorActive a.preset m a.state a.epoch idx = false := Bool.eq_false_iff.mpr hact
        simp only [hactF, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        have h2 : (if isValidatorActive a.preset m a.state a.epoch idx = true then [idx] else []) = [] := by
          simp only [hactF, Bool.false_eq_true, ↓reduceIte]
        have hlen1 : (collectActive a.preset m a.state a.epoch 0 (idx + 1)).length =
            (collectActive a.preset m a.state a.epoch 0 idx).length := by
          rw [collectActive_succ, h2, List.append_nil]
        rw [hlen1]
    · rw [calls_append, hScalls, hTcalls, List.replicate_succ]; rfl
    · intro ev hev; rw [List.mem_append] at hev
      rcases hev with h1 | h2
      · exact hSstkPt ev h1
      · exact hTstkPt ev h2
    · exact stackUse_append e evsS evsT hSstkPt hTstkPt

private theorem within_loopReads {m : Lantern.Reference.Memory} {a : Args} (hent : entryFootprint m a) :
    ∀ rem idx, idx + rem = validatorsCount m a →
      ∀ p ∈ loopReads m a idx rem, spec.readable m a p := by
  intro rem
  induction rem with
  | zero => intro idx _ p hp; simp [loopReads] at hp
  | succ r ih =>
    intro idx hbound p hp
    dsimp only [loopReads, iterReads] at hp
    rw [List.mem_append] at hp
    rcases hp with hiter | hrest
    · rw [List.mem_append] at hiter
      rcases hiter with h12 | h112
      · rw [List.mem_append] at h12
        rcases h12 with hE | h104
        · exact Or.inr (Or.inr (Or.inl (within_addr8 hent.2.2.2.2.2.2.1 hE)))
        · have hvf : Fits (validatorAddr m a idx) 128 := by
            simpa [validatorAddr] using validatorAddr_fits hent (by omega)
          have h104f : Fits (validatorAddr m a idx + 104) 8 := by unfold Fits at hvf ⊢; omega
          exact Or.inr (Or.inl (within_validator_of_lt (by omega)
            (within_mono (Nat.le_add_right _ _) (by omega) (within_addr8 h104f h104))))
      · have hvf : Fits (validatorAddr m a idx) 128 := by
          simpa [validatorAddr] using validatorAddr_fits hent (by omega)
        have h112f : Fits (validatorAddr m a idx + 112) 8 := by unfold Fits at hvf ⊢; omega
        exact Or.inr (Or.inl (within_validator_of_lt (by omega)
          (within_mono (Nat.le_add_right _ _) (by omega) (within_addr8 h112f h112))))
    · exact ih (idx + 1) (by omega) p hrest

private theorem within_loopWrites {m : Lantern.Reference.Memory} {a : Args}
    (hent : entryFootprint m a) (hsuf : 24 + 8 * validatorsCount m a ≤ listSize m a.out) :
    ∀ rem idx cursor, idx + rem = validatorsCount m a → cursor ≤ idx →
      ∀ p ∈ loopWrites m a idx rem cursor, Within a.out (listSize m a.out) p := by
  intro rem
  induction rem with
  | zero => intro idx _ _ _ p hp; simp [loopWrites] at hp
  | succ r ih =>
    intro idx cursor hbound hcur p hp
    dsimp only [loopWrites] at hp
    split at hp
    · rw [List.mem_append] at hp
      rcases hp with h0 | hrest
      · have hfit : Fits (a.out + (24 + 8 * cursor)) 8 := out_slot_fits m a hent hsuf (by omega)
        have hw := within_addr8 (by simpa [Nat.add_assoc] using hfit) h0
        rw [Nat.add_assoc] at hw
        exact out_slot_within_total m a hsuf (off := 24 + 8 * cursor) (by omega) p hw
      · exact ih (idx + 1) (cursor + 1) (by omega) (by omega) p hrest
    · exact ih (idx + 1) cursor (by omega) (by omega) p hp

set_option maxRecDepth 400000 in
set_option maxHeartbeats 1600000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entryFootprint m a) (hCP : HasCalleePreset e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      evs.length = expectedSteps m a ∧
      dataBytes e false evs = expectedReads e m a ∧
      dataBytes e true evs = expectedWrites e m a ∧
      calls e evs = expectedCalls m a := by
  rcases hCP with ⟨hText, hEo, hMk, calleeBase, hProg, hReach, hCName, hCload, hCns⟩
  have hPlaced : e.base.toNat + e.textBytes ≤ 2 ^ 64 := by
    have hl := hAdm.loaded
    rw [hProg] at hl
    have h1 := (codeLoaded_placed_iff hl).2
    rw [linkedWords_len, Nat.mul_comm] at h1
    rw [hText, presetWords_size]; exact h1
  have hSb : e.stackBytes = 112 := hAdm.stackBytes
  have hRoom : 112 ≤ e.state.sp.toNat := by simpa [spec, GetActiveValidatorIndices.spec, stackBytes] using hAdm.stackRoom
  have hSp16 : e.state.sp.toNat % 16 = 0 := hAdm.spAligned
  have hStkPerm : ∀ q, stack e q → e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true :=
    hAdm.stackPerm
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [argsList, GetActiveValidatorIndices.argsList, argReg] using
      hAdm.argRegs 0 (by simp [argsList, GetActiveValidatorIndices.argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.epoch := by
    simpa [argsList, GetActiveValidatorIndices.argsList, argReg] using
      hAdm.argRegs 1 (by simp [argsList, GetActiveValidatorIndices.argsList])
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, GetActiveValidatorIndices.argsList, argReg] using
      hAdm.argRegs 2 (by simp [argsList, GetActiveValidatorIndices.argsList])
  obtain ⟨sP, evsP, hPw, hPlen, hPrun, hPpc, hPsp, hPx19, hPx20, hPx21, hPx18,
      hPload, hPcload, hPperm, hPlazy, hPslots, hPns, hPrd, hPwr, hPcalls, hPstkPt, _⟩ :=
    eval_prol e m a calleeBase hText hEo hProg hPlaced hCload hMk hent
      (by simpa [spec, GetActiveValidatorIndices.spec, stackBytes] using hAdm)
  obtain ⟨sL, evsL, hLw, hLlen, hLrun, hLpc, hLsp, hLx19, hLx20, hLx21, hLx22, hLx23, hLx18_rel, hLmem,
      hLrd, hLwr, hLcalls, hLstkPt, _⟩ :=
    eval_preset_load e m a calleeBase hText hProg hPlaced hSb hRoom hMk hent hAdm sP
      hPrun hPpc hPsp hPx19 hPx20 hPx21 hPload hPperm hPlazy hPns
  have hLcload : (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded sL.mem := hLmem ▸ hPcload
  have hLload : e.prog.CodeLoaded sL.mem := hLmem ▸ hPload
  have hLperm : ∀ q, sL.mem.perm q = e.state.mem.perm q := fun q => hLmem ▸ hPperm q
  have hLlazy : ∀ q, e.state.mem.isLazyFree q = false → sL.mem.isLazyFree q = false := fun q hq => hLmem ▸ hPlazy q hq
  have hLslots : SavedSlots e sL.mem := hLmem ▸ hPslots
  have hLx18 : sL.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := hLx18_rel.trans hPx18
  have hLns : ∀ q, ¬stack e q → sL.mem.read8 q = m q := fun q hns => by
    rw [hLmem]; exact hPns q hns
  obtain ⟨sH, evsH, hHw, hHlen, hHrun, hHpc, hHsp, hHx19, hHx20, hHx21, hHx22, hHx23, hHx18_rel,
      hHmem, hHrd, hHwr, hHcalls, hHstkPt, _⟩ :=
    eval_tail_head e m a calleeBase hText hProg hPlaced hSb hRoom hMk hent hAdm sL
      hLrun hLpc hLsp hLx19 hLx20 hLx21 hLx22 hLx23 hLload hLperm hLlazy hLns
  have hHx18 : sH.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := hHx18_rel.trans hLx18
  have hHcload : (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_is_active_validator.words0.toList).CodeLoaded sH.mem := hHmem ▸ hLcload
  have hHload : e.prog.CodeLoaded sH.mem := hHmem ▸ hLload
  have hHperm : ∀ q, sH.mem.perm q = e.state.mem.perm q := fun q => hHmem ▸ hLperm q
  have hHlazy : ∀ q, e.state.mem.isLazyFree q = false → sH.mem.isLazyFree q = false := fun q hq => hHmem ▸ hLlazy q hq
  have hHslots : SavedSlots e sH.mem := hHmem ▸ hLslots
  have hHns : ∀ q, ¬stack e q → sH.mem.read8 q = m q := fun q hns => by rw [hHmem]; exact hLns q hns
  have hPLH_rd : dataBytes e false (evsP ++ evsL ++ evsH) =
      (addr8 (a.state + validatorsOffset a.preset) ++
       addr8 (a.state + validatorsCountOffset a.preset) ++
       addr8 a.out).filter (pubFilter e) := by
    rw [dataBytes_append, dataBytes_append, hPrd, List.nil_append, hLrd, hHrd, ← List.filter_append]
  have hPLH_wr : dataBytes e true (evsP ++ evsL ++ evsH) = [] := by
    rw [dataBytes_append, dataBytes_append, hPwr, hLwr, hHwr]; rfl
  have hPLH_calls : calls e (evsP ++ evsL ++ evsH) = [] := by
    rw [calls_append, calls_append, hPcalls, hLcalls, hHcalls]; rfl
  have hPLH_stk : ∀ ev ∈ evsP ++ evsL ++ evsH, (e.state.sp - ev.low).toNat ≤ 112 := by
    intro ev hev
    rw [List.mem_append, List.mem_append] at hev
    rcases hev with (h | h) | h
    · exact hPstkPt ev h
    · exact hLstkPt ev h
    · exact hHstkPt ev h
  have hPlen' : evsP.length = 10 := hPlen
  have hLlen' : evsL.length = prolSteps a.preset - 16 := hLlen
  have hHlen' : evsH.length = 6 := hHlen
  have hPLH_len : (evsP ++ evsL ++ evsH).length = prolSteps a.preset := by
    have hprol_ge : 16 ≤ prolSteps a.preset := by cases a.preset <;> decide
    simp only [List.length_append, hPlen', hLlen', hHlen']; omega
  have hfitSt : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hfitOut : Fits a.out (listSize m a.out) := hent.2.2.2.2.2.2.2.2.2.1
  have houtMin : 8 ≤ listSize m a.out := hent.2.2.2.2.2.2.2.2.1
  by_cases hlt : listSize m a.out < 24 + 8 * validatorsCount m a
  · -- Too small branch
    have hHpc_ts : sH.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 34)) := by
      rw [hHpc, show (if listSize m a.out < 24 + 8 * validatorsCount m a then 34 else 6) = 34 from by simp only [hlt, ↓reduceIte]]
    obtain ⟨f, evsT, hTw, hTlen, hTrun, hTmem, hTpc, hTsp, hTx0, hTsaved, hTx18, hTrd, hTwr, hTcalls, hTstkPt, _⟩ :=
      eval_tooSmall e a.preset calleeBase hText hProg hPlaced hSb hRoom hSp16 hStkPerm hMk sH
        hHrun hHpc_ts hHsp hHload hHperm hHlazy hHslots hHx18
    let evs := (evsP ++ evsL ++ evsH) ++ evsT
    have hWalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
      dsimp only [evs]; simp only [List.append_assoc]
      exact hPw f _ (hLw f _ (hHw f evsT hTw))
    have hLen : evs.length = expectedSteps m a := by
      dsimp only [evs, expectedSteps]
      simp only [hlt, ↓reduceIte, List.length_append, hPLH_len, hTlen]
    have hReads : dataBytes e false evs = expectedReads e m a := by
      dsimp only [evs, expectedReads]
      simp only [hlt, ↓reduceIte]
      rw [dataBytes_append, hPLH_rd, hTrd, List.append_nil]
    have hWrites : dataBytes e true evs = expectedWrites e m a := by
      dsimp only [evs, expectedWrites]
      simp only [hlt, ↓reduceIte]
      rw [dataBytes_append, hPLH_wr, hTwr]; rfl
    have hCalls : calls e evs = expectedCalls m a := by
      dsimp only [evs, expectedCalls]
      simp only [hlt, ↓reduceIte]
      rw [calls_append, hPLH_calls, hTcalls]; rfl
    have hStk : stackUse e evs ≤ 112 :=
      stackUse_append e _ evsT hPLH_stk hTstkPt
    have hGuar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := by
          dsimp only [project, spec, GetActiveValidatorIndices.spec]
          rw [result_tooSmall hlt, hTx0]
          refine ⟨rfl, ?_⟩
          intro q hq _
          rw [hTmem]
          exact hHns q (fun hStack => (hAdm.stackApart q hStack).2.2 hq)
        writes := fun p hp => by
          dsimp only [project] at hp; rw [hWrites] at hp; dsimp only [expectedWrites] at hp
          simp only [hlt, ↓reduceIte] at hp; cases hp
        reads := fun p hp => by
          dsimp only [project] at hp
          rw [hReads] at hp; dsimp only [expectedReads] at hp
          simp only [hlt, ↓reduceIte, List.mem_filter, List.mem_append, List.mem_append] at hp
          rcases hp.1 with (h1 | h2) | h3
          · have hvf := validatorsOffset_fits a.preset
            have hf : Fits (a.state + validatorsOffset a.preset) 8 := by unfold Fits at hfitSt ⊢; omega
            have hw : Within (a.state + validatorsOffset a.preset) 8 p := by simpa [Nat.add_assoc] using within_addr8 hf h1
            left; exact Or.inl (within_mono (Nat.le_add_right _ _) (by omega) hw)
          · have hvcf := validatorsCountOffset_fits a.preset
            have hf : Fits (a.state + validatorsCountOffset a.preset) 8 := by unfold Fits at hfitSt ⊢; omega
            have hw : Within (a.state + validatorsCountOffset a.preset) 8 p := by simpa [Nat.add_assoc] using within_addr8 hf h2
            left; exact Or.inl (within_mono (Nat.le_add_right _ _) (by omega) hw)
          · have hf : Fits a.out 8 := by unfold Fits at hfitOut ⊢; omega
            left; exact Or.inr (Or.inr (Or.inr (within_addr8 hf h3)))
        unchanged := fun q _ _ hns => by
          dsimp only [project]; rw [hTmem]; exact hHns q hns
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          dsimp only [project] at hc; rw [hCalls] at hc; dsimp only [expectedCalls] at hc
          simp only [hlt, ↓reduceIte] at hc; cases hc
        stack := by dsimp only [project, spec, GetActiveValidatorIndices.spec, stackBytes]; exact hStk
        steps := by dsimp only [project]; rw [hLen]; exact expectedSteps_le m a
        effects := rfl }
    exact ⟨f, evs, hWalk, hGuar, ⟨hTpc, hTsp, hTsaved, hTx18⟩, hLen, hReads, hWrites, hCalls⟩
  · -- Sufficient branch
    have hsuf : 24 + 8 * validatorsCount m a ≤ listSize m a.out := by omega
    have hHpc_ok : sH.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)) := by
      rw [hHpc, show (if listSize m a.out < 24 + 8 * validatorsCount m a then 34 else 6) = 6 from by
        simp only [hlt, ↓reduceIte]]
    obtain ⟨sS, evsS, hSw, hSlen, hSrun, hSpc, hSsp, hSx19, hSx20, hSx21, hSx22, hSx23, hSx24, hSx25, hSx18,
        hSLoop, hSrd, hSwr, hScalls, hSstkPt, _⟩ :=
      eval_setup e m a calleeBase hText hProg hPlaced hSb hRoom hMk hent hsuf hAdm sH
        hHrun hHpc_ok hHsp hHx19 hHx20 hHx21 hHx22 hHx23 hHx18 hHload hHcload hHperm hHlazy hHslots hHns
    obtain ⟨f, evsL2, hL2w, hL2len, hL2run, hL2pc, hL2sp, hL2x0, hL2saved, hL2x18,
        hL2off, hL2cnt, hL2elem, hL2ns, hL2rd, hL2wr, hL2calls, hL2stkPt, _⟩ :=
      eval_loop e m a calleeBase hText hProg hReach hCName hCns hPlaced hSb hRoom hSp16 hStkPerm hMk
        hent hsuf hAdm (validatorsCount m a) 0 (Nat.zero_add _) sS
        hSrun hSpc hSsp hSx19 hSx20 hSx21 hSx22 hSx23 hSx24 hSx25 hSx18 hSLoop
    let evs := (evsP ++ evsL ++ evsH) ++ evsS ++ evsL2
    have hWalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
      dsimp only [evs]; simp only [List.append_assoc]
      exact hPw f _ (hLw f _ (hHw f _ (hSw f evsL2 hL2w)))
    have hLen : evs.length = expectedSteps m a := by
      dsimp only [evs, expectedSteps]
      simp only [hlt, ↓reduceIte, List.length_append, hPLH_len, hSlen, hL2len]
    have hReads : dataBytes e false evs = expectedReads e m a := by
      dsimp only [evs, expectedReads]
      simp only [hlt, ↓reduceIte]
      rw [dataBytes_append, dataBytes_append, hPLH_rd, hSrd, List.append_nil, hL2rd, ← List.filter_append, List.append_assoc]
    have hWrites : dataBytes e true evs = expectedWrites e m a := by
      dsimp only [evs, expectedWrites]
      simp only [hlt, ↓reduceIte]
      rw [dataBytes_append, dataBytes_append, hPLH_wr, List.nil_append, hSwr, hL2wr]
      have hnil0 : (collectActive a.preset m a.state a.epoch 0 0).length = 0 := by simp [collectActive]
      rw [hnil0, ← List.filter_append, List.append_assoc]
    have hCalls : calls e evs = expectedCalls m a := by
      dsimp only [evs, expectedCalls]
      simp only [hlt, ↓reduceIte]
      rw [calls_append, calls_append, hPLH_calls, hScalls, List.nil_append, hL2calls]; rfl
    have hStk : stackUse e evs ≤ 112 := by
      refine stackUse_append e _ evsL2 ?_ hL2stkPt
      intro ev hev; rw [List.mem_append] at hev
      rcases hev with h1 | h2
      · exact hPLH_stk ev h1
      · exact hSstkPt ev h2
    have hGuar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
      { result := by
          dsimp only [project, spec, GetActiveValidatorIndices.spec]
          rw [result_ok hsuf]
          refine ⟨by rw [hL2x0]; rfl, ?_, hL2off, ?_, ?_, ?_⟩
          · unfold HoldsU64 listSize
            refine ⟨u64At_lt m a.out, ?_⟩
            apply u64At_eq_of_agree
            intro j hj
            have hfit8 : Fits a.out 8 := by unfold Fits at hfitOut ⊢; omega
            have hw8 : Within a.out 8 (addr (a.out + j)) := by
              rw [← addr_add_nat a.out j (by unfold Fits at hfit8; omega)]
              exact within_of_add hfit8 hj
            have hnoS : ¬stack e (addr (a.out + j)) := fun hst =>
              (hAdm.stackApart _ hst).2.2 (within_mono (Nat.le_refl _) (by omega) hw8)
            have hno8 : ¬Within (a.out + 8) 8 (addr (a.out + j)) := by unfold Within at hw8 ⊢; omega
            have hno16 : ¬Within (a.out + 16) 8 (addr (a.out + j)) := by unfold Within at hw8 ⊢; omega
            have hno24 : ¬Within (a.out + 24) (8 * (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length)
                (addr (a.out + j)) := by unfold Within at hw8 ⊢; omega
            exact hL2ns _ hnoS hno8 hno16 hno24
          · dsimp only [listCount]; rw [hL2cnt]; exact (ref_length_eq_collectActive a.preset m a.state a.epoch).symm
          · intro q hq hUnwritten
            rw [ref_length_eq_collectActive] at hUnwritten
            change ¬Within (a.out + 8)
              (16 + 8 * (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length)
              q at hUnwritten
            apply hL2ns q (fun hStack => (hAdm.stackApart q hStack).2.2 hq)
            all_goals intro hw; apply hUnwritten; unfold Within at hw ⊢; omega
          · intro i
            have hi' : i.val < (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length := by
              dsimp only [validatorsCount]; rw [← ref_length_eq_collectActive]; exact i.isLt
            unfold HoldsU64
            refine ⟨(ref a.preset m a.state a.epoch)[i].toBitVec.isLt, ?_⟩
            rw [hL2elem i.val hi']
            exact (ref_getElem_toNat a.preset m a.state a.epoch i.val i.isLt).symm
        writes := fun p hp => by
          dsimp only [project] at hp
          rw [hWrites] at hp; dsimp only [expectedWrites] at hp
          simp only [hlt, ↓reduceIte, List.mem_filter, List.mem_append, List.mem_append] at hp
          rcases hp.1 with (h1 | h2) | h3
          · left; exact out_slot_within_total m a hsuf (off := 8) (by omega) p
              (within_addr8 (out_slot_fits m a hent hsuf (by omega)) h1)
          · left; exact within_loopWrites hent hsuf (validatorsCount m a) 0 0 (Nat.zero_add _) (Nat.le_refl _) p h2
          · left; exact out_slot_within_total m a hsuf (off := 16) (by omega) p
              (within_addr8 (out_slot_fits m a hent hsuf (by omega)) h3)
        reads := fun p hp => by
          dsimp only [project] at hp
          rw [hReads] at hp; dsimp only [expectedReads] at hp
          simp only [hlt, ↓reduceIte, List.mem_filter, List.mem_append, List.mem_append, List.mem_append] at hp
          rcases hp.1 with ((h1 | h2) | h3) | h4
          · have hvf := validatorsOffset_fits a.preset
            have hf : Fits (a.state + validatorsOffset a.preset) 8 := by unfold Fits at hfitSt ⊢; omega
            have hw : Within (a.state + validatorsOffset a.preset) 8 p := by simpa [Nat.add_assoc] using within_addr8 hf h1
            left; exact Or.inl (within_mono (Nat.le_add_right _ _) (by omega) hw)
          · have hvcf := validatorsCountOffset_fits a.preset
            have hf : Fits (a.state + validatorsCountOffset a.preset) 8 := by unfold Fits at hfitSt ⊢; omega
            have hw : Within (a.state + validatorsCountOffset a.preset) 8 p := by simpa [Nat.add_assoc] using within_addr8 hf h2
            left; exact Or.inl (within_mono (Nat.le_add_right _ _) (by omega) hw)
          · have hf : Fits a.out 8 := by unfold Fits at hfitOut ⊢; omega
            left; exact Or.inr (Or.inr (Or.inr (within_addr8 hf h3)))
          · left; exact within_loopReads hent (validatorsCount m a) 0 (Nat.zero_add _) p h4
        unchanged := fun q hnw _ hns => by
          dsimp only [project]
          have hnw' : ¬Within a.out (listSize m a.out) q := hnw
          have hno8 : ¬Within (a.out + 8) 8 q := fun hq =>
            hnw' (out_slot_within_total m a hsuf (off := 8) (by omega) q hq)
          have hno16 : ¬Within (a.out + 16) 8 q := fun hq =>
            hnw' (out_slot_within_total m a hsuf (off := 16) (by omega) q hq)
          have hno24 : ¬Within (a.out + 24)
              (8 * (collectActive a.preset m a.state a.epoch 0 (validatorsCount m a)).length) q := fun hq => by
            have hle := collectActive_length_le a.preset m a.state a.epoch 0 (validatorsCount m a)
            exact hnw' (within_mono (Nat.le_add_right a.out 24) (by omega) hq)
          exact hL2ns q hns hno8 hno16 hno24
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          dsimp only [project] at hc; rw [hCalls] at hc; dsimp only [expectedCalls] at hc
          simp only [hlt, ↓reduceIte, List.mem_replicate] at hc
          rw [hc.2]; simp [spec, GetActiveValidatorIndices.spec]
        stack := by dsimp only [project, spec, GetActiveValidatorIndices.spec, stackBytes]; exact hStk
        steps := by dsimp only [project]; rw [hLen]; exact expectedSteps_le m a
        effects := rfl }
    exact ⟨f, evs, hWalk, hGuar, ⟨hL2pc, hL2sp, hL2saved, hL2x18⟩, hLen, hReads, hWrites, hCalls⟩

private theorem exec_unique {e : Contract.Env} {f1 f2 : Arm64.State} {r1 r2 : Lantern.Contract.Run}
    (h1 : Exec e f1 r1) (h2 : Exec e f2 r2) : f1 = f2 ∧ r1 = r2 := by
  rcases h1 with ⟨e1, hw1, rfl⟩
  rcases h2 with ⟨e2, hw2, rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw2
  exact ⟨rfl, rfl⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a ⟨hent, _⟩ ⟨⟨_, hAdm⟩, hCP, _⟩
  obtain ⟨f, evs, hWalk, hGuar, hRet, _⟩ := eval_fn e m a hent hCP hAdm
  refine ⟨⟨f, project e f evs, evs, hWalk, rfl⟩, ?_⟩
  intro f' r' hExec'
  obtain ⟨hf_eq, hr_eq⟩ := exec_unique hExec' ⟨evs, hWalk, rfl⟩
  rw [hf_eq, hr_eq]
  exact ⟨hGuar, hRet⟩

/-- Every borrowed state byte is preserved, including fields outside the execution footprint. -/
theorem statePreserved {e m a f run} (hEntry : spec.entry m a)
    (hAdm : machine.admissible e m a) (hRun : machine.exec e f run) :
    ∀ p, Within a.state (stateExtent m a) p → run.after p = m p := by
  intro p hp
  have hGuarantees := ((equal e m a hEntry hAdm).2 f run hRun).1
  exact hGuarantees.unchanged p (entry_out_apart_state hEntry hp) (fun h => h)
    (fun hStack => hAdm.2.2 p hStack hp)


theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 ⟨hent1, _⟩ ⟨hent2, _⟩ ⟨⟨_, hAdm1⟩, hCP1, _⟩ ⟨⟨_, hAdm2⟩, hCP2, _⟩
    hpub hagree hex1 hex2
  obtain ⟨f1', evs1', hW1, _, _, hLen1, hRd1, hWr1, hCl1⟩ := eval_fn e1 m1 a hent1 hCP1 hAdm1
  obtain ⟨f2', evs2', hW2, _, _, hLen2, hRd2, hWr2, hCl2⟩ := eval_fn e2 m2 a hent2 hCP2 hAdm2
  obtain ⟨hf1, hr1⟩ := exec_unique hex1 ⟨evs1', hW1, rfl⟩
  obtain ⟨hf2, hr2⟩ := exec_unique hex2 ⟨evs2', hW2, rfl⟩
  subst hf1 hf2
  rw [hr1, hr2]
  have hfitS1 := hent1.2.1
  have hfitE1 := hent1.2.2.2.2.2.2.1
  have hfitOut1 : Fits a.out (listSize m1 a.out) := hent1.2.2.2.2.2.2.2.2.2.1
  have hOutMin1 : 8 ≤ listSize m1 a.out := hent1.2.2.2.2.2.2.2.2.1
  have hAgreeAll : ∀ p, publicByte m1 a p → m1 p = m2 p :=
    fun p hp => hagree p (public_readable hp) (fun h => h hp)
  have hvc_eq : validatorsCount m1 a = validatorsCount m2 a := by
    apply u64At_eq_of_agree
    intro j hj
    have hvcf := validatorsCountOffset_fits a.preset
    have hf : Fits (a.state + validatorsCountOffset a.preset) 8 := by unfold Fits at hfitS1 ⊢; omega
    have hw := within_of_add hf hj
    rw [addr_add_nat (a.state + validatorsCountOffset a.preset) j (by unfold Fits at hf; omega)] at hw
    have hoff : validatorsCountOffset a.preset = validatorsOffset a.preset + 8 := rfl
    exact hAgreeAll _ (Or.inl (by unfold Within at hw ⊢; omega))
  have hvo_eq : validatorsPartOffset m1 a = validatorsPartOffset m2 a := by
    apply u64At_eq_of_agree
    intro j hj
    have hvf := validatorsOffset_fits a.preset
    have hf : Fits (a.state + validatorsOffset a.preset) 8 := by unfold Fits at hfitS1 ⊢; omega
    have hw := within_of_add hf hj
    rw [addr_add_nat (a.state + validatorsOffset a.preset) j (by unfold Fits at hf; omega)] at hw
    exact hAgreeAll _ (Or.inl (by unfold Within at hw ⊢; omega))
  have hls_eq : listSize m1 a.out = listSize m2 a.out := by
    apply u64At_eq_of_agree
    intro j hj
    have hf : Fits a.out 8 := by unfold Fits at hfitOut1 ⊢; omega
    have hw : Within a.out 8 (addr (a.out + j)) := by
      rw [← addr_add_nat a.out j (by unfold Fits at hf; omega)]; exact within_of_add hf hj
    exact hAgreeAll _ (Or.inr (Or.inr (Or.inl hw)))
  have hact_eq : ∀ i, i < validatorsCount m1 a →
      isValidatorActive a.preset m1 a.state a.epoch i =
      isValidatorActive a.preset m2 a.state a.epoch i := by
    intro i hi
    simp only [isValidatorActive, Lantern.Reference.IsActiveValidator.activeBool_eq]
    have hE : u64At m1 a.epoch = u64At m2 a.epoch := by
      apply u64At_eq_of_agree; intro j hj
      have hw : Within a.epoch 8 (addr (a.epoch + j)) := by
        rw [← addr_add_nat a.epoch j (by unfold Fits at hfitE1; omega)]; exact within_of_add hfitE1 hj
      exact hAgreeAll _ (Or.inr (Or.inl hw))
    have hvalF : Fits (validatorAddrAt a.preset m1 a.state i) 128 :=
      validatorAddr_fits hent1 hi
    have hva_eq : validatorAddrAt a.preset m1 a.state i = validatorAddrAt a.preset m2 a.state i := by
      simp [validatorAddrAt, show validatorsPartOffsetAt a.preset m1 a.state = validatorsPartOffset m1 a from rfl,
        show validatorsPartOffsetAt a.preset m2 a.state = validatorsPartOffset m2 a from rfl, hvo_eq]
    have h104 : u64At m1 (validatorAddrAt a.preset m1 a.state i + 104) =
        u64At m2 (validatorAddrAt a.preset m2 a.state i + 104) := by
      rw [← hva_eq]; apply u64At_eq_of_agree; intro j hj
      have hf : Fits (validatorAddrAt a.preset m1 a.state i + 104) 8 := by unfold Fits at hvalF ⊢; omega
      have h1 := within_of_add hf hj
      rw [addr_add_nat (validatorAddrAt a.preset m1 a.state i + 104) j (by unfold Fits at hf; omega)] at h1
      exact hAgreeAll _ (Or.inr (Or.inr (Or.inr ⟨i, hi, by
        unfold Within at h1 ⊢
        unfold validatorAddr
        omega⟩)))
    have h112 : u64At m1 (validatorAddrAt a.preset m1 a.state i + 112) =
        u64At m2 (validatorAddrAt a.preset m2 a.state i + 112) := by
      rw [← hva_eq]; apply u64At_eq_of_agree; intro j hj
      have hf : Fits (validatorAddrAt a.preset m1 a.state i + 112) 8 := by unfold Fits at hvalF ⊢; omega
      have h1 := within_of_add hf hj
      rw [addr_add_nat (validatorAddrAt a.preset m1 a.state i + 112) j (by unfold Fits at hf; omega)] at h1
      exact hAgreeAll _ (Or.inr (Or.inr (Or.inr ⟨i, hi, by
        unfold Within at h1 ⊢
        unfold validatorAddr
        omega⟩)))
    rw [hE, h104, h112]
  have hloopSteps_eq : ∀ rem idx, idx + rem = validatorsCount m1 a →
      loopSteps m1 a idx rem = loopSteps m2 a idx rem := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro idx hbd
      simp only [loopSteps, hact_eq idx (by omega), ih (idx + 1) (by omega)]
  have hloopReads_eq : ∀ rem idx, idx + rem = validatorsCount m1 a →
      loopReads m1 a idx rem = loopReads m2 a idx rem := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro idx hbd
      have hva : validatorAddr m1 a idx = validatorAddr m2 a idx := by
        simp [validatorAddr, validatorAddrAt,
          show validatorsPartOffsetAt a.preset m1 a.state = validatorsPartOffset m1 a from rfl,
          show validatorsPartOffsetAt a.preset m2 a.state = validatorsPartOffset m2 a from rfl, hvo_eq]
      simp only [loopReads, iterReads, hva, ih (idx + 1) (by omega)]
  have hloopWrites_eq : ∀ rem idx cursor, idx + rem = validatorsCount m1 a →
      loopWrites m1 a idx rem cursor = loopWrites m2 a idx rem cursor := by
    intro rem; induction rem with
    | zero => intro _ _ _; rfl
    | succ r ih =>
      intro idx cursor hbd
      simp only [loopWrites, hact_eq idx (by omega)]
      split
      · simp only [ih (idx + 1) (cursor + 1) (by omega)]
      · exact ih (idx + 1) cursor (by omega)
  have hsteps_eq : expectedSteps m1 a = expectedSteps m2 a := by
    dsimp only [expectedSteps]; rw [hvc_eq, hls_eq]
    split
    · rfl
    · rw [← hvc_eq, hloopSteps_eq (validatorsCount m1 a) 0 (Nat.zero_add _)]
  have hreads_eq : expectedReads e1 m1 a = expectedReads e2 m2 a := by
    dsimp only [expectedReads]; rw [pubFilter_eq hpub, hvc_eq, hls_eq]
    split
    · rfl
    · rw [← hvc_eq, hloopReads_eq (validatorsCount m1 a) 0 (Nat.zero_add _)]
  have hwrites_eq : expectedWrites e1 m1 a = expectedWrites e2 m2 a := by
    dsimp only [expectedWrites]; rw [pubFilter_eq hpub, hvc_eq, hls_eq]
    split
    · rfl
    · rw [← hvc_eq, hloopWrites_eq (validatorsCount m1 a) 0 0 (Nat.zero_add _)]
  have hcalls_eq : expectedCalls m1 a = expectedCalls m2 a := by
    dsimp only [expectedCalls]; rw [hvc_eq, hls_eq]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]; rw [hRd1, hRd2, hreads_eq]
  · dsimp only [project]; rw [hWr1, hWr2, hwrites_eq]
  · dsimp only [project]; rw [hCl1, hCl2, hcalls_eq]
  · dsimp only [project]; rw [hLen1, hLen2, hsteps_eq]

section Witness

private def nvArgs : Args :=
  { preset := .minimal, state := 0x100000, epoch := 0x200000, out := 0x300000 }

private def nvBase : BitVec 64 := 0x400000#64
private def nvCalleeBase : BitVec 64 := 0x500000#64
private def nvSp : BitVec 64 := 0x700000#64

private def nvProg : Arm64.Program :=
  Arm64.Program.ofWords nvBase (linkedWords .minimal nvBase nvCalleeBase)

private def nvCalleeProg : Arm64.Program :=
  Arm64.Program.ofWords nvCalleeBase Lantern.Models.ARM64.lantern_is_active_validator.words0.toList

private def nvDataRead8 (p : BitVec 64) : BitVec 8 :=
  if p.toNat = 0x100000 then 0xe8#8
  else if p.toNat = 0x100001 then 0x1b#8
  else if p.toNat = 0x101128 then 0xe8#8
  else if p.toNat = 0x101129 then 0x1b#8
  else if p.toNat = 0x300000 then 24#8
  else 0#8

private def nvMem : Arm64.Memory :=
  ⟨fun p =>
    if (p - nvBase).toNat < nvProg.code.length then
      some (some .rx, nvProg.code[(p - nvBase).toNat]!)
    else if (p - nvCalleeBase).toNat < nvCalleeProg.code.length then
      some (some .rx, nvCalleeProg.code[(p - nvCalleeBase).toNat]!)
    else if (0x100000 ≤ p.toNat ∧ p.toNat < 0x101be8) ∨
        (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) ∨
        (0x300000 ≤ p.toNat ∧ p.toNat < 0x300018) ∨
        (0x700000 - 112 ≤ p.toNat ∧ p.toNat < 0x700000) then
      some (some .rw, nvDataRead8 p)
    else none⟩

private def nvRefMem : Lantern.Reference.Memory := fun p => nvMem.read8 p

private def nvState : Arm64.State :=
  { regs := ⟨fun i =>
      if i = 0#5 then addr nvArgs.state
      else if i = 1#5 then addr nvArgs.epoch
      else if i = 2#5 then addr nvArgs.out
      else 0#64⟩
    pc := nvBase
    sp := nvSp
    mem := nvMem
    status := .Running }

private def nvEnv : Contract.Env :=
  { base := nvBase
    textBytes := 4 * (presetWords .minimal).size
    entryOffset := 0
    stackBytes := 112
    prog := nvProg
    mkEvent := mkEvent
    state := nvState
    calleeName := fun p => if p == nvCalleeBase then "lantern_is_active_validator" else "" }

private theorem nvProg_code_len : nvProg.code.length = 216 := by
  dsimp only [nvProg]
  rw [ofWords_code_length, linkedWords_len]
  decide

private theorem nvCallee_code_len : nvCalleeProg.code.length = 36 := by
  dsimp only [nvCalleeProg]
  rw [ofWords_code_length]
  decide

private theorem nvRefMem_data_eq (a : Nat)
    (hdata : (0x100000 ≤ a ∧ a < 0x101be8) ∨ (0x200000 ≤ a ∧ a < 0x200008) ∨
      (0x300000 ≤ a ∧ a < 0x300018)) :
    nvRefMem (addr a) = nvDataRead8 (addr a) := by
  have hlt : a < 0x400000 := by omega
  have hnat : (addr a).toNat = a := by simp [addr, BitVec.toNat_ofNat]; omega
  have hb1 : ¬((addr a - nvBase).toNat < nvProg.code.length) := by
    rw [nvProg_code_len, BitVec.toNat_sub, hnat, show nvBase.toNat = 0x400000 by decide]; omega
  have hb2 : ¬((addr a - nvCalleeBase).toNat < nvCalleeProg.code.length) := by
    rw [nvCallee_code_len, BitVec.toNat_sub, hnat, show nvCalleeBase.toNat = 0x500000 by decide]; omega
  have hIn : (0x100000 ≤ (addr a).toNat ∧ (addr a).toNat < 0x101be8) ∨
      (0x200000 ≤ (addr a).toNat ∧ (addr a).toNat < 0x200008) ∨
      (0x300000 ≤ (addr a).toNat ∧ (addr a).toNat < 0x300018) ∨
      (0x700000 - 112 ≤ (addr a).toNat ∧ (addr a).toNat < 0x700000) := by
    rw [hnat]; rcases hdata with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  simp only [nvRefMem, nvMem, Arm64.Memory.read8, hb1, hb2, ite_false, hIn, ite_true]

private theorem nvRead_vo : validatorsPartOffset nvRefMem nvArgs = 0x1be8 := by
  have hvo : validatorsOffset .minimal = 0x1128 := by decide
  simp only [validatorsPartOffset, validatorsPartOffsetAt, u64At, readLE, byteAt, nvArgs, hvo]
  rw [nvRefMem_data_eq 0x101128 (by omega), nvRefMem_data_eq 0x101129 (by omega),
    nvRefMem_data_eq 0x10112a (by omega), nvRefMem_data_eq 0x10112b (by omega),
    nvRefMem_data_eq 0x10112c (by omega), nvRefMem_data_eq 0x10112d (by omega),
    nvRefMem_data_eq 0x10112e (by omega), nvRefMem_data_eq 0x10112f (by omega)]
  decide

private theorem nvRead_vc : validatorsCount nvRefMem nvArgs = 0 := by
  have hvc : validatorsCountOffset .minimal = 0x1130 := by decide
  simp only [validatorsCount, validatorsCountAt, u64At, readLE, byteAt, nvArgs, hvc]
  rw [nvRefMem_data_eq 0x101130 (by omega), nvRefMem_data_eq 0x101131 (by omega),
    nvRefMem_data_eq 0x101132 (by omega), nvRefMem_data_eq 0x101133 (by omega),
    nvRefMem_data_eq 0x101134 (by omega), nvRefMem_data_eq 0x101135 (by omega),
    nvRefMem_data_eq 0x101136 (by omega), nvRefMem_data_eq 0x101137 (by omega)]
  decide

private theorem nvRead_ls : listSize nvRefMem nvArgs.out = 24 := by
  simp only [listSize, u64At, readLE, byteAt, nvArgs]
  rw [nvRefMem_data_eq 0x300000 (by omega), nvRefMem_data_eq 0x300001 (by omega),
    nvRefMem_data_eq 0x300002 (by omega), nvRefMem_data_eq 0x300003 (by omega),
    nvRefMem_data_eq 0x300004 (by omega), nvRefMem_data_eq 0x300005 (by omega),
    nvRefMem_data_eq 0x300006 (by omega), nvRefMem_data_eq 0x300007 (by omega)]
  decide

private theorem list_getBang_eq (l : List (BitVec 8)) {k i : Nat} (hk : k = i) (hi : i < l.length) :
    l[k]! = l[i] := by
  subst hk
  simp [hi]

private theorem nvHasCallee : HasCalleePreset nvEnv .minimal := by
  have hsp : nvSp.toNat = 0x700000 := by decide
  have hbase : nvBase.toNat = 0x400000 := by decide
  have hcbase : nvCalleeBase.toNat = 0x500000 := by decide
  refine ⟨rfl, rfl, rfl, nvCalleeBase, rfl, ?_, rfl, ?_, ?_⟩
  · dsimp only [CallReach, callImm, nvEnv, nvBase, nvCalleeBase, callOff, tailStart, presetWords]
    decide
  · change nvCalleeProg.CodeLoaded nvEnv.state.mem
    rw [Arm64.Program.CodeLoaded]
    refine ⟨by decide, by rw [nvCallee_code_len]; decide, fun i hi => ?_⟩
    have hi36 : i < 36 := by rw [nvCallee_code_len] at hi; exact hi
    have hSubC : (nvCalleeBase + BitVec.ofNat 64 i) - nvCalleeBase = BitVec.ofNat 64 i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have hModC : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hSubB_le : nvBase ≤ nvCalleeBase + BitVec.ofNat 64 i := by
      rw [BitVec.le_def, BitVec.toNat_add, hcbase, hbase, hModC, Nat.mod_eq_of_lt (by omega)]; omega
    have hNotMain : ¬(((nvCalleeBase + BitVec.ofNat 64 i) - nvBase).toNat < nvProg.code.length) := by
      rw [nvProg_code_len, BitVec.toNat_sub_of_le hSubB_le, BitVec.toNat_add, hcbase, hbase, hModC,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hSubC_lt : (nvCalleeBase + BitVec.ofNat 64 i - nvCalleeBase).toNat < nvCalleeProg.code.length := by
      rw [nvCallee_code_len, hSubC, hModC]; exact hi36
    have hBaseC : nvCalleeProg.base = nvCalleeBase := rfl
    dsimp only [nvEnv, nvState]
    rw [hBaseC]
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, nvMem,
      hNotMain, hSubC_lt, ite_false, ite_true]
    refine ⟨list_getBang_eq nvCalleeProg.code (by rw [hSubC, hModC]) hi, rfl, rfl⟩
  · intro q hq hq_st
    simp only [Within, hcbase] at hq
    simp only [stack, nvEnv, nvState, hsp] at hq_st
    omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hvo := nvRead_vo
  have hvc := nvRead_vc
  have hls := nvRead_ls
  have hbm : beaconStateMinBytes nvArgs.preset = 0x1be8 := by decide
  have hsp : nvSp.toNat = 0x700000 := by decide
  have hbase : nvBase.toNat = 0x400000 := by decide
  have hcbase : nvCalleeBase.toNat = 0x500000 := by decide
  have hExtent : stateExtent nvRefMem nvArgs = 0x1be8 := by
    simp only [stateExtent, u64At, readLE, byteAt, nvArgs]
    rw [nvRefMem_data_eq 0x100000 (by omega), nvRefMem_data_eq 0x100001 (by omega),
      nvRefMem_data_eq 0x100002 (by omega), nvRefMem_data_eq 0x100003 (by omega),
      nvRefMem_data_eq 0x100004 (by omega), nvRefMem_data_eq 0x100005 (by omega),
      nvRefMem_data_eq 0x100006 (by omega), nvRefMem_data_eq 0x100007 (by omega)]
    decide
  refine ⟨nvEnv, nvRefMem, nvArgs, ?_, ⟨⟨.minimal, nvHasCallee⟩, ?_⟩, nvHasCallee, ?_⟩
  · refine ⟨?_, by rw [hExtent]; unfold Fits nvArgs; decide,
      by rw [hExtent, hvo, hvc]; decide,
      by rw [hExtent, hls]; exact Or.inr (by decide)⟩
    refine ⟨by decide, by unfold Fits nvArgs beaconStateMinBytes; decide,
      by rw [hvo], by rw [hvo]; unfold beaconStateMinBytes; decide,
      by rw [hvo, hvc]; unfold Fits nvArgs; decide,
      by decide, by unfold Fits nvArgs; decide,
      by decide, by rw [hls]; decide, by rw [hls]; unfold Fits nvArgs; decide,
      Or.inr (by unfold nvArgs beaconStateMinBytes; decide),
      Or.inr (by rw [hvo, hvc]; unfold nvArgs; decide),
      Or.inr (by unfold nvArgs; decide)⟩
  · refine
      { loaded := by
          change nvProg.CodeLoaded nvEnv.state.mem
          rw [Arm64.Program.CodeLoaded]
          refine ⟨by decide, by rw [nvProg_code_len]; decide, fun i hi => ?_⟩
          have hi216 : i < 216 := by rw [nvProg_code_len] at hi; exact hi
          have hSubB : (nvBase + BitVec.ofNat 64 i) - nvBase = BitVec.ofNat 64 i := by
            rw [BitVec.add_comm, BitVec.add_sub_cancel]
          have hModB : (BitVec.ofNat 64 i).toNat = i := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hSubB_lt : (nvBase + BitVec.ofNat 64 i - nvBase).toNat < nvProg.code.length := by
            rw [nvProg_code_len, hSubB, hModB]; exact hi216
          have hBaseP : nvProg.base = nvBase := rfl
          dsimp only [nvEnv, nvState]
          rw [hBaseP]
          simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, nvMem,
            hSubB_lt, ite_true]
          refine ⟨list_getBang_eq nvProg.code (by rw [hSubB, hModB]) hi, rfl, rfl⟩
        running := rfl
        placed := by simp only [nvEnv, nvBase]; decide
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          simp only [argsList, GetActiveValidatorIndices.argsList, List.length_cons, List.length_nil] at hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
        argFit := by simp [argsList, GetActiveValidatorIndices.argsList, nvArgs]
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun q hq => by
          simp only [stack, nvEnv, nvState, hsp] at hq
          refine ⟨?_, ?_, ?_⟩
          · intro him; simp only [image, nvEnv, Within, hbase] at him
            have hpw : (presetWords .minimal).size = 54 := by decide
            rw [hpw] at him; omega
          · rintro (h1 | h2 | h3 | h4)
            · unfold Within at h1; rw [hbm] at h1; dsimp only [nvArgs] at h1; omega
            · unfold Within at h2; rw [hvo, hvc] at h2; dsimp only [nvArgs] at h2; omega
            · unfold Within at h3; dsimp only [nvArgs] at h3; omega
            · unfold Within at h4; dsimp only [nvArgs] at h4; omega
          · intro hw; change Within nvArgs.out (listSize nvRefMem nvArgs.out) q at hw
            rw [hls] at hw; unfold Within at hw; dsimp only [nvArgs] at hw; omega
        dataApart := fun q hw him => by
          change Within nvArgs.out (listSize nvRefMem nvArgs.out) q at hw
          rw [hls] at hw; unfold Within at hw; dsimp only [nvArgs] at hw
          simp only [image, nvEnv, Within, hbase] at him
          have hpw : (presetWords .minimal).size = 54 := by decide
          rw [hpw] at him; omega
        stackPerm := fun q hq => by
          simp only [stack, nvEnv, nvState, hsp] at hq
          have hnb : ¬((q - nvBase).toNat < nvProg.code.length) := by
            rw [nvProg_code_len, BitVec.toNat_sub, hbase]; omega
          have hnc : ¬((q - nvCalleeBase).toNat < nvCalleeProg.code.length) := by
            rw [nvCallee_code_len, BitVec.toNat_sub, hcbase]; omega
          have hIn : (0x100000 ≤ q.toNat ∧ q.toNat < 0x101be8) ∨
              (0x200000 ≤ q.toNat ∧ q.toNat < 0x200008) ∨
              (0x300000 ≤ q.toNat ∧ q.toNat < 0x300018) ∨
              (0x700000 - 112 ≤ q.toNat ∧ q.toNat < 0x700000) := Or.inr (Or.inr (Or.inr hq))
          simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, nvEnv, nvState, nvMem,
            hnb, hnc, ite_false, hIn, ite_true]
          exact ⟨rfl, rfl⟩
        readPerm := fun q hq => by
          have hRange : (0x100000 ≤ q.toNat ∧ q.toNat < 0x101be8) ∨
              (0x200000 ≤ q.toNat ∧ q.toNat < 0x200008) ∨
              (0x300000 ≤ q.toNat ∧ q.toNat < 0x300018) ∨
              (0x700000 - 112 ≤ q.toNat ∧ q.toNat < 0x700000) := by
            rcases hq with h1 | h2 | h3 | h4
            · unfold Within at h1; rw [hbm] at h1; dsimp only [nvArgs] at h1; exact Or.inl (by omega)
            · unfold Within at h2; rw [hvo, hvc] at h2; dsimp only [nvArgs] at h2; omega
            · unfold Within at h3; dsimp only [nvArgs] at h3; exact Or.inr (Or.inl h3)
            · unfold Within at h4; dsimp only [nvArgs] at h4; exact Or.inr (Or.inr (Or.inl (by omega)))
          have hnb : ¬((q - nvBase).toNat < nvProg.code.length) := by
            rw [nvProg_code_len, BitVec.toNat_sub, hbase]; omega
          have hnc : ¬((q - nvCalleeBase).toNat < nvCalleeProg.code.length) := by
            rw [nvCallee_code_len, BitVec.toNat_sub, hcbase]; omega
          simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, nvEnv, nvState, nvMem,
            hnb, hnc, ite_false, hRange, ite_true]
          rfl
        writePerm := fun q hq => by
          change Within nvArgs.out (listSize nvRefMem nvArgs.out) q at hq
          rw [hls] at hq; unfold Within at hq; dsimp only [nvArgs] at hq
          have hRange : (0x100000 ≤ q.toNat ∧ q.toNat < 0x101be8) ∨
              (0x200000 ≤ q.toNat ∧ q.toNat < 0x200008) ∨
              (0x300000 ≤ q.toNat ∧ q.toNat < 0x300018) ∨
              (0x700000 - 112 ≤ q.toNat ∧ q.toNat < 0x700000) := Or.inr (Or.inr (Or.inl hq))
          have hnb : ¬((q - nvBase).toNat < nvProg.code.length) := by
            rw [nvProg_code_len, BitVec.toNat_sub, hbase]; omega
          have hnc : ¬((q - nvCalleeBase).toNat < nvCalleeProg.code.length) := by
            rw [nvCallee_code_len, BitVec.toNat_sub, hcbase]; omega
          simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, nvEnv, nvState, nvMem,
            hnb, hnc, ite_false, hRange, ite_true]
          exact ⟨rfl, rfl⟩ }
  · intro p hp hs
    change Within (0x700000 - 112) 112 p at hp
    unfold Within at hp hs
    rw [hExtent] at hs
    dsimp only [nvArgs] at hs
    omega

end Witness

end Lantern.Proofs.ARM64.lantern_get_active_validator_indices

namespace Lantern.ARM64.lantern_get_active_validator_indices

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetActiveValidatorIndices.Args :=
  Lantern.Proofs.ARM64.lantern_get_active_validator_indices.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetActiveValidatorIndices.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_active_validator_indices.stepBound

theorem equal : Lantern.Reference.GetActiveValidatorIndices.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_active_validator_indices.equal

theorem publicTrace : Lantern.Reference.GetActiveValidatorIndices.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_active_validator_indices.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetActiveValidatorIndices.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_active_validator_indices.nonVacuity

end Lantern.ARM64.lantern_get_active_validator_indices
