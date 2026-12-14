import LanternReference.DepositTreeRoot
import LanternProofs.RISCV64.Helpers
import LanternModels.RISCV64.lantern_deposit_tree_rootImage
import LanternModels.RISCV64.lantern_e1_hash2Image
import LanternProofs.RISCV64.lantern_e1_hash2.Equal

/-!
Checked linked RV64GC instruction image and Sail instruction replay for
`lantern_deposit_tree_root`. The root and E1 hash-pair are adjacent. SHA-256
is loaded separately at the displacement established by the linked artifact.
-/

namespace Lantern.RISCV64.lantern_deposit_tree_root.Relocation

/-- Include the carry from sign-extending the low 12 bits. -/
def high (distance : BitVec 64) : BitVec 20 :=
  ((distance + 0x800#64) >>> 12).setWidth 20

def low (distance : BitVec 64) : BitVec 12 := distance.setWidth 12

def auipc (distance : BitVec 64) : BitVec 32 := high distance ++ 0x097#12

def jalr (distance : BitVec 64) : BitVec 32 := low distance ++ 0x080e7#20

set_option maxRecDepth 8192 in
theorem signedParts (distance : BitVec 64) (h : distance < 0x7ffff800#64) :
    ((high distance ++ 0#12).signExtend 64) + (low distance).signExtend 64 = distance := by
  have hd : distance.toNat < 0x7ffff800 := h
  have hAdd : (distance + 0x800#64).toNat = distance.toNat + 2048 := by
    rw [BitVec.toNat_add, show (0x800#64).toNat = 2048 by decide, Nat.mod_eq_of_lt (by omega)]
  have hHigh : (high distance).toNat = (distance.toNat + 2048) / 4096 := by
    unfold high
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hAdd, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  have hLow : (low distance).toNat = distance.toNat % 4096 := rfl
  have hHighWord : (high distance ++ 0#12).toNat = (distance.toNat + 2048) / 4096 * 4096 := by
    rw [BitVec.toNat_append_eq_mul_add, hHigh]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
  have hHighSig : (high distance ++ 0#12).msb = false := by
    apply BitVec.msb_eq_false_iff_two_mul_lt.mpr
    rw [hHighWord]
    change 2 * ((distance.toNat + 2048) / 4096 * 4096) < 2 ^ 32
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_signExtend,
    BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_setWidth_of_le (by decide),
    hHighWord, hLow, hHighSig]
  cases hbl : (low distance).msb
  · have hlo := BitVec.msb_eq_false_iff_two_mul_lt.mp hbl
    rw [hLow] at hlo
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hv : (distance.toNat + 2048) / 4096 * 4096 + distance.toNat % 4096 = distance.toNat := by omega
    rw [hv, Nat.mod_eq_of_lt (by omega)]
  · have hlo := BitVec.msb_eq_true_iff_two_mul_ge.mp hbl
    rw [hLow] at hlo
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hv : (distance.toNat + 2048) / 4096 * 4096 + (distance.toNat % 4096 + (2^64 - 2^12)) =
      2^64 + distance.toNat := by omega
    rw [hv, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem forwardTarget (pc distance : BitVec 64) (h : distance < 0x7ffff800#64)
    (aligned : (pc + distance) &&& (~~~1#64) = pc + distance) :
    (pc + (high distance ++ 0#12).signExtend 64 + (low distance).signExtend 64) &&&
      (~~~1#64) = pc + distance := by
  rw [BitVec.add_assoc, signedParts distance h, aligned]

theorem mainnetRunnerWords :
    auipc (BitVec.ofNat 64 (801888 - 208 - 98)) = 0x000c4097#32 ∧
    jalr (BitVec.ofNat 64 (801888 - 208 - 98)) = 0xb2e080e7#32 := by decide

theorem minimalRunnerWords :
    auipc (BitVec.ofNat 64 (791264 - 208 - 98)) = 0x000c1097#32 ∧
    jalr (BitVec.ofNat 64 (791264 - 208 - 98)) = 0x1ae080e7#32 := by decide

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64 Lantern.Proofs.RISCV64.Helpers

private theorem reject {n : Nat} {v w : BitVec n}
    (h : v.extractLsb' 0 7 ≠ w.extractLsb' 0 7) : (v == w) = false := by
  cases hvw : v == w
  · rfl
  · have heq := beq_iff_eq.mp hvw
    subst w
    exact False.elim (h rfl)

private theorem hiRejectZicbop (imm : BitVec 20) :
    ((imm ++ 0x097#12).extractLsb' 0 15 == 24595#15) = false := by
  apply reject
  rw [BitVec.extractLsb'_extractLsb'_of_le (by decide)]
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem hiRejectNtl (imm : BitVec 20) :
    ((imm ++ 0x097#12).extractLsb' 0 20 == 51#20) = false := by
  apply reject
  rw [BitVec.extractLsb'_extractLsb'_of_le (by decide)]
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem lowRejectZicbop (imm : BitVec 12) :
    ((imm ++ 0x080e7#20).extractLsb' 0 15 == 24595#15) = false := by
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem lowRejectNtl (imm : BitVec 12) :
    ((imm ++ 0x080e7#20).extractLsb' 0 20 == 51#20) = false := by
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem lowRejectLpad (imm : BitVec 12) :
    ((imm ++ 0x080e7#20).extractLsb' 0 12 == 23#12) = false := by
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem hiRejectPause (imm : BitVec 20) :
    ((imm ++ 0x097#12 : BitVec (20 + 12)) == BitVec.ofNat (20 + 12) 0x0100000f) = false := by
  apply reject
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem lowRejectPause (imm : BitVec 12) :
    ((imm ++ 0x080e7#20 : BitVec (12 + 20)) == BitVec.ofNat (12 + 20) 0x0100000f) = false := by
  apply reject
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem hiRejectLpad (imm : BitVec 20) :
    ((imm ++ 0x097#12).extractLsb' 0 12 == 23#12) = false := by
  rw [BitVec.extractLsb'_append_eq_right]
  decide

private theorem hiHead (imm : BitVec 20) : (imm ++ 0x097#12).extractLsb' 0 7 = 0x17#7 := by
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem hiReg (imm : BitVec 20) : (imm ++ 0x097#12).extractLsb' 7 5 = 1#5 := by
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem hiImm (imm : BitVec 20) : (imm ++ 0x097#12).extractLsb' 12 20 = imm :=
  BitVec.extractLsb'_append_eq_left

private theorem lowHead (imm : BitVec 12) : (imm ++ 0x080e7#20).extractLsb' 0 7 = 0x67#7 := by
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem lowDest (imm : BitVec 12) : (imm ++ 0x080e7#20).extractLsb' 7 5 = 1#5 := by
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem lowMode (imm : BitVec 12) : (imm ++ 0x080e7#20).extractLsb' 12 3 = 0#3 := by
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem lowSrc (imm : BitVec 12) : (imm ++ 0x080e7#20).extractLsb' 15 5 = 1#5 := by
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem lowImm (imm : BitVec 12) : (imm ++ 0x080e7#20).extractLsb' 20 12 = imm :=
  BitVec.extractLsb'_append_eq_left

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem decodeHigh (imm : BitVec 20) (m : SailMachine) (hb : BareMachine m) :
    (ext_decode (imm ++ 0x097#12)).run m =
      .ok (.Make_instruction_U (.UTYPE (imm, .Regidx 1#5, .AUIPC))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb,
    Nat.reduceSub, Nat.reduceAdd, hiHead, hiReg, hiImm,
    hiRejectZicbop, hiRejectNtl, hiRejectPause, hiRejectLpad,
    Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem decodeLow (imm : BitVec 12) (m : SailMachine) (hb : BareMachine m) :
    (ext_decode (imm ++ 0x080e7#20)).run m =
      .ok (.Make_instruction_J (.JALR (imm, .Regidx 1#5, .Regidx 1#5))) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb,
    Nat.reduceSub, Nat.reduceAdd, lowHead, lowDest, lowMode, lowSrc, lowImm,
    lowRejectZicbop, lowRejectNtl, lowRejectLpad, lowRejectPause,
    Bool.and_false, Bool.false_eq_true, ite_false, ite_true]


end Lantern.RISCV64.lantern_deposit_tree_root.Relocation

/-! The two forward-call parameters and the exact linked text ranges. Code loaded outside the
    three executed images is irrelevant to the memory-equality premise. -/
namespace Lantern.RISCV64.lantern_deposit_tree_root.LinkedImage

open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.SailData

def callerSize : Nat := 198
def e1Offset : Nat := 208
def e1Size : Nat := 112
def shaImageSize : Nat := 1344

def textSize (shaOffset : Nat) : Nat := shaOffset + shaImageSize

def linkable (shaOffset : Nat) : Prop :=
  e1Offset + e1Size ≤ shaOffset ∧ shaOffset % 8 = 0 ∧ shaOffset - (e1Offset + 98) < 0x7ffff800

def shaDistance (shaOffset : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (shaOffset - (e1Offset + 98))

def rawCallerBytes : List (BitVec 8) :=
  Models.RISCV64.lantern_deposit_tree_root.bytes0.data.toList.map UInt8.toBitVec

def patch32 (bs : List (BitVec 8)) (off : Nat) (w : BitVec 32) : List (BitVec 8) :=
  (((bs.set off (w.extractLsb' 0 8))
    |>.set (off + 1) (w.extractLsb' 8 8))
    |>.set (off + 2) (w.extractLsb' 16 8))
    |>.set (off + 3) (w.extractLsb' 24 8)

/-- The caller's trailing alignment bytes are verified by the linked-image checker. The aligned
    four-byte fetch of the final compressed return reads the first two of them. -/
def patchedCallerBytes : List (BitVec 8) :=
  let bs := rawCallerBytes ++ [0x13#8, 0#8, 0#8, 0#8, 0x13#8, 0#8, 0#8, 0#8, 1#8, 0#8]
  let bs := patch32 bs 0x42 0x00031463#32
  let bs := patch32 bs 0x50 0x084080e7#32
  let bs := patch32 bs 0x6e 0x066080e7#32
  let bs := patch32 bs 0x8c 0xfa5be3e3#32
  patch32 bs 0xa6 0x02e080e7#32

def rawE1Bytes : List (BitVec 8) :=
  Models.RISCV64.lantern_e1_hash2.bytes0.data.toList.map UInt8.toBitVec

def patchedE1Bytes (shaOffset : Nat) : List (BitVec 8) :=
  let dist := shaDistance shaOffset
  let bs := patch32 rawE1Bytes 98 (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.auipc dist)
  patch32 bs 102 (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.jalr dist)

def frontBytes (shaOffset : Nat) : List (BitVec 8) :=
  patchedCallerBytes ++ patchedE1Bytes shaOffset

set_option maxRecDepth 4096 in
theorem patchedCallerBytes_length : patchedCallerBytes.length = e1Offset := by decide

set_option maxRecDepth 4096 in
theorem patchedE1Bytes_length (shaOffset : Nat) : (patchedE1Bytes shaOffset).length = e1Size := by
  simp only [patchedE1Bytes, patch32, List.length_set, rawE1Bytes, List.length_map, Array.length_toList]
  decide

theorem frontBytes_length (shaOffset : Nat) : (frontBytes shaOffset).length = e1Offset + e1Size := by
  simp only [frontBytes, List.length_append, patchedCallerBytes_length, patchedE1Bytes_length]

structure CodeLoaded (base : Addr) (shaOffset : Nat) (mem : Lantern.Reference.Memory) : Prop where
  front : ∀ i, i < e1Offset + e1Size →
    mem (base + BitVec.ofNat 64 i) = (frontBytes shaOffset)[i]!
  sha : ∀ i, i < shaImageSize →
    mem (base + BitVec.ofNat 64 (shaOffset + i)) = Crypto.RISCV64.image[i]!.toBitVec

theorem CodeLoaded.congr {base : Addr} {shaOffset : Nat} {before after : Lantern.Reference.Memory}
    (load : CodeLoaded base shaOffset before)
    (same : ∀ i, i < textSize shaOffset → after (base + BitVec.ofNat 64 i) = before (base + BitVec.ofNat 64 i))
    (link : linkable shaOffset) :
    CodeLoaded base shaOffset after := by
  constructor
  · intro i hi
    rw [same i (by have h := link.1; unfold textSize; omega)]
    exact load.front i hi
  · intro i hi
    rw [same (shaOffset + i) (by unfold textSize; omega)]
    exact load.sha i hi

def byteAtFront (shaOffset i : Nat) : BitVec 8 := (frontBytes shaOffset)[i]!

def halfAtFront (shaOffset i : Nat) : BitVec 16 :=
  byteAtFront shaOffset (i + 1) ++ byteAtFront shaOffset i

def wordAtFront (shaOffset i : Nat) : BitVec 32 :=
  (((byteAtFront shaOffset (i + 3)).append (byteAtFront shaOffset (i + 2))).append
    (byteAtFront shaOffset (i + 1))).append (byteAtFront shaOffset i)

theorem byteAtFront_caller {shaOffset i : Nat} (h : i < e1Offset) :
    byteAtFront shaOffset i = patchedCallerBytes[i]! := by
  have h' : i < patchedCallerBytes.length := by rw [patchedCallerBytes_length]; exact h
  unfold byteAtFront frontBytes
  rw [getElem!_pos (patchedCallerBytes ++ patchedE1Bytes shaOffset) _ (by
    simp only [List.length_append]; omega), getElem!_pos patchedCallerBytes i h']
  exact List.getElem_append_left h'

def wordOf (bytes : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  (((bytes[i + 3]!).append bytes[i + 2]!).append bytes[i + 1]!).append bytes[i]!

theorem wordAtFront_caller {shaOffset i : Nat} (h : i + 3 < e1Offset) :
    wordAtFront shaOffset i = wordOf patchedCallerBytes i := by
  simp only [wordAtFront, wordOf, byteAtFront_caller h,
    byteAtFront_caller (show i + 2 < e1Offset by omega),
    byteAtFront_caller (show i + 1 < e1Offset by omega),
    byteAtFront_caller (show i < e1Offset by omega)]

set_option maxRecDepth 4096 in
theorem actualCallerCalls (shaOffset : Nat) :
    wordAtFront shaOffset 0x50 = 0x084080e7#32 ∧
    wordAtFront shaOffset 0x6e = 0x066080e7#32 ∧
    wordAtFront shaOffset 0xa6 = 0x02e080e7#32 := by
  simp only [wordAtFront_caller (i := 0x50) (by decide),
    wordAtFront_caller (i := 0x6e) (by decide),
    wordAtFront_caller (i := 0xa6) (by decide)]
  decide

private theorem wordOfBytes (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append (w.extractLsb' 8 8)).append
      (w.extractLsb' 0 8) = w := by
  change (((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8) ++
    w.extractLsb' 0 8 : BitVec 32) = w
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_eq_self]

theorem byteAtFront_e1 {shaOffset i : Nat} (h : i < e1Size) :
    byteAtFront shaOffset (e1Offset + i) = (patchedE1Bytes shaOffset)[i]! := by
  have h' : i < (patchedE1Bytes shaOffset).length := by rw [patchedE1Bytes_length]; exact h
  have hLen := patchedCallerBytes_length
  unfold byteAtFront frontBytes
  rw [getElem!_pos (patchedCallerBytes ++ patchedE1Bytes shaOffset) _ (by
    simp only [List.length_append]; omega), getElem!_pos (patchedE1Bytes shaOffset) i h']
  rw [List.getElem_append_right (by omega)]
  simp only [hLen, Nat.add_sub_cancel_left]

theorem wordAtFront_e1 {shaOffset i : Nat} (h : i + 3 < e1Size) :
    wordAtFront shaOffset (e1Offset + i) = wordOf (patchedE1Bytes shaOffset) i := by
  simp only [wordAtFront, wordOf, Nat.add_assoc, byteAtFront_e1 h,
    byteAtFront_e1 (show i + 2 < e1Size by omega), byteAtFront_e1 (show i + 1 < e1Size by omega),
    byteAtFront_e1 (show i < e1Size by omega)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem actualE1Calls (shaOffset : Nat) :
    wordAtFront shaOffset (e1Offset + 98) = Lantern.RISCV64.lantern_deposit_tree_root.Relocation.auipc (shaDistance shaOffset) ∧
    wordAtFront shaOffset (e1Offset + 102) = Lantern.RISCV64.lantern_deposit_tree_root.Relocation.jalr (shaDistance shaOffset) := by
  simp only [wordAtFront_e1 (i := 98) (by decide), wordAtFront_e1 (i := 102) (by decide)]
  constructor
  · exact wordOfBytes (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.auipc (shaDistance shaOffset))
  · exact wordOfBytes (Lantern.RISCV64.lantern_deposit_tree_root.Relocation.jalr (shaDistance shaOffset))

end Lantern.RISCV64.lantern_deposit_tree_root.LinkedImage

namespace Lantern.RISCV64.lantern_deposit_tree_root

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference

open LinkedImage

variable {shaOffset : Nat}

/-- The root and E1 are adjacent, and SHA occupies a separately loaded range. -/
structure CodePlaced (base : Addr) (shaOffset : Nat) : Prop where
  full : RAMWindow base (textSize shaOffset)
  link : linkable shaOffset

theorem CodePlaced.front {base : Addr} (h : CodePlaced base shaOffset) :
    RAMWindow base (e1Offset + e1Size) := by
  have hsize := h.link.1
  have hspan : 0 + (e1Offset + e1Size) ≤ textSize shaOffset := by unfold textSize; omega
  simpa only [BitVec.add_zero] using h.full.offset (k := 0) (size := e1Offset + e1Size) hspan

def fetchWidth (off : Nat) : Nat := if off % 4 = 0 then 4 else 2


/-! ### Caller instruction abbreviations and decoder checks -/

abbrev i00 : instruction := .Make_instruction_C (.C_ADDI16SP 0x34#6)
abbrev i01 : instruction := .Make_instruction_C (.C_SDSP (0x0c#6, .Regidx 1#5))
abbrev i02 : instruction := .Make_instruction_C (.C_SDSP (0x0d#6, .Regidx 9#5))
abbrev i03 : instruction := .Make_instruction_C (.C_SDSP (0x0e#6, .Regidx 18#5))
abbrev i04 : instruction := .Make_instruction_C (.C_SDSP (0x0f#6, .Regidx 19#5))
abbrev i05 : instruction := .Make_instruction_C (.C_SDSP (0x10#6, .Regidx 20#5))
abbrev i06 : instruction := .Make_instruction_C (.C_SDSP (0x11#6, .Regidx 21#5))
abbrev i07 : instruction := .Make_instruction_C (.C_SDSP (0x12#6, .Regidx 22#5))
abbrev i08 : instruction := .Make_instruction_C (.C_SDSP (0x13#6, .Regidx 23#5))
abbrev i09 : instruction := .Make_instruction_C (.C_SDSP (0x14#6, .Regidx 24#5))
abbrev i10 : instruction := .Make_instruction_C (.C_SDSP (0x15#6, .Regidx 25#5))
abbrev i11 : instruction := .Make_instruction_C (.C_SDSP (0x16#6, .Regidx 26#5))
abbrev i12 : instruction := .Make_instruction_C (.C_MV (.Regidx 18#5, .Regidx 10#5))
abbrev i13 : instruction := .Make_instruction_C (.C_MV (.Regidx 19#5, .Regidx 11#5))
abbrev i14 : instruction := .Make_instruction_C (.C_SDSP (0x00#6, .Regidx 0#5))
abbrev i15 : instruction := .Make_instruction_C (.C_SDSP (0x01#6, .Regidx 0#5))
abbrev i16 : instruction := .Make_instruction_C (.C_SDSP (0x02#6, .Regidx 0#5))
abbrev i17 : instruction := .Make_instruction_C (.C_SDSP (0x03#6, .Regidx 0#5))
abbrev i18 : instruction := .Make_instruction_C (.C_SDSP (0x04#6, .Regidx 0#5))
abbrev i19 : instruction := .Make_instruction_C (.C_SDSP (0x05#6, .Regidx 0#5))
abbrev i20 : instruction := .Make_instruction_C (.C_SDSP (0x06#6, .Regidx 0#5))
abbrev i21 : instruction := .Make_instruction_C (.C_SDSP (0x07#6, .Regidx 0#5))
abbrev i22 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 18#5, .Regidx 20#5, false, 8))
abbrev i23 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 23#5))
abbrev i24 : instruction := .Make_instruction_S (.SHIFTIOP (5#6, .Regidx 23#5, .Regidx 5#5, .SLLI))
abbrev i25 : instruction := .Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 18#5, .Regidx 10#5, .ADD))
abbrev i26 : instruction := .Make_instruction_C (.C_ADDI (8#6, .Regidx 10#5))
abbrev i27 : instruction := .Make_instruction_C (.C_MV (.Regidx 11#5, .Regidx 2#5))
abbrev i28 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 20#5, .Regidx 6#5, .ANDI))
abbrev i29 : instruction := .Make_instruction_B (.BTYPE (8#13, .Regidx 0#5, .Regidx 6#5, .BNE))
abbrev i30 : instruction := .Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 2#5))
abbrev i31 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 8#8))
abbrev i32 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 0x10#8))
abbrev i33 : instruction := .Make_instruction_U (.UTYPE (0#20, .Regidx 1#5, .AUIPC))
abbrev i34 : instruction := .Make_instruction_J (.JALR (0x084#12, .Regidx 1#5, .Regidx 1#5))
abbrev i35 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 2#3, 8#8))
abbrev i36 : instruction := .Make_instruction_C (.C_MV (.Regidx 11#5, .Regidx 10#5))
abbrev i37 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 4#3, 0x10#8))
abbrev i38 : instruction := .Make_instruction_U (.UTYPE (0#20, .Regidx 1#5, .AUIPC))
abbrev i39 : instruction := .Make_instruction_J (.JALR (0x066#12, .Regidx 1#5, .Regidx 1#5))
abbrev i40 : instruction := .Make_instruction_S (.SHIFTIOP (1#6, .Regidx 20#5, .Regidx 20#5, .SRLI))
abbrev i41 : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 23#5))
abbrev i42 : instruction := .Make_instruction_I (.ITYPE (0x020#12, .Regidx 0#5, .Regidx 5#5, .ADDI))
abbrev i43 : instruction := .Make_instruction_B (.BTYPE (0x1fa6#13, .Regidx 5#5, .Regidx 23#5, .BLTU))
abbrev i44 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 18#5, .Regidx 5#5, false, 8))
abbrev i45 : instruction := .Make_instruction_C (.C_SDSP (0x08#6, .Regidx 5#5))
abbrev i46 : instruction := .Make_instruction_C (.C_SDSP (0x09#6, .Regidx 0#5))
abbrev i47 : instruction := .Make_instruction_C (.C_SDSP (0x0a#6, .Regidx 0#5))
abbrev i48 : instruction := .Make_instruction_C (.C_SDSP (0x0b#6, .Regidx 0#5))
abbrev i49 : instruction := .Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 2#5))
abbrev i50 : instruction := .Make_instruction_C (.C_ADDI4SPN (.Cregidx 3#3, 16#8))
abbrev i51 : instruction := .Make_instruction_C (.C_MV (.Regidx 12#5, .Regidx 19#5))
abbrev i52 : instruction := .Make_instruction_U (.UTYPE (0#20, .Regidx 1#5, .AUIPC))
abbrev i53 : instruction := .Make_instruction_J (.JALR (0x02e#12, .Regidx 1#5, .Regidx 1#5))
abbrev i54 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
abbrev i55 : instruction := .Make_instruction_C (.C_LDSP (0x0c#6, .Regidx 1#5))
abbrev i56 : instruction := .Make_instruction_C (.C_LDSP (0x0d#6, .Regidx 9#5))
abbrev i57 : instruction := .Make_instruction_C (.C_LDSP (0x0e#6, .Regidx 18#5))
abbrev i58 : instruction := .Make_instruction_C (.C_LDSP (0x0f#6, .Regidx 19#5))
abbrev i59 : instruction := .Make_instruction_C (.C_LDSP (0x10#6, .Regidx 20#5))
abbrev i60 : instruction := .Make_instruction_C (.C_LDSP (0x11#6, .Regidx 21#5))
abbrev i61 : instruction := .Make_instruction_C (.C_LDSP (0x12#6, .Regidx 22#5))
abbrev i62 : instruction := .Make_instruction_C (.C_LDSP (0x13#6, .Regidx 23#5))
abbrev i63 : instruction := .Make_instruction_C (.C_LDSP (0x14#6, .Regidx 24#5))
abbrev i64 : instruction := .Make_instruction_C (.C_LDSP (0x15#6, .Regidx 25#5))
abbrev i65 : instruction := .Make_instruction_C (.C_LDSP (0x16#6, .Regidx 26#5))
abbrev i66 : instruction := .Make_instruction_C (.C_ADDI16SP 0x0c#6)
abbrev i67 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem regidx_bne (a b : BitVec 5) :
    (LeanRV64D.regidx.Regidx a != LeanRV64D.regidx.Regidx b) = (a != b) := rfl

abbrev copyLoad0 : instruction := .Make_instruction_C (.C_LDSP (8#6, .Regidx 5#5))
abbrev copyLoad1 : instruction := .Make_instruction_C (.C_LDSP (9#6, .Regidx 6#5))
abbrev copyLoad2 : instruction := .Make_instruction_C (.C_LDSP (10#6, .Regidx 7#5))
abbrev copyLoad3 : instruction := .Make_instruction_C (.C_LDSP (11#6, .Regidx 28#5))

abbrev copyNode0 : instruction := .Make_instruction_C (.C_SDSP (0#6, .Regidx 5#5))
abbrev copyNode1 : instruction := .Make_instruction_C (.C_SDSP (1#6, .Regidx 6#5))
abbrev copyNode2 : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 7#5))
abbrev copyNode3 : instruction := .Make_instruction_C (.C_SDSP (3#6, .Regidx 28#5))

abbrev copyZero0 : instruction := .Make_instruction_C (.C_SDSP (4#6, .Regidx 5#5))
abbrev copyZero1 : instruction := .Make_instruction_C (.C_SDSP (5#6, .Regidx 6#5))
abbrev copyZero2 : instruction := .Make_instruction_C (.C_SDSP (6#6, .Regidx 7#5))
abbrev copyZero3 : instruction := .Make_instruction_C (.C_SDSP (7#6, .Regidx 28#5))

theorem dec16_copy (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x6286#16).run m = .ok copyLoad0 m ∧
    (ext_decode_compressed 0x6326#16).run m = .ok copyLoad1 m ∧
    (ext_decode_compressed 0x63c6#16).run m = .ok copyLoad2 m ∧
    (ext_decode_compressed 0x6e66#16).run m = .ok copyLoad3 m ∧
    (ext_decode_compressed 0xe016#16).run m = .ok copyNode0 m ∧
    (ext_decode_compressed 0xe41a#16).run m = .ok copyNode1 m ∧
    (ext_decode_compressed 0xe81e#16).run m = .ok copyNode2 m ∧
    (ext_decode_compressed 0xec72#16).run m = .ok copyNode3 m ∧
    (ext_decode_compressed 0xf016#16).run m = .ok copyZero0 m ∧
    (ext_decode_compressed 0xf41a#16).run m = .ok copyZero1 m ∧
    (ext_decode_compressed 0xf81e#16).run m = .ok copyZero2 m ∧
    (ext_decode_compressed 0xfc72#16).run m = .ok copyZero3 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, LeanRV64D.Functions.xlen,
      LeanRV64D.zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend, regidx_bne,
      Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb])

theorem dec16_a (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x7131#16).run m = .ok i00 m ∧
    (ext_decode_compressed 0xf086#16).run m = .ok i01 m ∧
    (ext_decode_compressed 0xf4a6#16).run m = .ok i02 m ∧
    (ext_decode_compressed 0xf8ca#16).run m = .ok i03 m ∧
    (ext_decode_compressed 0xfcce#16).run m = .ok i04 m ∧
    (ext_decode_compressed 0xe152#16).run m = .ok i05 m ∧
    (ext_decode_compressed 0xe556#16).run m = .ok i06 m ∧
    (ext_decode_compressed 0xe95a#16).run m = .ok i07 m ∧
    (ext_decode_compressed 0xed5e#16).run m = .ok i08 m ∧
    (ext_decode_compressed 0xf162#16).run m = .ok i09 m ∧
    (ext_decode_compressed 0xf566#16).run m = .ok i10 m ∧
    (ext_decode_compressed 0xf96a#16).run m = .ok i11 m ∧
    (ext_decode_compressed 0x892a#16).run m = .ok i12 m ∧
    (ext_decode_compressed 0x89ae#16).run m = .ok i13 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, LeanRV64D.Functions.xlen,
      LeanRV64D.zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend, regidx_bne,
      Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb])

theorem dec16_b (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0xe002#16).run m = .ok i14 m ∧
    (ext_decode_compressed 0xe402#16).run m = .ok i15 m ∧
    (ext_decode_compressed 0xe802#16).run m = .ok i16 m ∧
    (ext_decode_compressed 0xec02#16).run m = .ok i17 m ∧
    (ext_decode_compressed 0xf002#16).run m = .ok i18 m ∧
    (ext_decode_compressed 0xf402#16).run m = .ok i19 m ∧
    (ext_decode_compressed 0xf802#16).run m = .ok i20 m ∧
    (ext_decode_compressed 0xfc02#16).run m = .ok i21 m ∧
    (ext_decode_compressed 0x4b81#16).run m = .ok i23 m ∧
    (ext_decode_compressed 0x0521#16).run m = .ok i26 m ∧
    (ext_decode_compressed 0x858a#16).run m = .ok i27 m ∧
    (ext_decode_compressed 0x850a#16).run m = .ok i30 m ∧
    (ext_decode_compressed 0x100c#16).run m = .ok i31 m ∧
    (ext_decode_compressed 0x0090#16).run m = .ok i32 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, LeanRV64D.Functions.xlen,
      LeanRV64D.zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend, regidx_bne,
      Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m hb])

theorem dec16_c (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x1008#16).run m = .ok i35 m ∧
    (ext_decode_compressed 0x85aa#16).run m = .ok i36 m ∧
    (ext_decode_compressed 0x0090#16).run m = .ok i37 m ∧
    (ext_decode_compressed 0x0b85#16).run m = .ok i41 m ∧
    (ext_decode_compressed 0xe096#16).run m = .ok i45 m ∧
    (ext_decode_compressed 0xe482#16).run m = .ok i46 m ∧
    (ext_decode_compressed 0xe882#16).run m = .ok i47 m ∧
    (ext_decode_compressed 0xec82#16).run m = .ok i48 m ∧
    (ext_decode_compressed 0x008c#16).run m = .ok i50 m ∧
    (ext_decode_compressed 0x864e#16).run m = .ok i51 m ∧
    (ext_decode_compressed 0x4501#16).run m = .ok i54 m ∧
    (ext_decode_compressed 0x6129#16).run m = .ok i66 m ∧
    (ext_decode_compressed 0x8082#16).run m = .ok i67 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, LeanRV64D.Functions.xlen,
      LeanRV64D.zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend, regidx_bne,
      Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m hb])

theorem dec16_d (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x7086#16).run m = .ok i55 m ∧
    (ext_decode_compressed 0x74a6#16).run m = .ok i56 m ∧
    (ext_decode_compressed 0x7946#16).run m = .ok i57 m ∧
    (ext_decode_compressed 0x79e6#16).run m = .ok i58 m ∧
    (ext_decode_compressed 0x6a0a#16).run m = .ok i59 m ∧
    (ext_decode_compressed 0x6aaa#16).run m = .ok i60 m ∧
    (ext_decode_compressed 0x6b4a#16).run m = .ok i61 m ∧
    (ext_decode_compressed 0x6bea#16).run m = .ok i62 m ∧
    (ext_decode_compressed 0x7c0a#16).run m = .ok i63 m ∧
    (ext_decode_compressed 0x7caa#16).run m = .ok i64 m ∧
    (ext_decode_compressed 0x7d4a#16).run m = .ok i65 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode_compressed encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, LeanRV64D.Functions.xlen,
      LeanRV64D.zero_extend, Sail.BitVec.zeroExtend, BitVec.zeroExtend, regidx_bne,
      Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec32_a (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00093a03#32).run m = .ok i22 m ∧
    (ext_decode 0x005b9293#32).run m = .ok i24 m ∧
    (ext_decode 0x00590533#32).run m = .ok i25 m ∧
    (ext_decode 0x001a7313#32).run m = .ok i28 m ∧
    (ext_decode 0x00031463#32).run m = .ok i29 m ∧
    (ext_decode 0x00000097#32).run m = .ok i33 m ∧
    (ext_decode 0x084080e7#32).run m = .ok i34 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem dec32_b (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x066080e7#32).run m = .ok i39 m ∧
    (ext_decode 0x001a5a13#32).run m = .ok i40 m ∧
    (ext_decode 0x02000293#32).run m = .ok i42 m ∧
    (ext_decode 0xfa5be3e3#32).run m = .ok i43 m ∧
    (ext_decode 0x00093283#32).run m = .ok i44 m ∧
    (ext_decode 0x02e080e7#32).run m = .ok i53 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl)

/-! ### `cpuStep`, `mkEvent`, `SailWalk`, and `SailWalk.unique` -/

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP imm) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (imm +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_SDSP (imm, .Regidx rs2)) =>
      { s with pc := (cpuAdvance s 2).pc,
               mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) }
  | .Make_instruction_C (.C_LDSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rsd)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI4SPN (rdc, nzimm)) =>
      let rd := match rdc with | .Cregidx c => BitVec.ofNat 5 (8 + c.toNat)
      cpuPut (cpuAdvance s 2) rd (s.reg 2#5 + (0#2 +++ (nzimm +++ 0#2)).zeroExtend 64)
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs2)
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 }
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)) =>
      { s with pc := (cpuAdvance s 4).pc,
               mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) }
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 &&& imm.signExtend 64)
  | .Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SLLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 <<< shamt.toNat)
  | .Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> shamt.toNat)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)) =>
      if s.reg rs1 ≠ s.reg rs2 then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64)
  | .Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd)) =>
      cpuPut { s with pc := (s.reg rs1 + imm.signExtend 64) &&& (~~~1#64) } rd (cpuAdvance s 4).pc
  | _ => s

def instrAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, false, width)) =>
      [⟨false, s.reg base + imm.signExtend 64, width.toNat⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx base, width)) =>
      [⟨true, s.reg base + imm.signExtend 64, width.toNat⟩]
  | .Make_instruction_C (.C_SDSP (imm, _)) =>
      [⟨true, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_LDSP (imm, _)) =>
      [⟨false, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | _ => []

def isRetInst : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx rs1)) => rs1 == 1#5
  | _ => false

def instrTarget (s : CPU) : instruction → Option Addr
  | .Make_instruction_J (.JALR (imm, .Regidx rs1, _)) =>
      some ((s.reg rs1 + imm.signExtend 64) &&& (~~~1#64))
  | _ => none

def mkEvent (s : CPU) (inst : instruction) : Event :=
  { pc := s.pc
    sp := s.reg 2#5
    accesses := instrAccesses s inst
    target := instrTarget s inst }

inductive SailWalk (eBase e1Base shaBase : Addr) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {inst : instruction} :
      s.pc ≠ e1Base →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = true →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk eBase e1Base shaBase m s m' (cpuStep s inst) [mkEvent s inst]
  | step {m m' mf : SailMachine} {s sf : CPU} {inst : instruction} {evs : List Event} :
      s.pc ≠ e1Base →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = false →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk eBase e1Base shaBase m' (cpuStep s inst) mf sf evs →
      SailWalk eBase e1Base shaBase m s mf sf (mkEvent s inst :: evs)
  | callE1 {m m1 mf : SailMachine} {s s1 sf : CPU} {evs1 evsPost : List Event} :
      s.pc = e1Base →
      Lantern.RISCV64.lantern_e1_hash2.SailWalk (shaBase - 112#64) shaBase m s m1 s1 evs1 →
      SailWalk eBase e1Base shaBase m1 s1 mf sf evsPost →
      SailWalk eBase e1Base shaBase m s mf sf (evs1 ++ evsPost)

theorem SailWalk.last' {eBase e1Base shaBase : Addr} {m m' : SailMachine} {s s1 : CPU} {inst : instruction}
    (hne : s.pc ≠ e1Base)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = true)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1) :
    SailWalk eBase e1Base shaBase m s m' s1 [mkEvent s inst] :=
  heq ▸ SailWalk.last hne hs hr (heq ▸ hag)

theorem SailWalk.step' {eBase e1Base shaBase : Addr} {m m' mf : SailMachine} {s s1 sf : CPU} {inst : instruction} {evs : List Event}
    (hne : s.pc ≠ e1Base)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = false)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1)
    (rest : SailWalk eBase e1Base shaBase m' s1 mf sf evs) :
    SailWalk eBase e1Base shaBase m s mf sf (mkEvent s inst :: evs) :=
  SailWalk.step hne hs hr (heq ▸ hag) (heq ▸ rest)

theorem SailWalk.unique {eBase e1Base shaBase : Addr}
    {m mf1 mf2 : SailMachine} {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : SailWalk eBase e1Base shaBase m s mf1 sf1 evs1)
    (w2 : SailWalk eBase e1Base shaBase m s mf2 sf2 evs2) :
    mf1 = mf2 ∧ sf1 = sf2 ∧ evs1 = evs2 := by
  induction w1 generalizing mf2 sf2 evs2 with
  | last hne1 hs1 hr1 _ =>
    cases w2 with
    | last _ hs2 _ _ => rw [hs1] at hs2; cases hs2; exact ⟨rfl, rfl, rfl⟩
    | step _ hs2 hr2 _ _ => rw [hs1] at hs2; cases hs2; exact absurd hr1 (by rw [hr2]; decide)
    | callE1 heq2 _ _ => exact absurd heq2 hne1
  | step hne1 hs1 hr1 _ rest1 ih =>
    cases w2 with
    | last _ hs2 hr2 _ => rw [hs1] at hs2; cases hs2; exact absurd hr2 (by rw [hr1]; decide)
    | step _ hs2 _ _ rest2 =>
      rw [hs1] at hs2; cases hs2
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩
    | callE1 heq2 _ _ => exact absurd heq2 hne1
  | callE1 heq1 we1 rest1 ih =>
    cases w2 with
    | last hne2 _ _ _ => exact absurd heq1 hne2
    | step hne2 _ _ _ _ => exact absurd heq1 hne2
    | callE1 _ we2 rest2 =>
      obtain ⟨hm, hs, he⟩ := Lantern.RISCV64.lantern_e1_hash2.SailWalk.unique we1 we2
      subst hm; subst hs; subst he
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩

/-! ### Fetch and Execution Step Helpers -/

theorem cpuPut_reg_eq (s : CPU) {d : Reg} (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]
  split
  · next h0 => exact absurd h0 hd
  · split
    · rfl
    · next hne => exact absurd rfl hne

theorem cpuPut_reg_ne (s : CPU) {d r : Reg} (hdr : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · have hr0' : ¬(r = 0) := hr0
    rw [ite_eq_right hr0', ite_eq_right hdr]

theorem pc_mod2_at {base : Addr} {off : Nat}
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hoff : off < textSize shaOffset) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hplaced.full.noWrap
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

theorem rvc_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base shaOffset s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + fetchWidth off ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : halfAtFront shaOffset off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧
    isRVC hw = true := by
  have hfront := hplaced.link.1
  have hfit2 : off + 2 ≤ e1Offset + e1Size := by unfold fetchWidth at hfit; split at hfit <;> omega
  have hpcNat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    have hno := hplaced.full.noWrap
    unfold textSize at hno
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hw2 : RAMWindow (base + BitVec.ofNat 64 off) 2 := hplaced.front.offset (k := off) (size := 2) hfit2
  have hw4 (ha : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true) :
      RAMWindow (base + BitVec.ofNat 64 off) 4 := by
    have hmod4 : off % 4 = 0 := by
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at ha
      let pc := base + BitVec.ofNat 64 off
      have ht : (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = (↑(pc.toNat % 4) : Int) :=
        (Int.ofNat_tmod pc.toNat 4).symm
      change (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at ha
      rw [ht] at ha
      have h4 : (base + BitVec.ofNat 64 off).toNat % 4 = 0 := Int.ofNat.inj ha
      rw [hpcNat] at h4
      omega
    exact hplaced.front.offset (k := off) (size := 4) (by simpa [fetchWidth, hmod4] using hfit)
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by unfold textSize; omega) hoff2, hw2, hw4,
    fun _ => canReadSpan_of_ramWindow _ 2 hw2, fun ha => canReadSpan_of_ramWindow _ 4 (hw4 ha), ?_, hrvc⟩
  rw [← hhw]
  exact Mem.readValue_code_2 s base (e1Offset + e1Size) (byteAtFront shaOffset) off hfit2 hload.front

theorem base_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base shaOffset s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    canReadSpan ramWindowPred s.pc 4 = true ∧
    canReadSpan ramWindowPred s.pc 2 = true ∧
    canReadSpan ramWindowPred (s.pc + 2#64) 2 = true ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hfront := hplaced.link.1
  have hw4 : RAMWindow (base + BitVec.ofNat 64 off) 4 := hplaced.front.offset (k := off) (size := 4) (by omega)
  have hw2a : RAMWindow (base + BitVec.ofNat 64 off) 2 := hplaced.front.offset (k := off) (size := 2) (by omega)
  have hw2b : RAMWindow (base + BitVec.ofNat 64 off + 2#64) 2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hplaced.front.offset (k := off + 2) (size := 2) (by omega)
  have hr4 : readValue s.mem (base + BitVec.ofNat 64 off) 4 = wordAtFront shaOffset off :=
    Mem.readValue_code_4 s base (e1Offset + e1Size) (byteAtFront shaOffset) off hfit hload.front
  have hr2 : readValue s.mem (base + BitVec.ofNat 64 off) 2 = halfAtFront shaOffset off :=
    Mem.readValue_code_2 s base (e1Offset + e1Size) (byteAtFront shaOffset) off (by omega) hload.front
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by unfold textSize; omega) hoff2, hw4,
    canReadSpan_of_ramWindow _ 4 hw4, canReadSpan_of_ramWindow _ 2 hw2a,
    canReadSpan_of_ramWindow _ 2 hw2b, hr4.trans hw, ?_⟩
  rw [hr2]; exact hnr

theorem step_rvc_gpr {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + fetchWidth off ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAtFront shaOffset off = hw) (hrvc : isRVC hw = true)
    (inst : instruction)
    (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) dst val))
    (hstep : cpuStep s inst = cpuPut (cpuAdvance s 2) dst val) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s agree board 2 inst expanded dst val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret,
    hb', hstep ▸ hag'⟩

theorem step_base_gpr {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (inst : instruction)
    (hdec : (ext_decode w).run m = .ok inst m)
    (dst : Reg) (val : Addr)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) dst val))
    (hstep : cpuStep s inst = cpuPut (cpuAdvance s 4) dst val) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 inst dst val hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 (fun _ => map4) (fun _ => map2a) (fun _ => map2b) w hread hnr' inst hdec hret,
    hb', hstep ▸ hag'⟩

private theorem ze9 (x : BitVec 9) : (zero_extend x : BitVec 12) = 0#3 +++ x := by revert x; decide
private theorem imm_sdsp_eq (imm : BitVec 6) :
    ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := by
  revert imm; decide
private theorem se10_12_64 (x : BitVec 10) : (x.signExtend 12).signExtend 64 = x.signExtend 64 := by
  revert x; decide
private theorem se6_12_64 (x : BitVec 6) : (x.signExtend 12).signExtend 64 = x.signExtend 64 := by
  revert x; decide
private theorem ze10_12_64 (x : BitVec 10) : (x.zeroExtend 12).signExtend 64 = (0#2 +++ x).zeroExtend 64 := by
  revert x; decide

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mask_lsb_zero (v : Addr) (hv : v.toNat % 2 = 0) :
    Sail.BitVec.update v 0 0#1 = v := by
  have h0 : v[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have hmaskBit : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmaskBit]

private theorem and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

theorem step_rvc_addi16sp {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + fetchWidth off ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAtFront shaOffset off = hw) (hrvc : isRVC hw = true) (imm : BitVec 6)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ADDI16SP imm)) m) :
    let inst := instruction.Make_instruction_C (.C_ADDI16SP imm)
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  let imm12 : BitVec 12 := (imm +++ 0#4).signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, exp, imm12, executeSupported, executeScalar, hsp, sign_extend, Sail.BitVec.signExtend]; rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 2#5 (s.reg 2#5 + (imm +++ 0#4).signExtend 64)) := by
    simpa [exp, imm12, se10_12_64] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) imm12 2#5 2#5 .ADDI
  exact step_rvc_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 hw hhw hrvc inst hdec exp 2#5 _ hexp hexec rfl

theorem step_rvc_li {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + fetchWidth off ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAtFront shaOffset off = hw) (hrvc : isRVC hw = true) (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m) :
    let inst := instruction.Make_instruction_C (.C_LI (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  let imm12 : BitVec 12 := imm.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx 0#5, .Regidx rd, .ADDI))
  have hz : zreg = .Regidx 0#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, exp, imm12, executeSupported, executeScalar, hz, sign_extend, Sail.BitVec.signExtend]; rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd (imm.signExtend 64)) := by
    have he := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) imm12 0#5 rd .ADDI
    simpa [exp, imm12, se6_12_64, CPU.reg] using he
  exact step_rvc_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 hw hhw hrvc inst hdec exp rd _ hexp hexec rfl

theorem step_rvc_addi {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + fetchWidth off ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAtFront shaOffset off = hw) (hrvc : isRVC hw = true) (imm : BitVec 6) (rsd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ADDI (imm, .Regidx rsd))) m) :
    let inst := instruction.Make_instruction_C (.C_ADDI (imm, .Regidx rsd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  let imm12 : BitVec 12 := imm.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx rsd, .Regidx rsd, .ADDI))
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, exp, imm12, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]; rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rsd (s.reg rsd + imm.signExtend 64)) := by
    simpa [exp, imm12, se6_12_64] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) imm12 rsd rsd .ADDI
  exact step_rvc_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 hw hhw hrvc inst hdec exp rsd _ hexp hexec rfl

private theorem creg2reg_eq (c : BitVec 3) :
    creg2reg_idx (.Cregidx c) = .Regidx (BitVec.ofNat 5 (8 + c.toNat)) := by
  apply congrArg regidx.Regidx; revert c; decide

private theorem addi4spn_imm_eq (nzimm : BitVec 8) :
    (0#2 +++ (nzimm +++ 0#2) : BitVec 12).signExtend 64 =
      (0#2 +++ (nzimm +++ 0#2) : BitVec 12).zeroExtend 64 := by
  revert nzimm; decide

theorem step_rvc_addi4spn {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + fetchWidth off ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAtFront shaOffset off = hw) (hrvc : isRVC hw = true) (c : BitVec 3) (nzimm : BitVec 8)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ADDI4SPN (.Cregidx c, nzimm))) m) :
    let inst := instruction.Make_instruction_C (.C_ADDI4SPN (.Cregidx c, nzimm))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  let rd : Reg := BitVec.ofNat 5 (8 + c.toNat)
  let imm12 : BitVec 12 := 0#2 +++ (nzimm +++ 0#2)
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx 2#5, .Regidx rd, .ADDI))
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, exp, imm12, executeSupported, executeScalar, hsp, creg2reg_eq]; rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd (s.reg 2#5 + (0#2 +++ (nzimm +++ 0#2)).zeroExtend 64)) := by
    simpa [exp, imm12, addi4spn_imm_eq nzimm] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) imm12 2#5 rd .ADDI
  exact step_rvc_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 hw hhw hrvc inst hdec exp rd _ hexp hexec rfl

theorem step_rvc_mv {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + fetchWidth off ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAtFront shaOffset off = hw) (hrvc : isRVC hw = true) (rd rs2 : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2))) m) :
    let inst := instruction.Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx 0#5, .Regidx rd, .ADD))
  have hz : zreg = .Regidx 0#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, exp, executeSupported, executeScalar, hz]; rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd (s.reg rs2)) := by
    simpa [exp, CPU.reg] using exec_RTYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) rs2 0#5 rd .ADD
  exact step_rvc_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 hw hhw hrvc inst hdec exp rd _ hexp hexec rfl

private theorem retire_load_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s bytes).pc, mem := store64Mem s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem step_rvc_sdsp {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + fetchWidth off ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAtFront shaOffset off = hw) (hrvc : isRVC hw = true) (imm : BitVec 6) (rs2 : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))) m)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  have himm : ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := imm_sdsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE ((0#3 +++ (imm +++ 0#3)), .Regidx rs2, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze9]; rfl
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_expanded m s agree board 2 inst rs2 2#5 (0#3 +++ (imm +++ 0#3))
    (by simpa only [himm] using hwin) (by simpa only [himm] using hal) hexp
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', ?_⟩
  simpa only [cpuStep, himm] using hag'

theorem step_rvc_ldsp {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + fetchWidth off ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAtFront shaOffset off = hw) (hrvc : isRVC hw = true) (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LDSP (imm, .Regidx rd))) m)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_C (.C_LDSP (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  have himm : ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := imm_sdsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD ((0#3 +++ (imm +++ 0#3)), .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze9]; rfl
  have hwin' : RAMWindow (s.reg 2#5 + (0#3 +++ (imm +++ 0#3)).signExtend 64) 8 := by
    simpa only [himm] using hwin
  obtain ⟨m', hret, hb', hag'⟩ := retire_load_8_expanded m s agree board 2 inst 2#5 rd (0#3 +++ (imm +++ 0#3))
    hwin' (by simpa only [himm] using hal) (canReadSpan_of_ramWindow _ 8 hwin') hexp
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', ?_⟩
  simpa only [cpuStep, himm] using hag'

theorem step_rvc_jr_ra {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + fetchWidth off ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAtFront shaOffset off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_JR (.Regidx 1#5))) m)
    (ht2 : (s.reg 1#5).toNat % 2 = 0) :
    let inst := instruction.Make_instruction_C (.C_JR (.Regidx 1#5))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hz : zreg = .Regidx 0#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, exp, executeSupported, executeScalar, hz]; rfl
  have hw0 : writeGpr (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc =
      setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5) := rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5)) := by
    have h := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
      (board.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
      (lookup_setNextPC m _) ht2
    simpa only [exp, hw0] using h
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s agree board 2 inst exp (s.reg 1#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', hag'⟩

private theorem retire_load_8_direct {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar 4 (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8)))).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst v) := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s 4) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexec, run_bind, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_store_8_direct {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)))).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s 4).pc, mem := store64Mem s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem step_base_load8 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) m)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_load_8_direct m s agree board rs1 rd imm hwin hal (canReadSpan_of_ramWindow _ 8 hwin)
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 (fun _ => map4) (fun _ => map2a) (fun _ => map2b) w hread hnr' inst hdec hret, hb', hag'⟩

theorem step_base_store8 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (imm : BitVec 12) (rs2 rs1 : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))) m)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  obtain ⟨m', hret, hb', hag'⟩ := retire_store_8_direct m s agree board rs2 rs1 imm hwin hal
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 (fun _ => map4) (fun _ => map2a) (fun _ => map2b) w hread hnr' inst hdec hret, hb', hag'⟩

theorem step_base_addi {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) m) :
    let inst := instruction.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) :=
  step_base_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 w hw hnr _ hdec rd _
    (exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) imm rs1 rd .ADDI) rfl

theorem step_base_andi {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI))) m) :
    let inst := instruction.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) :=
  step_base_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 w hw hnr _ hdec rd _
    (exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) imm rs1 rd .ANDI) rfl

theorem step_base_slli {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (shamt : BitVec 6) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SLLI))) m) :
    let inst := instruction.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SLLI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) :=
  step_base_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 w hw hnr _ hdec rd _
    (exec_SHIFTIOP (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) shamt rs1 rd .SLLI) rfl

theorem step_base_srli {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (shamt : BitVec 6) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI))) m) :
    let inst := instruction.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) :=
  step_base_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 w hw hnr _ hdec rd _
    (exec_SHIFTIOP (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) shamt rs1 rd .SRLI) rfl

theorem step_base_add {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (rs2 rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))) m) :
    let inst := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) :=
  step_base_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 w hw hnr _ hdec rd _
    (exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) rs2 rs1 rd .ADD) rfl

theorem step_base_auipc {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (imm : BitVec 20) (rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC))) m) :
    let inst := instruction.Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) rd imm
  exact step_base_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 w hw hnr inst hdec rd _ hexec rfl

theorem step_base_bne {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE))) m)
    (himm2 : (imm.signExtend 64).toNat % 2 = 0) :
    let inst := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) rs1 rs2 imm himm2 hmod2
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s agree board 4 inst
    (decide (s.reg rs1 ≠ s.reg rs2)) (s.pc + imm.signExtend 64)
    (by by_cases hne : s.reg rs1 ≠ s.reg rs2 <;> simp [hne] at hexec ⊢ <;> exact hexec)
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 (fun _ => map4) (fun _ => map2a) (fun _ => map2b) w hread hnr' inst hdec hret, hb', ?_⟩
  by_cases hne : s.reg rs1 ≠ s.reg rs2
  · dsimp only [inst, cpuStep]
    simp [hne] at hag' ⊢
    exact hag'
  · dsimp only [inst, cpuStep, cpuAdvance]
    simp [hne] at hag' ⊢
    exact hag'

theorem step_base_bltu {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))) m)
    (ht2 : (s.pc + imm.signExtend 64).toNat % 2 = 0) :
    let inst := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)).bare imm rs2 rs1 (access0_of_mod2 ht2)
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s agree board 4 inst
    (decide ((s.reg rs1).toNat < (s.reg rs2).toNat)) (s.pc + imm.signExtend 64)
    (by by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat <;> simp [hlt] at hexec ⊢ <;> exact hexec)
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 (fun _ => map4) (fun _ => map2a) (fun _ => map2b) w hread hnr' inst hdec hret, hb', ?_⟩
  by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat
  · dsimp only [inst, cpuStep]
    simp [hlt] at hag' ⊢
    exact hag'
  · dsimp only [inst, cpuStep, cpuAdvance]
    simp [hlt] at hag' ⊢
    exact hag'

private theorem run_JALR_imm (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg) (link : Addr) (hlink : m.regs.get? .nextPC = some link)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  have hMask := mask_lsb_zero (s.reg x + imm.signExtend 64) ht2
  have hJump := run_jump_to m (s.reg x + imm.signExtend 64) board.bare (access0_of_mod2 ht2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr]

theorem step_base_jalr {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base shaOffset) (hbase8 : base.toNat % 8 = 0) (hload : CodeLoaded base shaOffset s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ e1Offset + e1Size) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAtFront shaOffset off = w) (hnr : isRVC (halfAtFront shaOffset off) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd))) m)
    (ht2 : (s.reg rs1 + imm.signExtend 64).toNat % 2 = 0) :
    let inst := instruction.Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  let target := s.reg rs1 + imm.signExtend 64
  let link := (cpuAdvance s 4).pc
  let next := setNextPC m link
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have regsNext := agree.regs.next link
  have hexec := run_JALR_imm next s regsNext boardNext imm rs1 rd link (lookup_setNextPC m link) ht2
  let after := writeGpr (setNextPC next target) rd link
  have hmem : (cpuPut { s with pc := target } rd link).mem = s.mem := by
    unfold cpuPut writeRegCpu; split <;> rfl
  have hret : (retireScalar 4 inst).run m = .ok true (setPC after target) := by
    simp only [inst, retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, link, target] at hexec ⊢
    simp only [hexec, run_bind, run_pure]
    dsimp only [after]
    rw [run_tick_pc (writeGpr (setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.reg rs1 + imm.signExtend 64)) rd (cpuAdvance s 4).pc)
      (s.reg rs1 + imm.signExtend 64) (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  have hb' : ScalarBoard (setPC after target) :=
    board.of_system (((SystemRegistersAgree.setNextPC m link).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      ((SystemRegistersAgree.writeGpr (setNextPC next target) rd link).trans
        (SystemRegistersAgree.setPC after target)))
  have hag' : StateAgrees ramWindowPred (setPC after target) (cpuStep s inst) := by
    refine ⟨?_, ?_⟩
    · have hregsAfter := (RegistersAgree.put ((agree.regs.next link).next target) rd link).setPC target
      dsimp only [inst, cpuStep]; rw [and_not_one_eq_self _ ht2]
      by_cases hd : rd = 0#5 <;> simpa [cpuPut, writeRegCpu, hd, after, next, target, link] using hregsAfter
    · dsimp only [inst, cpuStep]; rw [and_not_one_eq_self _ ht2, hmem]
      exact agree.ram.of_mem_eq (by dsimp only [after, next]; simp [setPC, writeGpr]; split <;> rfl)
  exact ⟨setPC after target, stepScalar_base m _ s agree board hmod2 win4 (fun _ => map4) (fun _ => map2a) (fun _ => map2b) w hread hnr' inst hdec hret, hb', hag'⟩

end Lantern.RISCV64.lantern_deposit_tree_root

