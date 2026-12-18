import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_sha256_shortImage
import LanternReference.Sha256Short
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.RISCV64.CryptoCall

/-!
Formal `Lantern.Contract.Spec.Equal`, `PublicTrace`, and `NonVacuity` proofs for
`lantern_sha256_short` (`docs/reference/helpers.md`, Role L0, `phase0..gloas` ×
`mainnet`/`minimal`, calls `crypto_sha256`) on RISC-V RV64GC (`LeanRV64D`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_sha256_short

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_sha256_short
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.Sha256Short
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.CryptoCall

/-! ## Section 1: Relocated caller and pinned SHA-256 images -/

def codeSize : Nat := 60
def shaImageSize : Nat := 0x540

/-- The image span starts at the caller and ends after the linked callee. -/
def shaOffset (textSize : Nat) : Nat := textSize - shaImageSize

def shaAddress (e : Lantern.Proofs.RISCV64.Contract.Env) : Addr :=
  e.base + BitVec.ofNat 64 (shaOffset e.textBytes)

private def callHi (textSize : Nat) : BitVec 20 :=
  BitVec.ofNat 20 ((shaOffset textSize - 44 + 2048) / 4096)

private def callLo (textSize : Nat) : BitVec 12 :=
  BitVec.ofNat 12 (shaOffset textSize - 44)

private def callUWord (textSize : Nat) : BitVec 32 := callHi textSize ++ 0x097#12
private def callIWord (textSize : Nat) : BitVec 32 := callLo textSize ++ 0x080e7#20

def callDisp (textSize : Nat) : BitVec 64 :=
  (callHi textSize ++ 0#12).signExtend 64 + (callLo textSize).signExtend 64

private def witnessTextSize : Nat := 64 + 1344

variable {textSize : Nat}

set_option maxRecDepth 16384 in
private theorem sha_image_size : Crypto.RISCV64.image.size = shaImageSize := by decide

private theorem sha_code_end : Crypto.RISCV64.codeEnd = 0x416 := rfl

def rawCodeBytes : List (BitVec 8) :=
  bytes0.data.toList.map UInt8.toBitVec

private theorem rawCodeBytes_length : rawCodeBytes.length = codeSize := by decide

private def patch32 (bs : List (BitVec 8)) (off : Nat) (w : BitVec 32) : List (BitVec 8) :=
  (((bs.set off (w.extractLsb' 0 8))
    |>.set (off + 1) (w.extractLsb' 8 8))
    |>.set (off + 2) (w.extractLsb' 16 8))
    |>.set (off + 3) (w.extractLsb' 24 8)

private def patch16 (bs : List (BitVec 8)) (off : Nat) (hw : BitVec 16) : List (BitVec 8) :=
  (bs.set off (hw.extractLsb' 0 8)).set (off + 1) (hw.extractLsb' 8 8)

/-- Apply the compressed branch relocation and the unrelaxed direct call.
    The mapped bytes between the two routines are unrestricted. -/
def patchedCallerBytes (textSize : Nat) : List (BitVec 8) :=
  let b1 := patch16 rawCodeBytes 0x16 0xc989#16
  let b2 := patch32 b1 0x2c (callUWord textSize)
  patch32 b2 0x30 (callIWord textSize)

private theorem patchedCallerBytes_length (textSize : Nat) :
    (patchedCallerBytes textSize).length = codeSize := by
  simp only [patchedCallerBytes, patch32, patch16, List.length_set, rawCodeBytes_length]

structure CodeLoaded (base : Addr) (textSize : Nat) (mem : Lantern.Reference.Memory) : Prop where
  room : 64 + shaImageSize ≤ textSize
  caller : ∀ j, j < codeSize →
    mem (base + BitVec.ofNat 64 j) = (patchedCallerBytes textSize)[j]!
  sha : ∀ j, j < shaImageSize →
    mem (base + BitVec.ofNat 64 (shaOffset textSize + j)) = Crypto.RISCV64.image[j]!.toBitVec

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem bv_ofNat_add_one (off : Nat) :
    BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) := by
  simpa using bv_ofNat_add off 1

def expectedHalfAt (textSize off : Nat) : BitVec 16 :=
  (patchedCallerBytes textSize)[off + 1]! ++ (patchedCallerBytes textSize)[off]!

def expectedWordAt (textSize off : Nat) : BitVec 32 :=
  (patchedCallerBytes textSize)[off + 3]! ++ (patchedCallerBytes textSize)[off + 2]! ++
    (patchedCallerBytes textSize)[off + 1]! ++ (patchedCallerBytes textSize)[off]!

private theorem append4_eq (b3 b2 b1 b0 : BitVec 8) :
    ((b3.append b2).append b1).append b0 = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_toNat_eq; rfl

private theorem readValue2_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base textSize mem) (hfit : off + 2 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt textSize off := by
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  rw [readValue, readValue, h1,
    hload.caller off (by omega), hload.caller (off + 1) (by omega)]
  rfl

private theorem readValue4_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base textSize mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = expectedWordAt textSize off := by
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have h2 : base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have h3 : base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  rw [readValue, readValue, readValue, readValue, h1, h2, h3,
    hload.caller off (by omega), hload.caller (off + 1) (by omega),
    hload.caller (off + 2) (by omega), hload.caller (off + 3) (by omega), append4_eq]
  rfl

private theorem readValue2_of_word {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base textSize mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt textSize off :=
  readValue2_at hload (by omega)

/-! ## Section 2: Instruction Constants & Exact Sail Decodes -/

abbrev i00 : instruction := .Make_instruction_C (.C_ADDI16SP 0x37#6)
abbrev i02 : instruction := .Make_instruction_C (.C_SDSP (0x10#6, .Regidx 1#5))
abbrev i04 : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 3#3))
abbrev i06 : instruction := .Make_instruction_I (.ITYPE (0x018#12, .Regidx 11#5, .Regidx 5#5, .ADDI))
abbrev i0a : instruction := .Make_instruction_C (.C_SDSP (0x00#6, .Regidx 5#5))
abbrev i0c : instruction := .Make_instruction_C (.C_LI (0x18#6, .Regidx 5#5))
abbrev i0e : instruction := .Make_instruction_C (.C_SDSP (0x01#6, .Regidx 5#5))
abbrev i10 : instruction := .Make_instruction_C (.C_SDSP (0x02#6, .Regidx 11#5))
abbrev i12 : instruction := .Make_instruction_I (.ITYPE (0x018#12, .Regidx 2#5, .Regidx 6#5, .ADDI))
abbrev i16 : instruction := .Make_instruction_C (.C_BEQZ (0x09#8, .Cregidx 3#3))
abbrev i18 : instruction := .Make_instruction_L (.LOAD (0x000#12, .Regidx 10#5, .Regidx 7#5, true, 1))
abbrev i1c : instruction := .Make_instruction_C (.C_ADDI (0x01#6, .Regidx 10#5))
abbrev i1e : instruction := .Make_instruction_S (.STORE (0x000#12, .Regidx 7#5, .Regidx 6#5, 1))
abbrev i22 : instruction := .Make_instruction_C (.C_ADDI (0x01#6, .Regidx 6#5))
abbrev i24 : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 11#5))
abbrev i26 : instruction := .Make_instruction_C (.C_BNEZ (0xf9#8, .Cregidx 3#3))
abbrev i28 : instruction := .Make_instruction_C (.C_MV (.Regidx 10#5, .Regidx 2#5))
abbrev i2a : instruction := .Make_instruction_C (.C_MV (.Regidx 11#5, .Regidx 12#5))
abbrev i2c (t : Nat) : instruction := .Make_instruction_U (.UTYPE (callHi t, .Regidx 1#5, .AUIPC))
abbrev i30 (t : Nat) : instruction := .Make_instruction_J (.JALR (callLo t, .Regidx 1#5, .Regidx 1#5))
abbrev i34 : instruction := .Make_instruction_C (.C_LI (0x00#6, .Regidx 10#5))
abbrev i36 : instruction := .Make_instruction_C (.C_LDSP (0x10#6, .Regidx 1#5))
abbrev i38 : instruction := .Make_instruction_C (.C_ADDI16SP 0x09#6)
abbrev i3a : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

section LinkedWords

set_option linter.unusedSimpArgs false

private theorem hhalf_00 : expectedHalfAt textSize 0x00 = 0x7175#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_02 : expectedHalfAt textSize 0x02 = 0xe106#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_04 : expectedHalfAt textSize 0x04 = 0x618c#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_0a : expectedHalfAt textSize 0x0a = 0xe016#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_0c : expectedHalfAt textSize 0x0c = 0x42e1#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_0e : expectedHalfAt textSize 0x0e = 0xe416#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_10 : expectedHalfAt textSize 0x10 = 0xe82e#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_16 : expectedHalfAt textSize 0x16 = 0xc989#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_1c : expectedHalfAt textSize 0x1c = 0x0505#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_22 : expectedHalfAt textSize 0x22 = 0x0305#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_24 : expectedHalfAt textSize 0x24 = 0x15fd#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_26 : expectedHalfAt textSize 0x26 = 0xf9ed#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_28 : expectedHalfAt textSize 0x28 = 0x850a#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_2a : expectedHalfAt textSize 0x2a = 0x85b2#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_34 : expectedHalfAt textSize 0x34 = 0x4501#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_36 : expectedHalfAt textSize 0x36 = 0x608a#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_38 : expectedHalfAt textSize 0x38 = 0x6149#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hhalf_3a : expectedHalfAt textSize 0x3a = 0x8082#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem hword_06 : expectedWordAt textSize 0x06 = 0x01858293#32 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hword_12 : expectedWordAt textSize 0x12 = 0x01810313#32 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hword_18 : expectedWordAt textSize 0x18 = 0x00054383#32 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hword_1e : expectedWordAt textSize 0x1e = 0x00730023#32 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hword_2c :
    expectedWordAt textSize 0x2c = callUWord textSize := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp
private theorem hword_30 :
    expectedWordAt textSize 0x30 = callIWord textSize := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

private theorem hrvc_true (hw : BitVec 16)
    (h : hw = 0x7175#16 ∨ hw = 0xe106#16 ∨ hw = 0xe016#16 ∨ hw = 0x42e1#16 ∨
         hw = 0xe416#16 ∨ hw = 0xe82e#16 ∨ hw = 0xc989#16 ∨ hw = 0x0505#16 ∨
         hw = 0x0305#16 ∨ hw = 0x15fd#16 ∨ hw = 0xf9ed#16 ∨ hw = 0x850a#16 ∨
         hw = 0x85b2#16 ∨ hw = 0x4501#16 ∨ hw = 0x608a#16 ∨ hw = 0x6149#16 ∨
         hw = 0x8082#16) :
    isRVC hw = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hbase_06 : isRVC (expectedHalfAt textSize 0x06) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hbase_12 : isRVC (expectedHalfAt textSize 0x12) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hbase_18 : isRVC (expectedHalfAt textSize 0x18) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hbase_1e : isRVC (expectedHalfAt textSize 0x1e) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem hbase_2c : isRVC (expectedHalfAt textSize 0x2c) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  change Bool.not (((callUWord textSize).extractLsb' 8 8 ++
    (callUWord textSize).extractLsb' 0 8).extractLsb' 0 2 == 3#2) = false
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),
    BitVec.extractLsb'_extractLsb'_of_le (by decide)]
  unfold callUWord
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide
private theorem hbase_30 : isRVC (expectedHalfAt textSize 0x30) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, patchedCallerBytes,
    patch32, patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  change Bool.not (((callIWord textSize).extractLsb' 8 8 ++
    (callIWord textSize).extractLsb' 0 8).extractLsb' 0 2 == 3#2) = false
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),
    BitVec.extractLsb'_extractLsb'_of_le (by decide)]
  unfold callIWord
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

end LinkedWords

private theorem reg_dec (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_beq (r q : BitVec 5) : ((.Regidx r : regidx) == .Regidx q) = (r == q) := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

private theorem run_currentlyEnabled_zca (s : SailMachine)
    (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  have hc : (currentlyEnabled .Ext_C).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM, Functions.xlen, Functions.not, run_readRegister s hm]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_currentlyEnabled_zicfilp (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run s = .ok false s := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister s hs, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister s hp, hartSupports, run_andM]

set_option linter.unusedSimpArgs false in
private theorem dec16_part1 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x7175#16).run s = .ok i00 s ∧
    (ext_decode_compressed 0xe106#16).run s = .ok i02 s ∧
    (ext_decode_compressed 0xe016#16).run s = .ok i0a s ∧
    (ext_decode_compressed 0x42e1#16).run s = .ok i0c s ∧
    (ext_decode_compressed 0xe416#16).run s = .ok i0e s ∧
    (ext_decode_compressed 0xe82e#16).run s = .ok i10 s ∧
    (ext_decode_compressed 0xc989#16).run s = .ok i16 s ∧
    (ext_decode_compressed 0x0505#16).run s = .ok i1c s ∧
    (ext_decode_compressed 0x0305#16).run s = .ok i22 s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option linter.unusedSimpArgs false in
private theorem dec16_part2 (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x15fd#16).run s = .ok i24 s ∧
    (ext_decode_compressed 0xf9ed#16).run s = .ok i26 s ∧
    (ext_decode_compressed 0x850a#16).run s = .ok i28 s ∧
    (ext_decode_compressed 0x85b2#16).run s = .ok i2a s ∧
    (ext_decode_compressed 0x4501#16).run s = .ok i34 s ∧
    (ext_decode_compressed 0x608a#16).run s = .ok i36 s ∧
    (ext_decode_compressed 0x6149#16).run s = .ok i38 s ∧
    (ext_decode_compressed 0x8082#16).run s = .ok i3a s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_compressed_backwards _).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards, run_currentlyEnabled_zca s hm])

set_option linter.unusedSimpArgs false in
private theorem dec16_length (s : SailMachine) (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (ext_decode_compressed 0x618c#16).run s = .ok i04 s := by
  change (encdec_compressed_backwards _).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, reg_dec, decode_zero_reg, decode_reg_bne,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards,
    run_currentlyEnabled_zca s hm]

set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem dec32_all (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (ext_decode 0x01858293#32).run s = .ok i06 s ∧
    (ext_decode 0x01810313#32).run s = .ok i12 s ∧
    (ext_decode 0x00054383#32).run s = .ok i18 s ∧
    (ext_decode 0x00730023#32).run s = .ok i1e s := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    change (encdec_backwards _).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM_pure, run_orM_pure, run_andM, run_orM,
      reg_dec, decode_zero_reg, decode_reg_beq, decode_reg_bne, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb,
      encdec_bop_backwards, encdec_iop_backwards, encdec_uop_backwards,
      run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s hp hs])

private theorem extract_ne {w n : Nat} {x y : BitVec w}
    (hne : x.extractLsb' 0 n ≠ y.extractLsb' 0 n) : x ≠ y :=
  fun he => hne (congrArg (BitVec.extractLsb' 0 n) he)

private theorem lowField_ne {w hi n : Nat} {x : BitVec hi} {y : BitVec w}
    (total : Nat) (hn : n ≤ total) (hw : n ≤ w) {k : BitVec total}
    (hne : y.extractLsb' 0 n ≠ k.extractLsb' 0 n) :
    (x ++ y).extractLsb' 0 total ≠ k := by
  apply extract_ne (n := n)
  rw [BitVec.extractLsb'_extractLsb'_of_le (by omega),
      BitVec.extractLsb'_append_eq_of_add_le (by omega)]
  exact hne


set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_AUIPC (s : SailMachine) (board : ScalarBoard s) (imm : BitVec 20) :
    (ext_decode (imm ++ 0x097#12)).run s =
      .ok (.Make_instruction_U (.UTYPE (imm, .Regidx 1#5, .AUIPC))) s := by
  let w := (imm ++ 0x097#12)
  have n15 : w.extractLsb' 0 15 ≠ 0b110000000010011#15 :=
    lowField_ne 15 (n := 12) (by decide) (by decide) (by decide)
  have n20 : w.extractLsb' 0 20 ≠ 0x00033#20 :=
    lowField_ne 20 (n := 12) (by decide) (by decide) (by decide)
  have n32 : w ≠ 0x0100000f#32 := by
    apply extract_ne (n := 12)
    change (imm ++ 0x097#12).extractLsb' 0 12 ≠ _
    rw [BitVec.extractLsb'_append_eq_right]
    decide
  have h1 :
      (encdec_cbop_zicbop_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
        encdec_reg_backwards_matches (Sail.BitVec.extractLsb w 19 15) &&
        (Sail.BitVec.extractLsb w 14 0 == 0b110000000010011#15)) = false := by
    change (_ && (w.extractLsb' 0 15 == _)) = false
    rw [beq_eq_false_iff_ne.mpr n15, Bool.and_false]
  have h2 :
      (encdec_ntl_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
        ((Sail.BitVec.extractLsb w 31 25 == 0#7) &&
          (Sail.BitVec.extractLsb w 19 0 == 0x00033#20))) = false := by
    change (_ && (_ && (w.extractLsb' 0 20 == _))) = false
    rw [beq_eq_false_iff_ne.mpr n20, Bool.and_false, Bool.and_false]
  have pause : (w == 0x0100000f#32) = false := beq_eq_false_iff_ne.mpr n32
  have hop : Sail.BitVec.extractLsb w 6 0 = 0x17#7 := by
    change (imm ++ 0x097#12).extractLsb' 0 7 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have hrd : Sail.BitVec.extractLsb w 11 7 = 1#5 := by
    change (imm ++ 0x097#12).extractLsb' 7 5 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have himm : Sail.BitVec.extractLsb w 31 12 = imm :=
    BitVec.extractLsb'_append_eq_left
  change (encdec_backwards w).run s = _
  unfold encdec_backwards
  simp (config := {decide := true, maxSteps := 200000}) only
    [↓h1, ↓h2, ↓pause, ↓hop, ↓hrd, ↓himm,
     ↓run_bind, ↓run_pure, ↓run_andM, ↓run_andM_pure, ↓run_orM, ↓run_orM_pure, ↓run_map,
     ↓reduceIte, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
     run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s board.privilege board.security,
     encdec_uop_backwards_matches, encdec_reg_backwards_matches, encdec_uop_backwards,
     reg_dec, Sail.BitVec.extractLsb, BitVec.extractLsb, Functions.xlen]
  rfl


set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
theorem decode_JALR (s : SailMachine) (board : ScalarBoard s) (imm : BitVec 12) :
    (ext_decode (imm ++ 0x080e7#20)).run s =
      .ok (.Make_instruction_J (.JALR (imm, .Regidx 1#5, .Regidx 1#5))) s := by
  let w := (imm ++ 0x080e7#20)
  have n15 : w.extractLsb' 0 15 ≠ 0b110000000010011#15 :=
    lowField_ne 15 (n := 12) (by decide) (by decide) (by decide)
  have n20 : w.extractLsb' 0 20 ≠ 0x00033#20 :=
    lowField_ne 20 (n := 12) (by decide) (by decide) (by decide)
  have n32 : w ≠ 0x0100000f#32 := by
    apply extract_ne (n := 20)
    change (imm ++ 0x080e7#20).extractLsb' 0 20 ≠ _
    rw [BitVec.extractLsb'_append_eq_right]
    decide
  have h1 :
      (encdec_cbop_zicbop_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
        encdec_reg_backwards_matches (Sail.BitVec.extractLsb w 19 15) &&
        (Sail.BitVec.extractLsb w 14 0 == 0b110000000010011#15)) = false := by
    change (_ && (w.extractLsb' 0 15 == _)) = false
    rw [beq_eq_false_iff_ne.mpr n15, Bool.and_false]
  have h2 :
      (encdec_ntl_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
        ((Sail.BitVec.extractLsb w 31 25 == 0#7) &&
          (Sail.BitVec.extractLsb w 19 0 == 0x00033#20))) = false := by
    change (_ && (_ && (w.extractLsb' 0 20 == _))) = false
    rw [beq_eq_false_iff_ne.mpr n20, Bool.and_false, Bool.and_false]
  have pause : (w == 0x0100000f#32) = false := beq_eq_false_iff_ne.mpr n32
  have hop : Sail.BitVec.extractLsb w 6 0 = 0x67#7 := by
    change (imm ++ 0x080e7#20).extractLsb' 0 7 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have hrd : Sail.BitVec.extractLsb w 11 7 = 1#5 := by
    change (imm ++ 0x080e7#20).extractLsb' 7 5 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have himm : Sail.BitVec.extractLsb w 31 20 = imm :=
    BitVec.extractLsb'_append_eq_left
  have hrs : Sail.BitVec.extractLsb w 19 15 = 1#5 := by
    change (imm ++ 0x080e7#20).extractLsb' 15 5 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have hf : Sail.BitVec.extractLsb w 14 12 = 0#3 := by
    change (imm ++ 0x080e7#20).extractLsb' 12 3 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  change (encdec_backwards w).run s = _
  unfold encdec_backwards
  simp (config := {decide := true, maxSteps := 200000}) only
    [↓h1, ↓h2, ↓pause, ↓hop, ↓hrd, ↓himm, ↓hrs, ↓hf,
     ↓run_bind, ↓run_pure, ↓run_andM, ↓run_andM_pure, ↓run_orM, ↓run_orM_pure, ↓run_map,
     ↓reduceIte, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
     run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s board.privilege board.security,
     encdec_uop_backwards_matches, encdec_reg_backwards_matches, encdec_uop_backwards,
     reg_dec, Sail.BitVec.extractLsb, BitVec.extractLsb, Functions.xlen]
  rfl

/-- Both relocated call words decode on every scalar board. The AUIPC/JALR
    immediate fields may vary with each linked image. -/
theorem linkedCallDecodes (textSize : Nat) (s : SailMachine) (board : ScalarBoard s) :
    (ext_decode (expectedWordAt textSize 44)).run s = .ok (i2c textSize) s ∧
    (ext_decode (expectedWordAt textSize 48)).run s = .ok (i30 textSize) s := by
  rw [hword_2c, hword_30]
  exact ⟨decode_AUIPC s board (callHi textSize), decode_JALR s board (callLo textSize)⟩

/-! ## Section 3: Retire & Step Wrappers + Symbolic CPU Semantics -/

private theorem retire_gpr_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (val : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst val)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst val) ∧ SystemRegistersAgree m m' := by
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst val
  let m' := setPC written pc
  have hcpu : { cpuPut s dst val with pc := pc } = cpuPut (cpuAdvance s bytes) dst val := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst val).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc)

private theorem retire_gpr_expanded_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst val)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst val) ∧ SystemRegistersAgree m m' := by
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst val
  let m' := setPC written pc
  have hcpu : { cpuPut s dst val with pc := pc } = cpuPut (cpuAdvance s bytes) dst val := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst val).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc)

private theorem retire_branch_expanded_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (cond : Bool) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } ∧ SystemRegistersAgree m m' := by
  intro nextPC
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  by_cases hc : cond = true
  · subst hc
    let after := setNextPC next target
    refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexpand, run_bind, hexec, ite_true, run_pure]
      rw [run_tick_pc _ target (lookup_setNextPC next target)]
    · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target))
    · exact ((agree.regs.next fall).next target).setPC target
    · exact agree.ram.of_mem_eq rfl
    · exact ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target)
  · have hc' : cond = false := Bool.eq_false_iff.mpr hc
    subst hc'
    refine ⟨setPC next fall, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexpand, run_bind, hexec, Bool.false_eq_true, ite_false, run_pure]
      rw [run_tick_pc _ fall (lookup_setNextPC m fall)]
    · exact board.of_system ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setPC next fall))
    · exact (agree.regs.next fall).setPC fall
    · exact agree.ram.of_mem_eq rfl
    · exact (SystemRegistersAgree.setNextPC m fall).trans (SystemRegistersAgree.setPC next fall)

private theorem retire_jump_expanded_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := target } ∧ SystemRegistersAgree m m' := by
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  let after := writeGpr (setNextPC next target) 0#5 fall
  have hafter : after = setNextPC next target := by simp [after, writeGpr]
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    rw [show writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc = after from hafter.symm]
    rw [run_tick_pc after target (by rw [hafter]; exact lookup_setNextPC next target)]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
      (SystemRegistersAgree.setNextPC next target)).trans (hafter ▸ SystemRegistersAgree.setPC (setNextPC next target) target))
  · exact hafter ▸ ((agree.regs.next fall).next target).setPC target
  · exact agree.ram.of_mem_eq (by rw [hafter]; rfl)
  · exact ((SystemRegistersAgree.setNextPC m fall).trans
      (SystemRegistersAgree.setNextPC next target)).trans
        (hafter ▸ SystemRegistersAgree.setPC (setNextPC next target) target)

private theorem retire_store_byte_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base src : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 8
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 1)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨hexec, hboard', hram'⟩ :=
    execute_STORE1_RAM next s base src imm boardNext regsNext ramNext win
  let written := putByte next a.toNat v
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [putByte_regs]; exact lookup_setNextPC m _)]
  · exact hboard'.of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨(regsNext.setPC pc).pc, (regsNext.setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl
  · intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (SystemRegistersAgree.setNextPC m pc r hr)

private theorem retire_load_byte {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 1 = true) :
    let a := s.reg base + imm.signExtend 64
    let v : Addr := (s.mem a).zeroExtend 64
    ∃ m', (retireScalar 4 (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, true, 1)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst v) ∧ SystemRegistersAgree m m' :=
  retire_gpr_system m s agree board 4 (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, true, 1))) dst _
    (execute_LOAD1_RAM (setNextPC m (cpuAdvance s 4).pc) s base dst imm true
      (board.of_system (SystemRegistersAgree.setNextPC m _)) (agree.regs.next _)
      (agree.ram.of_mem_eq rfl) win allowed)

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
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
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
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩, ?_⟩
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
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)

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
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl
  · intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans
      ((congrArg (fun regs => regs.get? r) hregs).trans
        (SystemRegistersAgree.setNextPC m pc r hr))

private theorem exec_RTYPE_ADD_zreg (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (src dst : Reg) :
    (executeSupported (.Make_instruction_R (.RTYPE (.Regidx src, .Regidx 0#5, .Regidx dst, .ADD)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (s.reg src)) := by
  change (execute_RTYPE (.Regidx src) (.Regidx 0#5) (.Regidx dst) .ADD).run m = _
  unfold execute_RTYPE
  have hz : (rX_bits (.Regidx 0#5)).run m = .ok 0#64 m := by
    simpa [CPU.reg] using run_readGpr m s hagree 0#5
  have hs : (rX_bits (.Regidx src)).run m = .ok (s.reg src) m := run_readGpr m s hagree src
  have hw : (wX_bits (.Regidx dst) (s.reg src)).run m = .ok () (writeGpr m dst (s.reg src)) :=
    run_writeGpr m dst (s.reg src)
  simp [run_map, hz, hs, BitVec.zero_add, hw, RETIRE_SUCCESS]

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mask_lsb_zero (v : Addr) (hv : v.toNat % 2 = 0) :
    Sail.BitVec.update v 0 0#1 = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have hmaskBit : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmaskBit]

private theorem and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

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

theorem retire_jalr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let target := s.reg x + imm.signExtend 64
    let link := (cpuAdvance s 4).pc
    ∃ m', (retireScalar 4 (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut { s with pc := target } d link) := by
  intro target link
  let next := setNextPC m link
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have regsNext := agree.regs.next link
  have hexec := run_JALR_imm next s regsNext boardNext imm x d link (lookup_setNextPC m link) ht2
  let after := writeGpr (setNextPC next target) d link
  have hmem : (cpuPut { s with pc := target } d link).mem = s.mem := by
    unfold cpuPut writeRegCpu; split <;> rfl
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, link, target] at hexec ⊢
    simp only [hexec, run_bind, run_pure]
    dsimp only [after]
    rw [run_tick_pc (writeGpr (setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64)) d (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64) (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m link).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      ((SystemRegistersAgree.writeGpr (setNextPC next target) d link).trans
        (SystemRegistersAgree.setPC after target)))
  · have hregsAfter := (RegistersAgree.put ((agree.regs.next link).next target) d link).setPC target
    by_cases hd : d = 0#5 <;> simpa [cpuPut, writeRegCpu, hd, after] using hregsAfter
  · rw [hmem]; exact agree.ram.of_mem_eq (by dsimp only [after, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_jalr_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let target := s.reg x + imm.signExtend 64
    let link := (cpuAdvance s 4).pc
    ∃ m', (retireScalar 4 (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut { s with pc := target } d link) ∧ SystemRegistersAgree m m' := by
  intro target link
  let next := setNextPC m link
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have regsNext := agree.regs.next link
  have hexec := run_JALR_imm next s regsNext boardNext imm x d link (lookup_setNextPC m link) ht2
  let after := writeGpr (setNextPC next target) d link
  have hmem : (cpuPut { s with pc := target } d link).mem = s.mem := by
    unfold cpuPut writeRegCpu; split <;> rfl
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, link, target] at hexec ⊢
    simp only [hexec, run_bind, run_pure]
    dsimp only [after]
    rw [run_tick_pc (writeGpr (setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64)) d (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64) (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m link).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      ((SystemRegistersAgree.writeGpr (setNextPC next target) d link).trans
        (SystemRegistersAgree.setPC after target)))
  · have hregsAfter := (RegistersAgree.put ((agree.regs.next link).next target) d link).setPC target
    by_cases hd : d = 0#5 <;> simpa [cpuPut, writeRegCpu, hd, after] using hregsAfter
  · rw [hmem]; exact agree.ram.of_mem_eq (by dsimp only [after, next]; simp [setPC, writeGpr]; split <;> rfl)

  · exact ((SystemRegistersAgree.setNextPC m link).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      ((SystemRegistersAgree.writeGpr (setNextPC next target) d link).trans
        (SystemRegistersAgree.setPC after target))

private abbrev store8Fun (mem : Lantern.Reference.Memory) (a v : BitVec 64) : Lantern.Reference.Memory :=
  fun p =>
    if p = a + 7#64 then v.extractLsb' 56 8
    else if p = a + 6#64 then v.extractLsb' 48 8
    else if p = a + 5#64 then v.extractLsb' 40 8
    else if p = a + 4#64 then v.extractLsb' 32 8
    else if p = a + 3#64 then v.extractLsb' 24 8
    else if p = a + 2#64 then v.extractLsb' 16 8
    else if p = a + 1#64 then v.extractLsb' 8 8
    else if p = a then v.extractLsb' 0 8
    else mem p

private theorem store8Fun_eq_store64Mem (mem : Lantern.Reference.Memory) (a v : BitVec 64) :
    store8Fun mem a v = store64Mem mem a v := rfl

def cregReg (rs : cregidx) : Reg :=
  match creg2reg_idx rs with
  | .Regidx r => r

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd)) =>
      cpuPut { s with pc := (s.reg rs1 + imm.signExtend 64) &&& (~~~1#64) } rd (cpuAdvance s 4).pc
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 1)) =>
      cpuPut (cpuAdvance s 4) rd ((s.mem (s.reg rs1 + imm.signExtend 64)).zeroExtend 64)
  | .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 1)) =>
      { s with pc := (cpuAdvance s 4).pc,
               mem := writeMem1 s.mem (s.reg rs1 + imm.signExtend 64) ((s.reg rs2).setWidth 8) }
  | .Make_instruction_C (.C_ADDI16SP imm) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (imm +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_SDSP (imm, .Regidx rs2)) =>
      { s with pc := (cpuAdvance s 2).pc,
               mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) }
  | .Make_instruction_C (.C_LD (imm, rs1, rd)) =>
      cpuPut (cpuAdvance s 2) (cregReg rd)
        (read64Mem s.mem (s.reg (cregReg rs1) + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_LDSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rsd)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + imm.signExtend 64)
  | .Make_instruction_C (.C_BEQZ (imm, rs)) =>
      { s with pc := if s.reg (cregReg rs) = 0#64 then s.pc + (imm +++ 0#1).signExtend 64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_BNEZ (imm, rs)) =>
      { s with pc := if s.reg (cregReg rs) ≠ 0#64 then s.pc + (imm +++ 0#1).signExtend 64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs2)
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 }
  | _ => s

def instrAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, _, width)) =>
      [⟨false, s.reg base + imm.signExtend 64, width.toNat⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx base, width)) =>
      [⟨true, s.reg base + imm.signExtend 64, width.toNat⟩]
  | .Make_instruction_C (.C_SDSP (imm, _)) =>
      [⟨true, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_LD (imm, rs1, _)) =>
      [⟨false, s.reg (cregReg rs1) + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_LDSP (imm, _)) =>
      [⟨false, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | _ => []

def isRetInst : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx rs1)) => rs1 == 1#5
  | _ => false

def mkEvent (s : CPU) (inst : instruction) : Event :=
  { pc := s.pc
    sp := s.reg 2#5
    accesses := instrAccesses s inst
    target := match inst with
      | .Make_instruction_J (.JALR (imm, .Regidx rs1, _)) =>
          some ((s.reg rs1 + imm.signExtend 64) &&& (~~~1#64))
      | _ => none }

/-! ## Section 4: `crypto_sha256` External Callee Bridge & `SailWalk` -/

def shaPerm (textSize : Nat) (eBase : Addr) (a : Addr) : Option Arm64.Perm :=
  if RAMWindow a 1 then
    if eBase.toNat ≤ a.toNat ∧ a.toNat < eBase.toNat + textSize then
      some Arm64.Perm.rx
    else
      some Arm64.Perm.rw
  else none

private theorem shaPerm_isSome_iff (eBase a : Addr) :
    (shaPerm textSize eBase a).isSome = ramWindowPred a 1 := by
  unfold shaPerm ramWindowPred
  by_cases hw : RAMWindow a 1
  · simp [hw]; split <;> rfl
  · simp [hw]

private theorem shaPerm_isSome_iff_true (eBase a : Addr) :
    (shaPerm textSize eBase a).isSome = true ↔ RAMWindow a 1 := by
  rw [shaPerm_isSome_iff, ramWindowPred, decide_eq_true_eq]

private theorem perm_rwx_rx : Arm64.Perm.rx.rwx = Arm64.Perm.rx := rfl
private theorem perm_rwx_rw : Arm64.Perm.rw.rwx = Arm64.Perm.rw := rfl

private theorem shaPerm_mem_perm_rx (eBase : Addr) (s : CPU) (a : Addr)
    (hw : RAMWindow a 1) (hin : eBase.toNat ≤ a.toNat ∧ a.toNat < eBase.toNat + textSize) :
    (toCryptoCPU s (shaPerm textSize eBase)).mem.perm a = some Arm64.Perm.rx := by
  unfold toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn
  simp [shaPerm, hw, hin, perm_rwx_rx]

private theorem shaPerm_mem_perm_rw (eBase : Addr) (s : CPU) (a : Addr)
    (hw : RAMWindow a 1) (hout : ¬(eBase.toNat ≤ a.toNat ∧ a.toNat < eBase.toNat + textSize)) :
    (toCryptoCPU s (shaPerm textSize eBase)).mem.perm a = some Arm64.Perm.rw := by
  unfold toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn
  simp [shaPerm, hw, hout, perm_rwx_rw]

def cryptoAccessToEvent (spSha : Addr) : Crypto.RISCV64.Access → Event
  | .fetch pc _ => { pc := pc, sp := spSha, accesses := [], target := none }
  | .read a w => { pc := 0#64, sp := spSha, accesses := [⟨false, a, w.bytes⟩], target := none }
  | .write a w => { pc := 0#64, sp := spSha, accesses := [⟨true, a, w.bytes⟩], target := none }

def cryptoEvents (textSize : Nat) (eBase : Addr) (s : CPU) (n : Nat) : List Event :=
  let spSha := s.reg 2#5 - 480#64
  (Crypto.RISCV64.accessTrace (Crypto.RISCV64.callCode n) (toCryptoCPU s (shaPerm textSize eBase))).map
    (cryptoAccessToEvent spSha)

def shaCallCount (s : CPU) : Nat :=
  (read64Mem s.mem (s.reg 10#5 + 16#64)).toNat

def shaAfterCPU (textSize : Nat) (eBase : Addr) (s : CPU) : CPU :=
  ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount s)) (toCryptoCPU s (shaPerm textSize eBase)))

private theorem crypto_to_scalarBoard {m : SailMachine}
    (bc : Crypto.RISCV64.SailPort.ScalarBoard m) : ScalarBoard m :=
  ⟨bc.misa, bc.privilege, bc.status, bc.security, bc.pmpConfig, bc.pmpAddresses, bc.htif, bc.pma⟩

private theorem sailRunToReturn_det : ∀ (k1 k2 : Nat) (m m1 m2 : SailMachine),
    (sailRunToReturn k1).run m = .ok true m1 →
    (sailRunToReturn k2).run m = .ok true m2 →
    m1 = m2
  | 0, _, _, _, _, h1, _ => by simp [sailRunToReturn] at h1
  | _, 0, _, _, _, _, h2 => by simp [sailRunToReturn] at h2
  | k1 + 1, k2 + 1, m, m1, m2, h1, h2 => by
    unfold sailRunToReturn at h1 h2
    rw [run_bind] at h1 h2
    cases hs : Lantern.Models.RISCV64.stepScalar.run m with
    | error _ _ => rw [hs] at h1; cases h1
    | ok opt mMid =>
      rw [hs] at h1 h2
      dsimp only at h1 h2
      cases opt with
      | none => simp at h1
      | some ast =>
        by_cases hret : Crypto.RISCV64.SailPort.scalarOp ast = some .ret
        · simp only [hret, ↓reduceIte, run_pure, EStateM.Result.ok.injEq] at h1 h2
          exact h1.2.symm.trans h2.2
        · simp only [hret, ↓reduceIte] at h1 h2
          exact sailRunToReturn_det k1 k2 mMid m1 m2 h1 h2

private theorem step_perm (i : Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (p : Addr) :
    (i.step s).mem.perm p = s.mem.perm p := by
  unfold Crypto.RISCV64.Instruction.step
  cases i.op with
  | store w _ _ _ =>
    cases w <;> simp [Crypto.RISCV64.Width.store, Crypto.RISCV64.CPU.write, Arm64.Memory.write32, Arm64.Memory.write64]
  | branch test lhs rhs _ =>
    dsimp only
    cases test.taken (s.reg lhs) (s.reg rhs) <;> rfl
  | _ => rfl

private theorem run_perm (code : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) (p : Addr) :
    (Crypto.RISCV64.run code s).mem.perm p = s.mem.perm p := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => exact (ih (i.step s)).trans (step_perm i s p)

inductive SailWalk (textSize : Nat) (eBase shaBase : Addr) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {inst : instruction} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = true →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk textSize eBase shaBase m s m' (cpuStep s inst) [mkEvent s inst]
  | step {m m' mf : SailMachine} {s sf : CPU} {inst : instruction} {evs : List Event} :
      s.pc ≠ shaBase →
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = false →
      StateAgrees ramWindowPred m' (cpuStep s inst) →
      SailWalk textSize eBase shaBase m' (cpuStep s inst) mf sf evs →
      SailWalk textSize eBase shaBase m s mf sf (mkEvent s inst :: evs)
  | callSha {m m' mf : SailMachine} {s sf : CPU} {evs : List Event} :
      s.pc = shaBase →
      (sailRunToReturn (Crypto.RISCV64.callSteps (shaCallCount s))).run m = .ok true m' →
      StateAgrees ramWindowPred m' (shaAfterCPU textSize eBase s) →
      SailWalk textSize eBase shaBase m' (shaAfterCPU textSize eBase s) mf sf evs →
      SailWalk textSize eBase shaBase m s mf sf (cryptoEvents textSize eBase s (shaCallCount s) ++ evs)

private theorem SailWalk.last' {eBase shaBase : Addr} {m m' : SailMachine} {s s1 : CPU} {inst : instruction}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = true)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1) :
    SailWalk textSize eBase shaBase m s m' s1 [mkEvent s inst] :=
  heq ▸ SailWalk.last hne hs hr (heq ▸ hag)

private theorem SailWalk.step' {eBase shaBase : Addr} {m m' mf : SailMachine} {s s1 sf : CPU} {inst : instruction} {evs : List Event}
    (hne : s.pc ≠ shaBase)
    (hs : stepScalar.run m = .ok (some inst) m')
    (hr : isRetInst inst = false)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m' s1)
    (rest : SailWalk textSize eBase shaBase m' s1 mf sf evs) :
    SailWalk textSize eBase shaBase m s mf sf (mkEvent s inst :: evs) :=
  SailWalk.step hne hs hr (heq ▸ hag) (heq ▸ rest)

theorem SailWalk.unique {eBase shaBase : Addr} {m mf1 mf2 : SailMachine}
    {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : SailWalk textSize eBase shaBase m s mf1 sf1 evs1)
    (w2 : SailWalk textSize eBase shaBase m s mf2 sf2 evs2) :
    mf1 = mf2 ∧ sf1 = sf2 ∧ evs1 = evs2 := by
  induction w1 generalizing mf2 sf2 evs2 with
  | last hne1 hs1 hr1 _ =>
    cases w2 with
    | last _ hs2 _ _ => rw [hs1] at hs2; cases hs2; exact ⟨rfl, rfl, rfl⟩
    | step _ hs2 hr2 _ _ => rw [hs1] at hs2; cases hs2; exact absurd hr1 (by rw [hr2]; decide)
    | callSha heq2 _ _ _ => exact absurd heq2 hne1
  | step hne1 hs1 hr1 _ rest1 ih =>
    cases w2 with
    | last _ hs2 hr2 _ => rw [hs1] at hs2; cases hs2; exact absurd hr2 (by rw [hr1]; decide)
    | step _ hs2 _ _ rest2 =>
      rw [hs1] at hs2; cases hs2
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩
    | callSha heq2 _ _ _ => exact absurd heq2 hne1
  | callSha heq1 hrun1 _ rest1 ih =>
    cases w2 with
    | last hne2 _ _ _ => exact absurd heq1 hne2
    | step hne2 _ _ _ _ => exact absurd heq1 hne2
    | callSha _ hrun2 _ rest2 =>
      have hm : _ = _ := sailRunToReturn_det _ _ _ _ _ hrun1 hrun2
      subst hm
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩

def fixEnv (e : Lantern.Proofs.RISCV64.Contract.Env) : Prop :=
  e.entryOffset = 0 ∧
  ((shaOffset e.textBytes) % 8 = 0 ∧
    44#64 + callDisp e.textBytes = BitVec.ofNat 64 (shaOffset e.textBytes)) ∧
  e.base.toNat % 8 = 0 ∧
  e.calleeName = (fun a => if a == shaAddress e then "crypto_sha256" else "") ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees ramWindowPred e.sail e.cpu ∧
  e.placed = RAMWindow e.base e.textBytes ∧
  e.imageRead = CodeLoaded e.base e.textBytes e.cpu.mem ∧
  e.canRead = ramWindowPred ∧
  e.canWrite = ramWindowPred ∧
  e.execRun = SailWalk e.textBytes e.base (shaAddress e)

/-! ## Section 5: Address / Fetch / Memory Alignment Helpers -/

private theorem pc_mod2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hoff : off < textSize) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hplaced.noWrap
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

private theorem shaAddress_toNat {e : Lantern.Proofs.RISCV64.Contract.Env}
    (hp : RAMWindow e.base e.textBytes) (hr : 64 + shaImageSize ≤ e.textBytes) :
    (shaAddress e).toNat = e.base.toNat + shaOffset e.textBytes := by
  have := hp.noWrap
  unfold shaAddress
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold shaOffset shaImageSize at *; omega),
    Nat.mod_eq_of_lt (by unfold shaOffset shaImageSize at *; omega)]

private theorem caller_ne_sha {e : Lantern.Proofs.RISCV64.Contract.Env}
    (hp : RAMWindow e.base e.textBytes) (hr : 64 + shaImageSize ≤ e.textBytes)
    (off : Nat) (hoff : off < 64) : e.base + BitVec.ofNat 64 off ≠ shaAddress e := by
  have hp' := hp.noWrap
  intro h
  have hn := congrArg BitVec.toNat h
  rw [shaAddress_toNat hp hr, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold shaImageSize at *; omega)] at hn
  unfold shaOffset at hn
  omega

private theorem win2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 2 :=
  hplaced.offset (k := off) (size := 2) (by omega)

private theorem win4_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 4 :=
  hplaced.offset (k := off) (size := 4) (by omega)

private theorem rvc_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt textSize off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧
    isRVC hw = true := by
  have hct : off + 4 ≤ textSize := by
    have := hload.room
    unfold codeSize shaImageSize at *
    omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win2_at hplaced hct,
    fun _ => win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    ?_, hrvc⟩
  simpa only [hhw] using readValue2_at hload hfit

private theorem base_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt textSize off = w) (hrvc : isRVC (expectedHalfAt textSize off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred (s.pc + 2#64) 2 = true) ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hct : off + 4 ≤ textSize := by
    have := hload.room
    unfold codeSize shaImageSize at *
    omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (by
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := off + 2) (size := 2) (by omega)),
    ?_, ?_⟩
  · simpa only [hw] using readValue4_at hload hfit
  · rw [readValue2_of_word hload hfit]; exact hrvc

/-! ## Section 6: Per-Instruction `step_iXX` Lemmas (Opaque Boundaries) -/

private theorem step_rvc_gpr {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : expectedHalfAt textSize off = hw) (hrvc : isRVC hw = true)
    (inst : instruction)
    (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) dst val)) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s 2) dst val) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_gpr_expanded_system m s agree board 2 inst expanded dst val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', hag', sys⟩

private theorem step_i00 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 0#64) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i00) ∧ SystemRegistersAgree m m' := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 0 hpc (by decide) (by decide)
    0x7175#16 hhalf_00 (hrvc_true _ (by left; rfl)) i00 (dec16_part1 m board.misa).1
    (.Make_instruction_I (.ITYPE (0xf70#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0xf70#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0xf70#12 2#5 2#5 .ADDI)
  simpa only [cpuStep, show ((0x37#6 : BitVec 6) +++ 0#4).signExtend 64 = (0xf70#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i02 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 2#64)
    (hwin : RAMWindow (s.reg 2#5 + 128#64) 8)
    (hal : (s.reg 2#5 + 128#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i02) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i02) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_02 (hrvc_true _ (by right; left; rfl))
  have himm1 : (0x080#12 : BitVec 12).signExtend 64 = 128#64 := rfl
  have himm2 : ((0x10#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 128#64 := rfl
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_store_8_expanded m s agree board 2 i02 1#5 2#5 0x080#12
    (by simpa only [himm1] using hwin) (by simpa only [himm1] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i02
    (dec16_part1 m board.misa).2.1 hret, hb', ?_, sys⟩
  simpa only [cpuStep, himm1, himm2, show (0x080#12 : BitVec 12).signExtend 64 = 128#64 from by decide, ← store8Fun_eq_store64Mem] using hag'

private theorem step_i04 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 4#64)
    (hwin : RAMWindow (s.reg 11#5) 8)
    (hal : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i04) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i04) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_04 (by decide)
  have hwin' : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hwin
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_load_8_expanded m s agree board 2 i04 11#5 11#5 0#12
    hwin' (by simpa only [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] using hal)
    (canReadSpan_of_ramWindow _ 8 hwin') rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i04
    (dec16_length m board.misa) hret, hb', ?_, sys⟩
  simpa only [cpuStep, cregReg, show (creg2reg_idx (.Cregidx 3#3)) = .Regidx 11#5 from rfl,
    show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl,
    show ((0#5 : BitVec 5) +++ 0#3).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero] using hag'

private theorem step_i06 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 6#64) :
    ∃ m', stepScalar.run m = .ok (some i06) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i06) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_06 hbase_06
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 0x018#12 11#5 5#5 .ADDI
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_gpr_system m s agree board 4 i06 5#5 _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i06
    (dec32_all m board.privilege board.security).1 hret, hb', hag', sys⟩

private theorem step_i0a {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 10#64)
    (hwin : RAMWindow (s.reg 2#5) 8) (hal : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i0a) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i0a) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_0a (hrvc_true _ (by right; right; left; rfl))
  have himm : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_store_8_expanded m s agree board 2 i0a 5#5 2#5 0x000#12
    (by simpa only [himm, BitVec.add_zero] using hwin)
    (by simpa only [himm, BitVec.add_zero] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i0a
    (dec16_part1 m board.misa).2.2.1 hret, hb', ?_, sys⟩
  simpa only [cpuStep, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from by decide, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero, ← store8Fun_eq_store64Mem] using hag'

private theorem step_i0c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 12#64) :
    ∃ m', stepScalar.run m = .ok (some i0c) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i0c) ∧ SystemRegistersAgree m m' := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 12 hpc (by decide) (by decide)
    0x42e1#16 hhalf_0c (hrvc_true _ (by right; right; right; left; rfl)) i0c
    (dec16_part1 m board.misa).2.2.2.1
    (.Make_instruction_I (.ITYPE (0x018#12, .Regidx 0#5, .Regidx 5#5, .ADDI))) 5#5 24#64 rfl
    (by simpa [CPU.reg] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x018#12 0#5 5#5 .ADDI)
  simpa only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide] using hs

private theorem step_i0e {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 14#64)
    (hwin : RAMWindow (s.reg 2#5 + 8#64) 8) (hal : (s.reg 2#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i0e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i0e) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_0e (hrvc_true _ (by right; right; right; right; left; rfl))
  have himm : (0x008#12 : BitVec 12).signExtend 64 = 8#64 := rfl
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_store_8_expanded m s agree board 2 i0e 5#5 2#5 0x008#12
    (by simpa only [himm] using hwin) (by simpa only [himm] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i0e
    (dec16_part1 m board.misa).2.2.2.2.1 hret, hb', ?_, sys⟩
  simpa only [cpuStep, show ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64 = (0x008#12 : BitVec 12).signExtend 64 from rfl,
    ← store8Fun_eq_store64Mem] using hag'

private theorem step_i10 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 16#64)
    (hwin : RAMWindow (s.reg 2#5 + 16#64) 8) (hal : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i10) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i10) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_10 (hrvc_true _ (by right; right; right; right; right; left; rfl))
  have himm : (0x010#12 : BitVec 12).signExtend 64 = 16#64 := rfl
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_store_8_expanded m s agree board 2 i10 11#5 2#5 0x010#12
    (by simpa only [himm] using hwin) (by simpa only [himm] using hal) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i10
    (dec16_part1 m board.misa).2.2.2.2.2.1 hret, hb', ?_, sys⟩
  simpa only [cpuStep, show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = (0x010#12 : BitVec 12).signExtend 64 from rfl,
    ← store8Fun_eq_store64Mem] using hag'

private theorem step_i12 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 18#64) :
    ∃ m', stepScalar.run m = .ok (some i12) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i12) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_12 hbase_12
  have hexec := exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 0x018#12 2#5 6#5 .ADDI
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_gpr_system m s agree board 4 i12 6#5 _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i12
    (dec32_all m board.privilege board.security).2.1 hret, hb', hag', sys⟩

private theorem step_i16 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 22#64) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i16) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_16 (hrvc_true _ (by right; right; right; right; right; right; left; rfl))
  have hev : ((0x012#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 11#5 0#5 0x012#13 hev hmod2
  have hzero : s.reg 0#5 = 0#64 := rfl
  simp only [hzero] at hexec
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_branch_expanded_system m s agree board 2 i16
    (.Make_instruction_B (.BTYPE (0x012#13, .Regidx 0#5, .Regidx 11#5, .BEQ)))
    (decide (s.reg 11#5 = 0#64)) (s.pc + (0x012#13 : BitVec 13).signExtend 64) rfl
    (by by_cases hc : s.reg 11#5 = 0#64 <;> simp [hc] at hexec ⊢ <;> exact hexec)
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i16
    (dec16_part1 m board.misa).2.2.2.2.2.2.1 hret, hb', ?_, sys⟩
  simpa only [cpuStep, show cregReg (.Cregidx 3#3) = 11#5 from rfl,
    show ((0x09#8 : BitVec 8) +++ 0#1).signExtend 64 = (0x012#13 : BitVec 13).signExtend 64 from rfl,
    decide_eq_true_eq] using hag'

private theorem step_i18 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 24#64)
    (hwin : RAMWindow (s.reg 10#5) 1) :
    ∃ m', stepScalar.run m = .ok (some i18) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i18) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_18 hbase_18
  have himm : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  have hwin' : RAMWindow (s.reg 10#5 + (0x000#12 : BitVec 12).signExtend 64) 1 := by
    simpa only [himm, BitVec.add_zero] using hwin
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_load_byte m s agree board 10#5 7#5 0x000#12
    hwin' (canReadSpan_of_ramWindow _ 1 hwin')
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i18
    (dec32_all m board.privilege board.security).2.2.1 hret, hb', hag', sys⟩

private theorem step_i1c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 28#64) :
    ∃ m', stepScalar.run m = .ok (some i1c) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i1c) ∧ SystemRegistersAgree m m' := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 28 hpc (by decide) (by decide)
    0x0505#16 hhalf_1c (hrvc_true _ (by right; right; right; right; right; right; right; left; rfl)) i1c
    (dec16_part1 m board.misa).2.2.2.2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x001#12, .Regidx 10#5, .Regidx 10#5, .ADDI))) 10#5
    (s.reg 10#5 + 1#64) rfl
    (by simpa using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x001#12 10#5 10#5 .ADDI)
  simpa only [cpuStep, show ((0x01#6 : BitVec 6).signExtend 64) = 1#64 from rfl] using hs

private theorem step_i1e {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 30#64)
    (hwin : RAMWindow (s.reg 6#5) 1) :
    ∃ m', stepScalar.run m = .ok (some i1e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i1e) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_1e hbase_1e
  have himm : (0x000#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_store_byte_system m s agree board 6#5 7#5 0x000#12
    (by simpa only [himm, BitVec.add_zero] using hwin)
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr i1e
    (dec32_all m board.privilege board.security).2.2.2 hret, hb', hag', sys⟩

private theorem step_i22 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 34#64) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i22) ∧ SystemRegistersAgree m m' := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 34 hpc (by decide) (by decide)
    0x0305#16 hhalf_22 (hrvc_true _ (by right; right; right; right; right; right; right; right; left; rfl)) i22
    (dec16_part1 m board.misa).2.2.2.2.2.2.2.2
    (.Make_instruction_I (.ITYPE (0x001#12, .Regidx 6#5, .Regidx 6#5, .ADDI))) 6#5
    (s.reg 6#5 + 1#64) rfl
    (by simpa using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x001#12 6#5 6#5 .ADDI)
  simpa only [cpuStep, show ((0x01#6 : BitVec 6).signExtend 64) = 1#64 from rfl] using hs

private theorem step_i24 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 36#64) :
    ∃ m', stepScalar.run m = .ok (some i24) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i24) ∧ SystemRegistersAgree m m' := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 36 hpc (by decide) (by decide)
    0x15fd#16 hhalf_24 (hrvc_true _ (by right; right; right; right; right; right; right; right; right; left; rfl)) i24
    (dec16_part2 m board.misa).1
    (.Make_instruction_I (.ITYPE (0xfff#12, .Regidx 11#5, .Regidx 11#5, .ADDI))) 11#5
    (s.reg 11#5 + (0xfff#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0xfff#12 11#5 11#5 .ADDI)
  simpa only [cpuStep, show ((0x3f#6 : BitVec 6).signExtend 64) = (0xfff#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i26 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 38#64) :
    ∃ m', stepScalar.run m = .ok (some i26) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i26) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_26
      (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; left; rfl))
  have hev : ((0x1ff2#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by decide
  have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 11#5 0#5 0x1ff2#13 hev hmod2
  have hzero : s.reg 0#5 = 0#64 := rfl
  simp only [hzero] at hexec
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_branch_expanded_system m s agree board 2 i26
    (.Make_instruction_B (.BTYPE (0x1ff2#13, .Regidx 0#5, .Regidx 11#5, .BNE)))
    (decide (s.reg 11#5 ≠ 0#64)) (s.pc + (0x1ff2#13 : BitVec 13).signExtend 64) rfl
    (by by_cases hc : s.reg 11#5 ≠ 0#64 <;> simp [hc] at hexec ⊢ <;> exact hexec)
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i26
    (dec16_part2 m board.misa).2.1 hret, hb', ?_, sys⟩
  simpa only [cpuStep, show cregReg (.Cregidx 3#3) = 11#5 from rfl,
    show ((0xf9#8 : BitVec 8) +++ 0#1).signExtend 64 = (0x1ff2#13 : BitVec 13).signExtend 64 from rfl,
    decide_eq_true_eq] using hag'

private theorem step_i28 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 40#64) :
    ∃ m', stepScalar.run m = .ok (some i28) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i28) ∧ SystemRegistersAgree m m' := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 40 hpc (by decide) (by decide)
    0x850a#16 hhalf_28 (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; left; rfl)) i28
    (dec16_part2 m board.misa).2.2.1
    (.Make_instruction_R (.RTYPE (.Regidx 2#5, .Regidx 0#5, .Regidx 10#5, .ADD))) 10#5 (s.reg 2#5) rfl
    (exec_RTYPE_ADD_zreg (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 2#5 10#5)
  simpa only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide] using hs

private theorem step_i2a {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 42#64) :
    ∃ m', stepScalar.run m = .ok (some i2a) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i2a) ∧ SystemRegistersAgree m m' := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 42 hpc (by decide) (by decide)
    0x85b2#16 hhalf_2a (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; right; left; rfl)) i2a
    (dec16_part2 m board.misa).2.2.2.1
    (.Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 0#5, .Regidx 11#5, .ADD))) 11#5 (s.reg 12#5) rfl
    (exec_RTYPE_ADD_zreg (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 12#5 11#5)
  simpa only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide] using hs

private theorem step_i2c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 44#64) :
    ∃ m', stepScalar.run m = .ok (some (i2c textSize)) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (i2c textSize)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_2c hbase_2c
  have hexec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 1#5 (callHi textSize)
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_gpr_system m s agree board 4 (i2c textSize) 1#5 _ hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr (i2c textSize)
    (decode_AUIPC m board (callHi textSize)) hret, hb', hag', sys⟩

private theorem step_i30 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 48#64)
    (ht2 : (s.reg 1#5 + ((callLo textSize) : BitVec 12).signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (i30 textSize)) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (i30 textSize)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hr⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hword_30 hbase_30
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_jalr_system m s agree board (callLo textSize) 1#5 1#5 ht2
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 map4 map2a map2b _ hread hr (i30 textSize)
    (decode_JALR m board (callLo textSize)) hret, hb', ?_, sys⟩
  have hlsb := and_not_one_eq_self (s.reg 1#5 + ((callLo textSize) : BitVec 12).signExtend 64) ht2
  simpa only [cpuStep, hlsb] using hag'

private theorem step_i34 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 52#64) :
    ∃ m', stepScalar.run m = .ok (some i34) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i34) ∧ SystemRegistersAgree m m' := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 52 hpc (by decide) (by decide)
    0x4501#16 hhalf_34 (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl)) i34
    (dec16_part2 m board.misa).2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x000#12, .Regidx 0#5, .Regidx 10#5, .ADDI))) 10#5 0#64 rfl
    (by simpa [CPU.reg] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x000#12 0#5 10#5 .ADDI)
  simpa only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide] using hs

private theorem step_i36 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 54#64)
    (hwin : RAMWindow (s.reg 2#5 + 128#64) 8)
    (hal : (s.reg 2#5 + 128#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i36) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i36) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_36
      (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl))
  have himm1 : (0x080#12 : BitVec 12).signExtend 64 = 128#64 := by decide
  have himm2 : ((0x10#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 128#64 := by decide
  have hwin' : RAMWindow (s.reg 2#5 + (0x080#12 : BitVec 12).signExtend 64) 8 := by
    simpa only [himm1] using hwin
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_load_8_expanded m s agree board 2 i36 2#5 1#5 0x080#12
    hwin' (by simpa only [himm1] using hal) (canReadSpan_of_ramWindow _ 8 hwin') rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i36
    (dec16_part2 m board.misa).2.2.2.2.2.1 hret, hb', ?_, sys⟩
  simpa only [cpuStep, himm1, himm2] using hag'

private theorem step_i38 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 56#64) :
    ∃ m', stepScalar.run m = .ok (some i38) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i38) ∧ SystemRegistersAgree m m' := by
  have hs := step_rvc_gpr board agree hplaced hbase8 hload 56 hpc (by decide) (by decide)
    0x6149#16 hhalf_38 (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; rfl)) i38
    (dec16_part2 m board.misa).2.2.2.2.2.2.1
    (.Make_instruction_I (.ITYPE (0x090#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0x090#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x090#12 2#5 2#5 .ADDI)
  simpa only [cpuStep, show ((0x09#6 : BitVec 6) +++ 0#4).signExtend 64 = (0x090#12 : BitVec 12).signExtend 64 from rfl] using hs

private theorem step_i3a {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem) (hpc : s.pc = base + 58#64)
    (hra2 : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i3a) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i3a) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc (by decide) (by decide) hhalf_3a
      (hrvc_true _ (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; rfl))
  have hexec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
    (lookup_setNextPC m _) hra2
  obtain ⟨m', hret, hb', hag', sys⟩ := retire_jump_expanded_system m s agree board 2 i3a
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5) rfl
    (by simpa only [show (0#12 : BitVec 12) = 0#12 from rfl] using hexec)
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 _ hread hr i3a
    (dec16_part2 m board.misa).2.2.2.2.2.2.2 hret, hb', hag', sys⟩

/-! ## Section 7: Symbolic `cpuStep` Simplification & Address Arithmetic -/

private theorem cpuStep_i00 (s : CPU) :
    cpuStep s i00 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 - 144#64) := by
  simp only [cpuStep, show ((0x37#6 : BitVec 6) +++ 0#4).signExtend 64 = (-144#64 : BitVec 64) from by decide, BitVec.sub_eq_add_neg]
private theorem cpuStep_i02 (s : CPU) :
    cpuStep s i02 = { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem (s.reg 2#5 + 128#64) (s.reg 1#5) } := by
  simp only [cpuStep, show ((0x10#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 128#64 from by decide]
private theorem cpuStep_i04 (s : CPU) :
    cpuStep s i04 = cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 11#5)) := by
  change cpuPut (cpuAdvance s 2) 11#5 (read64Mem s.mem (s.reg 11#5 + 0#64)) = _
  rw [BitVec.add_zero]

private theorem cpuStep_i06 (s : CPU) :
    cpuStep s i06 = cpuPut (cpuAdvance s 4) 5#5 (s.reg 11#5 + 24#64) := by
  simp only [cpuStep, show (0x018#12 : BitVec 12).signExtend 64 = 24#64 from by decide]
private theorem cpuStep_i0a (s : CPU) :
    cpuStep s i0a = { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem (s.reg 2#5) (s.reg 5#5) } := by
  simp only [cpuStep, show ((0x00#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 0#64 from by decide, BitVec.add_zero]
private theorem cpuStep_i0c (s : CPU) :
    cpuStep s i0c = cpuPut (cpuAdvance s 2) 5#5 24#64 := by
  simp only [cpuStep, show (0x18#6 : BitVec 6).signExtend 64 = 24#64 from by decide]
private theorem cpuStep_i0e (s : CPU) :
    cpuStep s i0e = { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem (s.reg 2#5 + 8#64) (s.reg 5#5) } := by
  simp only [cpuStep, show ((0x01#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 8#64 from by decide]
private theorem cpuStep_i10 (s : CPU) :
    cpuStep s i10 = { s with pc := (cpuAdvance s 2).pc, mem := store64Mem s.mem (s.reg 2#5 + 16#64) (s.reg 11#5) } := by
  simp only [cpuStep, show ((0x02#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 16#64 from by decide]
private theorem cpuStep_i12 (s : CPU) :
    cpuStep s i12 = cpuPut (cpuAdvance s 4) 6#5 (s.reg 2#5 + 24#64) := by
  simp only [cpuStep, show (0x018#12 : BitVec 12).signExtend 64 = 24#64 from by decide]
private theorem cpuStep_i16 (s : CPU) :
    cpuStep s i16 = { s with pc := if s.reg 11#5 = 0#64 then s.pc + 18#64 else (cpuAdvance s 2).pc } := by
  simp only [cpuStep, show cregReg (.Cregidx 3#3) = 11#5 from rfl, show ((0x09#8 : BitVec 8) +++ 0#1).signExtend 64 = 18#64 from by decide]
private theorem cpuStep_i18 (s : CPU) :
    cpuStep s i18 = cpuPut (cpuAdvance s 4) 7#5 ((s.mem (s.reg 10#5)).zeroExtend 64) := by
  simp only [cpuStep, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
private theorem cpuStep_i1c (s : CPU) :
    cpuStep s i1c = cpuPut (cpuAdvance s 2) 10#5 (s.reg 10#5 + 1#64) := by
  simp only [cpuStep, show (0x01#6 : BitVec 6).signExtend 64 = 1#64 from by decide]
private theorem cpuStep_i1e (s : CPU) :
    cpuStep s i1e = { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg 6#5) ((s.reg 7#5).setWidth 8) } := by
  simp only [cpuStep, show (0x000#12 : BitVec 12).signExtend 64 = 0#64 from by decide, BitVec.add_zero]
private theorem cpuStep_i22 (s : CPU) :
    cpuStep s i22 = cpuPut (cpuAdvance s 2) 6#5 (s.reg 6#5 + 1#64) := by
  simp only [cpuStep, show (0x01#6 : BitVec 6).signExtend 64 = 1#64 from by decide]
private theorem cpuStep_i24 (s : CPU) :
    cpuStep s i24 = cpuPut (cpuAdvance s 2) 11#5 (s.reg 11#5 - 1#64) := by
  simp only [cpuStep, show (0x3f#6 : BitVec 6).signExtend 64 = (-1#64 : BitVec 64) from by decide, BitVec.sub_eq_add_neg]
private theorem cpuStep_i26 (s : CPU) :
    cpuStep s i26 = { s with pc := if s.reg 11#5 ≠ 0#64 then s.pc - 14#64 else (cpuAdvance s 2).pc } := by
  simp only [cpuStep, show cregReg (.Cregidx 3#3) = 11#5 from rfl, show ((0xf9#8 : BitVec 8) +++ 0#1).signExtend 64 = (-14#64 : BitVec 64) from by decide, BitVec.sub_eq_add_neg]
private theorem cpuStep_i28 (s : CPU) :
    cpuStep s i28 = cpuPut (cpuAdvance s 2) 10#5 (s.reg 2#5) := by
  simp only [cpuStep]
private theorem cpuStep_i2a (s : CPU) :
    cpuStep s i2a = cpuPut (cpuAdvance s 2) 11#5 (s.reg 12#5) := by
  simp only [cpuStep]
private theorem cpuStep_i2c (s : CPU) (t : Nat) :
    cpuStep s (i2c t) = cpuPut (cpuAdvance s 4) 1#5
      (s.pc + (callHi t ++ 0#12).signExtend 64) := rfl

private theorem cpuStep_i30 (s : CPU) (t : Nat) :
    cpuStep s (i30 t) = cpuPut
      { s with pc := (s.reg 1#5 + (callLo t).signExtend 64) &&& (~~~1#64) }
      1#5 (cpuAdvance s 4).pc := rfl

private theorem cpuStep_i34 (s : CPU) :
    cpuStep s i34 = cpuPut (cpuAdvance s 2) 10#5 0#64 := by
  simp only [cpuStep, show (0x00#6 : BitVec 6).signExtend 64 = 0#64 from by decide]
private theorem cpuStep_i36 (s : CPU) :
    cpuStep s i36 = cpuPut (cpuAdvance s 2) 1#5 (read64Mem s.mem (s.reg 2#5 + 128#64)) := by
  simp only [cpuStep, show ((0x10#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 128#64 from by decide]
private theorem cpuStep_i38 (s : CPU) :
    cpuStep s i38 = cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + 144#64) := by
  simp only [cpuStep, show ((0x09#6 : BitVec 6) +++ 0#4).signExtend 64 = 144#64 from by decide]
private theorem cpuStep_i3a (s : CPU) :
    cpuStep s i3a = { s with pc := s.reg 1#5 } := by
  simp only [cpuStep]

private theorem cpuPut_reg_eq (s : CPU) (d : Reg) (hd : d ≠ 0#5) (v : Addr) :
    (cpuPut s d v).reg d = v := by
  simp [cpuPut, writeRegCpu, CPU.reg, hd]

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (hne : r ≠ d) (v : Addr) :
    (cpuPut s d v).reg r = s.reg r := by
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · by_cases hd0 : d = 0#5 <;> simp [cpuPut, writeRegCpu, CPU.reg, hr0, hne, hd0]

private theorem stack_sub_toNat (sp0 : Addr) (k : Nat) (hk : k ≤ sp0.toNat) :
    (sp0 - BitVec.ofNat 64 k).toNat = sp0.toNat - k := by
  have hlt := sp0.isLt
  have hklt : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  have hle : BitVec.ofNat 64 k ≤ sp0 := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat, hklt]; exact hk
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem stack_sub_add_toNat (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    (sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off).toNat = sp0.toNat - k + off := by
  have hlt := sp0.isLt
  rw [BitVec.toNat_add, stack_sub_toNat sp0 k hk, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem addr_add_nat_eq (a k : Nat) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  unfold addr; rw [bv_ofNat_add]

private theorem read64Mem_store64Mem_same (mem : Lantern.Reference.Memory) (a : Nat)
    (v : BitVec 64) (hfit : Fits a 8) :
    read64Mem (store64Mem mem (addr a) v) (addr a) = v := by
  rw [read64Mem_eq_ofNat_u64At _ a hfit, u64At_store64Mem mem a v hfit, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem addr_sub_add_eq (sp0 : Addr) (k off : Nat)
    (hk : k ≤ sp0.toNat) (hoff : off ≤ k) :
    sp0 - BitVec.ofNat 64 k + BitVec.ofNat 64 off = addr (sp0.toNat - k + off) := by
  apply BitVec.eq_of_toNat_eq
  rw [stack_sub_add_toNat sp0 k off hk hoff]
  unfold addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := sp0.isLt; omega)]

private theorem read64Mem_store64Mem_disjoint (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (k1 k2 : Nat) (hlo : 144 ≤ sp0.toNat) (hk1 : k1 + 8 ≤ 144) (hk2 : k2 + 8 ≤ 144)
    (hdisj : k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1) (v : BitVec 64) :
    read64Mem (store64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k1) v) (sp0 - 144#64 + BitVec.ofNat 64 k2) =
      read64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k2) := by
  have ha1 : sp0 - 144#64 + BitVec.ofNat 64 k1 = addr (sp0.toNat - 144 + k1) :=
    addr_sub_add_eq sp0 144 k1 hlo (by omega)
  have hb (j : Nat) (hj : j < 8) :
      store64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k1) v
        (sp0 - 144#64 + BitVec.ofNat 64 k2 + BitVec.ofNat 64 j) =
      mem (sp0 - 144#64 + BitVec.ofNat 64 k2 + BitVec.ofNat 64 j) := by
    rw [ha1]
    apply store64Mem_outside
    · have := sp0.isLt; unfold Fits; omega
    · intro hw
      rcases hw with ⟨h1, h2⟩
      rw [show (144#64 : Addr) = BitVec.ofNat 64 144 from rfl, BitVec.add_assoc, bv_ofNat_add,
          stack_sub_add_toNat _ 144 (k2 + j) hlo (by omega)] at h1 h2
      omega
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]

private theorem writeMem1_outside (mem : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8)
    (p : Addr) (hne : p ≠ a) : writeMem1 mem a v p = mem p := by
  simp [writeMem1, hne]

private theorem writeMem1_same (mem : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8) :
    writeMem1 mem a v a = v := by
  simp [writeMem1]

private theorem read64Mem_writeMem1_disjoint (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (kSlot kByte : Nat) (hlo : 144 ≤ sp0.toNat) (hkSlot : kSlot + 8 ≤ 144) (hkByte : kByte < 144)
    (hdisj : kByte < kSlot ∨ kSlot + 8 ≤ kByte) (v : BitVec 8) :
    read64Mem (writeMem1 mem (sp0 - 144#64 + BitVec.ofNat 64 kByte) v)
      (sp0 - 144#64 + BitVec.ofNat 64 kSlot) =
    read64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 kSlot) := by
  have hb (j : Nat) (hj : j < 8) :
      writeMem1 mem (sp0 - 144#64 + BitVec.ofNat 64 kByte) v
        (sp0 - 144#64 + BitVec.ofNat 64 kSlot + BitVec.ofNat 64 j) =
      mem (sp0 - 144#64 + BitVec.ofNat 64 kSlot + BitVec.ofNat 64 j) := by
    apply writeMem1_outside
    intro heq
    have ht := congrArg BitVec.toNat heq
    rw [show (144#64 : Addr) = BitVec.ofNat 64 144 from rfl,
        BitVec.add_assoc, bv_ofNat_add,
        stack_sub_add_toNat _ 144 (kSlot + j) hlo (by omega),
        stack_sub_add_toNat _ 144 kByte hlo (by omega)] at ht
    omega
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]

/-! ## Section 8: `RunEnv`, Prologue, Copy Loop, `crypto_sha256` Call, Epilogue -/

structure RunEnv (e : Lantern.Proofs.RISCV64.Contract.Env)
    (m : Lantern.Reference.Memory) (a : Args) : Prop where
  hfix : fixEnv e
  hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
    (spec.readable m a) (spec.writable m a) e m
  hentry : spec.entry m a

private theorem runEnv_stackRAM {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    0x80000000 + 624 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
  have hsb : spec.stackBound .riscv64 m a = 624 := rfl
  simpa [hsb] using hr.hadm.stackRAM

private theorem runEnv_stack144_win {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) (off size : Nat)
    (h1 : off + size ≤ 144) (hpos : 0 < size) :
    RAMWindow (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 off) size := by
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hto : (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 off).toNat =
      (e.cpu.reg 2#5).toNat - 144 + off :=
    stack_sub_add_toNat _ 144 off (by omega) (by omega)
  refine ⟨by omega, by omega⟩

private theorem runEnv_stack_aligned {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) (off : Nat)
    (hoff : off ≤ 144) (hoff8 : off % 8 = 0) :
    (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  obtain ⟨hlo, hhi⟩ := runEnv_stackRAM hr
  have hsp16 := hr.hadm.spAligned
  change (e.cpu.reg 2#5).toNat % 16 = 0 at hsp16
  rw [stack_sub_add_toNat _ 144 off (by omega) hoff]
  omega

private theorem read64Mem_store64Mem_disjoint_k0 (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (k1 : Nat) (hlo : 144 ≤ sp0.toNat) (hk1 : k1 + 8 ≤ 144) (hdisj : 8 ≤ k1) (v : BitVec 64) :
    read64Mem (store64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k1) v) (sp0 - 144#64) =
      read64Mem mem (sp0 - 144#64) := by
  have hadd0 : sp0 - 144#64 = sp0 - 144#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  conv_lhs => arg 2; rw [hadd0]
  rw [read64Mem_store64Mem_disjoint mem sp0 k1 0 hlo hk1 (by omega) (by omega) v, ← hadd0]

private theorem read64Mem_writeMem1_disjoint_k0 (mem : Lantern.Reference.Memory) (sp0 : Addr)
    (kByte : Nat) (hlo : 144 ≤ sp0.toNat) (hkByte : kByte < 144) (hdisj : 8 ≤ kByte) (v : BitVec 8) :
    read64Mem (writeMem1 mem (sp0 - 144#64 + BitVec.ofNat 64 kByte) v) (sp0 - 144#64) =
      read64Mem mem (sp0 - 144#64) := by
  have hadd0 : sp0 - 144#64 = sp0 - 144#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  conv_lhs => arg 2; rw [hadd0]
  rw [read64Mem_writeMem1_disjoint mem sp0 0 kByte hlo (by omega) hkByte (by omega) v, ← hadd0]

private theorem store64Mem_outside_nat (mem : Lantern.Reference.Memory) (sp0 : Addr) (k : Nat)
    (hlo : 144 ≤ sp0.toNat) (hk : k + 8 ≤ 144) (v : BitVec 64)
    (p : Addr) (hp : ∀ j : Nat, j < 8 → sp0 - 144#64 + BitVec.ofNat 64 (k + j) ≠ p) :
    store64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k) v p = mem p := by
  rw [show (144#64 : Addr) = BitVec.ofNat 64 144 from rfl, addr_sub_add_eq sp0 144 k hlo (by omega)]
  apply store64Mem_outside
  · have := sp0.isLt; unfold Fits; omega
  · intro hw
    rcases hw with ⟨h1, h2⟩
    have hj : p.toNat - (sp0.toNat - 144 + k) < 8 := by omega
    apply hp (p.toNat - (sp0.toNat - 144 + k)) hj
    apply BitVec.eq_of_toNat_eq
    rw [show (144#64 : Addr) = BitVec.ofNat 64 144 from rfl,
        stack_sub_add_toNat _ 144 (k + (p.toNat - (sp0.toNat - 144 + k))) hlo (by omega)]
    omega

private theorem CodeLoaded.congrMem {base : Addr} {mem mem' : Lantern.Reference.Memory}
    (loaded : CodeLoaded base textSize mem)
    (same : ∀ j < textSize, mem' (base + BitVec.ofNat 64 j) = mem (base + BitVec.ofNat 64 j)) :
    CodeLoaded base textSize mem' := by
  refine ⟨loaded.room, fun j hj => ?_, fun j hj => ?_⟩
  · rw [same j (by have := loaded.room; unfold codeSize at hj; omega)]
    exact loaded.caller j hj
  · rw [same (shaOffset textSize + j) (by have := loaded.room; unfold shaOffset; omega)]
    exact loaded.sha j hj

private theorem codeLoaded_write64_pres {base : Addr} {sp0 : Addr} {mem : Lantern.Reference.Memory}
    (hload : CodeLoaded base textSize mem) (hlo : 624 ≤ sp0.toNat)
    (hstkApart : ∀ p, ((sp0.toNat - 624 ≤ p.toNat ∧ p.toNat < sp0.toNat)) → ¬Within base.toNat textSize p)
    (hplaced : RAMWindow base textSize) (k : Nat) (hk : k + 8 ≤ 144) (v : BitVec 64) :
    CodeLoaded base textSize (store64Mem mem (sp0 - 144#64 + BitVec.ofNat 64 k) v) := by
  apply CodeLoaded.congrMem hload
  intro i hi
  rw [store64Mem_outside_nat mem sp0 k (by omega) hk v]
  intro j hj heq
  have hno := hplaced.noWrap
  have hmem_to : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply hstkApart (base + BitVec.ofNat 64 i) _ (by unfold Within; rw [hmem_to]; omega)
  rw [← heq, stack_sub_add_toNat _ 144 (k + j) (by omega) (by omega)]
  omega

private theorem codeLoaded_writeByte_pres {base : Addr} {sp0 : Addr} {mem : Lantern.Reference.Memory}
    (hload : CodeLoaded base textSize mem) (hlo : 624 ≤ sp0.toNat)
    (hstkApart : ∀ p, (sp0.toNat - 624 ≤ p.toNat ∧ p.toNat < sp0.toNat) → ¬Within base.toNat textSize p)
    (hplaced : RAMWindow base textSize) (k : Nat) (hk : k < 144) (v : BitVec 8) :
    CodeLoaded base textSize (writeMem1 mem (sp0 - 144#64 + BitVec.ofNat 64 k) v) := by
  apply CodeLoaded.congrMem hload
  intro i hi
  rw [writeMem1_outside]
  intro heq
  have hno := hplaced.noWrap
  have hmem_to : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply hstkApart (base + BitVec.ofNat 64 i) _ (by unfold Within; rw [hmem_to]; omega)
  rw [heq, stack_sub_add_toNat _ 144 k (by omega) (by omega)]
  omega

/-! ### Prologue State & Events (`0x00..0x16`) -/

def prologueEvents (base sp0 : Addr) (a : Args) : List Event :=
  let sp1 := sp0 - 144#64
  [ { pc := base + 0#64, sp := sp0, accesses := [], target := none },
    { pc := base + 2#64, sp := sp1, accesses := [⟨true, sp1 + 128#64, 8⟩], target := none },
    { pc := base + 4#64, sp := sp1, accesses := [⟨false, addr a.length, 8⟩], target := none },
    { pc := base + 6#64, sp := sp1, accesses := [], target := none },
    { pc := base + 10#64, sp := sp1, accesses := [⟨true, sp1, 8⟩], target := none },
    { pc := base + 12#64, sp := sp1, accesses := [], target := none },
    { pc := base + 14#64, sp := sp1, accesses := [⟨true, sp1 + 8#64, 8⟩], target := none },
    { pc := base + 16#64, sp := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none },
    { pc := base + 18#64, sp := sp1, accesses := [], target := none },
    { pc := base + 22#64, sp := sp1, accesses := [], target := none } ]

structure ProloguePost (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.base + (if (a.byteCount m) = 0 then 40#64 else 24#64)
  ra : s.reg 1#5 = e.cpu.reg 1#5
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 144#64
  a0 : s.reg 10#5 = addr a.bytes
  a1 : s.reg 11#5 = BitVec.ofNat 64 (a.byteCount m)
  a2 : s.reg 12#5 = addr a.digest
  t1 : s.reg 6#5 = e.cpu.reg 2#5 - 144#64 + 24#64
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base e.textBytes s.mem
  outside : ∀ p, ¬stack e p → s.mem p = m p
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 128#64) = e.cpu.reg 1#5
  slotSize : read64Mem s.mem (e.cpu.reg 2#5 - 144#64) = BitVec.ofNat 64 ((a.byteCount m) + 24)
  slotOff : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 8#64) = 24#64
  slotCnt : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 16#64) = BitVec.ofNat 64 (a.byteCount m)

private theorem run_prologue {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ m9 s9, SystemRegistersAgree e.sail m9 ∧ StateAgrees ramWindowPred m9 s9 ∧ ScalarBoard m9 ∧
      ProloguePost e m a s9 ∧
      (∀ mf sf evsTail, SailWalk e.textBytes e.base (shaAddress e) m9 s9 mf sf evsTail →
        SailWalk e.textBytes e.base (shaAddress e) e.sail e.cpu mf sf (prologueEvents e.base (e.cpu.reg 2#5) a ++ evsTail)) := by
  have hf := hr.hfix
  have ha := hr.hadm
  have he := hr.hentry
  have hboard0 : ScalarBoard e.sail := by rw [← hf.2.2.2.2.1]; exact ha.board
  have hview0 : StateAgrees ramWindowPred e.sail e.cpu := by rw [← hf.2.2.2.2.2.1]; exact ha.view
  have hplaced : RAMWindow e.base e.textBytes := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hload0 : CodeLoaded e.base e.textBytes e.cpu.mem := by rw [← hf.2.2.2.2.2.2.2.1]; exact ha.imageRead
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hpc0 : e.cpu.pc = e.base + 0#64 := by
    have hp := ha.pc; rw [hf.1] at hp; simpa using hp
  have ha0_0 : e.cpu.reg 10#5 = addr a.bytes := by
    have hlen : 0 < (argsList a).length := by simp [argsList]
    simpa [argsList] using ha.argRegs 0 hlen
  have ha1_0 : e.cpu.reg 11#5 = addr a.length := by
    have hlen : 1 < (argsList a).length := by simp [argsList]
    simpa [argsList] using ha.argRegs 1 hlen
  have ha2_0 : e.cpu.reg 12#5 = addr a.digest := by
    have hlen : 2 < (argsList a).length := by simp [argsList]
    simpa [argsList] using ha.argRegs 2 hlen
  have hstkRam := runEnv_stackRAM hr
  have hbd : e.bound = 624 := ha.stackBound
  have hstkApart : ∀ p, (e.cpu.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat →
      ¬Within e.base.toNat e.textBytes p := by
    intro p hp hw
    apply (ha.stackApart p (by unfold stack; rw [hbd]; exact hp)).1
    unfold image; exact hw
  have hne64 : shaAddress e ≠ e.base + 0#64 :=
    (caller_ne_sha hplaced hload0.room 0 (by decide)).symm
  have hne_off := caller_ne_sha hplaced hload0.room
  -- Step 1: i00 @ 0x00
  obtain ⟨m1, hs1, hb1, hag1, sys1⟩ := step_i00 hboard0 hview0 hplaced hbase8 hload0 hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 2#64 := by rw [hs1_eq, cpuStep_i00]; simp [cpuPut, cpuAdvance, hpc0]
  have hs1_sp : s1.reg 2#5 = e.cpu.reg 2#5 - 144#64 := by rw [hs1_eq, cpuStep_i00, cpuPut_reg_eq _ 2#5 (by decide)]
  have hs1_reg {r : Reg} (hr2 : r ≠ 2#5) : s1.reg r = e.cpu.reg r := by rw [hs1_eq, cpuStep_i00, cpuPut_reg_ne _ 2#5 r hr2]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_i00]; rfl
  have hs1_load : CodeLoaded e.base e.textBytes s1.mem := by rw [hs1_mem]; exact hload0
  have hev1 : mkEvent e.cpu i00 = { pc := e.base + 0#64, sp := e.cpu.reg 2#5, accesses := [], target := none } := by
    simp [mkEvent, instrAccesses, hpc0]
  -- Step 2: i02 @ 0x02 (sd ra, 128(sp))
  have hwin128 : RAMWindow (s1.reg 2#5 + 128#64) 8 := by rw [hs1_sp]; exact runEnv_stack144_win hr 128 8 (by omega) (by omega)
  have hal128 : (s1.reg 2#5 + 128#64).toNat % 8 = 0 := by rw [hs1_sp]; exact runEnv_stack_aligned hr 128 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2, sys2⟩ := step_i02 hb1 hag1 hplaced hbase8 hs1_load hs1_pc hwin128 hal128
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i02 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 4#64 := by rw [hs2_eq, cpuStep_i02]; simp [cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_reg (r : Reg) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_i02]; rfl
  have hs2_mem : s2.mem = store64Mem s1.mem (e.cpu.reg 2#5 - 144#64 + 128#64) (e.cpu.reg 1#5) := by
    rw [hs2_eq, cpuStep_i02, hs1_sp, hs1_reg (by decide)]
  have hs2_load : CodeLoaded e.base e.textBytes s2.mem := by
    rw [hs2_mem, hs1_mem]
    exact codeLoaded_write64_pres hload0 (by omega) hstkApart hplaced 128 (by omega) _
  have hev2 : mkEvent s1 i02 = { pc := e.base + 2#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨true, e.cpu.reg 2#5 - 144#64 + 128#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs1_pc, hs1_sp]
  have hlenFit : Fits a.length 8 := he.2.2.2.2.2.2.2.1
  have hlenNat : ∀ j < 8, (addr a.length + BitVec.ofNat 64 j).toNat = a.length + j := by
    intro j hj
    unfold addr Fits at *
    rw [bv_ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenRead : ∀ j < 8, spec.readable m a (addr a.length + BitVec.ofNat 64 j) := by
    intro j hj
    right; unfold Within; rw [hlenNat j hj]; omega
  have hlenWin : RAMWindow (addr a.length) 8 := by
    have h0 := ha.readPerm _ (hlenRead 0 (by decide))
    have h7 := ha.readPerm _ (hlenRead 7 (by decide))
    rw [hf.2.2.2.2.2.2.2.2.1, ramWindowPred, decide_eq_true_eq] at h0 h7
    have hn0 := hlenNat 0 (by decide)
    have hn7 := hlenNat 7 (by decide)
    change 0x80000000 ≤ (addr a.length).toNat ∧ (addr a.length).toNat + 8 ≤ 0x100000000
    have hnat : (addr a.length).toNat = a.length := by simpa only [BitVec.add_zero, Nat.add_zero] using hn0
    change 0x80000000 ≤ (addr a.length + 0#64).toNat ∧
      (addr a.length + 0#64).toNat + 1 ≤ 0x100000000 at h0
    change 0x80000000 ≤ (addr a.length + 7#64).toNat ∧
      (addr a.length + 7#64).toNat + 1 ≤ 0x100000000 at h7
    rw [hn0] at h0; rw [hn7] at h7; rw [hnat]
    exact ⟨by have := h0.1; omega, by have := h7.2; omega⟩
  have hs2_a1 : s2.reg 11#5 = addr a.length := by
    rw [hs2_reg, hs1_reg (by decide : (11#5 : Reg) ≠ 2#5), ha1_0]
  have hlenAlign : (s2.reg 11#5).toNat % 8 = 0 := by
    rw [hs2_a1, show (addr a.length).toNat = a.length from by
      simpa only [BitVec.add_zero, Nat.add_zero] using hlenNat 0 (by decide)]
    exact he.2.2.2.2.2.2.1
  have hwinLen : RAMWindow (s2.reg 11#5) 8 := hs2_a1.symm ▸ hlenWin
  obtain ⟨mLen, hsLen, hbLen, hagLen, sysLen⟩ := step_i04 hb2 hag2 hplaced hbase8 hs2_load hs2_pc hwinLen hlenAlign
  obtain ⟨sLen, hsLen_eq⟩ : ∃ sLen : CPU, sLen = cpuStep s2 i04 := ⟨_, rfl⟩
  rw [← hsLen_eq] at hagLen
  have hsLen_pc : sLen.pc = e.base + 6#64 := by
    rw [hsLen_eq, cpuStep_i04]; simp [cpuPut, cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hsLen_reg {r : Reg} (hr11 : r ≠ 11#5) : sLen.reg r = s2.reg r := by
    rw [hsLen_eq, cpuStep_i04, cpuPut_reg_ne _ 11#5 r hr11]; rfl
  have hsLen_sp : sLen.reg 2#5 = e.cpu.reg 2#5 - 144#64 := by
    rw [hsLen_reg (by decide), hs2_reg, hs1_sp]
  have hsLen_mem : sLen.mem = s2.mem := by rw [hsLen_eq, cpuStep_i04]; rfl
  have hsLen_load : CodeLoaded e.base e.textBytes sLen.mem := by rw [hsLen_mem]; exact hs2_load
  have hsLen_a1 : sLen.reg 11#5 = BitVec.ofNat 64 (a.byteCount m) := by
    rw [hsLen_eq, cpuStep_i04, cpuPut_reg_eq _ 11#5 (by decide), hs2_a1]
    rw [show read64Mem s2.mem (addr a.length) = read64Mem m (addr a.length) from by
      unfold read64Mem
      have hbyte (j : Nat) (hj : j < 8) : s2.mem (addr a.length + BitVec.ofNat 64 j) =
          m (addr a.length + BitVec.ofNat 64 j) := by
        rw [hs2_mem, hs1_mem, store64Mem_outside_nat _ _ 128 (by omega) (by omega)]
        · exact ha.memory _
        · intro k hk heq
          have hstk : stack e (addr a.length + BitVec.ofNat 64 j) := by
            unfold stack; change (e.cpu.reg 2#5).toNat - e.bound ≤ _ ∧ _ < (e.cpu.reg 2#5).toNat
            rw [← heq, hbd, stack_sub_add_toNat _ 144 (128 + k) (by omega) (by omega)]
            omega
          exact (ha.stackApart _ hstk).2.1 (hlenRead j hj)
      have hbyte0 : s2.mem (addr a.length) = m (addr a.length) := by
        simpa only [BitVec.add_zero] using hbyte 0 (by decide)
      rw [hbyte0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
        hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]]
    exact read64Mem_eq_ofNat_u64At m a.length hlenFit
  have hevLen : mkEvent s2 i04 =
      { pc := e.base + 4#64, sp := e.cpu.reg 2#5 - 144#64,
        accesses := [⟨false, addr a.length, 8⟩], target := none } := by
    change (⟨s2.pc, s2.reg 2#5, [⟨false, s2.reg 11#5 + 0#64, 8⟩], none⟩ : Event) = _
    rw [hs2_pc, hs2_a1, hs2_reg, hs1_sp, BitVec.add_zero]
  -- Step 3: i06 @ 0x06 (addi t0, a1, 24)
  obtain ⟨m3, hs3, hb3, hag3, sys3⟩ := step_i06 hbLen hagLen hplaced hbase8 hsLen_load hsLen_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep sLen i06 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 10#64 := by rw [hs3_eq, cpuStep_i06]; simp [cpuPut, cpuAdvance, hsLen_pc, BitVec.add_assoc]
  have hs3_t0 : s3.reg 5#5 = BitVec.ofNat 64 ((a.byteCount m) + 24) := by
    rw [hs3_eq, cpuStep_i06, cpuPut_reg_eq _ 5#5 (by decide), hsLen_a1,
      show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]
  have hs3_reg {r : Reg} (hr5 : r ≠ 5#5) : s3.reg r = sLen.reg r := by rw [hs3_eq, cpuStep_i06, cpuPut_reg_ne _ 5#5 r hr5]; rfl
  have hs3_mem : s3.mem = sLen.mem := by rw [hs3_eq, cpuStep_i06]; rfl
  have hs3_load : CodeLoaded e.base e.textBytes s3.mem := by rw [hs3_mem]; exact hsLen_load
  have hev3 : mkEvent sLen i06 = { pc := e.base + 6#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hsLen_pc, hsLen_sp]
  -- Step 4: i0a @ 0x0a (sd t0, 0(sp))
  have hwin0 : RAMWindow (s3.reg 2#5) 8 := by
    rw [hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_sp]
    simpa only [BitVec.add_zero] using runEnv_stack144_win hr 0 8 (by omega) (by omega)
  have hal0 : (s3.reg 2#5).toNat % 8 = 0 := by
    rw [hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_sp]
    simpa only [BitVec.add_zero] using runEnv_stack_aligned hr 0 (by omega) (by decide)
  obtain ⟨m4, hs4, hb4, hag4, sys4⟩ := step_i0a hb3 hag3 hplaced hbase8 hs3_load hs3_pc hwin0 hal0
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i0a := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + 12#64 := by rw [hs4_eq, cpuStep_i0a]; simp [cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_i0a]; rfl
  have hs4_mem : s4.mem = store64Mem s3.mem (e.cpu.reg 2#5 - 144#64) (BitVec.ofNat 64 ((a.byteCount m) + 24)) := by
    rw [hs4_eq, cpuStep_i0a, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_reg (by decide), hs2_reg, hs1_sp, hs3_t0]
  have hs4_load : CodeLoaded e.base e.textBytes s4.mem := by
    rw [hs4_mem]
    simpa only [BitVec.add_zero] using codeLoaded_write64_pres hs3_load (by omega) hstkApart hplaced 0 (by omega) _
  have hev4 : mkEvent s3 i0a = { pc := e.base + 10#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨true, e.cpu.reg 2#5 - 144#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs3_pc, hs3_reg, hsLen_sp]
  -- Step 5: i0c @ 0x0c (li t0, 24)
  obtain ⟨m5, hs5, hb5, hag5, sys5⟩ := step_i0c hb4 hag4 hplaced hbase8 hs4_load hs4_pc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i0c := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + 14#64 := by rw [hs5_eq, cpuStep_i0c]; simp [cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc]
  have hs5_t0 : s5.reg 5#5 = 24#64 := by rw [hs5_eq, cpuStep_i0c, cpuPut_reg_eq _ 5#5 (by decide)]
  have hs5_reg {r : Reg} (hr5 : r ≠ 5#5) : s5.reg r = s4.reg r := by rw [hs5_eq, cpuStep_i0c, cpuPut_reg_ne _ 5#5 r hr5]; rfl
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_i0c]; rfl
  have hs5_load : CodeLoaded e.base e.textBytes s5.mem := by rw [hs5_mem]; exact hs4_load
  have hev5 : mkEvent s4 i0c = { pc := e.base + 12#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs4_pc, hs4_reg, hs3_reg, hsLen_sp]
  -- Step 6: i0e @ 0x0e (sd t0, 8(sp))
  have hwin8 : RAMWindow (s5.reg 2#5 + 8#64) 8 := by
    rw [hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_sp]
    exact runEnv_stack144_win hr 8 8 (by omega) (by omega)
  have hal8 : (s5.reg 2#5 + 8#64).toNat % 8 = 0 := by
    rw [hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_sp]
    exact runEnv_stack_aligned hr 8 (by omega) (by decide)
  obtain ⟨m6, hs6, hb6, hag6, sys6⟩ := step_i0e hb5 hag5 hplaced hbase8 hs5_load hs5_pc hwin8 hal8
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i0e := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = e.base + 16#64 := by rw [hs6_eq, cpuStep_i0e]; simp [cpuAdvance, hs5_pc, BitVec.add_assoc]
  have hs6_reg (r : Reg) : s6.reg r = s5.reg r := by rw [hs6_eq, cpuStep_i0e]; rfl
  have hs6_mem : s6.mem = store64Mem s5.mem (e.cpu.reg 2#5 - 144#64 + 8#64) 24#64 := by
    rw [hs6_eq, cpuStep_i0e, hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_reg (by decide), hs2_reg, hs1_sp, hs5_t0]
  have hs6_load : CodeLoaded e.base e.textBytes s6.mem := by
    rw [hs6_mem]
    exact codeLoaded_write64_pres hs5_load (by omega) hstkApart hplaced 8 (by omega) _
  have hev6 : mkEvent s5 i0e = { pc := e.base + 14#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨true, e.cpu.reg 2#5 - 144#64 + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs5_pc, hs5_reg, hs4_reg, hs3_reg, hsLen_sp]
  -- Step 7: i10 @ 0x10 (sd a1, 16(sp))
  have hwin16 : RAMWindow (s6.reg 2#5 + 16#64) 8 := by
    rw [hs6_reg, hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_sp]
    exact runEnv_stack144_win hr 16 8 (by omega) (by omega)
  have hal16 : (s6.reg 2#5 + 16#64).toNat % 8 = 0 := by
    rw [hs6_reg, hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_sp]
    exact runEnv_stack_aligned hr 16 (by omega) (by decide)
  obtain ⟨m7, hs7, hb7, hag7, sys7⟩ := step_i10 hb6 hag6 hplaced hbase8 hs6_load hs6_pc hwin16 hal16
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i10 := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = e.base + 18#64 := by rw [hs7_eq, cpuStep_i10]; simp [cpuAdvance, hs6_pc, BitVec.add_assoc]
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq, cpuStep_i10]; rfl
  have hs7_a1 : s7.reg 11#5 = BitVec.ofNat 64 (a.byteCount m) := by
    rw [hs7_reg, hs6_reg, hs5_reg (by decide), hs4_reg, hs3_reg (by decide : (11#5 : Reg) ≠ 5#5), hsLen_a1]
  have hs7_mem : s7.mem = store64Mem s6.mem (e.cpu.reg 2#5 - 144#64 + 16#64) (BitVec.ofNat 64 (a.byteCount m)) := by
    rw [hs7_eq, cpuStep_i10, hs6_reg, hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_reg (by decide), hs2_reg, hs1_sp,
      hs6_reg, hs5_reg (by decide), hs4_reg, hs3_reg (by decide : (11#5 : Reg) ≠ 5#5), hsLen_a1]
  have hs7_load : CodeLoaded e.base e.textBytes s7.mem := by
    rw [hs7_mem]
    exact codeLoaded_write64_pres hs6_load (by omega) hstkApart hplaced 16 (by omega) _
  have hev7 : mkEvent s6 i10 = { pc := e.base + 16#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨true, e.cpu.reg 2#5 - 144#64 + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs6_pc, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hsLen_sp]
  -- Step 8: i12 @ 0x12 (addi t1, sp, 24)
  obtain ⟨m8, hs8, hb8, hag8, sys8⟩ := step_i12 hb7 hag7 hplaced hbase8 hs7_load hs7_pc
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i12 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = e.base + 22#64 := by rw [hs8_eq, cpuStep_i12]; simp [cpuPut, cpuAdvance, hs7_pc, BitVec.add_assoc]
  have hs8_t1 : s8.reg 6#5 = e.cpu.reg 2#5 - 144#64 + 24#64 := by
    rw [hs8_eq, cpuStep_i12, cpuPut_reg_eq _ 6#5 (by decide),
      hs7_reg, hs6_reg, hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_sp]
  have hs8_reg {r : Reg} (hr6 : r ≠ 6#5) : s8.reg r = s7.reg r := by rw [hs8_eq, cpuStep_i12, cpuPut_reg_ne _ 6#5 r hr6]; rfl
  have hs8_mem : s8.mem = s7.mem := by rw [hs8_eq, cpuStep_i12]; rfl
  have hs8_load : CodeLoaded e.base e.textBytes s8.mem := by rw [hs8_mem]; exact hs7_load
  have hev8 : mkEvent s7 i12 = { pc := e.base + 18#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs7_pc, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hsLen_sp]
  -- Step 9: i16 @ 0x16 (c.beqz a1, +18)
  obtain ⟨m9, hs9, hb9, hag9, sys9⟩ := step_i16 hb8 hag8 hplaced hbase8 hs8_load hs8_pc
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 i16 := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs8_a1 : s8.reg 11#5 = BitVec.ofNat 64 (a.byteCount m) := by rw [hs8_reg (by decide)]; exact hs7_a1
  have ha_eq0 : (BitVec.ofNat 64 (a.byteCount m) = 0#64) ↔ (a.byteCount m) = 0 := by
    have hn : (a.byteCount m) ≤ 96 := he.2.1
    constructor
    · intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
      exact ht
    · intro h0; rw [h0]
  have hs9_pc : s9.pc = e.base + (if (a.byteCount m) = 0 then 40#64 else 24#64) := by
    rw [hs9_eq, cpuStep_i16, hs8_a1]
    by_cases h0 : (a.byteCount m) = 0
    · have ht : BitVec.ofNat 64 (a.byteCount m) = 0#64 := ha_eq0.mpr h0
      simp [h0, hs8_pc, BitVec.add_assoc]
    · have hf' : BitVec.ofNat 64 (a.byteCount m) ≠ 0#64 := mt ha_eq0.mp h0
      simp [h0, hf', cpuAdvance, hs8_pc, BitVec.add_assoc]
  have hs9_reg (r : Reg) : s9.reg r = s8.reg r := by rw [hs9_eq, cpuStep_i16]; rfl
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_eq, cpuStep_i16]
  have hev9 : mkEvent s8 i16 = { pc := e.base + 22#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs8_pc, hs8_reg, hs7_reg, hs6_reg,
      hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_sp]
  have hmem_pres (p : Addr) (hns : ¬stack e p) : s9.mem p = m p := by
    have hns' : ¬((e.cpu.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat) := by
      intro hp; apply hns; unfold stack; rw [hbd]; exact hp
    have hout (k : Nat) (hk : k + 8 ≤ 144) (v : BitVec 64) (mem : Lantern.Reference.Memory) :
        store64Mem mem (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 k) v p = mem p := by
      apply store64Mem_outside_nat mem _ k (by omega) hk v p
      intro j hj heq; apply hns'
      rw [← heq, stack_sub_add_toNat _ 144 (k + j) (by omega) (by omega)]; omega
    rw [hs9_mem, hs8_mem, hs7_mem, hout 16 (by omega), hs6_mem, hout 8 (by omega),
        hs5_mem, hs4_mem, show e.cpu.reg 2#5 - 144#64 = e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 0 from by simp,
        hout 0 (by omega), hs3_mem, hsLen_mem, hs2_mem, hout 128 (by omega), hs1_mem]
    exact ha.memory p
  have hadd0 : e.cpu.reg 2#5 - 144#64 = e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have hslot_ra : read64Mem s9.mem (e.cpu.reg 2#5 - 144#64 + 128#64) = e.cpu.reg 1#5 := by
    have hfit128 : Fits (e.cpu.reg 2#5 - 144#64 + 128#64).toNat 8 := by
      rw [stack_sub_add_toNat _ 144 128 (by omega) (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    rw [hs9_mem, hs8_mem, hs7_mem,
      read64Mem_store64Mem_disjoint _ (e.cpu.reg 2#5) 16 128 (by omega) (by omega) (by omega) (by omega),
      hs6_mem, read64Mem_store64Mem_disjoint _ (e.cpu.reg 2#5) 8 128 (by omega) (by omega) (by omega) (by omega),
      hs5_mem, hs4_mem]
    conv_lhs => arg 1; arg 2; rw [hadd0]
    rw [read64Mem_store64Mem_disjoint _ (e.cpu.reg 2#5) 0 128 (by omega) (by omega) (by omega) (by omega),
      hs3_mem, hsLen_mem, hs2_mem]
    rw [show e.cpu.reg 2#5 - 144#64 + 128#64 = addr ((e.cpu.reg 2#5 - 144#64 + 128#64).toNat) from by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (e.cpu.reg 2#5 - 144#64 + 128#64).isLt; exact this)]]
    exact read64Mem_store64Mem_same _ _ (e.cpu.reg 1#5) hfit128
  have hslot_sz : read64Mem s9.mem (e.cpu.reg 2#5 - 144#64) = BitVec.ofNat 64 ((a.byteCount m) + 24) := by
    have hfit0 : Fits (e.cpu.reg 2#5 - 144#64).toNat 8 := by
      rw [stack_sub_toNat _ 144 (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    rw [hs9_mem, hs8_mem, hs7_mem,
      read64Mem_store64Mem_disjoint_k0 _ (e.cpu.reg 2#5) 16 (by omega) (by omega) (by omega),
      hs6_mem, read64Mem_store64Mem_disjoint_k0 _ (e.cpu.reg 2#5) 8 (by omega) (by omega) (by omega),
      hs5_mem, hs4_mem]
    rw [show e.cpu.reg 2#5 - 144#64 = addr ((e.cpu.reg 2#5 - 144#64).toNat) from by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact (e.cpu.reg 2#5 - 144#64).isLt)]]
    exact read64Mem_store64Mem_same s3.mem (e.cpu.reg 2#5 - 144#64).toNat (BitVec.ofNat 64 ((a.byteCount m) + 24)) hfit0
  have hslot_off : read64Mem s9.mem (e.cpu.reg 2#5 - 144#64 + 8#64) = 24#64 := by
    have hfit8 : Fits (e.cpu.reg 2#5 - 144#64 + 8#64).toNat 8 := by
      rw [stack_sub_add_toNat _ 144 8 (by omega) (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    rw [hs9_mem, hs8_mem, hs7_mem,
      read64Mem_store64Mem_disjoint _ (e.cpu.reg 2#5) 16 8 (by omega) (by omega) (by omega) (by omega),
      hs6_mem]
    rw [show e.cpu.reg 2#5 - 144#64 + 8#64 = addr ((e.cpu.reg 2#5 - 144#64 + 8#64).toNat) from by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact (e.cpu.reg 2#5 - 144#64 + 8#64).isLt)]]
    exact read64Mem_store64Mem_same s5.mem _ 24#64 hfit8
  have hslot_cnt : read64Mem s9.mem (e.cpu.reg 2#5 - 144#64 + 16#64) = BitVec.ofNat 64 (a.byteCount m) := by
    have hfit16 : Fits (e.cpu.reg 2#5 - 144#64 + 16#64).toNat 8 := by
      rw [stack_sub_add_toNat _ 144 16 (by omega) (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    rw [hs9_mem, hs8_mem, hs7_mem]
    rw [show e.cpu.reg 2#5 - 144#64 + 16#64 = addr ((e.cpu.reg 2#5 - 144#64 + 16#64).toNat) from by
      apply BitVec.eq_of_toNat_eq; unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact (e.cpu.reg 2#5 - 144#64 + 16#64).isLt)]]
    exact read64Mem_store64Mem_same s6.mem _ (BitVec.ofNat 64 (a.byteCount m)) hfit16
  have hpres : ∀ r ∈ lp64dPreservedRegs, s9.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hs9_reg, hs8_reg (by decide : (2#5 : Reg) ≠ 6#5), hs7_reg, hs6_reg,
        hs5_reg (by decide : (2#5 : Reg) ≠ 5#5), hs4_reg, hs3_reg (by decide : (2#5 : Reg) ≠ 5#5), hsLen_sp]
    all_goals
      (simp (discharger := decide) [hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg,
         hs4_reg, hs3_reg, hsLen_reg, hs2_reg, hs1_reg])
  have hpost : ProloguePost e m a s9 :=
    { pc := hs9_pc
      ra := by rw [hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg, hs5_reg (by decide),
        hs4_reg, hs3_reg (by decide), hsLen_reg (by decide), hs2_reg, hs1_reg (by decide)]
      sp := by rw [hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg, hs5_reg (by decide),
        hs4_reg, hs3_reg (by decide), hsLen_sp]
      a0 := by rw [hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg, hs5_reg (by decide),
        hs4_reg, hs3_reg (by decide), hsLen_reg (by decide), hs2_reg, hs1_reg (by decide), ha0_0]
      a1 := hs9_reg 11#5 ▸ hs8_a1
      a2 := by rw [hs9_reg, hs8_reg (by decide), hs7_reg, hs6_reg, hs5_reg (by decide),
        hs4_reg, hs3_reg (by decide), hsLen_reg (by decide), hs2_reg, hs1_reg (by decide), ha2_0]
      t1 := by rw [hs9_reg, hs8_t1]
      pres := hpres
      loaded := by rw [hs9_mem]; exact hs8_load
      outside := hmem_pres
      slotRa := hslot_ra
      slotSize := hslot_sz
      slotOff := hslot_off
      slotCnt := hslot_cnt }
  refine ⟨m9, s9, (((((((((sys1.trans sys2).trans sysLen).trans sys3).trans sys4).trans sys5).trans sys6).trans sys7).trans sys8).trans sys9), hag9, hb9, hpost, fun mf sf evsTail htail => ?_⟩
  have w8 := SailWalk.step' (by rw [hs8_pc]; exact hne_off 22 (by omega)) hs9 (by decide) hs9_eq hag9 htail
  have w7 := SailWalk.step' (by rw [hs7_pc]; exact hne_off 18 (by omega)) hs8 (by decide) hs8_eq hag8 w8
  have w6 := SailWalk.step' (by rw [hs6_pc]; exact hne_off 16 (by omega)) hs7 (by decide) hs7_eq hag7 w7
  have w5 := SailWalk.step' (by rw [hs5_pc]; exact hne_off 14 (by omega)) hs6 (by decide) hs6_eq hag6 w6
  have w4 := SailWalk.step' (by rw [hs4_pc]; exact hne_off 12 (by omega)) hs5 (by decide) hs5_eq hag5 w5
  have w3 := SailWalk.step' (by rw [hs3_pc]; exact hne_off 10 (by omega)) hs4 (by decide) hs4_eq hag4 w4
  have wLen := SailWalk.step' (by rw [hsLen_pc]; exact hne_off 6 (by omega)) hs3
    (by decide) hs3_eq hag3 w3
  have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne_off 4 (by omega)) hsLen
    (by decide) hsLen_eq hagLen wLen
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne_off 2 (by omega)) hs2 (by decide) hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hpc0]; exact hne64.symm) hs1 (by decide) hs1_eq hag1 w1
  simpa only [prologueEvents, hev1, hev2, hevLen, hev3, hev4, hev5, hev6, hev7, hev8, hev9, List.cons_append, List.nil_append] using w0

/-! ### Copy Loop (`0x18..0x26`, `k` remaining iterations) -/

def loopIterEvents (base sp0 : Addr) (a : Args) (idx : Nat) : List Event :=
  let sp1 := sp0 - 144#64
  [ { pc := base + 24#64, sp := sp1, accesses := [⟨false, addr (a.bytes + idx), 1⟩], target := none },
    { pc := base + 28#64, sp := sp1, accesses := [], target := none },
    { pc := base + 30#64, sp := sp1, accesses := [⟨true, sp1 + BitVec.ofNat 64 (24 + idx), 1⟩], target := none },
    { pc := base + 34#64, sp := sp1, accesses := [], target := none },
    { pc := base + 36#64, sp := sp1, accesses := [], target := none },
    { pc := base + 38#64, sp := sp1, accesses := [], target := none } ]

def loopEvents (base sp0 : Addr) (a : Args) (n k : Nat) : List Event :=
  (List.range k).flatMap fun t => loopIterEvents base sp0 a (n - k + t)

structure LoopInv (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (k : Nat) (s : CPU) : Prop where
  pc : s.pc = e.base + 24#64
  ra : s.reg 1#5 = e.cpu.reg 1#5
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 144#64
  a0 : s.reg 10#5 = addr (a.bytes + ((a.byteCount m) - k))
  a1 : s.reg 11#5 = BitVec.ofNat 64 k
  a2 : s.reg 12#5 = addr a.digest
  t1 : s.reg 6#5 = e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + ((a.byteCount m) - k))
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base e.textBytes s.mem
  outside : ∀ p, ¬stack e p → s.mem p = m p
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 128#64) = e.cpu.reg 1#5
  slotSize : read64Mem s.mem (e.cpu.reg 2#5 - 144#64) = BitVec.ofNat 64 ((a.byteCount m) + 24)
  slotOff : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 8#64) = 24#64
  slotCnt : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 16#64) = BitVec.ofNat 64 (a.byteCount m)
  copied : ∀ j : Nat, j < (a.byteCount m) - k →
    s.mem (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + j)) = m (addr (a.bytes + j))

structure LoopPost (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.base + 40#64
  ra : s.reg 1#5 = e.cpu.reg 1#5
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 144#64
  a2 : s.reg 12#5 = addr a.digest
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base e.textBytes s.mem
  outside : ∀ p, ¬stack e p → s.mem p = m p
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 128#64) = e.cpu.reg 1#5
  slotSize : read64Mem s.mem (e.cpu.reg 2#5 - 144#64) = BitVec.ofNat 64 ((a.byteCount m) + 24)
  slotOff : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 8#64) = 24#64
  slotCnt : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 16#64) = BitVec.ofNat 64 (a.byteCount m)
  copied : ∀ j : Nat, j < (a.byteCount m) →
    s.mem (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + j)) = m (addr (a.bytes + j))

private theorem copy_loop_one {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ (a.byteCount m))
    {mc : SailMachine} {sc : CPU}
    (hb : ScalarBoard mc) (hag : StateAgrees ramWindowPred mc sc)
    (inv : LoopInv e m a k sc) :
    ∃ mc' sc', SystemRegistersAgree mc mc' ∧ ScalarBoard mc' ∧ StateAgrees ramWindowPred mc' sc' ∧
      sc'.pc = e.base + (if k - 1 = 0 then 40#64 else 24#64) ∧
      (1 < k → LoopInv e m a (k - 1) sc') ∧
      (k - 1 = 0 → LoopPost e m a sc') ∧
      (∀ mf sf evsTail, SailWalk e.textBytes e.base (shaAddress e) mc' sc' mf sf evsTail →
        SailWalk e.textBytes e.base (shaAddress e) mc sc mf sf (loopIterEvents e.base (e.cpu.reg 2#5) a ((a.byteCount m) - k) ++ evsTail)) := by
  have hf := hr.hfix
  have ha := hr.hadm
  have he := hr.hentry
  have hplaced : RAMWindow e.base e.textBytes := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hn96 : (a.byteCount m) ≤ 96 := he.2.1
  have hstkRam := runEnv_stackRAM hr
  have hbd : e.bound = 624 := ha.stackBound
  have hstkApart : ∀ p, (e.cpu.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat →
      ¬Within e.base.toNat e.textBytes p := by
    intro p hp hw
    apply (ha.stackApart p (by unfold stack; rw [hbd]; exact hp)).1
    unfold image; exact hw
  have hne_off := caller_ne_sha hplaced inv.loaded.room
  have hidx_lt : (a.byteCount m) - k < (a.byteCount m) := by omega
  have hwin_src : RAMWindow (sc.reg 10#5) 1 := by
    rw [inv.a0]
    have hlt64 : a.bytes + ((a.byteCount m) - k) < 2 ^ 64 := by
      have hfit := he.2.2.1; unfold Fits at hfit; omega
    have hrd : e.canRead (addr (a.bytes + ((a.byteCount m) - k))) 1 = true :=
      ha.readPerm _ (by simp only [spec, readable, Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; left; omega)
    rw [hf.2.2.2.2.2.2.2.2.1, ramWindowPred, decide_eq_true_eq] at hrd
    exact hrd
  -- 1. i18 @ 0x18 (lbu t2, 0(a0))
  obtain ⟨m1, hs1, hb1, hag1, sys1⟩ := step_i18 hb hag hplaced hbase8 inv.loaded inv.pc hwin_src
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep sc i18 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 28#64 := by rw [hs1_eq, cpuStep_i18]; simp [cpuPut, cpuAdvance, inv.pc, BitVec.add_assoc]
  have hs1_t2 : s1.reg 7#5 = (sc.mem (addr (a.bytes + ((a.byteCount m) - k)))).zeroExtend 64 := by
    rw [hs1_eq, cpuStep_i18, cpuPut_reg_eq _ 7#5 (by decide), inv.a0]
  have hs1_reg {r : Reg} (hr7 : r ≠ 7#5) : s1.reg r = sc.reg r := by rw [hs1_eq, cpuStep_i18, cpuPut_reg_ne _ 7#5 r hr7]; rfl
  have hs1_mem : s1.mem = sc.mem := by rw [hs1_eq, cpuStep_i18]; rfl
  have hs1_load : CodeLoaded e.base e.textBytes s1.mem := by rw [hs1_mem]; exact inv.loaded
  have hev1 : mkEvent sc i18 = { pc := e.base + 24#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨false, addr (a.bytes + ((a.byteCount m) - k)), 1⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, inv.pc, inv.sp, inv.a0]
  -- 2. i1c @ 0x1c (c.addi a0, 1)
  obtain ⟨m2, hs2, hb2, hag2, sys2⟩ := step_i1c hb1 hag1 hplaced hbase8 hs1_load hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i1c := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 30#64 := by rw [hs2_eq, cpuStep_i1c]; simp [cpuPut, cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_a0 : s2.reg 10#5 = addr (a.bytes + ((a.byteCount m) - k + 1)) := by
    rw [hs2_eq, cpuStep_i1c, cpuPut_reg_eq _ 10#5 (by decide), hs1_reg (by decide), inv.a0, addr_add_nat_eq, Nat.add_assoc]
  have hs2_reg {r : Reg} (hr10 : r ≠ 10#5) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_i1c, cpuPut_reg_ne _ 10#5 r hr10]; rfl
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq, cpuStep_i1c]; rfl
  have hs2_load : CodeLoaded e.base e.textBytes s2.mem := by rw [hs2_mem]; exact hs1_load
  have hev2 : mkEvent s1 i1c = { pc := e.base + 28#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs1_pc, hs1_reg, inv.sp]
  -- 3. i1e @ 0x1e (sb t2, 0(t1))
  have hwin_dst : RAMWindow (s2.reg 6#5) 1 := by
    rw [hs2_reg (by decide), hs1_reg (by decide), inv.t1]
    exact runEnv_stack144_win hr (24 + ((a.byteCount m) - k)) 1 (by omega) (by omega)
  obtain ⟨m3, hs3, hb3, hag3, sys3⟩ := step_i1e hb2 hag2 hplaced hbase8 hs2_load hs2_pc hwin_dst
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i1e := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 34#64 := by rw [hs3_eq, cpuStep_i1e]; simp [cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_i1e]; rfl
  have hsrc_not_stk : ¬stack e (addr (a.bytes + ((a.byteCount m) - k))) := by
    intro hst
    apply (ha.stackApart _ hst).2.1
    unfold spec readable Within
    have hlt64 : a.bytes + ((a.byteCount m) - k) < 2 ^ 64 := by have hfit := he.2.2.1; unfold Fits at hfit; omega
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
  have hval_byte : ((s2.reg 7#5).setWidth 8) = m (addr (a.bytes + ((a.byteCount m) - k))) := by
    rw [hs2_reg (by decide), hs1_t2, inv.outside _ hsrc_not_stk]
    apply BitVec.eq_of_toNat_eq
    simp
  have hs3_mem : s3.mem = writeMem1 sc.mem (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + ((a.byteCount m) - k)))
      (m (addr (a.bytes + ((a.byteCount m) - k)))) := by
    rw [hs3_eq, cpuStep_i1e, hs2_reg (by decide), hs1_reg (by decide), inv.t1, hval_byte, hs2_mem, hs1_mem]
  have hs3_load : CodeLoaded e.base e.textBytes s3.mem := by
    rw [hs3_mem]
    exact codeLoaded_writeByte_pres inv.loaded (by omega) hstkApart hplaced (24 + ((a.byteCount m) - k)) (by omega) _
  have hev3 : mkEvent s2 i1e = { pc := e.base + 30#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨true, e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + ((a.byteCount m) - k)), 1⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs2_pc, hs2_reg, hs1_reg, inv.sp, inv.t1]
  -- 4. i22 @ 0x22 (c.addi t1, 1)
  obtain ⟨m4, hs4, hb4, hag4, sys4⟩ := step_i22 hb3 hag3 hplaced hbase8 hs3_load hs3_pc
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i22 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + 36#64 := by rw [hs4_eq, cpuStep_i22]; simp [cpuPut, cpuAdvance, hs3_pc, BitVec.add_assoc]
  have hs4_t1 : s4.reg 6#5 = e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + ((a.byteCount m) - k + 1)) := by
    rw [hs4_eq, cpuStep_i22, cpuPut_reg_eq _ 6#5 (by decide), hs3_reg, hs2_reg (by decide), hs1_reg (by decide), inv.t1,
      BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, Nat.add_assoc]
  have hs4_reg {r : Reg} (hr6 : r ≠ 6#5) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_i22, cpuPut_reg_ne _ 6#5 r hr6]; rfl
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq, cpuStep_i22]; rfl
  have hev4 : mkEvent s3 i22 = { pc := e.base + 34#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs3_pc, hs3_reg, hs2_reg, hs1_reg, inv.sp]
  -- 5. i24 @ 0x24 (c.addi a1, -1)
  obtain ⟨m5, hs5, hb5, hag5, sys5⟩ := step_i24 hb4 hag4 hplaced hbase8 (by rw [hs4_mem]; exact hs3_load) hs4_pc
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i24 := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + 38#64 := by rw [hs5_eq, cpuStep_i24]; simp [cpuPut, cpuAdvance, hs4_pc, BitVec.add_assoc]
  have hs5_a1 : s5.reg 11#5 = BitVec.ofNat 64 (k - 1) := by
    rw [hs5_eq, cpuStep_i24, cpuPut_reg_eq _ 11#5 (by decide), hs4_reg (by decide), hs3_reg, hs2_reg (by decide), hs1_reg (by decide), inv.a1]
    apply BitVec.eq_of_toNat_eq
    have hle : (1#64 : Addr) ≤ BitVec.ofNat 64 k := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      exact hk1
    simp only [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)]
  have hs5_reg {r : Reg} (hr11 : r ≠ 11#5) : s5.reg r = s4.reg r := by rw [hs5_eq, cpuStep_i24, cpuPut_reg_ne _ 11#5 r hr11]; rfl
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_i24]; rfl
  have hev5 : mkEvent s4 i24 = { pc := e.base + 36#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs4_pc, hs4_reg, hs3_reg, hs2_reg, hs1_reg, inv.sp]
  -- 6. i26 @ 0x26 (c.bnez a1, -14)
  obtain ⟨m6, hs6, hb6, hag6, sys6⟩ := step_i26 hb5 hag5 hplaced hbase8 (by rw [hs5_mem, hs4_mem]; exact hs3_load) hs5_pc
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i26 := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have ha1_ne0 : (BitVec.ofNat 64 (k - 1) ≠ 0#64) ↔ k - 1 ≠ 0 := by
    constructor
    · intro hne h0; apply hne; rw [h0]
    · intro hne heq; apply hne
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
  have hs6_pc : s6.pc = e.base + (if k - 1 = 0 then 40#64 else 24#64) := by
    rw [hs6_eq, cpuStep_i26, hs5_a1]
    by_cases h0 : k - 1 = 0
    · simp [h0, cpuAdvance, hs5_pc, BitVec.add_assoc]
    · have ht' : BitVec.ofNat 64 (k - 1) ≠ 0#64 := ha1_ne0.mpr h0
      simp [h0, ht', hs5_pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hs6_reg (r : Reg) : s6.reg r = s5.reg r := by rw [hs6_eq, cpuStep_i26]; rfl
  have hs6_mem : s6.mem = s3.mem := by rw [hs6_eq, cpuStep_i26, hs5_mem, hs4_mem]
  have hev6 : mkEvent s5 i26 = { pc := e.base + 38#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs5_pc, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, inv.sp]
  -- Shared invariant facts on s6
  have hs6_pres : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    have hinv := inv.pres r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa (discharger := decide) only [hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg] using hinv
  have hs6_out (p : Addr) (hns : ¬stack e p) : s6.mem p = m p := by
    rw [hs6_mem, hs3_mem, writeMem1_outside]
    · exact inv.outside p hns
    · intro heq; apply hns; unfold stack
      have hstk : (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + ((a.byteCount m) - k))).toNat =
          (e.cpu.reg 2#5).toNat - 144 + (24 + ((a.byteCount m) - k)) :=
        stack_sub_add_toNat _ 144 (24 + ((a.byteCount m) - k)) (by omega) (by omega)
      rw [hbd, show (2 : Reg) = 2#5 from rfl, heq, hstk]; omega
  have hs6_slotRa : read64Mem s6.mem (e.cpu.reg 2#5 - 144#64 + 128#64) = e.cpu.reg 1#5 := by
    rw [hs6_mem, hs3_mem, read64Mem_writeMem1_disjoint _ _ 128 (24 + ((a.byteCount m) - k)) (by omega) (by omega) (by omega) (by omega)]
    exact inv.slotRa
  have hs6_slotSz : read64Mem s6.mem (e.cpu.reg 2#5 - 144#64) = BitVec.ofNat 64 ((a.byteCount m) + 24) := by
    rw [hs6_mem, hs3_mem,
      read64Mem_writeMem1_disjoint_k0 _ (e.cpu.reg 2#5) (24 + ((a.byteCount m) - k)) (by omega) (by omega) (by omega)]
    exact inv.slotSize
  have hs6_slotOff : read64Mem s6.mem (e.cpu.reg 2#5 - 144#64 + 8#64) = 24#64 := by
    rw [hs6_mem, hs3_mem, read64Mem_writeMem1_disjoint _ _ 8 (24 + ((a.byteCount m) - k)) (by omega) (by omega) (by omega) (by omega)]
    exact inv.slotOff
  have hs6_slotCnt : read64Mem s6.mem (e.cpu.reg 2#5 - 144#64 + 16#64) = BitVec.ofNat 64 (a.byteCount m) := by
    rw [hs6_mem, hs3_mem, read64Mem_writeMem1_disjoint _ _ 16 (24 + ((a.byteCount m) - k)) (by omega) (by omega) (by omega) (by omega)]
    exact inv.slotCnt
  have hs6_copied (j : Nat) (hj : j < (a.byteCount m) - (k - 1)) :
      s6.mem (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + j)) = m (addr (a.bytes + j)) := by
    rw [hs6_mem, hs3_mem]
    by_cases hcur : j = (a.byteCount m) - k
    · subst hcur; exact writeMem1_same _ _ _
    · rw [writeMem1_outside]
      · exact inv.copied j (by omega)
      · intro heq; apply hcur
        have ht := congrArg BitVec.toNat heq
        rw [stack_sub_add_toNat _ 144 (24 + j) (by omega) (by omega),
            stack_sub_add_toNat _ 144 (24 + ((a.byteCount m) - k)) (by omega) (by omega)] at ht
        omega
  refine ⟨m6, s6, (((((sys1.trans sys2).trans sys3).trans sys4).trans sys5).trans sys6), hb6, hag6, hs6_pc, ?_, ?_, fun mf sf evsTail htail => ?_⟩
  · intro hkgt
    have hsub : (a.byteCount m) - k + 1 = (a.byteCount m) - (k - 1) := by omega
    exact
      { pc := by simp [hs6_pc, show k - 1 ≠ 0 by omega]
        ra := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.ra]
        sp := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.sp]
        a0 := by rw [hs6_reg, hs5_reg (by decide), hs4_reg (by decide), hs3_reg, hs2_a0, hsub]
        a1 := by rw [hs6_reg, hs5_a1]
        a2 := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.a2]
        t1 := by rw [hs6_reg, hs5_reg (by decide), hs4_t1, hsub]
        pres := hs6_pres
        loaded := by rw [hs6_mem]; exact hs3_load
        outside := hs6_out
        slotRa := hs6_slotRa
        slotSize := hs6_slotSz
        slotOff := hs6_slotOff
        slotCnt := hs6_slotCnt
        copied := hs6_copied }
  · intro hk0
    exact
      { pc := by simp [hs6_pc, hk0]
        ra := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.ra]
        sp := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.sp]
        a2 := by rw [hs6_reg, hs5_reg (by decide : (_ : Reg) ≠ 11#5), hs4_reg (by decide : (_ : Reg) ≠ 6#5), hs3_reg, hs2_reg (by decide : (_ : Reg) ≠ 10#5), hs1_reg (by decide : (_ : Reg) ≠ 7#5), inv.a2]
        pres := hs6_pres
        loaded := by rw [hs6_mem]; exact hs3_load
        outside := hs6_out
        slotRa := hs6_slotRa
        slotSize := hs6_slotSz
        slotOff := hs6_slotOff
        slotCnt := hs6_slotCnt
        copied := fun j hj => hs6_copied j (by omega) }
  · have w5 := SailWalk.step' (by rw [hs5_pc]; exact hne_off 38 (by omega)) hs6 (by decide) hs6_eq hag6 htail
    have w4 := SailWalk.step' (by rw [hs4_pc]; exact hne_off 36 (by omega)) hs5 (by decide) hs5_eq hag5 w5
    have w3 := SailWalk.step' (by rw [hs3_pc]; exact hne_off 34 (by omega)) hs4 (by decide) hs4_eq hag4 w4
    have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne_off 30 (by omega)) hs3 (by rfl) hs3_eq hag3 w3
    have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne_off 28 (by omega)) hs2 (by decide) hs2_eq hag2 w2
    have w0 := SailWalk.step' (by rw [inv.pc]; exact hne_off 24 (by omega)) hs1 (by decide) hs1_eq hag1 w1
    simpa only [loopIterEvents, hev1, hev2, hev3, hev4, hev5, hev6, List.cons_append, List.nil_append] using w0

private theorem copy_loop_run {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∀ k : Nat, 1 ≤ k → k ≤ (a.byteCount m) → ∀ mc sc, ScalarBoard mc → StateAgrees ramWindowPred mc sc →
      LoopInv e m a k sc →
      ∃ mc' sc', SystemRegistersAgree mc mc' ∧ ScalarBoard mc' ∧ StateAgrees ramWindowPred mc' sc' ∧
        LoopPost e m a sc' ∧
        (∀ mf sf evsTail, SailWalk e.textBytes e.base (shaAddress e) mc' sc' mf sf evsTail →
          SailWalk e.textBytes e.base (shaAddress e) mc sc mf sf (loopEvents e.base (e.cpu.reg 2#5) a (a.byteCount m) k ++ evsTail)) := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ k' ih =>
    intro hk1 hk2 mc sc hb hag inv
    obtain ⟨mc1, sc1, first, hb1, hag1, _, hinv1, hpost1, hwalk1⟩ := copy_loop_one hr hk1 hk2 hb hag inv
    cases k' with
    | zero =>
      refine ⟨mc1, sc1, first, hb1, hag1, hpost1 rfl, fun mf sf evsTail htail => ?_⟩
      have hev : loopEvents e.base (e.cpu.reg 2#5) a (a.byteCount m) 1 =
          loopIterEvents e.base (e.cpu.reg 2#5) a ((a.byteCount m) - 1) := by
        simp [loopEvents, List.range_one]
      rw [hev]
      exact hwalk1 mf sf evsTail htail
    | succ m' =>
      obtain ⟨mcEnd, scEnd, restSys, hbEnd, hagEnd, hpostEnd, hwalkEnd⟩ :=
        ih (by omega) (by omega) mc1 sc1 hb1 hag1 (hinv1 (by omega))
      refine ⟨mcEnd, scEnd, first.trans restSys, hbEnd, hagEnd, hpostEnd, fun mf sf evsTail htail => ?_⟩
      have hev : loopEvents e.base (e.cpu.reg 2#5) a (a.byteCount m) (m' + 2) =
          loopIterEvents e.base (e.cpu.reg 2#5) a ((a.byteCount m) - (m' + 2)) ++
            loopEvents e.base (e.cpu.reg 2#5) a (a.byteCount m) (m' + 1) := by
        dsimp only [loopEvents]
        rw [show m' + 2 = 1 + (m' + 1) from by omega, List.range_add, List.flatMap_append]
        simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero]
        have hfl (f g : Nat → List Event) (n : Nat) :
            (∀ t < n, f t = g t) → (List.range n).flatMap f = (List.range n).flatMap g := by
          intro h; induction n with
          | zero => rfl
          | succ n ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_append,
              ih (fun t ht => h t (by omega))]
            dsimp only [List.flatMap]
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil, h n (by omega)]
        rw [List.flatMap_map]
        congr 1
        refine hfl _ (fun t => loopIterEvents e.base (e.cpu.reg 2#5) a ((a.byteCount m) - (m' + 1) + t)) (m' + 1) ?_
        intro t ht
        congr 1; omega
      rw [hev, List.append_assoc]
      exact hwalk1 mf sf _ (hwalkEnd mf sf evsTail htail)

private theorem run_to_loopPost {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ mc sc, SystemRegistersAgree e.sail mc ∧ ScalarBoard mc ∧ StateAgrees ramWindowPred mc sc ∧
      LoopPost e m a sc ∧
      (∀ mf sf evsTail, SailWalk e.textBytes e.base (shaAddress e) mc sc mf sf evsTail →
        SailWalk e.textBytes e.base (shaAddress e) e.sail e.cpu mf sf
          (prologueEvents e.base (e.cpu.reg 2#5) a ++ loopEvents e.base (e.cpu.reg 2#5) a (a.byteCount m) (a.byteCount m) ++ evsTail)) := by
  obtain ⟨m9, s9, proSys, hag9, hb9, hp9, hw9⟩ := run_prologue hr
  by_cases h0 : (a.byteCount m) = 0
  · have hp : LoopPost e m a s9 :=
      { pc := by simpa [h0] using hp9.pc
        ra := hp9.ra
        sp := hp9.sp
        a2 := hp9.a2
        pres := hp9.pres
        loaded := hp9.loaded
        outside := hp9.outside
        slotRa := hp9.slotRa
        slotSize := hp9.slotSize
        slotOff := hp9.slotOff
        slotCnt := hp9.slotCnt
        copied := fun j hj => by omega }
    refine ⟨m9, s9, proSys, hb9, hag9, hp, fun mf sf evsTail htail => ?_⟩
    simpa [h0, loopEvents] using hw9 mf sf evsTail htail
  · have hinv : LoopInv e m a (a.byteCount m) s9 :=
      { pc := by simpa [h0] using hp9.pc
        ra := hp9.ra
        sp := hp9.sp
        a0 := by simpa [Nat.sub_self, Nat.add_zero] using hp9.a0
        a1 := hp9.a1
        a2 := hp9.a2
        t1 := by simpa [Nat.sub_self, Nat.add_zero] using hp9.t1
        pres := hp9.pres
        loaded := hp9.loaded
        outside := hp9.outside
        slotRa := hp9.slotRa
        slotSize := hp9.slotSize
        slotOff := hp9.slotOff
        slotCnt := hp9.slotCnt
        copied := fun j hj => by omega }
    obtain ⟨mc, sc, loopSys, hbc, hagc, hpostc, hwc⟩ := copy_loop_run hr (a.byteCount m) (by omega) (le_refl _) m9 s9 hb9 hag9 hinv
    refine ⟨mc, sc, proSys.trans loopSys, hbc, hagc, hpostc, fun mf sf evsTail htail => ?_⟩
    rw [List.append_assoc]
    exact hw9 mf sf _ (hwc mf sf evsTail htail)

/-! ### Mid Call Setup, `crypto_sha256`, Epilogue -/

def midSetupEvents (base sp0 shaBase : Addr) : List Event :=
  let sp1 := sp0 - 144#64
  [ { pc := base + 40#64, sp := sp1, accesses := [], target := none },
    { pc := base + 42#64, sp := sp1, accesses := [], target := none },
    { pc := base + 44#64, sp := sp1, accesses := [], target := none },
    { pc := base + 48#64, sp := sp1, accesses := [], target := some shaBase } ]

def epilogueEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 144#64
  [ { pc := base + 52#64, sp := sp1, accesses := [], target := none },
    { pc := base + 54#64, sp := sp1, accesses := [⟨false, sp1 + 128#64, 8⟩], target := none },
    { pc := base + 56#64, sp := sp1, accesses := [], target := none },
    { pc := base + 58#64, sp := sp0, accesses := [], target := none } ]

structure ShaEntryState (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (s : CPU) : Prop where
  pc : s.pc = shaAddress e
  ra : s.reg 1#5 = e.base + 52#64
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 144#64
  a0 : s.reg 10#5 = e.cpu.reg 2#5 - 144#64
  a1 : s.reg 11#5 = addr a.digest
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base e.textBytes s.mem
  outside : ∀ p, ¬stack e p → s.mem p = m p
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 128#64) = e.cpu.reg 1#5
  slotSize : read64Mem s.mem (e.cpu.reg 2#5 - 144#64) = BitVec.ofNat 64 ((a.byteCount m) + 24)
  slotOff : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 8#64) = 24#64
  slotCnt : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 16#64) = BitVec.ofNat 64 (a.byteCount m)
  copied : ∀ j : Nat, j < (a.byteCount m) →
    s.mem (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + j)) = m (addr (a.bytes + j))

private theorem run_mid_setup {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {mc : SailMachine} {sc : CPU} (hb : ScalarBoard mc) (hag : StateAgrees ramWindowPred mc sc)
    (hp : LoopPost e m a sc) :
    ∃ mc' sc', SystemRegistersAgree mc mc' ∧ ScalarBoard mc' ∧ StateAgrees ramWindowPred mc' sc' ∧
      ShaEntryState e m a sc' ∧
      (∀ mf sf evsTail, SailWalk e.textBytes e.base (shaAddress e) mc' sc' mf sf evsTail →
        SailWalk e.textBytes e.base (shaAddress e) mc sc mf sf (midSetupEvents e.base (e.cpu.reg 2#5) (shaAddress e) ++ evsTail)) := by
  have hf := hr.hfix
  have ha := hr.hadm
  have hplaced : RAMWindow e.base e.textBytes := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hne_off := caller_ne_sha hplaced hp.loaded.room
  -- 1. i28 @ 0x28 (c.mv a0, sp)
  obtain ⟨m1, hs1, hb1, hag1, sys1⟩ := step_i28 hb hag hplaced hbase8 hp.loaded hp.pc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep sc i28 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 42#64 := by rw [hs1_eq, cpuStep_i28]; simp [cpuPut, cpuAdvance, hp.pc, BitVec.add_assoc]
  have hs1_a0 : s1.reg 10#5 = e.cpu.reg 2#5 - 144#64 := by rw [hs1_eq, cpuStep_i28, cpuPut_reg_eq _ 10#5 (by decide), hp.sp]
  have hs1_reg {r : Reg} (hr10 : r ≠ 10#5) : s1.reg r = sc.reg r := by rw [hs1_eq, cpuStep_i28, cpuPut_reg_ne _ 10#5 r hr10]; rfl
  have hs1_mem : s1.mem = sc.mem := by rw [hs1_eq, cpuStep_i28]; rfl
  have hev1 : mkEvent sc i28 = { pc := e.base + 40#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hp.pc, hp.sp]
  -- 2. i2a @ 0x2a (c.mv a1, a2)
  obtain ⟨m2, hs2, hb2, hag2, sys2⟩ := step_i2a hb1 hag1 hplaced hbase8 (by rw [hs1_mem]; exact hp.loaded) hs1_pc
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i2a := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 44#64 := by rw [hs2_eq, cpuStep_i2a]; simp [cpuPut, cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_a1 : s2.reg 11#5 = addr a.digest := by
    rw [hs2_eq, cpuStep_i2a, cpuPut_reg_eq _ 11#5 (by decide), hs1_reg (by decide), hp.a2]
  have hs2_reg {r : Reg} (hr11 : r ≠ 11#5) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_i2a, cpuPut_reg_ne _ 11#5 r hr11]; rfl
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq, cpuStep_i2a]; rfl
  have hev2 : mkEvent s1 i2a = { pc := e.base + 42#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs1_pc, hs1_reg, hp.sp]
  -- 3. i2c @ 0x2c (auipc ra, %pcrel_hi(crypto_sha256))
  obtain ⟨m3, hs3, hb3, hag3, sys3⟩ := step_i2c hb2 hag2 hplaced hbase8 (by rw [hs2_mem, hs1_mem]; exact hp.loaded) hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 (i2c e.textBytes) := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 48#64 := by rw [hs3_eq, cpuStep_i2c]; simp [cpuPut, cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_ra : s3.reg 1#5 = e.base + 44#64 + (callHi e.textBytes ++ 0#12).signExtend 64 := by rw [hs3_eq, cpuStep_i2c, cpuPut_reg_eq _ 1#5 (by decide), hs2_pc]
  have hs3_reg {r : Reg} (hr1 : r ≠ 1#5) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_i2c, cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hs3_mem : s3.mem = s2.mem := by rw [hs3_eq, cpuStep_i2c]; rfl
  have hev3 : mkEvent s2 (i2c e.textBytes) = { pc := e.base + 44#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs2_pc, hs2_reg, hs1_reg, hp.sp]
  -- 4. i30 @ 0x30 (jalr ra, %pcrel_lo(crypto_sha256)(ra))
  have htarget : s3.reg 1#5 + (callLo e.textBytes).signExtend 64 = shaAddress e := by
    rw [hs3_ra, BitVec.add_assoc, BitVec.add_assoc]
    change e.base + (44#64 + callDisp e.textBytes) = _
    rw [hf.2.1.2]; rfl
  have ht2 : (s3.reg 1#5 + (callLo e.textBytes).signExtend 64).toNat % 2 = 0 := by
    rw [htarget]
    exact pc_mod2_at hplaced hbase8
      (by have := hp.loaded.room; unfold shaOffset shaImageSize at *; omega)
      (by have := hf.2.1.1; omega)
  obtain ⟨m4, hs4, hb4, hag4, sys4⟩ := step_i30 hb3 hag3 hplaced hbase8
    (by rw [hs3_mem, hs2_mem, hs1_mem]; exact hp.loaded) hs3_pc ht2
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 (i30 e.textBytes) := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have htar4 : ((s3.reg 1#5 + (callLo e.textBytes).signExtend 64) &&& (~~~1#64)) = shaAddress e :=
    (and_not_one_eq_self _ ht2).trans htarget
  have hs4_pc : s4.pc = shaAddress e := by
    rw [hs4_eq, cpuStep_i30, htar4]; rfl
  have hs4_ra : s4.reg 1#5 = e.base + 52#64 := by
    rw [hs4_eq, cpuStep_i30, cpuPut_reg_eq _ 1#5 (by decide), cpuAdvance, hs3_pc, BitVec.add_assoc]; rfl
  have hs4_reg {r : Reg} (hr1 : r ≠ 1#5) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_i30, cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hs4_mem : s4.mem = sc.mem := by rw [hs4_eq, cpuStep_i30, hs3_mem, hs2_mem, hs1_mem]; rfl
  have hev4 : mkEvent s3 (i30 e.textBytes) = { pc := e.base + 48#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := some (shaAddress e) } := by
    have hsp4 : s3.reg 2#5 = e.cpu.reg 2#5 - 144#64 := by
      rw [hs3_reg (by decide), hs2_reg (by decide), hs1_reg (by decide), hp.sp]
    simp only [mkEvent, instrAccesses, hs3_pc, hsp4, htar4]
  have hpres4 : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    have hinv := hp.pres r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa (discharger := decide) only [hs4_reg, hs3_reg, hs2_reg, hs1_reg] using hinv
  have hst : ShaEntryState e m a s4 :=
    { pc := hs4_pc
      ra := hs4_ra
      sp := by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg (by decide), hs1_reg (by decide), hp.sp]
      a0 := by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_reg (by decide), hs1_a0]
      a1 := by rw [hs4_reg (by decide), hs3_reg (by decide), hs2_a1]
      pres := hpres4
      loaded := by rw [hs4_mem]; exact hp.loaded
      outside := fun p hns => by rw [hs4_mem]; exact hp.outside p hns
      slotRa := by rw [hs4_mem]; exact hp.slotRa
      slotSize := by rw [hs4_mem]; exact hp.slotSize
      slotOff := by rw [hs4_mem]; exact hp.slotOff
      slotCnt := by rw [hs4_mem]; exact hp.slotCnt
      copied := fun j hj => by rw [hs4_mem]; exact hp.copied j hj }
  refine ⟨m4, s4, (((sys1.trans sys2).trans sys3).trans sys4), hb4, hag4, hst, fun mf sf evsTail htail => ?_⟩
  have w3 := SailWalk.step' (by rw [hs3_pc]; exact hne_off 48 (by omega)) hs4 (by rfl) hs4_eq hag4 htail
  have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne_off 44 (by omega)) hs3 (by rfl) hs3_eq hag3 w3
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne_off 42 (by omega)) hs2 (by decide) hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hp.pc]; exact hne_off 40 (by omega)) hs1 (by decide) hs1_eq hag1 w1
  simpa only [midSetupEvents, hev1, hev2, hev3, hev4, List.cons_append, List.nil_append] using w0

structure ShaExitState (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (s : CPU) : Prop where
  pc : s.pc = e.base + 52#64
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 144#64
  pres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) =
    if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r)
  loaded : CodeLoaded e.base e.textBytes s.mem
  slotRa : read64Mem s.mem (e.cpu.reg 2#5 - 144#64 + 128#64) = e.cpu.reg 1#5
  digest : HoldsBytes s.mem a.digest (sha256Digest m a)
  outside : ∀ p, ¬Within a.digest 32 p → ¬stack e p → s.mem p = m p

private theorem bytesAt_get!_local (m : Lantern.Reference.Memory) (a n k : Nat) (hk : k < n) :
    (bytesAt m a n).get! k = byteAt m (a + k) := by
  have hsz : k < (bytesAt m a n).data.size := by
    change k < (bytesAt m a n).size; rw [bytesAt_size]; exact hk
  change (bytesAt m a n).data[k]! = byteAt m (a + k)
  rw [getElem!_pos (bytesAt m a n).data k hsz]
  change (List.map (fun i => byteAt m (a + i)) (List.range n)).toArray[k]'(by simp [hk]) = byteAt m (a + k)
  simp

private theorem sha256_sail_step {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {ms : SailMachine} {ss : CPU} (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms ss)
    (hse : ShaEntryState e m a ss) :
    ∃ ms' ss', SystemRegistersAgree ms ms' ∧ ScalarBoard ms' ∧ StateAgrees ramWindowPred ms' ss' ∧
      ShaExitState e m a ss' ∧
      (∀ mf sf evsTail, SailWalk e.textBytes e.base (shaAddress e) ms' ss' mf sf evsTail →
        SailWalk e.textBytes e.base (shaAddress e) ms ss mf sf (cryptoEvents e.textBytes e.base ss (shaCallCount ss) ++ evsTail)) ∧
      Crypto.RISCV64.CallEntry (shaAddress e) (toCryptoCPU ss (shaPerm e.textBytes e.base)) (bytesAt m a.bytes (a.byteCount m)) ∧
      (∀ ev ∈ cryptoEvents e.textBytes e.base ss (shaCallCount ss),
        (e.cpu.reg 2#5 - ev.sp).toNat ≤ 624 ∧ ev.target = none ∧
        ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.digest 32 p)) := by
  have hf := hr.hfix
  have ha := hr.hadm
  have he := hr.hentry
  have hn96 : (a.byteCount m) ≤ 96 := he.2.1
  obtain ⟨hstkLo, hstkHi⟩ := runEnv_stackRAM hr
  have hstkRam := runEnv_stackRAM hr
  have hbd : e.bound = 624 := ha.stackBound
  have hplaced : RAMWindow e.base e.textBytes := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have ⟨hplLo, hplHi⟩ := hplaced
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  let shaBase := shaAddress e
  let cs := toCryptoCPU ss (shaPerm e.textBytes e.base)
  have hsp1_al8 : (e.cpu.reg 2#5 - 144#64).toNat % 8 = 0 := by
    simpa only [BitVec.add_zero] using runEnv_stack_aligned hr 0 (by omega) (by decide)
  have haddr0 : addr (e.cpu.reg 2#5 - 144#64).toNat = e.cpu.reg 2#5 - 144#64 := by
    apply BitVec.eq_of_toNat_eq; unfold addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (e.cpu.reg 2#5 - 144#64).isLt]
  have haddr8 : addr ((e.cpu.reg 2#5 - 144#64).toNat + 8) = e.cpu.reg 2#5 - 144#64 + 8#64 := by
    rw [← addr_add_nat_eq, haddr0]
  have haddr16 : addr ((e.cpu.reg 2#5 - 144#64).toNat + 16) = e.cpu.reg 2#5 - 144#64 + 16#64 := by
    rw [← addr_add_nat_eq, haddr0]
  have hu0 : u64At ss.mem (e.cpu.reg 2#5 - 144#64).toNat = (a.byteCount m) + 24 := by
    have hfit0 : Fits (e.cpu.reg 2#5 - 144#64).toNat 8 := by
      rw [stack_sub_toNat _ 144 (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotSize
    rw [← haddr0, read64Mem_eq_ofNat_u64At ss.mem _ hfit0, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  have hu8 : u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 8) = 24 := by
    have hfit8 : Fits ((e.cpu.reg 2#5 - 144#64).toNat + 8) 8 := by
      rw [stack_sub_toNat _ 144 (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotOff
    rw [← haddr8, read64Mem_eq_ofNat_u64At ss.mem _ hfit8, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _)] at h1
    exact h1
  have hu16 : u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 16) = (a.byteCount m) := by
    have hfit16 : Fits ((e.cpu.reg 2#5 - 144#64).toNat + 16) 8 := by
      rw [stack_sub_toNat _ 144 (by omega)]; have := (e.cpu.reg 2#5).isLt; unfold Fits; omega
    have h1 := congrArg BitVec.toNat hse.slotCnt
    rw [← haddr16, read64Mem_eq_ofNat_u64At ss.mem _ hfit16, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt ss.mem _), Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  have hmsg_hdr : ByteListHeader ss.mem (ss.reg 10#5).toNat := by
    rw [hse.a0]
    refine ⟨hsp1_al8, ?_, ?_, ?_, ?_⟩
    · change 24 ≤ u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 8); rw [hu8]
    · change u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 8) % 8 = 0; rw [hu8]
    · change u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 8) + u64At ss.mem ((e.cpu.reg 2#5 - 144#64).toNat + 16) ≤ u64At ss.mem (e.cpu.reg 2#5 - 144#64).toNat
      rw [hu8, hu16, hu0]; omega
    · change Fits (e.cpu.reg 2#5 - 144#64).toNat (u64At ss.mem (e.cpu.reg 2#5 - 144#64).toNat)
      rw [hu0]; have := (e.cpu.reg 2#5).isLt; unfold Fits; rw [stack_sub_toNat _ 144 (by omega)]; omega
  let msg := byteListAt ss.mem (ss.reg 10#5).toNat
  have hmsg_wf : msg.WellFormed := byteListAt_wellFormed ss.mem _ hmsg_hdr
  have hmsg_sz : msg.size = (a.byteCount m) + 24 := by
    dsimp only [msg]; rw [byteListAt_size]; unfold listSize; rw [hse.a0]; exact hu0
  have hmsg_off : msg.offset = 24 := by
    dsimp only [msg]; rw [byteListAt_offset]; unfold listOffset; rw [hse.a0]; exact hu8
  have hmsg_len : msg.bytes.size = (a.byteCount m) := by
    dsimp only [msg]; rw [byteListAt_bytes, byteListBytes, bytesAt_size]; unfold listCount; rw [hse.a0]; exact hu16
  have hmsg_eq_bytesAt : msg.bytes = bytesAt m a.bytes (a.byteCount m) := by
    have hcnt : listCount ss.mem (ss.reg 10#5).toNat = (a.byteCount m) := by unfold listCount; rw [hse.a0]; exact hu16
    have hoff : listOffset ss.mem (ss.reg 10#5).toNat = 24 := by unfold listOffset; rw [hse.a0]; exact hu8
    dsimp only [msg]
    rw [byteListAt_bytes, byteListBytes, hoff, hcnt]
    apply ByteArray.ext
    change ((List.range (a.byteCount m)).map fun i => byteAt ss.mem ((ss.reg 10#5).toNat + 24 + i)).toArray =
      ((List.range (a.byteCount m)).map fun i => byteAt m (a.bytes + i)).toArray
    apply congrArg List.toArray
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    unfold byteAt
    rw [hse.a0, show addr ((e.cpu.reg 2#5 - 144#64).toNat + 24 + i) = e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 (24 + i) from by
      rw [Nat.add_assoc, ← addr_add_nat_eq, haddr0]]
    rw [hse.copied i hi]
  have hcount_eq : shaCallCount ss = (a.byteCount m) := by
    unfold shaCallCount
    rw [hse.a0, hse.slotCnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hShaRoom := hse.loaded.room
  have hShaEnd : shaOffset e.textBytes + shaImageSize = e.textBytes := by
    unfold shaOffset at *; omega
  have hshaBase_align : shaBase.toNat % 8 = 0 := by
    change (shaAddress e).toNat % 8 = 0
    rw [shaAddress_toNat hplaced hShaRoom]
    have hOff := hf.2.1.1
    omega
  have hshaImg_win : RAMWindow shaBase Crypto.RISCV64.image.size := by
    rw [sha_image_size]
    exact hplaced.offset (k := shaOffset e.textBytes) (size := shaImageSize) (by omega)
  have hwin_in128 : RAMWindow (ss.reg 10#5) 128 := by
    rw [hse.a0]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using runEnv_stack144_win hr 0 128 (by omega) (by omega)
  have hwin_out32 : RAMWindow (ss.reg 11#5) 32 := by
    rw [hse.a1]
    have hfits : Fits a.digest 32 := he.2.2.2.2.1
    have hwp (i : Nat) (hi : i < 32) : RAMWindow (addr (a.digest + i)) 1 := by
      have h1 := (ha.writePerm (addr (a.digest + i)) (by
        change Within a.digest 32 (addr (a.digest + i))
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
        omega)).2
      rw [hf.2.2.2.2.2.2.2.2.2.1, ramWindowPred, decide_eq_true_eq] at h1; exact h1
    have h0 := hwp 0 (by omega); have h31 := hwp 31 (by omega)
    unfold RAMWindow addr at h0 h31 ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at h31
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
    exact ⟨h0.1, by omega⟩
  have hwin_stk480 : RAMWindow (Crypto.RISCV64.entryStack cs) 480 := by
    change RAMWindow (cs.reg 2#5 - 480#64) 480
    rw [toCryptoCPU_reg, hse.sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show (-144#64 + -480#64 : BitVec 64) = -624#64 from rfl, ← BitVec.sub_eq_add_neg]
    unfold RAMWindow
    rw [stack_sub_toNat _ 624 (by omega)]; exact ⟨by omega, by omega⟩
  have hsha_perm_rx (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      cs.mem.perm (shaBase + BitVec.ofNat 64 j) = some Arm64.Perm.rx := by
    rw [sha_image_size] at hj
    have hno := hplaced.noWrap
    have hj_win : RAMWindow (shaBase + BitVec.ofNat 64 j) 1 := by
      change RAMWindow (e.base + BitVec.ofNat 64 (shaOffset e.textBytes) + BitVec.ofNat 64 j) 1
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := shaOffset e.textBytes + j) (size := 1) (by omega)
    have hj_in : e.base.toNat ≤ (shaBase + BitVec.ofNat 64 j).toNat ∧
        (shaBase + BitVec.ofNat 64 j).toNat < e.base.toNat + e.textBytes := by
      have hj_to : (shaBase + BitVec.ofNat 64 j).toNat = e.base.toNat + (shaOffset e.textBytes + j) := by
        dsimp only [shaBase, shaAddress]
        rw [BitVec.add_assoc, bv_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hj_to]
      omega
    exact shaPerm_mem_perm_rx e.base ss _ hj_win hj_in
  have hcs_sp_sub : Crypto.RISCV64.entryStack cs = e.cpu.reg 2#5 - 624#64 := by
    change cs.reg 2#5 - 480#64 = _
    rw [toCryptoCPU_reg, hse.sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show (-144#64 + -480#64 : BitVec 64) = -624#64 from rfl, ← BitVec.sub_eq_add_neg]
  have hreg_valid_of_win {p : Addr} {len : Nat} (hw : RAMWindow p len) :
      Crypto.Baseline.Region.Valid ⟨p, len⟩ := by
    have := hw.noWrap; unfold Crypto.Baseline.Region.Valid; exact this
  have hstk_bounds : ∀ p, (Crypto.RISCV64.callerStack cs).Contains p →
      (e.cpu.reg 2#5).toNat - 624 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat - 144 := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerStack, Crypto.Baseline.Region.Contains] at hp
    rw [hcs_sp_sub, stack_sub_toNat _ 624 (by omega)] at hp; omega
  have hin_bounds : ∀ p, (Crypto.RISCV64.callerInput cs 128).Contains p →
      (e.cpu.reg 2#5).toNat - 144 ≤ p.toNat ∧ p.toNat < (e.cpu.reg 2#5).toNat - 16 := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerInput, Crypto.Baseline.Region.Contains] at hp
    rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, stack_sub_toNat _ 144 (by omega)] at hp
    omega
  have hout_bounds : ∀ p, (Crypto.RISCV64.callerOutput cs).Contains p →
      a.digest ≤ p.toNat ∧ p.toNat < a.digest + 32 := by
    intro p hp
    have hfits : Fits a.digest 32 := he.2.2.2.2.1
    dsimp only [Crypto.RISCV64.callerOutput, Crypto.Baseline.Region.Contains] at hp
    rw [show (11 : Crypto.RISCV64.Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at hp
    exact hp
  have himg_bounds : ∀ p, (Crypto.RISCV64.callerImage shaBase).Contains p →
      e.base.toNat + shaOffset e.textBytes ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes := by
    intro p hp
    dsimp only [Crypto.RISCV64.callerImage, Crypto.Baseline.Region.Contains, shaBase] at hp
    rw [shaAddress_toNat hplaced hShaRoom, sha_image_size] at hp
    omega
  have hdisj_stack_in : (Crypto.RISCV64.callerStack cs).Disjoint (Crypto.RISCV64.callerInput cs 128) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hstk_bounds p hp1; have h2 := hin_bounds p hp2; omega
  have hdisj_out_stk : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerStack cs) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hout_bounds p hp1; have h2 := hstk_bounds p hp2
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).2.2
      (by unfold spec writable Within; exact h1)
  have hdisj_out_in : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerInput cs 128) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hout_bounds p hp1; have h2 := hin_bounds p hp2
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).2.2
      (by unfold spec writable Within; exact h1)
  have hdisj_out_img : (Crypto.RISCV64.callerOutput cs).Disjoint (Crypto.RISCV64.callerImage shaBase) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hout_bounds p hp1; have h2 := himg_bounds p hp2
    exact ha.dataApart p (by unfold spec writable Within; exact h1)
      (by unfold image; unfold Within; omega)
  have hdisj_stk_img : (Crypto.RISCV64.callerStack cs).Disjoint (Crypto.RISCV64.callerImage shaBase) := by
    intro p ⟨hp1, hp2⟩
    have h1 := hstk_bounds p hp1; have h2 := himg_bounds p hp2
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).1
      (by unfold image; unfold Within; omega)
  have hperm_read {p : Addr} (hw : RAMWindow p 1) : cs.mem.canRead p 1 = true := by
    by_cases hin : e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree, Arm64.Memory.perm, cs, toCryptoCPU,
        Arm64.Memory.ofFn, shaPerm, hw, hin, Arm64.Perm.rx, Arm64.Perm.rwx]
    · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.isLazyFree, Arm64.Memory.perm, cs, toCryptoCPU,
        Arm64.Memory.ofFn, shaPerm, hw, hin, Arm64.Perm.rw, Arm64.Perm.rwx]
  have hperm_write {p : Addr} (hw : RAMWindow p 1) (hout : ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes)) :
      cs.mem.canWrite p 1 = true := by
    simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm,
      Arm64.Memory.perm, cs, toCryptoCPU,
      Arm64.Memory.ofFn, shaPerm, hw, hout, Arm64.Perm.rw, Arm64.Perm.rwx]
  have hin_not_img : ∀ p, (Crypto.RISCV64.callerInput cs 128).Contains p →
      ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes) := by
    intro p hp hin
    have h2 := hin_bounds p hp
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).1
      (by unfold image; exact hin)
  have hstk_not_img : ∀ p, (Crypto.RISCV64.callerStack cs).Contains p →
      ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes) := by
    intro p hp hin
    have h1 := hstk_bounds p hp
    exact (ha.stackApart p (by unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]; omega)).1
      (by unfold image; exact hin)
  have hout_not_img : ∀ p, (Crypto.RISCV64.callerOutput cs).Contains p →
      ¬(e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes) := by
    intro p hp hin
    have h1 := hout_bounds p hp
    exact ha.dataApart p (by unfold spec writable Within; exact h1)
      (by unfold image; exact hin)
  have hloaded_sha : Crypto.RISCV64.ImageLoaded shaBase cs.mem := by
    intro j hj
    rw [sha_image_size] at hj
    change ss.mem (shaBase + BitVec.ofNat 64 j) = Crypto.RISCV64.image[j]!.toBitVec
    dsimp only [shaBase, shaAddress]
    rw [BitVec.add_assoc, bv_ofNat_add]
    exact hse.loaded.sha j hj
  have hcs_read8 (q : Addr) : cs.mem.read8 q = ss.mem q := rfl
  have hcs_read64 (p : Addr) : cs.mem.read64 p = read64Mem ss.mem p := by
    unfold Arm64.Memory.read64 read64Mem
    simp only [hcs_read8, BitVec.add_zero]
    rfl
  have hcs_no_lazy (b : Addr) (k : Nat) : cs.mem.allNoLazyFree b k = true := by
    induction k generalizing b with
    | zero => rfl
    | succ k ih =>
      unfold Arm64.Memory.allNoLazyFree
      rw [ih]
      have hlz : cs.mem.isLazyFree b = false := by
        unfold Arm64.Memory.isLazyFree cs toCryptoCPU Arm64.Memory.ofFn shaPerm
        by_cases hw : RAMWindow b 1
        · by_cases hin : e.base.toNat ≤ b.toNat ∧ b.toNat < e.base.toNat + e.textBytes <;>
            simp [hw, hin, Arm64.Perm.rx, Arm64.Perm.rw]
        · simp [hw]
      simp [hlz]
  have entry : Crypto.RISCV64.CallerEntry shaBase cs msg 128 :=
    { layout := hmsg_wf
      size64 := by rw [hmsg_sz]; omega
      accessible := by rw [hmsg_sz]; omega
      length := by rw [hmsg_len]; omega
      messageAligned := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0]
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          runEnv_stack_aligned hr 0 (by omega) (by decide)
      digestAligned := by
        have hfits : Fits a.digest 32 := he.2.2.2.2.1
        have hlt : a.digest < 2 ^ 64 := by unfold Fits at hfits; omega
        rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact he.2.2.2.1
      stackAligned := by
        have hsp := ha.spAligned
        rw [show (2 : Reg) = 2#5 from rfl] at hsp
        rw [show (2 : Reg) = 2#5 from rfl, toCryptoCPU_reg, hse.sp, stack_sub_toNat _ 144 (by omega)]
        omega
      stackAvailable := by
        rw [show (2 : Reg) = 2#5 from rfl, toCryptoCPU_reg, hse.sp, stack_sub_toNat _ 144 (by omega)]; omega
      returnAligned := by
        rw [show (1 : Reg) = 1#5 from rfl, toCryptoCPU_reg, hse.ra]
        exact pc_mod2_at hplaced hbase8 (by omega) (by decide)
      inputValid := by
        change Crypto.Baseline.Region.Valid ⟨cs.reg 10#5, 128⟩
        rw [toCryptoCPU_reg]; exact hreg_valid_of_win hwin_in128
      outputValid := by
        change Crypto.Baseline.Region.Valid ⟨cs.reg 11#5, 32⟩
        rw [toCryptoCPU_reg]; exact hreg_valid_of_win hwin_out32
      stackValid := hreg_valid_of_win hwin_stk480
      imageValid := hreg_valid_of_win hshaImg_win
      outputInput := hdisj_out_in
      outputStack := hdisj_out_stk
      outputImage := hdisj_out_img
      stackInput := hdisj_stack_in
      stackImage := hdisj_stk_img
      inputRead := fun p hp => by
        apply hperm_read
        have h := hin_bounds p hp
        exact ⟨by omega, by omega⟩
      stackRead := fun p hp => by
        apply hperm_read
        have h := hstk_bounds p hp
        exact ⟨by omega, by omega⟩
      stackWrite := fun p hp => by
        apply hperm_write _ (hstk_not_img p hp)
        have h := hstk_bounds p hp
        exact ⟨by omega, by omega⟩
      outputWrite := fun p hp => by
        apply hperm_write _ (hout_not_img p hp)
        have ⟨hlo, hhi⟩ := hwin_out32
        have hfits : Fits a.digest 32 := he.2.2.2.2.1
        rw [hse.a1, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)] at hlo hhi
        have h := hout_bounds p hp
        exact ⟨by omega, by omega⟩
      sizeValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, hse.slotSize, hmsg_sz]
      offsetValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, show (8 : Addr) = 8#64 from rfl, hse.slotOff, hmsg_off]
      countValue := by
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, hcs_read64, show (16 : Addr) = 16#64 from rfl, hse.slotCnt, hmsg_len]
      bytes := fun i => by
        have hi_n : i.val < (a.byteCount m) := by simpa [hmsg_len] using i.isLt
        have hbi : msg.bytes.get! i.val = byteAt m (a.bytes + i.val) := by
          rw [congrArg (fun b : ByteArray => b.get! i.val) hmsg_eq_bytesAt]
          exact bytesAt_get!_local m a.bytes (a.byteCount m) i.val hi_n
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hmsg_off, hse.a0, hcs_read8, hse.copied i.val hi_n, hbi]
        rfl
      pc := hse.pc
      loaded := hloaded_sha
      imageAligned := hshaBase_align
      imageRead := by
        unfold Arm64.Memory.canRead
        rw [hcs_no_lazy, Bool.and_true, Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj; rw [hsha_perm_rx j hj]; rfl
      textExecute := by
        unfold Arm64.Memory.canExec
        rw [Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj
        have hfit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by rw [sha_code_end, sha_image_size]; decide
        rw [hsha_perm_rx j (by omega)]; rfl
      imageReadOnly := fun j hj => by rw [hsha_perm_rx j hj]; rfl }
  have place : Crypto.RISCV64.SailPort.CallerPlacement shaBase cs 128 :=
    { input := by rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg]; exact hwin_in128
      output := by rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg]; exact hwin_out32
      stack := hwin_stk480
      imageWindow := hshaImg_win
      fetchExecutable := by
        unfold Arm64.Memory.canExec
        rw [Crypto.ARM64.Imported.allPerm_true_iff]
        intro j hj
        have hfit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by rw [sha_code_end, sha_image_size]; decide
        rw [hsha_perm_rx j (by omega)]; rfl }
  -- Invoke prebuilt CryptoCall.sha256_call + sha_call_path/run_image for ScalarBoard final
  have hbound61 : (byteListBytes ss.mem (ss.reg 10#5).toNat).size < 2 ^ 61 := by
    change msg.bytes.size < 2 ^ 61; rw [hmsg_len]; omega
  obtain ⟨final, out, outCrypto, hcall⟩ := sha256_call hb hag
    (fun p hp => by rw [← shaPerm_isSome_iff e.base p]; exact hp) hse.a1 hbound61 entry place
  obtain ⟨out1, path1, perms1, res1, frame1⟩ := Crypto.RISCV64.SailPort.sha_call_path entry
  have hstart1 : (cs.pc - shaBase).toNat ∈ Crypto.RISCV64.SailPort.shaStarts := by
    simpa [entry.pc] using Crypto.RISCV64.SailPort.sha_entry_boundary
  obtain ⟨final1, hrun1, hag1_c, hsys1⟩ := Crypto.RISCV64.SailPort.run_image path1 perms1
    (Crypto.RISCV64.call_has_return _) place.imageWindow entry.imageAligned place.fetchExecutable
    (place.access_trace entry) hstart1 Crypto.RISCV64.SailPort.sha_certificate
    (scalarBoard_to_crypto hb) (stateAgrees_to_crypto hag (fun p hp => by rw [← shaPerm_isSome_iff e.base p]; exact hp))
  rw [Crypto.RISCV64.call_instruction_count] at hrun1
  have hrun1_lift := runToReturn_lift (Crypto.RISCV64.callSteps msg.bytes.size) ms final1 hrun1
  have hsteps_eq : Crypto.RISCV64.callSteps msg.bytes.size =
      Crypto.RISCV64.callSteps (byteListBytes ss.mem (ss.reg 10#5).toNat).size := rfl
  have hfinal_eq : final1 = final :=
    sailRunToReturn_det _ _ ms final1 final hrun1_lift hcall.sailRun
  subst hfinal_eq
  have hb_final : ScalarBoard final1 :=
    crypto_to_scalarBoard ((scalarBoard_to_crypto hb).of_system hsys1)
  have hout1_eq : out1 = Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs := by
    have hr1 := path1.result
    simpa [hcount_eq, hmsg_len] using hr1
  have hperm_out1 : ∀ p, ramWindowPred p 1 = true → (out1.mem.perm p).isSome = true := by
    intro p hp
    rw [hout1_eq, run_perm]
    unfold cs toCryptoCPU Arm64.Memory.perm Arm64.Memory.ofFn shaPerm
    have hw : RAMWindow p 1 := decide_eq_true_eq.mp hp
    by_cases hin : e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes <;>
      simp [hw, hin, perm_rwx_rx, perm_rwx_rw]
  have hag_final : StateAgrees ramWindowPred final1 (shaAfterCPU e.textBytes e.base ss) := by
    change StateAgrees ramWindowPred final1 (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs))
    rw [← hout1_eq]
    exact stateAgrees_of_crypto hag1_c hperm_out1
  -- Connect shaAfterCPU e.textBytes e.base ss (= ofCryptoCPU out1) with out (= ofCryptoCPU outCrypto) via final1
  have hreg_same (r : Reg) : (shaAfterCPU e.textBytes e.base ss).reg r = out.reg r := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).reg r = out.reg r
    rw [← hout1_eq]
    have heq_gpr : Crypto.RISCV64.SailPort.readGpr final1 r = Lantern.Proofs.RISCV64.Helpers.readGpr final1 r := by
      have : ∀ q : Reg, Crypto.RISCV64.SailPort.readGpr final1 q = Lantern.Proofs.RISCV64.Helpers.readGpr final1 q := by
        intro q
        refine forall_reg (P := fun q => Crypto.RISCV64.SailPort.readGpr final1 q = Lantern.Proofs.RISCV64.Helpers.readGpr final1 q) ?_ q
        intro n hn; match n with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => rfl | n+32 => omega
      exact this r
    have hsome : some ((ofCryptoCPU out1).reg r) = some (out.reg r) := by
      rw [ofCryptoCPU_reg, ← hag1_c.regs.gprs r, heq_gpr, hcall.regsAgree.gprs r]
    exact Option.some.inj hsome
  have hpc_same : (shaAfterCPU e.textBytes e.base ss).pc = out.pc := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).pc = out.pc
    rw [← hout1_eq]
    have hsome : some ((ofCryptoCPU out1).pc) = some out.pc := by
      rw [ofCryptoCPU_pc, ← hag1_c.regs.pc, hcall.regsAgree.pc]
    exact Option.some.inj hsome
  have hdigest_out : HoldsBytes (shaAfterCPU e.textBytes e.base ss).mem a.digest (sha256Digest m a) := by
    change HoldsBytes (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem
      a.digest (sha256Digest m a)
    rw [← hout1_eq]
    have hvec : Vector.ofFn (fun i : Fin 32 =>
        (byteAt (ofCryptoCPU out1).mem (a.digest + i.val)).toBitVec) =
        (Crypto.Reference.sha256 msg).2.map UInt8.toBitVec := by
      have hd := res1.digest
      rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1] at hd
      rw [← hd]
      apply Vector.ext
      intro i hi
      simp only [Crypto.ARM64.Imported.memoryBytes32, Vector.getElem_ofFn,
        ofCryptoCPU_mem, byteAt, addr, BitVec.ofNat_add]
    have hb_dig := holdsBytes_of_digestBytes32 (ofCryptoCPU out1).mem a.digest (Crypto.Reference.sha256 msg).2 hvec
    have hbound_msg : msg.bytes.size < 2 ^ 61 := by rw [hmsg_len]; omega
    rw [crypto_sha256_digest_eq msg hbound_msg, hmsg_eq_bytesAt] at hb_dig
    exact hb_dig
  have hframe_out (p : Addr) (hd : ¬Within a.digest 32 p) (hs : ¬stack e p) :
      (shaAfterCPU e.textBytes e.base ss).mem p = m p := by
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem p = m p
    rw [← hout1_eq]
    have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains p := by
      intro hp; apply hs; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
      have h := hstk_bounds p hp; omega
    have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains p := by
      intro hp; apply hd; unfold Within; exact hout_bounds p hp
    have hcell : out1.mem.cells p = cs.mem.cells p := frame1 p hns_c hnd_c
    have hr8 : out1.mem.read8 p = cs.mem.read8 p := by
      unfold Arm64.Memory.read8; rw [hcell]
    change out1.mem.read8 p = m p
    rw [hr8]
    exact hse.outside p hs
  have hslot_ra_out : read64Mem (shaAfterCPU e.textBytes e.base ss).mem (e.cpu.reg 2#5 - 144#64 + 128#64) =
      e.cpu.reg 1#5 := by
    have hbyte (j : Nat) (hj : j < 8) :
        (shaAfterCPU e.textBytes e.base ss).mem (e.cpu.reg 2#5 - 144#64 + 128#64 + BitVec.ofNat 64 j) =
        ss.mem (e.cpu.reg 2#5 - 144#64 + 128#64 + BitVec.ofNat 64 j) := by
      let q := e.cpu.reg 2#5 - 144#64 + 128#64 + BitVec.ofNat 64 j
      have hq_to : q.toNat = (e.cpu.reg 2#5).toNat - 144 + (128 + j) := by
        dsimp only [q]; rw [BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 144 (128 + j) (by omega) (by omega)]
      have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains q := by
        intro hp; have h := hstk_bounds q hp; omega
      have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains q := by
        intro hp
        apply (ha.stackApart q ?_).2.2
        · unfold spec writable Within; exact hout_bounds q hp
        · unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl, hq_to]; omega
      change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem q = ss.mem q
      rw [← hout1_eq]
      change out1.mem.read8 q = ss.mem q
      unfold Arm64.Memory.read8; rw [frame1 q hns_c hnd_c]; rfl
    have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
    have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
    have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
    have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
    simp only [BitVec.add_zero] at b0
    rw [← hse.slotRa]
    simp only [read64Mem]
    rw [show (1#64 : Addr) = BitVec.ofNat 64 1 from rfl,
        show (2#64 : Addr) = BitVec.ofNat 64 2 from rfl,
        show (3#64 : Addr) = BitVec.ofNat 64 3 from rfl,
        show (4#64 : Addr) = BitVec.ofNat 64 4 from rfl,
        show (5#64 : Addr) = BitVec.ofNat 64 5 from rfl,
        show (6#64 : Addr) = BitVec.ofNat 64 6 from rfl,
        show (7#64 : Addr) = BitVec.ofNat 64 7 from rfl,
        b7, b6, b5, b4, b3, b2, b1, b0]
  have hloaded_out : CodeLoaded e.base e.textBytes (shaAfterCPU e.textBytes e.base ss).mem := by
    apply CodeLoaded.congrMem hse.loaded
    intro j hj
    let q := e.base + BitVec.ofNat 64 j
    have hno := hplaced.noWrap
    have hq_to : q.toNat = e.base.toNat + j := by
      dsimp only [q]
      have h1 : e.base.toNat + j < 2 ^ 64 := by omega
      have h2 : j < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1]
    have hq_ns : ¬stack e q := by
      intro hst; apply (ha.stackApart q hst).1; unfold image; unfold Within; rw [hq_to]; omega
    have hq_nw : ¬Within a.digest 32 q := by
      intro hw; apply ha.dataApart q hw; unfold image; unfold Within; rw [hq_to]; omega
    have hns_c : ¬(Crypto.RISCV64.callerStack cs).Contains q := by
      intro hp; apply hq_ns; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
      have h := hstk_bounds q hp; omega
    have hnd_c : ¬(Crypto.RISCV64.callerOutput cs).Contains q := by
      intro hp; apply hq_nw; unfold Within; exact hout_bounds q hp
    change (ofCryptoCPU (Crypto.RISCV64.run (Crypto.RISCV64.callCode (shaCallCount ss)) cs)).mem q = ss.mem q
    rw [← hout1_eq]
    change out1.mem.read8 q = ss.mem q
    unfold Arm64.Memory.read8; rw [frame1 q hns_c hnd_c]
    exact hcs_read8 q
  have hpres_out : ∀ r ∈ lp64dPreservedRegs, (shaAfterCPU e.textBytes e.base ss).reg (BitVec.ofNat 5 r) =
      if r = 2 then e.cpu.reg 2#5 - 144#64 else e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    rw [hreg_same, hcall.preserved r hr_mem]
    exact hse.pres r hr_mem
  have hexit : ShaExitState e m a (shaAfterCPU e.textBytes e.base ss) :=
    { pc := by rw [hpc_same, hcall.pc, show (1 : Reg) = 1#5 from rfl, hse.ra]
      sp := hpres_out 2 (by decide)
      pres := hpres_out
      loaded := hloaded_out
      slotRa := hslot_ra_out
      digest := hdigest_out
      outside := hframe_out }
  have hevs_prop : ∀ ev ∈ cryptoEvents e.textBytes e.base ss (shaCallCount ss),
      (e.cpu.reg 2#5 - ev.sp).toNat ≤ 624 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.digest 32 p) := by
    intro ev hev
    unfold cryptoEvents at hev
    rw [List.mem_map] at hev
    obtain ⟨cacc, hcacc_mem, rfl⟩ := hev
    have hsp_ev : (e.cpu.reg 2#5 - (ss.reg 2#5 - 480#64)).toNat = 624 := by
      rw [hse.sp]
      rw [show e.cpu.reg 2#5 - 144#64 - 480#64 = e.cpu.reg 2#5 - 624#64 from by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          show (-144#64 + -480#64 : BitVec 64) = -624#64 from rfl, ← BitVec.sub_eq_add_neg]]
      have hsub_nat := stack_sub_toNat (e.cpu.reg 2#5) 624 (by omega)
      rw [BitVec.toNat_sub_of_le (by change (e.cpu.reg 2#5 - 624#64).toNat ≤ (e.cpu.reg 2#5).toNat; omega), hsub_nat]
      omega
    cases cacc with
    | fetch pc _ =>
      refine ⟨by simpa [cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, by simp [cryptoAccessToEvent]⟩
    | read ad w =>
      refine ⟨by simpa [cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, ?_⟩
      intro acc hacc p hp
      simp only [cryptoAccessToEvent, List.mem_singleton] at hacc
      subst acc
      have hdata : Crypto.RISCV64.Access.read ad w ∈
          Crypto.RISCV64.dataTrace (Crypto.RISCV64.callCode (shaCallCount ss)) cs := by
        rw [Crypto.RISCV64.dataTrace_eq, List.mem_filter]
        exact ⟨by simpa [hcount_eq] using hcacc_mem, rfl⟩
      have hcd := Crypto.RISCV64.call_data_footprint shaBase cs _ entry.decoded_layout.1 (.read ad w)
        (by simpa [hcount_eq, hmsg_len] using hdata)
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨off, hoff, rfl⟩ := hp
      rcases hcd with ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        rw [hcs_sp_sub, BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 624 (baseOff + off) (by omega) (by omega)]
        omega
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 144 (baseOff + off) (by omega) (by omega)]
        omega
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        have hpay : Crypto.RISCV64.inputPayload cs = e.cpu.reg 2#5 - 144#64 + 24#64 := by
          unfold Crypto.RISCV64.inputPayload
          rw [show (10 : Reg) = 10#5 from rfl, toCryptoCPU_reg, hse.a0, show (8 : Addr) = 8#64 from rfl,
              hcs_read64, hse.slotOff]
        rw [hpay, BitVec.add_assoc, bv_ofNat_add, BitVec.add_assoc, bv_ofNat_add,
            stack_sub_add_toNat _ 144 (24 + (baseOff + off)) (by omega) (by omega)]
        omega
      · right; left; unfold image
        have hno := hplaced.noWrap
        have hsha : shaBase + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 off =
            e.base + BitVec.ofNat 64 (shaOffset e.textBytes + (baseOff + off)) := by
          dsimp only [shaBase, shaAddress]
          rw [BitVec.add_assoc, BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add]
        rw [sha_image_size] at fit
        have hg : e.base.toNat + (shaOffset e.textBytes + (baseOff + off)) < 2 ^ 64 := by omega
        have hp : shaOffset e.textBytes + (baseOff + off) < 2 ^ 64 := by omega
        unfold Within
        rw [hsha, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hg]
        omega
    | write ad w =>
      refine ⟨by simpa [cryptoAccessToEvent] using le_of_eq hsp_ev, rfl, ?_⟩
      intro acc hacc p hp
      simp only [cryptoAccessToEvent, List.mem_singleton] at hacc
      subst acc
      have hdata : Crypto.RISCV64.Access.write ad w ∈
          Crypto.RISCV64.dataTrace (Crypto.RISCV64.callCode (shaCallCount ss)) cs := by
        rw [Crypto.RISCV64.dataTrace_eq, List.mem_filter]
        exact ⟨by simpa [hcount_eq] using hcacc_mem, rfl⟩
      have hcd := Crypto.RISCV64.call_data_footprint shaBase cs _ entry.decoded_layout.1 (.write ad w)
        (by simpa [hcount_eq, hmsg_len] using hdata)
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨off, hoff, rfl⟩ := hp
      rcases hcd with ⟨baseOff, fit, _, rfl⟩ | ⟨baseOff, fit, _, rfl⟩
      · left; unfold stack; rw [hbd, show (2 : Reg) = 2#5 from rfl]
        rw [hcs_sp_sub, BitVec.add_assoc, bv_ofNat_add, stack_sub_add_toNat _ 624 (baseOff + off) (by omega) (by omega)]
        omega
      · right; right; refine ⟨rfl, ?_⟩
        unfold Within
        have hfits : Fits a.digest 32 := he.2.2.2.2.1
        have hadd_lt : a.digest + (baseOff + off) < 2 ^ 64 := by unfold Fits at hfits; omega
        have hbo_lt : baseOff + off < 2 ^ 64 := by omega
        have ha_lt : a.digest < 2 ^ 64 := by unfold Fits at hfits; omega
        rw [show (11 : Reg) = 11#5 from rfl, toCryptoCPU_reg, hse.a1, BitVec.add_assoc, bv_ofNat_add, addr,
            BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hbo_lt, Nat.mod_eq_of_lt hadd_lt]
        omega
  have hce_out : Crypto.RISCV64.CallEntry (shaAddress e) (toCryptoCPU ss (shaPerm e.textBytes e.base)) (bytesAt m a.bytes (a.byteCount m)) := by
    simpa only [hmsg_eq_bytesAt] using entry.decoded_layout.1
  have hwalk_sha : ∀ mf sf evsTail, SailWalk e.textBytes e.base (shaAddress e) final1 (shaAfterCPU e.textBytes e.base ss) mf sf evsTail →
      SailWalk e.textBytes e.base (shaAddress e) ms ss mf sf (cryptoEvents e.textBytes e.base ss (shaCallCount ss) ++ evsTail) := by
    intro mf sf evsTail htail
    have hrun_sha : (sailRunToReturn (Crypto.RISCV64.callSteps (shaCallCount ss))).run ms = .ok true final1 := by
      rw [hcount_eq, ← hmsg_len]; exact hcall.sailRun
    exact SailWalk.callSha hse.pc hrun_sha hag_final htail
  exact ⟨final1, shaAfterCPU e.textBytes e.base ss, (fun r hr => hsys1 r hr), hb_final, hag_final, hexit, hwalk_sha, hce_out, hevs_prop⟩

private theorem run_epilogue {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {ms : SailMachine} {ss : CPU} (hb : ScalarBoard ms) (hag : StateAgrees ramWindowPred ms ss)
    (hse : ShaExitState e m a ss) :
    ∃ fSail fCpu, SystemRegistersAgree ms fSail ∧
      SailWalk e.textBytes e.base (shaAddress e) ms ss fSail fCpu (epilogueEvents e.base (e.cpu.reg 2#5)) ∧
      ScalarBoard fSail ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsBytes fCpu.mem a.digest (sha256Digest m a) ∧
      (∀ p, ¬Within a.digest 32 p → ¬stack e p → fCpu.mem p = m p) := by
  have hf := hr.hfix
  have ha := hr.hadm
  have hplaced : RAMWindow e.base e.textBytes := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hstkRam := runEnv_stackRAM hr
  have hne_off := caller_ne_sha hplaced hse.loaded.room
  -- 1. i34 @ 0x34 (c.li a0, 0)
  obtain ⟨m1, hs1, hb1, hag1, sys1⟩ := step_i34 hb hag hplaced hbase8 hse.loaded hse.pc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep ss i34 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 54#64 := by rw [hs1_eq, cpuStep_i34]; simp [cpuPut, cpuAdvance, hse.pc, BitVec.add_assoc]
  have hs1_a0 : s1.reg 10#5 = 0#64 := by rw [hs1_eq, cpuStep_i34, cpuPut_reg_eq _ 10#5 (by decide)]
  have hs1_reg {r : Reg} (hr10 : r ≠ 10#5) : s1.reg r = ss.reg r := by rw [hs1_eq, cpuStep_i34, cpuPut_reg_ne _ 10#5 r hr10]; rfl
  have hs1_mem : s1.mem = ss.mem := by rw [hs1_eq, cpuStep_i34]; rfl
  have hev1 : mkEvent ss i34 = { pc := e.base + 52#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hse.pc, hse.sp]
  -- 2. i36 @ 0x36 (c.ld ra, 128(sp))
  have hwin128 : RAMWindow (s1.reg 2#5 + 128#64) 8 := by
    rw [hs1_reg (by decide), hse.sp]; exact runEnv_stack144_win hr 128 8 (by omega) (by omega)
  have hal128 : (s1.reg 2#5 + 128#64).toNat % 8 = 0 := by
    rw [hs1_reg (by decide), hse.sp]; exact runEnv_stack_aligned hr 128 (by omega) (by decide)
  obtain ⟨m2, hs2, hb2, hag2, sys2⟩ := step_i36 hb1 hag1 hplaced hbase8 (by rw [hs1_mem]; exact hse.loaded) hs1_pc hwin128 hal128
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i36 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 56#64 := by rw [hs2_eq, cpuStep_i36]; simp [cpuPut, cpuAdvance, hs1_pc, BitVec.add_assoc]
  have hs2_ra : s2.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs2_eq, cpuStep_i36, cpuPut_reg_eq _ 1#5 (by decide), hs1_reg (by decide), hse.sp, hs1_mem, hse.slotRa]
  have hs2_reg {r : Reg} (hr1 : r ≠ 1#5) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_i36, cpuPut_reg_ne _ 1#5 r hr1]; rfl
  have hs2_mem : s2.mem = ss.mem := by rw [hs2_eq, cpuStep_i36, cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hev2 : mkEvent s1 i36 = { pc := e.base + 54#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [⟨false, e.cpu.reg 2#5 - 144#64 + 128#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs1_pc, hs1_reg, hse.sp]
  -- 3. i38 @ 0x38 (c.addi16sp 144)
  obtain ⟨m3, hs3, hb3, hag3, sys3⟩ := step_i38 hb2 hag2 hplaced hbase8 (by rw [hs2_mem]; exact hse.loaded) hs2_pc
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i38 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 58#64 := by rw [hs3_eq, cpuStep_i38]; simp [cpuPut, cpuAdvance, hs2_pc, BitVec.add_assoc]
  have hs3_sp : s3.reg 2#5 = e.cpu.reg 2#5 := by
    rw [hs3_eq, cpuStep_i38, cpuPut_reg_eq _ 2#5 (by decide), hs2_reg (by decide), hs1_reg (by decide), hse.sp, BitVec.sub_add_cancel]
  have hs3_reg {r : Reg} (hr2 : r ≠ 2#5) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_i38, cpuPut_reg_ne _ 2#5 r hr2]; rfl
  have hs3_mem : s3.mem = ss.mem := by rw [hs3_eq, cpuStep_i38, cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hev3 : mkEvent s2 i38 = { pc := e.base + 56#64, sp := e.cpu.reg 2#5 - 144#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs2_pc, hs2_reg, hs1_reg, hse.sp]
  -- 4. i3a @ 0x3a (c.jr ra)
  have hs3_ra : s3.reg 1#5 = e.cpu.reg 1#5 := by rw [hs3_reg (by decide), hs2_ra]
  have hra2 : (s3.reg 1#5).toNat % 2 = 0 := by rw [hs3_ra]; exact ha.raEven
  obtain ⟨m4, hs4, hb4, hag4, sys4⟩ := step_i3a hb3 hag3 hplaced hbase8 (by rw [hs3_mem]; exact hse.loaded) hs3_pc hra2
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i3a := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.cpu.reg 1#5 := by rw [hs4_eq, cpuStep_i3a, hs3_ra]
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_i3a]; rfl
  have hs4_mem : s4.mem = ss.mem := by rw [hs4_eq, cpuStep_i3a, hs3_mem]
  have hev4 : mkEvent s3 i3a = { pc := e.base + 58#64, sp := e.cpu.reg 2#5, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, hs3_pc, hs3_sp]
  have hpres4 : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr_mem
    have hinv := hse.pres r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs4_reg, hs3_sp]
    all_goals
      (simpa (discharger := decide) [hs4_reg, hs3_reg, hs2_reg, hs1_reg] using hinv)
  have w3 : SailWalk e.textBytes e.base (shaAddress e) m3 s3 m4 s4 [mkEvent s3 i3a] :=
    SailWalk.last' (by rw [hs3_pc]; exact hne_off 58 (by omega)) hs4 rfl hs4_eq hag4
  have w2 := SailWalk.step' (by rw [hs2_pc]; exact hne_off 56 (by omega)) hs3 (by rfl) hs3_eq hag3 w3
  have w1 := SailWalk.step' (by rw [hs1_pc]; exact hne_off 54 (by omega)) hs2 (by decide) hs2_eq hag2 w2
  have w0 := SailWalk.step' (by rw [hse.pc]; exact hne_off 52 (by omega)) hs1 (by decide) hs1_eq hag1 w1
  have hevs_eq : [mkEvent ss i34, mkEvent s1 i36, mkEvent s2 i38, mkEvent s3 i3a] = epilogueEvents e.base (e.cpu.reg 2#5) := by
    rw [hev1, hev2, hev3, hev4]; rfl
  rw [hevs_eq] at w0
  refine ⟨m4, s4, (((sys1.trans sys2).trans sys3).trans sys4), w0, hb4, hs4_pc, ?_, hpres4, ?_, ?_⟩
  · rw [hs4_reg, hs3_reg (by decide), hs2_reg (by decide), hs1_a0]
  · rw [hs4_mem]; exact hse.digest
  · intro p hnd hns; rw [hs4_mem]; exact hse.outside p hnd hns

/-! ## Section 9: `fullEvents`, `eval_fn`, Trace Projections, `equal`, `publicTrace`, `nonVacuity` -/

def fullEvents (e : Lantern.Proofs.RISCV64.Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (ss : CPU) : List Event :=
  prologueEvents e.base (e.cpu.reg 2#5) a ++
  loopEvents e.base (e.cpu.reg 2#5) a (a.byteCount m) (a.byteCount m) ++
  midSetupEvents e.base (e.cpu.reg 2#5) (shaAddress e) ++
  cryptoEvents e.textBytes e.base ss (shaCallCount ss) ++
  epilogueEvents e.base (e.cpu.reg 2#5)

private theorem exec_full {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ fSail fCpu ss, SystemRegistersAgree e.sail fSail ∧
      SailWalk e.textBytes e.base (shaAddress e) e.sail e.cpu fSail fCpu (fullEvents e m a ss) ∧
      ShaEntryState e m a ss ∧
      ScalarBoard fSail ∧
      fCpu.pc = e.cpu.reg 1#5 ∧
      fCpu.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsBytes fCpu.mem a.digest (sha256Digest m a) ∧
      (∀ p, ¬Within a.digest 32 p → ¬stack e p → fCpu.mem p = m p) ∧
      Crypto.RISCV64.CallEntry (shaAddress e) (toCryptoCPU ss (shaPerm e.textBytes e.base)) (bytesAt m a.bytes (a.byteCount m)) ∧
      (∀ ev ∈ cryptoEvents e.textBytes e.base ss (shaCallCount ss),
        (e.cpu.reg 2#5 - ev.sp).toNat ≤ 624 ∧ ev.target = none ∧
        ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.digest 32 p)) := by
  obtain ⟨m1, s1, sys1, hb1, hag1, hlp, hw1⟩ := run_to_loopPost hr
  obtain ⟨m2, ss, sys2, hb2, hag2, hse, hw2⟩ := run_mid_setup hr hb1 hag1 hlp
  obtain ⟨m3, s3, sys3, hb3, hag3, hexit, hw3, hce, hcrypt⟩ := sha256_sail_step hr hb2 hag2 hse
  obtain ⟨fSail, fCpu, sys4, hw4, hb4, hpc, ha0, hpres, hdig, hout⟩ := run_epilogue hr hb3 hag3 hexit
  have hwalk := hw1 fSail fCpu _ (hw2 fSail fCpu _ (hw3 fSail fCpu _ hw4))
  have hwalk' : SailWalk e.textBytes e.base (shaAddress e) e.sail e.cpu fSail fCpu (fullEvents e m a ss) := by
    simpa only [fullEvents, List.append_assoc] using hwalk
  exact ⟨fSail, fCpu, ss, (((sys1.trans sys2).trans sys3).trans sys4), hwalk', hse, hb4, hpc, ha0, hpres, hdig, hout, hce, hcrypt⟩

private theorem events_stack_use {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) {ss : CPU}
    (hcrypt : ∀ ev ∈ cryptoEvents e.textBytes e.base ss (shaCallCount ss),
      (e.cpu.reg 2#5 - ev.sp).toNat ≤ 624 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.digest 32 p)) :
    stackUse e (fullEvents e m a ss) ≤ 624 := by
  have hstkRam := runEnv_stackRAM hr
  have hfold : ∀ (l : List Event) (init : Nat), init ≤ 624 →
      (∀ ev ∈ l, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 624) →
      (l.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max init ≤ 624 := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons hd tl ih =>
      intro init hi hl
      apply ih (max init (e.cpu.reg 2#5 - hd.sp).toNat) (Nat.max_le.mpr ⟨hi, hl hd (List.mem_cons_self)⟩)
      intro ev hev; exact hl ev (List.mem_cons_of_mem _ hev)
  apply hfold _ 0 (by omega)
  intro ev hev
  have h144 : (e.cpu.reg 2#5 - (e.cpu.reg 2#5 - 144#64)).toNat = 144 := by
    obtain ⟨hlo, hhi⟩ := hstkRam
    have hle : e.cpu.reg 2#5 - 144#64 ≤ e.cpu.reg 2#5 := by
      simp only [BitVec.le_def]; rw [stack_sub_toNat _ 144 (by omega)]; omega
    rw [BitVec.toNat_sub_of_le hle, stack_sub_toNat _ 144 (by omega)]
    omega
  simp only [fullEvents, List.mem_append] at hev
  rcases hev with (((h | h) | h) | h) | h
  · simp only [prologueEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    all_goals (dsimp only; rw [h144]; omega)
  · simp only [loopEvents, List.mem_flatMap, List.mem_range] at h
    obtain ⟨t, _, ht⟩ := h
    simp only [loopIterEvents, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; rw [h144]; omega)
  · simp only [midSetupEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> (dsimp only; rw [h144]; omega)
  · exact (hcrypt ev h).1
  · simp only [epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · dsimp only; rw [h144]; omega
    · dsimp only; rw [h144]; omega
    · dsimp only; rw [h144]; omega
    · simp

private theorem events_calls {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) {ss : CPU}
    (hcrypt : ∀ ev ∈ cryptoEvents e.textBytes e.base ss (shaCallCount ss),
      (e.cpu.reg 2#5 - ev.sp).toNat ≤ 624 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.digest 32 p)) :
    ∀ c ∈ calls e (fullEvents e m a ss), c ∈ spec.callees := by
  have hf := hr.hfix
  intro c hc
  simp only [calls, fullEvents, List.mem_filterMap, List.mem_append] at hc
  obtain ⟨ev, hev, hmap⟩ := hc
  rcases hev with (((h | h) | h) | h) | h
  · simp only [prologueEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hmap
  · simp only [loopEvents, List.mem_flatMap, List.mem_range] at h
    obtain ⟨t, _, ht⟩ := h
    simp only [loopIterEvents, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hmap
  · simp only [midSetupEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · simp at hmap
    · simp at hmap
    · simp at hmap
    · simp only [Option.map_some, Option.some.injEq] at hmap
      rw [← hmap, hf.2.2.2.1]
      simp [spec]
  · rw [(hcrypt ev h).2.1] at hmap; simp at hmap
  · simp only [epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp at hmap

private theorem events_dataBytes {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) {ss : CPU}
    (hcrypt : ∀ ev ∈ cryptoEvents e.textBytes e.base ss (shaCallCount ss),
      (e.cpu.reg 2#5 - ev.sp).toNat ≤ 624 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.digest 32 p)) :
    (∀ p ∈ dataBytes e true (fullEvents e m a ss), spec.writable m a p) ∧
    (∀ p ∈ dataBytes e false (fullEvents e m a ss), spec.readable m a p ∨ spec.writable m a p) := by
  have he := hr.hentry
  have ha := hr.hadm
  have hbd : e.bound = 624 := ha.stackBound
  have hstkRam := runEnv_stackRAM hr
  have hsp1_mem (k : Nat) (hk : k < 144) : stack e (e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 k) := by
    unfold stack
    rw [hbd, show (2 : Reg) = 2#5 from rfl, stack_sub_add_toNat _ 144 k (by omega) (by omega)]
    omega
  have hsp1_range (off len : Nat) (hlen : off + len ≤ 144) :
      ∀ p ∈ DataAccess.addresses ⟨true, e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 off, len⟩, stack e p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [BitVec.add_assoc, bv_ofNat_add]
    exact hsp1_mem (off + j) (by omega)
  have hsp1_range_r (off len : Nat) (hlen : off + len ≤ 144) :
      ∀ p ∈ DataAccess.addresses ⟨false, e.cpu.reg 2#5 - 144#64 + BitVec.ofNat 64 off, len⟩, stack e p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [BitVec.add_assoc, bv_ofNat_add]
    exact hsp1_mem (off + j) (by omega)
  have hacc : ∀ ev ∈ fullEvents e m a ss, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
      stack e p ∨ image e p ∨ (acc.write = true ∧ Within a.digest 32 p) ∨ (acc.write = false ∧ spec.readable m a p) := by
    intro ev hev acc hacc p hp
    simp only [fullEvents, List.mem_append] at hev
    rcases hev with (((h | h) | h) | h) | h
    · simp only [prologueEvents, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_singleton, List.not_mem_nil] at hacc
      · subst acc; left; exact hsp1_range 128 8 (by omega) p hp
      · subst acc; right; right; right; refine ⟨rfl, Or.inr ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have hfit := he.2.2.2.2.2.2.2.1
        unfold Within Fits at *
        rw [addr, bv_ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      · subst acc; left
        simpa only [BitVec.add_zero] using hsp1_range 0 8 (by omega) p (by simpa [DataAccess.addresses] using hp)
      · subst acc; left; exact hsp1_range 8 8 (by omega) p hp
      · subst acc; left; exact hsp1_range 16 8 (by omega) p hp
    · simp only [loopEvents, List.mem_flatMap, List.mem_range] at h
      obtain ⟨t, ht, hloop⟩ := h
      simp only [loopIterEvents, List.mem_cons, List.not_mem_nil, or_false] at hloop
      rcases hloop with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_singleton, List.not_mem_nil] at hacc
      · subst acc; right; right; right; refine ⟨rfl, Or.inl ?_⟩
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have hj0 : j = 0 := by omega
        subst hj0; simp only [BitVec.add_zero]
        unfold Within; have hfit := he.2.2.1; unfold Fits at hfit
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · subst acc; left
        have hn96 : (a.byteCount m) ≤ 96 := he.2.1
        exact hsp1_range (24 + ((a.byteCount m) - (a.byteCount m) + t)) 1 (by omega) p hp
    · simp only [midSetupEvents, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp at hacc
    · rcases hcrypt ev h with ⟨_, _, hf_ev⟩
      rcases hf_ev acc hacc p hp with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    · simp only [epilogueEvents, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp only [List.mem_singleton, List.not_mem_nil] at hacc
      subst acc; left; exact hsp1_range_r 128 8 (by omega) p hp
  constructor
  · intro p hp
    dsimp only [dataBytes] at hp
    rcases List.mem_filter.mp hp with ⟨hp1, hp2⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp2
    rcases List.mem_flatMap.mp hp1 with ⟨acc, hacc_filt, hpad⟩
    rcases List.mem_filter.mp hacc_filt with ⟨hacc_ev, hwr⟩
    simp only [beq_iff_eq] at hwr
    rcases List.mem_flatMap.mp hacc_ev with ⟨ev, hev, hacc_mem⟩
    rcases hacc ev hev acc hacc_mem p hpad with hs | hi | ⟨_, hw⟩ | ⟨hwf, _⟩
    · exact absurd hs hp2.1
    · exact absurd hi hp2.2
    · exact hw
    · rw [hwr] at hwf; cases hwf
  · intro p hp
    dsimp only [dataBytes] at hp
    rcases List.mem_filter.mp hp with ⟨hp1, hp2⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp2
    rcases List.mem_flatMap.mp hp1 with ⟨acc, hacc_filt, hpad⟩
    rcases List.mem_filter.mp hacc_filt with ⟨hacc_ev, _⟩
    rcases List.mem_flatMap.mp hacc_ev with ⟨ev, hev, hacc_mem⟩
    rcases hacc ev hev acc hacc_mem p hpad with hs | hi | ⟨_, hw⟩ | ⟨_, hr_b⟩
    · exact absurd hs hp2.1
    · exact absurd hi hp2.2
    · exact Or.inr hw
    · exact Or.inl hr_b

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  18 + 6 * (a.byteCount m) + 2 * (Crypto.RISCV64.callCode (a.byteCount m)).length

private theorem accessTrace_length_le (code : List Crypto.RISCV64.Instruction) (s : Crypto.RISCV64.CPU) :
    (Crypto.RISCV64.accessTrace code s).length ≤ 2 * code.length := by
  induction code generalizing s with
  | nil => simp [Crypto.RISCV64.accessTrace]
  | cons i tl ih =>
    have hobs : (i.observations s).length ≤ 2 := by
      unfold Crypto.RISCV64.Instruction.observations
      cases i.op <;> simp [Crypto.RISCV64.Op.accesses]
    simp only [Crypto.RISCV64.accessTrace, List.length_append, List.length_cons]
    have iht := ih (i.step s)
    omega

private theorem fullEvents_length_le {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) (ss : CPU)
    (hse : ShaEntryState e m a ss) :
    (fullEvents e m a ss).length ≤ stepBound m a := by
  have hstkRam := runEnv_stackRAM hr
  have he := hr.hentry
  have hn96 : (a.byteCount m) ≤ 96 := he.2.1
  have hcnt : shaCallCount ss = (a.byteCount m) := by
    unfold shaCallCount
    rw [hse.a0, hse.slotCnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hloop_len : (loopEvents e.base (e.cpu.reg 2#5) a (a.byteCount m) (a.byteCount m)).length = 6 * (a.byteCount m) := by
    unfold loopEvents
    have h6 : ∀ t, (loopIterEvents e.base (e.cpu.reg 2#5) a ((a.byteCount m) - (a.byteCount m) + t)).length = 6 := fun _ => rfl
    have hsum_c : ∀ (l : List Nat), (∀ x ∈ l, x = 6) → l.sum = 6 * l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons hd tl ih =>
        have hhd := hl hd List.mem_cons_self
        have iht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp [hhd, iht]; omega
    rw [List.length_flatMap, hsum_c _ (fun x hx => by
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; exact h6 t), List.length_map, List.length_range]
  have hcrypt_len : (cryptoEvents e.textBytes e.base ss (shaCallCount ss)).length ≤
      2 * (Crypto.RISCV64.callCode (a.byteCount m)).length := by
    unfold cryptoEvents
    rw [List.length_map, hcnt]
    exact accessTrace_length_le _ _
  simp only [fullEvents, List.length_append, stepBound]
  have hpro : (prologueEvents e.base (e.cpu.reg 2#5) a).length = 10 := rfl
  have hmid : (midSetupEvents e.base (e.cpu.reg 2#5) (shaAddress e)).length = 4 := rfl
  have hepi : (epilogueEvents e.base (e.cpu.reg 2#5)).length = 4 := rfl
  omega

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

private theorem runEnv_of_entry_adm {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hentry : spec.entry m a) (hadm : machine.admissible e m a) : RunEnv e m a :=
  ⟨hadm.1, hadm.2, hentry⟩

/-- The concrete SHA execution preserves the scalar board configuration. -/
theorem exec_full_board {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hentry : spec.entry m a) (hadm : machine.admissible e m a)
    {f : Lantern.Proofs.RISCV64.Contract.Final} {run : Lantern.Contract.Run}
    (hexec : machine.exec e f run) : ScalarBoard f.sail := by
  have hr := runEnv_of_entry_adm hentry hadm
  obtain ⟨fSail, fCpu, ss, _, walked, _, hboard, _⟩ := exec_full hr
  obtain ⟨events, hevents, _⟩ := hexec
  have hw : SailWalk e.textBytes e.base (shaAddress e) e.sail e.cpu f.sail f.cpu events := by
    rw [← hr.hfix.2.2.2.2.2.2.2.2.2.2]
    exact hevents
  exact (SailWalk.unique hw walked).1.symm ▸ hboard

theorem exec_full_platform {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hentry : spec.entry m a) (hadm : machine.admissible e m a)
    {f : Lantern.Proofs.RISCV64.Contract.Final} {run : Lantern.Contract.Run}
    (hexec : machine.exec e f run) : SystemRegistersAgree e.sail f.sail := by
  have hr := runEnv_of_entry_adm hentry hadm
  obtain ⟨fSail, fCpu, ss, sys, walked, _⟩ := exec_full hr
  obtain ⟨events, hevents, _⟩ := hexec
  have hw : SailWalk e.textBytes e.base (shaAddress e) e.sail e.cpu f.sail f.cpu events := by
    rw [← hr.hfix.2.2.2.2.2.2.2.2.2.2]
    exact hevents
  exact (SailWalk.unique hw walked).1.symm ▸ sys

section FinalContracts

attribute [local irreducible] stackUse fullEvents Crypto.RISCV64.accessTrace Crypto.RISCV64.callCode

set_option maxHeartbeats 3500000 in
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hentry hadm
  change Lantern.Proofs.RISCV64.Contract.Env at e
  have hr := runEnv_of_entry_adm hentry hadm
  obtain ⟨fSail, fCpu, ss, _, hwalk, hse, _, hfpc, hfa0, hfpres, hdig, hout, _, hcrypt⟩ := exec_full hr
  let f0 : Lantern.Proofs.RISCV64.Contract.Final := ⟨fSail, fCpu⟩
  let evs := fullEvents e m a ss
  let run0 := project e fCpu evs
  refine ⟨⟨f0, run0, ⟨evs, by rw [hr.hfix.2.2.2.2.2.2.2.2.2.2]; exact hwalk, rfl⟩⟩, ?_⟩
  intro f run hexec
  rcases hexec with ⟨evs', hexec', rfl⟩
  have hexec'' : SailWalk e.textBytes e.base (shaAddress e) e.sail e.cpu f.sail f.cpu evs' := by
    rw [← hr.hfix.2.2.2.2.2.2.2.2.2.2]; exact hexec'
  obtain ⟨_, hcpu, hevs⟩ := SailWalk.unique hexec'' hwalk
  subst hevs
  have hproj : project e f.cpu evs = run0 := by rw [hcpu]
  rw [hproj]
  have hstk := events_stack_use hr hcrypt
  have hstp := fullEvents_length_le hr ss hse
  obtain ⟨hwr_d, hrd_d⟩ := events_dataBytes hr hcrypt
  dsimp only [run0, project, evs]
  refine ⟨?_, ?_⟩
  · refine
      { result := ⟨by simp [hfa0]; rfl, hdig⟩
        writes := fun p hp => Or.inl (hwr_d p hp)
        reads := fun p hp => by rcases hrd_d p hp with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
        unchanged := fun p hnw _ hns => hout p hnw hns
        rollback := fun _ p hp => by cases hp
        noFailedEffects := fun _ => rfl
        calls := events_calls hr hcrypt
        stack := by
          change stackUse e (fullEvents e m a ss) ≤ 624
          exact hstk
        steps := hstp
        effects := rfl }
  · dsimp only [machine, Lantern.Proofs.RISCV64.Contract.machine, Returned]
    rw [hcpu]
    exact ⟨hfpc, hfpres⟩

set_option maxHeartbeats 3500000 in
/-- Exact SHA event equality, including stack events, follows from the public
loaded layout, stack pointer and length. Unused argument registers carry no
public inputs to this wrapper. -/
theorem pairedEvents_atLength
    {e₁ e₂ : Lantern.Proofs.RISCV64.Contract.Env} {m₁ m₂ : Memory} {a : Args}
    {f₁ f₂ : Lantern.Proofs.RISCV64.Contract.Final} {evs1 evs2 : List Event}
    (hentry1 : spec.entry m₁ a) (hentry2 : spec.entry m₂ a)
    (hadm1 : machine.admissible e₁ m₁ a) (hadm2 : machine.admissible e₂ m₂ a)
    (hbase_eq : e₁.base = e₂.base) (htext_eq : e₁.textBytes = e₂.textBytes)
    (hsp_eq : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5) (hn : a.byteCount m₁ = a.byteCount m₂)
    (hwalk1a : SailWalk e₁.textBytes e₁.base (shaAddress e₁) e₁.sail e₁.cpu f₁.sail f₁.cpu evs1)
    (hwalk2a : SailWalk e₂.textBytes e₂.base (shaAddress e₂) e₂.sail e₂.cpu f₂.sail f₂.cpu evs2) :
    evs1 = evs2 := by
  have hr1 := runEnv_of_entry_adm hentry1 hadm1
  have hr2 := runEnv_of_entry_adm hentry2 hadm2
  obtain ⟨f₁', c₁', ss₁, _, hwalk1', hse1, _, _, _, _, _, _, hce1, _⟩ := exec_full hr1
  obtain ⟨f₂', c₂', ss₂, _, hwalk2', hse2, _, _, _, _, _, _, hce2, _⟩ := exec_full hr2
  obtain ⟨_, _, hevs1⟩ := SailWalk.unique hwalk1a hwalk1'
  obtain ⟨_, _, hevs2⟩ := SailWalk.unique hwalk2a hwalk2'
  have hsha_eq : shaAddress e₁ = shaAddress e₂ := by unfold shaAddress; rw [hbase_eq, htext_eq]
  have hcnt1 : shaCallCount ss₁ = (a.byteCount m₁) := by
    unfold shaCallCount
    rw [hse1.a0, hse1.slotCnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hentry1.2.1; omega)]
  have hcnt2 : shaCallCount ss₂ = (a.byteCount m₂) := by
    unfold shaCallCount
    rw [hse2.a0, hse2.slotCnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hentry2.2.1; omega)]
  have hcrypt_eq : cryptoEvents e₁.textBytes e₁.base ss₁ (shaCallCount ss₁) = cryptoEvents e₂.textBytes e₂.base ss₂ (shaCallCount ss₂) := by
    have he1 : Crypto.RISCV64.PublicAgreement (Crypto.RISCV64.publicRegs Crypto.RISCV64.entryPublicRegs)
        (toCryptoCPU ss₁ (shaPerm e₁.textBytes e₁.base)) (toCryptoCPU ss₂ (shaPerm e₂.textBytes e₂.base)) := by
      refine ⟨by change ss₁.pc = ss₂.pc; rw [hse1.pc, hse2.pc, hsha_eq], ?_⟩
      intro r hr_mem
      simp only [Crypto.RISCV64.publicRegs, Crypto.RISCV64.entryPublicRegs, Bool.or_eq_true,
        beq_iff_eq, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
      rcases hr_mem with rfl | rfl | rfl | rfl | rfl
      · simp [toCryptoCPU_reg, Lantern.Proofs.RISCV64.Contract.CPU.reg]
      · simp [toCryptoCPU_reg, hse1.ra, hse2.ra, hbase_eq]
      · simp [toCryptoCPU_reg, hse1.sp, hse2.sp, hsp_eq]
      · simp [toCryptoCPU_reg, hse1.a0, hse2.a0, hsp_eq]
      · simp [toCryptoCPU_reg, hse1.a1, hse2.a1]
    have hread64 (s : CPU) (t : Nat) (b a : Addr) :
        Arm64.Memory.read64 (toCryptoCPU s (shaPerm t b)).mem a = read64Mem s.mem a := by
      simp [Arm64.Memory.read64, Arm64.Memory.read8, toCryptoCPU, Arm64.Memory.ofFn, read64Mem, BitVec.add_zero]
    have hpay1 : Crypto.RISCV64.inputPayload (toCryptoCPU ss₁ (shaPerm e₁.textBytes e₁.base)) =
        e₁.cpu.reg 2#5 - 144#64 + 24#64 := by
      unfold Crypto.RISCV64.inputPayload
      rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, hse1.a0, hread64,
          show (8 : Addr) = 8#64 from rfl, hse1.slotOff]
    have hpay2 : Crypto.RISCV64.inputPayload (toCryptoCPU ss₂ (shaPerm e₂.textBytes e₂.base)) =
        e₂.cpu.reg 2#5 - 144#64 + 24#64 := by
      unfold Crypto.RISCV64.inputPayload
      rw [show (10 : Crypto.RISCV64.Reg) = 10#5 from rfl, toCryptoCPU_reg, hse2.a0, hread64,
          show (8 : Addr) = 8#64 from rfl, hse2.slotOff]
    have hsp1_eq : ss₁.reg 2#5 - 480#64 = ss₂.reg 2#5 - 480#64 := by
      rw [hse1.sp, hse2.sp, hsp_eq]
    have hcall_eq : Crypto.RISCV64.accessTrace (Crypto.RISCV64.callCode (a.byteCount m₂)) (toCryptoCPU ss₁ (shaPerm e₁.textBytes e₁.base)) =
        Crypto.RISCV64.accessTrace (Crypto.RISCV64.callCode (a.byteCount m₂)) (toCryptoCPU ss₂ (shaPerm e₂.textBytes e₂.base)) := by
      have ha1 := bytesAt_size m₁ a.bytes (a.byteCount m₁)
      have ha2 := bytesAt_size m₂ a.bytes (a.byteCount m₂)
      have hce2' : Crypto.RISCV64.CallEntry (shaAddress e₁) (toCryptoCPU ss₂ (shaPerm e₂.textBytes e₂.base)) (bytesAt m₂ a.bytes (a.byteCount m₂)) := by
        rw [hsha_eq]; exact hce2
      have hacc := Crypto.RISCV64.call_public_accesses (shaAddress e₁)
        (toCryptoCPU ss₁ (shaPerm e₁.textBytes e₁.base)) (toCryptoCPU ss₂ (shaPerm e₂.textBytes e₂.base))
        (bytesAt m₁ a.bytes (a.byteCount m₁)) (bytesAt m₂ a.bytes (a.byteCount m₂)) hce1 hce2' he1
        (ha1.trans (hn.trans ha2.symm)) (hpay1.trans (by rw [hsp_eq]; exact hpay2.symm))
      rw [ha1, ha2, hn] at hacc
      exact hacc
    unfold cryptoEvents
    rw [hcnt1, hcnt2, hn, hsp1_eq]
    exact congrArg (List.map (cryptoAccessToEvent (ss₂.reg 2#5 - 480#64))) hcall_eq
  have hevs_eq : fullEvents e₁ m₁ a ss₁ = fullEvents e₂ m₂ a ss₂ := by
    unfold fullEvents
    rw [hcrypt_eq, hsha_eq, hbase_eq, hsp_eq, hn]
  exact hevs1.trans (hevs_eq.trans hevs2.symm)

set_option maxHeartbeats 3500000 in
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hentry1 hentry2 hadm1 hadm2 hpub hinputs hexec1 hexec2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  have hr1 := runEnv_of_entry_adm hentry1 hadm1
  have hr2 := runEnv_of_entry_adm hentry2 hadm2
  rcases hexec1 with ⟨evs1, hwalk1, rfl⟩
  rcases hexec2 with ⟨evs2, hwalk2, rfl⟩
  have hwalk1a : SailWalk e₁.textBytes e₁.base (shaAddress e₁) e₁.sail e₁.cpu f₁.sail f₁.cpu evs1 := by
    rw [← hr1.hfix.2.2.2.2.2.2.2.2.2.2]; exact hwalk1
  have hwalk2a : SailWalk e₂.textBytes e₂.base (shaAddress e₂) e₂.sail e₂.cpu f₂.sail f₂.cpu evs2 := by
    rw [← hr2.hfix.2.2.2.2.2.2.2.2.2.2]; exact hwalk2
  have hbase_eq : e₁.base = e₂.base := hpub.1
  have htext_eq : e₁.textBytes = e₂.textBytes := hpub.2.1
  have hsha_eq : shaAddress e₁ = shaAddress e₂ := by
    unfold shaAddress
    rw [hbase_eq, htext_eq]
  have hsp_eq : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hn := public_byteCount (a := a) hentry1.2.2.2.2.2.2.2.1
    (fun p hp => hinputs p hp (by simp [spec]))
  have hevs_eq := pairedEvents_atLength hentry1 hentry2 hadm1 hadm2 hbase_eq htext_eq hsp_eq hn hwalk1a hwalk2a
  have hpred : ∀ q : Addr,
      (!decide (Lantern.Proofs.RISCV64.Contract.stack e₁ q) &&
       !decide (Lantern.Proofs.RISCV64.Contract.image e₁ q)) =
      (!decide (Lantern.Proofs.RISCV64.Contract.stack e₂ q) &&
       !decide (Lantern.Proofs.RISCV64.Contract.image e₂ q)) := by
    intro q
    have hst : Lantern.Proofs.RISCV64.Contract.stack e₁ q ↔
        Lantern.Proofs.RISCV64.Contract.stack e₂ q := by
      unfold Lantern.Proofs.RISCV64.Contract.stack
      rw [show (2 : Reg) = 2#5 from rfl, hpub.2.2.2.1, hsp_eq]
    have him : Lantern.Proofs.RISCV64.Contract.image e₁ q ↔
        Lantern.Proofs.RISCV64.Contract.image e₂ q := by
      unfold Lantern.Proofs.RISCV64.Contract.image
      rw [hbase_eq, hpub.2.1]
    have hs_dec : decide (Lantern.Proofs.RISCV64.Contract.stack e₁ q) =
        decide (Lantern.Proofs.RISCV64.Contract.stack e₂ q) := by
      by_cases h : Lantern.Proofs.RISCV64.Contract.stack e₁ q
      · simp [h, hst.mp h]
      · simp [h, mt hst.mpr h]
    have hi_dec : decide (Lantern.Proofs.RISCV64.Contract.image e₁ q) =
        decide (Lantern.Proofs.RISCV64.Contract.image e₂ q) := by
      by_cases h : Lantern.Proofs.RISCV64.Contract.image e₁ q
      · simp [h, him.mp h]
      · simp [h, mt him.mpr h]
    rw [hs_dec, hi_dec]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project, dataBytes]
    rw [hevs_eq]
    congr 1; funext q; exact hpred q
  · dsimp only [project, dataBytes]
    rw [hevs_eq]
    congr 1; funext q; exact hpred q
  · dsimp only [project, calls]
    rw [hevs_eq, hr1.hfix.2.2.2.1, hr2.hfix.2.2.2.1, hsha_eq]
  · dsimp only [project]
    rw [hevs_eq]

end FinalContracts

/-! ## Section 10: Non-Vacuity Witness -/

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'

def shaCodeBytes : List (BitVec 8) :=
  Crypto.RISCV64.image.toList.map UInt8.toBitVec

private theorem shaCodeBytes_length : shaCodeBytes.length = shaImageSize := by
  simp only [shaCodeBytes, List.length_map, Array.length_toList, sha_image_size]

def imageCodeBytes : List (BitVec 8) :=
  (patchedCallerBytes witnessTextSize) ++ List.replicate 4 0#8 ++ shaCodeBytes

theorem imageCodeBytes_length : imageCodeBytes.length = witnessTextSize := by
  simp only [imageCodeBytes, List.length_append, patchedCallerBytes_length,
    List.length_replicate, shaCodeBytes_length]
  rfl

def WitnessLoaded (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  ∀ j, j < witnessTextSize → mem (base + BitVec.ofNat 64 j) = imageCodeBytes[j]!

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem imageCodeBytes_lt_codeSize (i : Nat) (hi : i < codeSize) :
    imageCodeBytes[i]! = (patchedCallerBytes witnessTextSize)[i]! := by
  have hi_tot : i < imageCodeBytes.length := by
    rw [imageCodeBytes_length]; unfold witnessTextSize codeSize at *; omega
  have hi_c : i < (patchedCallerBytes witnessTextSize).length := by rw [patchedCallerBytes_length]; exact hi
  rw [list_getElem!_eq _ i hi_tot, list_getElem!_eq _ i hi_c]
  simp only [imageCodeBytes, List.append_assoc, List.getElem_append_left hi_c]

private theorem imageCodeBytes_sha (j : Nat) (hj : j < shaImageSize) :
    imageCodeBytes[(shaOffset witnessTextSize) + j]! = Crypto.RISCV64.image[j]!.toBitVec := by
  have hpre : ((patchedCallerBytes witnessTextSize) ++ List.replicate 4 0#8).length = (shaOffset witnessTextSize) := by
    simp only [List.length_append, patchedCallerBytes_length, List.length_replicate]; rfl
  have hi_tot : (shaOffset witnessTextSize) + j < (((patchedCallerBytes witnessTextSize) ++ List.replicate 4 0#8) ++ shaCodeBytes).length := by
    change (shaOffset witnessTextSize) + j < imageCodeBytes.length
    rw [imageCodeBytes_length]; unfold shaOffset shaImageSize witnessTextSize at *; omega
  have hge : ((patchedCallerBytes witnessTextSize) ++ List.replicate 4 0#8).length ≤ (shaOffset witnessTextSize) + j := by rw [hpre]; omega
  change (((patchedCallerBytes witnessTextSize) ++ List.replicate 4 0#8) ++ shaCodeBytes)[(shaOffset witnessTextSize) + j]! = _
  rw [list_getElem!_eq _ _ hi_tot, List.getElem_append_right hge]
  simp only [hpre, Nat.add_sub_cancel_left, shaCodeBytes, List.getElem_map, Array.getElem_toList]
  have hj' : j < Crypto.RISCV64.image.size := by rw [sha_image_size]; exact hj
  rw [getElem!_pos Crypto.RISCV64.image j hj']

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x81000000, 0x81000100, 0x82000000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + witnessTextSize then
    imageCodeBytes[p.toNat - 0x80000000]!
  else
    0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then BitVec.ofNat 64 nvArgs.bytes
      else if r = 11#5 then addr nvArgs.length
      else if r = 12#5 then BitVec.ofNat 64 nvArgs.digest
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees ramWindowPred nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  rw [ramWindowPred, decide_eq_true_eq] at hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  by_cases hk : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + witnessTextSize
  · have hlen : p.toNat - 0x80000000 < imageCodeBytes.length := by
      rw [imageCodeBytes_length]; omega
    have hhit := fillBytes_get?_hit (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      imageCodeBytes (p.toNat - 0x80000000) hlen
    rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
    rw [hhit]
    dsimp only [nvMem]
    simp only [hk, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq imageCodeBytes (p.toNat - 0x80000000) hlen).symm
  · have hmiss := fillBytes_get?_miss (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      imageCodeBytes p.toNat (by rw [imageCodeBytes_length]; omega)
    rw [hmiss, fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hp.1, by have := hp.2; omega⟩]
    simp [nvMem, hk]

private theorem nvMem_codeLoaded : WitnessLoaded nvBase nvMem := by
  intro k hk
  have hts : witnessTextSize = 1408 := rfl
  have hk1408 : k < 1408 := hk
  have haddr : (nvBase + BitVec.ofNat 64 k).toNat = 0x80000000 + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show nvBase.toNat = 0x80000000 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hcond : 0x80000000 ≤ 0x80000000 + k ∧ 0x80000000 + k < 0x80000000 + witnessTextSize := by omega
  dsimp only [nvMem]
  rw [haddr]
  simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem nvMemoryLoaded : CodeLoaded nvBase witnessTextSize nvMem := by
  refine ⟨by decide, ?_, ?_⟩
  · intro j hj
    rw [nvMem_codeLoaded j (by unfold witnessTextSize codeSize at *; omega)]
    exact imageCodeBytes_lt_codeSize j hj
  · intro j hj
    rw [nvMem_codeLoaded _ (by unfold witnessTextSize shaOffset shaImageSize at *; omega)]
    exact imageCodeBytes_sha j hj

private def nvEnv : Lantern.Proofs.RISCV64.Contract.Env :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    textBytes := witnessTextSize
    entryOffset := 0
    bound := 624
    calleeName := fun a => if a == nvBase + 64#64 then "crypto_sha256" else ""
    view := StateAgrees ramWindowPred nvSail nvCpu
    board := ScalarBoard nvSail
    placed := RAMWindow nvBase witnessTextSize
    imageRead := CodeLoaded nvBase witnessTextSize nvCpu.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := SailWalk witnessTextSize nvBase (nvBase + 64#64) }

private theorem nvEnv_fix : fixEnv nvEnv := by
  exact ⟨rfl, ⟨by decide, by decide⟩,
    by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem nvCount : nvArgs.byteCount nvMem = 0 := by decide +kernel

private theorem nvEntry : spec.entry nvMem nvArgs := by
  change entry nvMem nvArgs
  unfold entry
  rw [nvCount]
  unfold nvArgs Fits Apart
  decide

private theorem nvAdm : machine.admissible nvEnv nvMem nvArgs := by
  refine ⟨nvEnv_fix, ?_⟩
  have hplaced : RAMWindow nvBase witnessTextSize := by
    unfold RAMWindow nvBase witnessTextSize; decide
  refine
    { board := nvSail_board
      view := nvSail_view
      placed := hplaced
      imageRead := nvMemoryLoaded
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
          change i < [nvArgs.bytes, nvArgs.length, nvArgs.digest].length at hi
          simp only [List.length_cons, List.length_nil] at hi; omega
        rcases hi3 with rfl | rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, nvArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1408 := rfl
        have hbd : nvEnv.bound = 624 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [hb_nat, htb]; omega
        · change ¬readable nvMem nvArgs p
          unfold readable; rw [nvCount]
          unfold nvArgs Within; simp only; omega
        · unfold spec writable nvArgs Within; simp only; omega
      dataApart := fun p hp => by
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 1408 := rfl
        unfold spec writable nvArgs Within at hp
        simp only at hp
        unfold image Within; rw [hb_nat, htb]; omega
      stackPerm := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hbd : nvEnv.bound = 624 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩
      readPerm := fun p hp => by
        change readable nvMem nvArgs p at hp
        unfold readable at hp; rw [nvCount] at hp
        unfold nvArgs Within at hp; simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        change ramWindowPred p 1 = true
        rw [ramWindowPred, decide_eq_true_eq]; exact hw
      writePerm := fun p hp => by
        unfold spec writable nvArgs Within at hp
        simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩ }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨nvEnv, nvMem, nvArgs, nvEntry, nvAdm⟩

end Lantern.RISCV64.lantern_sha256_short
end
