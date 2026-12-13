import LanternModels.RISCV64.lantern_sha256_atImage
import LanternProofs.RISCV64.lantern_sha256_short.Equal

/-! Linked instructions and signed AUIPC/JALR relocation for Gloas SHA-at. -/

namespace Lantern.Proofs.RISCV64.lantern_sha256_at.Linked

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64.lantern_sha256_at
open Lantern.Proofs.RISCV64.SailData

def codeSize : Nat := 56

def shaDelta (textSize : Nat) : Nat := textSize - 1344

/-- Use the imported AUIPC/JALR decoder theorem at the same displacement. -/
def shortSize (textSize : Nat) : Nat := shaDelta textSize + 6 + 1344

def callHi (t : Nat) : BitVec 20 :=
  BitVec.ofNat 20 ((shaDelta t - 38 + 2048) / 4096)

def callLo (t : Nat) : BitVec 12 := BitVec.ofNat 12 (shaDelta t - 38)

def upper (t : Nat) : BitVec 32 := callHi t ++ 0x097#12
def lower (t : Nat) : BitVec 32 := callLo t ++ 0x080e7#20

def displacement (upper lower : BitVec 32) : BitVec 64 :=
  (upper &&& 0xfffff000#32).signExtend 64 + (lower.extractLsb' 20 12).signExtend 64

def rawCodeList : List (BitVec 8) :=
  bytes0.data.toList.map UInt8.toBitVec

def patch16 (bs : List (BitVec 8)) (off : Nat) (hw : BitVec 16) : List (BitVec 8) :=
  (bs.set off (hw.extractLsb' 0 8)).set (off + 1) (hw.extractLsb' 8 8)

def patch32 (bs : List (BitVec 8)) (off : Nat) (w : BitVec 32) : List (BitVec 8) :=
  (((bs.set off (w.extractLsb' 0 8))
    |>.set (off + 1) (w.extractLsb' 8 8))
    |>.set (off + 2) (w.extractLsb' 16 8))
    |>.set (off + 3) (w.extractLsb' 24 8)

def relocatedList (t : Nat) : List (BitVec 8) :=
  let b := patch16 rawCodeList 16 0xe305#16
  let b := patch32 b 26 0x00e7eb63#32
  let b := patch32 b 38 (upper t)
  let b := patch32 b 42 (lower t)
  patch16 b 46 0xa011#16

def relocatedBytes (t : Nat) : Array (BitVec 8) := (relocatedList t).toArray

theorem rawCodeList_length : rawCodeList.length = codeSize := by decide

theorem relocatedList_length (t : Nat) : (relocatedList t).length = codeSize := by
  simp only [relocatedList, patch32, patch16, List.length_set, rawCodeList_length]

theorem bodySize : bytes0.size = codeSize := by decide

theorem relocationTable :
    relocations0 =
      [⟨16, ".local+0x30", "R_RISCV_RVC_BRANCH"⟩, ⟨26, ".local+0x30", "R_RISCV_BRANCH"⟩,
       ⟨38, "crypto_sha256", "R_RISCV_CALL_PLT"⟩, ⟨46, ".local+0x32", "R_RISCV_RVC_JUMP"⟩] :=
  rfl

theorem linkedCallDecodes (t : Nat) (state : Lantern.Models.RISCV64.SailMachine)
    (board : ScalarBoard state)
    (hi : Lantern.RISCV64.lantern_sha256_short.expectedWordAt (shortSize t) 44 = upper t)
    (lo : Lantern.RISCV64.lantern_sha256_short.expectedWordAt (shortSize t) 48 = lower t) :
    (ext_decode (upper t)).run state =
      .ok (Lantern.RISCV64.lantern_sha256_short.i2c (shortSize t)) state ∧
    (ext_decode (lower t)).run state =
      .ok (Lantern.RISCV64.lantern_sha256_short.i30 (shortSize t)) state := by
  rw [← hi, ← lo]
  exact Lantern.RISCV64.lantern_sha256_short.linkedCallDecodes (shortSize t) state board

end Lantern.Proofs.RISCV64.lantern_sha256_at.Linked
