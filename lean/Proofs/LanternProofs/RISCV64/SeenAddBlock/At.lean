import LanternProofs.RISCV64.SeenAddBlock.Decode

namespace Lantern.Proofs.RISCV64.SeenAddBlock

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.SeenAddBlock

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

theorem at0_0 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 0)).run m = .ok op7159 m := by
  have eq : halfAt (linkedByte hi lo) 0 = 0x7159#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7159 m b

theorem at0_2 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 2)).run m = .ok opf086 m := by
  have eq : halfAt (linkedByte hi lo) 2 = 0xf086#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopf086 m b

theorem at0_4 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 4)).run m = .ok op6210 m := by
  have eq : halfAt (linkedByte hi lo) 4 = 0x6210#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6210 m b

theorem at0_6 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 6)).run m = .ok op6294 m := by
  have eq : halfAt (linkedByte hi lo) 6 = 0x6294#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6294 m b

theorem at0_8 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 8)).run m = .ok ope02a m := by
  have eq : halfAt (linkedByte hi lo) 8 = 0xe02a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope02a m b

theorem at0_10 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 10)).run m = .ok ope42e m := by
  have eq : halfAt (linkedByte hi lo) 10 = 0xe42e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope42e m b

theorem at0_12 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 12)).run m = .ok ope832 m := by
  have eq : halfAt (linkedByte hi lo) 12 = 0xe832#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope832 m b

theorem at0_14 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 14)).run m = .ok opec36 m := by
  have eq : halfAt (linkedByte hi lo) 14 = 0xec36#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopec36 m b

theorem at0_16 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 16)).run m = .ok op02853283 m := by
  have eq : wordAt (linkedByte hi lo) 16 = 0x02853283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop02853283 m b

theorem at0_20 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 20)).run m = .ok op03053303 m := by
  have eq : wordAt (linkedByte hi lo) 20 = 0x03053303#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop03053303 m b

theorem at0_24 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 24)).run m = .ok op9516 m := by
  have eq : halfAt (linkedByte hi lo) 24 = 0x9516#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop9516 m b

theorem at0_26 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 26)).run m = .ok op03000393 m := by
  have eq : wordAt (linkedByte hi lo) 26 = 0x03000393#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop03000393 m b

theorem at0_30 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 30)).run m = .ok op1010 m := by
  have eq : halfAt (linkedByte hi lo) 30 = 0x1010#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop1010 m b

theorem at0_32 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 32)).run m = .ok op02663023 m := by
  have eq : wordAt (linkedByte hi lo) 32 = 0x02663023#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop02663023 m b

theorem at0_36 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 36)).run m = .ok op02763423 m := by
  have eq : wordAt (linkedByte hi lo) 36 = 0x02763423#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop02763423 m b

theorem at0_40 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 40)).run m = .ok opfe08 m := by
  have eq : halfAt (linkedByte hi lo) 40 = 0xfe08#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopfe08 m b

theorem at0_42 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 42)).run m = .ok op0005b283 m := by
  have eq : wordAt (linkedByte hi lo) 42 = 0x0005b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0005b283 m b

theorem at0_46 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 46)).run m = .ok op0085b303 m := by
  have eq : wordAt (linkedByte hi lo) 46 = 0x0085b303#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0085b303 m b

theorem at0_50 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 50)).run m = .ok op00563023 m := by
  have eq : wordAt (linkedByte hi lo) 50 = 0x00563023#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop00563023 m b

theorem at0_54 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 54)).run m = .ok op00663423 m := by
  have eq : wordAt (linkedByte hi lo) 54 = 0x00663423#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop00663423 m b

theorem at0_58 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 58)).run m = .ok op0105b283 m := by
  have eq : wordAt (linkedByte hi lo) 58 = 0x0105b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0105b283 m b

theorem at0_62 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 62)).run m = .ok op0185b303 m := by
  have eq : wordAt (linkedByte hi lo) 62 = 0x0185b303#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0185b303 m b

theorem at0_66 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 66)).run m = .ok op00563823 m := by
  have eq : wordAt (linkedByte hi lo) 66 = 0x00563823#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop00563823 m b

theorem at0_70 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 70)).run m = .ok op00663c23 m := by
  have eq : wordAt (linkedByte hi lo) 70 = 0x00663c23#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop00663c23 m b

theorem at0_74 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 74)).run m = .ok op85b2 m := by
  have eq : halfAt (linkedByte hi lo) 74 = 0x85b2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop85b2 m b

theorem at0_76 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 76)).run m = .ok op03060613 m := by
  have eq : wordAt (linkedByte hi lo) 76 = 0x03060613#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop03060613 m b

theorem at0_88 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 88)).run m = .ok op62c6 m := by
  have eq : halfAt (linkedByte hi lo) 88 = 0x62c6#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop62c6 m b

theorem at0_90 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 90)).run m = .ok op6366 m := by
  have eq : halfAt (linkedByte hi lo) 90 = 0x6366#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6366 m b

theorem at0_92 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 92)).run m = .ok op53fd m := by
  have eq : halfAt (linkedByte hi lo) 92 = 0x53fd#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop53fd m b

theorem at0_94 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 94)).run m = .ok op4501 m := by
  have eq : halfAt (linkedByte hi lo) 94 = 0x4501#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop4501 m b

theorem at0_96 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 96)).run m = .ok op00728863 m := by
  have eq : wordAt (linkedByte hi lo) 96 = 0x00728863#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop00728863 m b

theorem at0_100 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 100)).run m = .ok op03000393 m := by
  have eq : wordAt (linkedByte hi lo) 100 = 0x03000393#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop03000393 m b

theorem at0_104 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 104)).run m = .ok op027282b3 m := by
  have eq : wordAt (linkedByte hi lo) 104 = 0x027282b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop027282b3 m b

theorem at0_108 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 108)).run m = .ok op00530533 m := by
  have eq : wordAt (linkedByte hi lo) 108 = 0x00530533#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop00530533 m b

theorem at0_112 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 112)).run m = .ok ope939 m := by
  have eq : halfAt (linkedByte hi lo) 112 = 0xe939#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope939 m b

theorem at0_114 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 114)).run m = .ok op6502 m := by
  have eq : halfAt (linkedByte hi lo) 114 = 0x6502#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6502 m b

theorem at0_116 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 116)).run m = .ok op65a2 m := by
  have eq : halfAt (linkedByte hi lo) 116 = 0x65a2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop65a2 m b

theorem at0_118 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 118)).run m = .ok op03053303 m := by
  have eq : wordAt (linkedByte hi lo) 118 = 0x03053303#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop03053303 m b

theorem at0_122 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 122)).run m = .ok op02853283 m := by
  have eq : wordAt (linkedByte hi lo) 122 = 0x02853283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop02853283 m b

theorem at0_126 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 126)).run m = .ok op92aa m := by
  have eq : halfAt (linkedByte hi lo) 126 = 0x92aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop92aa m b

theorem at0_128 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 128)).run m = .ok op06053383 m := by
  have eq : wordAt (linkedByte hi lo) 128 = 0x06053383#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop06053383 m b

theorem at0_132 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 132)).run m = .ok op02853e03 m := by
  have eq : wordAt (linkedByte hi lo) 132 = 0x02853e03#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop02853e03 m b

theorem at0_136 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 136)).run m = .ok op41c383b3 m := by
  have eq : wordAt (linkedByte hi lo) 136 = 0x41c383b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop41c383b3 m b

theorem at0_140 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 140)).run m = .ok op03000e13 m := by
  have eq : wordAt (linkedByte hi lo) 140 = 0x03000e13#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop03000e13 m b

theorem at0_144 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 144)).run m = .ok op03c3d3b3 m := by
  have eq : wordAt (linkedByte hi lo) 144 = 0x03c3d3b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop03c3d3b3 m b

theorem at0_148 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 148)).run m = .ok op04737163 m := by
  have eq : wordAt (linkedByte hi lo) 148 = 0x04737163#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop04737163 m b

theorem at0_152 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 152)).run m = .ok op03c303b3 m := by
  have eq : wordAt (linkedByte hi lo) 152 = 0x03c303b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop03c303b3 m b

theorem at0_156 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 156)).run m = .ok op929e m := by
  have eq : halfAt (linkedByte hi lo) 156 = 0x929e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop929e m b

theorem at0_158 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 158)).run m = .ok op0305 m := by
  have eq : halfAt (linkedByte hi lo) 158 = 0x0305#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0305 m b

theorem at0_160 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 160)).run m = .ok op02653823 m := by
  have eq : wordAt (linkedByte hi lo) 160 = 0x02653823#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop02653823 m b

theorem at0_164 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 164)).run m = .ok op0005b803 m := by
  have eq : wordAt (linkedByte hi lo) 164 = 0x0005b803#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0005b803 m b

theorem at0_168 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 168)).run m = .ok op0085b883 m := by
  have eq : wordAt (linkedByte hi lo) 168 = 0x0085b883#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0085b883 m b

theorem at0_172 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 172)).run m = .ok op0102b023 m := by
  have eq : wordAt (linkedByte hi lo) 172 = 0x0102b023#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0102b023 m b

theorem at0_176 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 176)).run m = .ok op0112b423 m := by
  have eq : wordAt (linkedByte hi lo) 176 = 0x0112b423#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0112b423 m b

theorem at0_180 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 180)).run m = .ok op0105b803 m := by
  have eq : wordAt (linkedByte hi lo) 180 = 0x0105b803#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0105b803 m b

theorem at0_184 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 184)).run m = .ok op0185b883 m := by
  have eq : wordAt (linkedByte hi lo) 184 = 0x0185b883#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0185b883 m b

theorem at0_188 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 188)).run m = .ok op0102b823 m := by
  have eq : wordAt (linkedByte hi lo) 188 = 0x0102b823#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0102b823 m b

theorem at0_192 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 192)).run m = .ok op0112bc23 m := by
  have eq : wordAt (linkedByte hi lo) 192 = 0x0112bc23#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0112bc23 m b

theorem at0_196 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 196)).run m = .ok op8516 m := by
  have eq : halfAt (linkedByte hi lo) 196 = 0x8516#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop8516 m b

theorem at0_198 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 198)).run m = .ok op6642 m := by
  have eq : halfAt (linkedByte hi lo) 198 = 0x6642#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6642 m b

theorem at0_200 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 200)).run m = .ok opf110 m := by
  have eq : halfAt (linkedByte hi lo) 200 = 0xf110#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopf110 m b

theorem at0_202 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 202)).run m = .ok op6662 m := by
  have eq : halfAt (linkedByte hi lo) 202 = 0x6662#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6662 m b

theorem at0_204 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 204)).run m = .ok opf510 m := by
  have eq : halfAt (linkedByte hi lo) 204 = 0xf510#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopf510 m b

theorem at0_206 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 206)).run m = .ok op4501 m := by
  have eq : halfAt (linkedByte hi lo) 206 = 0x4501#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop4501 m b

theorem at0_208 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 208)).run m = .ok op7086 m := by
  have eq : halfAt (linkedByte hi lo) 208 = 0x7086#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7086 m b

theorem at0_210 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 210)).run m = .ok op6165 m := by
  have eq : halfAt (linkedByte hi lo) 210 = 0x6165#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6165 m b

theorem at0_212 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 212)).run m = .ok op8082 m := by
  have eq : halfAt (linkedByte hi lo) 212 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop8082 m b

theorem at0_214 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 214)).run m = .ok op4505 m := by
  have eq : halfAt (linkedByte hi lo) 214 = 0x4505#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop4505 m b

theorem at0_216 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 216)).run m = .ok op7086 m := by
  have eq : halfAt (linkedByte hi lo) 216 = 0x7086#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7086 m b

theorem at0_218 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 218)).run m = .ok op6165 m := by
  have eq : halfAt (linkedByte hi lo) 218 = 0x6165#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6165 m b

theorem at0_220 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 220)).run m = .ok op8082 m := by
  have eq : halfAt (linkedByte hi lo) 220 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop8082 m b

end Lantern.Proofs.RISCV64.SeenAddBlock
