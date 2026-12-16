import LanternProofs.RISCV64.DbFindRoot.Decode

namespace Lantern.Proofs.RISCV64.DbFindRoot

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

open Lantern.Reference.DbFindRoot

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

theorem at0_0 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 0)).run m = .ok op1101 m := by
  have eq : halfAt (linkedByte hi lo) 0 = 0x1101#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop1101 m b

theorem at0_2 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 2)).run m = .ok ope806 m := by
  have eq : halfAt (linkedByte hi lo) 2 = 0xe806#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope806 m b

theorem at0_4 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 4)).run m = .ok ope02a m := by
  have eq : halfAt (linkedByte hi lo) 4 = 0xe02a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope02a m b

theorem at0_6 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 6)).run m = .ok ope432 m := by
  have eq : halfAt (linkedByte hi lo) 6 = 0xe432#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope432 m b

theorem at0_16 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 16)).run m = .ok op62a2 m := by
  have eq : halfAt (linkedByte hi lo) 16 = 0x62a2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop62a2 m b

theorem at0_18 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 18)).run m = .ok op0002b503 m := by
  have eq : wordAt (linkedByte hi lo) 18 = 0x0002b503#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0002b503 m b

theorem at0_22 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 22)).run m = .ok op52fd m := by
  have eq : halfAt (linkedByte hi lo) 22 = 0x52fd#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop52fd m b

theorem at0_24 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 24)).run m = .ok op00550663 m := by
  have eq : wordAt (linkedByte hi lo) 24 = 0x00550663#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop00550663 m b

theorem at0_28 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 28)).run m = .ok op6282 m := by
  have eq : halfAt (linkedByte hi lo) 28 = 0x6282#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6282 m b

theorem at0_30 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 30)).run m = .ok op0082b283 m := by
  have eq : wordAt (linkedByte hi lo) 30 = 0x0082b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0082b283 m b

theorem at0_34 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 34)).run m = .ok op9516 m := by
  have eq : halfAt (linkedByte hi lo) 34 = 0x9516#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop9516 m b

theorem at0_36 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 36)).run m = .ok op62a2 m := by
  have eq : halfAt (linkedByte hi lo) 36 = 0x62a2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop62a2 m b

theorem at0_38 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 38)).run m = .ok op00a2b023 m := by
  have eq : wordAt (linkedByte hi lo) 38 = 0x00a2b023#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop00a2b023 m b

theorem at0_42 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 42)).run m = .ok op4501 m := by
  have eq : halfAt (linkedByte hi lo) 42 = 0x4501#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop4501 m b

theorem at0_44 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 44)).run m = .ok op60c2 m := by
  have eq : halfAt (linkedByte hi lo) 44 = 0x60c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop60c2 m b

theorem at0_46 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 46)).run m = .ok op6105 m := by
  have eq : halfAt (linkedByte hi lo) 46 = 0x6105#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6105 m b

theorem at0_48 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 48)).run m = .ok op8082 m := by
  have eq : halfAt (linkedByte hi lo) 48 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop8082 m b

end Lantern.Proofs.RISCV64.DbFindRoot
