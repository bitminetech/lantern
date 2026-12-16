import LanternProofs.RISCV64.NodeEntryServing.Decode

namespace Lantern.Proofs.RISCV64.NodeEntryServing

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

open Lantern.Reference.NodeEntryServing

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

theorem at0_0 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 0)).run m = .ok op7179 m := by
  have eq : halfAt (linkedByte hi lo) 0 = 0x7179#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7179 m b

theorem at0_2 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 2)).run m = .ok opf006 m := by
  have eq : halfAt (linkedByte hi lo) 2 = 0xf006#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopf006 m b

theorem at0_4 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 4)).run m = .ok ope02a m := by
  have eq : halfAt (linkedByte hi lo) 4 = 0xe02a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope02a m b

theorem at0_6 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 6)).run m = .ok ope42e m := by
  have eq : halfAt (linkedByte hi lo) 6 = 0xe42e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope42e m b

theorem at0_8 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 8)).run m = .ok ope832 m := by
  have eq : halfAt (linkedByte hi lo) 8 = 0xe832#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope832 m b

theorem at0_10 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 10)).run m = .ok opec36 m := by
  have eq : halfAt (linkedByte hi lo) 10 = 0xec36#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopec36 m b

theorem at0_12 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 12)).run m = .ok op04860613 m := by
  have eq : wordAt (linkedByte hi lo) 12 = 0x04860613#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop04860613 m b

theorem at0_24 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 24)).run m = .ok op66e2 m := by
  have eq : halfAt (linkedByte hi lo) 24 = 0x66e2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop66e2 m b

theorem at0_26 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 26)).run m = .ok op0006b283 m := by
  have eq : wordAt (linkedByte hi lo) 26 = 0x0006b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0006b283 m b

theorem at0_30 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 30)).run m = .ok op00029b63 m := by
  have eq : wordAt (linkedByte hi lo) 30 = 0x00029b63#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop00029b63 m b

theorem at0_34 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 34)).run m = .ok op6502 m := by
  have eq : halfAt (linkedByte hi lo) 34 = 0x6502#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6502 m b

theorem at0_36 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 36)).run m = .ok op65a2 m := by
  have eq : halfAt (linkedByte hi lo) 36 = 0x65a2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop65a2 m b

theorem at0_38 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 38)).run m = .ok op6642 m := by
  have eq : halfAt (linkedByte hi lo) 38 = 0x6642#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6642 m b

theorem at0_40 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 40)).run m = .ok op0d860613 m := by
  have eq : wordAt (linkedByte hi lo) 40 = 0x0d860613#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0d860613 m b

theorem at0_52 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 52)).run m = .ok op7082 m := by
  have eq : halfAt (linkedByte hi lo) 52 = 0x7082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7082 m b

theorem at0_54 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 54)).run m = .ok op6145 m := by
  have eq : halfAt (linkedByte hi lo) 54 = 0x6145#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6145 m b

theorem at0_56 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 56)).run m = .ok op8082 m := by
  have eq : halfAt (linkedByte hi lo) 56 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop8082 m b

end Lantern.Proofs.RISCV64.NodeEntryServing
