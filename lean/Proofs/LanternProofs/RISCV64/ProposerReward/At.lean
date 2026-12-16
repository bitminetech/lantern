import LanternProofs.RISCV64.ProposerReward.Decode

namespace Lantern.Proofs.RISCV64.ProposerReward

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

open Lantern.Reference.GetProposerReward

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
    (ext_decode_compressed (halfAt (linkedByte hi lo) 4)).run m = .ok ope036 m := by
  have eq : halfAt (linkedByte hi lo) 4 = 0xe036#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope036 m b

theorem at0_6 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 6)).run m = .ok op0034 m := by
  have eq : halfAt (linkedByte hi lo) 6 = 0x34#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0034 m b

theorem at0_16 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 16)).run m = .ok ope909 m := by
  have eq : halfAt (linkedByte hi lo) 16 = 0xe909#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope909 m b

theorem at0_18 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 18)).run m = .ok op62a2 m := by
  have eq : halfAt (linkedByte hi lo) 18 = 0x62a2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop62a2 m b

theorem at0_20 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 20)).run m = .ok op4321 m := by
  have eq : halfAt (linkedByte hi lo) 20 = 0x4321#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop4321 m b

theorem at0_22 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 22)).run m = .ok op0262d2b3 m := by
  have eq : wordAt (linkedByte hi lo) 22 = 0x262d2b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0262d2b3 m b

theorem at0_26 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 26)).run m = .ok op6302 m := by
  have eq : halfAt (linkedByte hi lo) 26 = 0x6302#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6302 m b

theorem at0_28 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode (wordAt (linkedByte hi lo) 28)).run m = .ok op00533023 m := by
  have eq : wordAt (linkedByte hi lo) 28 = 0x533023#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop00533023 m b

theorem at0_32 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 32)).run m = .ok op4501 m := by
  have eq : halfAt (linkedByte hi lo) 32 = 0x4501#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop4501 m b

theorem at0_34 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 34)).run m = .ok op60c2 m := by
  have eq : halfAt (linkedByte hi lo) 34 = 0x60c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop60c2 m b

theorem at0_36 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 36)).run m = .ok op6105 m := by
  have eq : halfAt (linkedByte hi lo) 36 = 0x6105#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6105 m b

theorem at0_38 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte hi lo) 38)).run m = .ok op8082 m := by
  have eq : halfAt (linkedByte hi lo) 38 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop8082 m b

end Lantern.Proofs.RISCV64.ProposerReward
