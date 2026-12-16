import LanternProofs.RISCV64.ValidatorReward.Decode

namespace Lantern.Proofs.RISCV64.ValidatorReward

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

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

theorem at0_0 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 0)).run m = .ok op7139 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 0 = 0x7139#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7139 m b

theorem at2_0 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 0)).run m = .ok op7139 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 0 = 0x7139#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7139 m b

theorem at0_2 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 2)).run m = .ok opf806 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 2 = 0xf806#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopf806 m b

theorem at2_2 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 2)).run m = .ok opf806 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 2 = 0xf806#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopf806 m b

theorem at0_4 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 4)).run m = .ok ope02a m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 4 = 0xe02a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope02a m b

theorem at1_4 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 4)).run m = .ok ope02a m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 4 = 0xe02a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope02a m b

theorem at2_4 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 4)).run m = .ok ope02a m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 4 = 0xe02a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope02a m b

theorem at3_4 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 4)).run m = .ok ope02a m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 4 = 0xe02a#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope02a m b

theorem at0_6 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 6)).run m = .ok ope42e m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 6 = 0xe42e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope42e m b

theorem at1_6 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 6)).run m = .ok ope42e m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 6 = 0xe42e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope42e m b

theorem at2_6 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 6)).run m = .ok ope42e m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 6 = 0xe42e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope42e m b

theorem at3_6 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 6)).run m = .ok ope42e m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 6 = 0xe42e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope42e m b

theorem at0_8 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 8)).run m = .ok ope836 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 8 = 0xe836#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope836 m b

theorem at1_8 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 8)).run m = .ok ope836 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 8 = 0xe836#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope836 m b

theorem at2_8 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 8)).run m = .ok ope836 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 8 = 0xe836#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope836 m b

theorem at3_8 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 8)).run m = .ok ope836 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 8 = 0xe836#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope836 m b

theorem at0_10 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 10)).run m = .ok op85b2 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 10 = 0x85b2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop85b2 m b

theorem at1_10 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 10)).run m = .ok op85b2 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 10 = 0x85b2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop85b2 m b

theorem at2_10 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 10)).run m = .ok op85b2 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 10 = 0x85b2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop85b2 m b

theorem at3_10 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 10)).run m = .ok op85b2 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 10 = 0x85b2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop85b2 m b

theorem at0_12 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 12)).run m = .ok op0830 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 12 = 0x830#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0830 m b

theorem at1_12 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 12)).run m = .ok op0830 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 12 = 0x830#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0830 m b

theorem at2_12 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 12)).run m = .ok op0830 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 12 = 0x830#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0830 m b

theorem at3_12 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 12)).run m = .ok op0830 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 12 = 0x830#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0830 m b

theorem at0_22 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 22)).run m = .ok ope931 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 22 = 0xe931#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope931 m b

theorem at0_24 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 24)).run m = .ok op0828 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 24 = 0x828#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0828 m b

theorem at2_24 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 24)).run m = .ok op0828 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 24 = 0x828#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0828 m b

theorem at0_26 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 26)).run m = .ok op100c m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 26 = 0x100c#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop100c m b

theorem at2_26 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 26)).run m = .ok op100c m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 26 = 0x100c#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop100c m b

theorem at0_36 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 36)).run m = .ok op6502 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 36 = 0x6502#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6502 m b

theorem at1_24 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 24)).run m = .ok op6502 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 24 = 0x6502#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6502 m b

theorem at2_36 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 36)).run m = .ok op6502 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 36 = 0x6502#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6502 m b

theorem at3_24 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 24)).run m = .ok op6502 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 24 = 0x6502#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6502 m b

theorem at0_38 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 38)).run m = .ok op65a2 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 38 = 0x65a2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop65a2 m b

theorem at1_26 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 26)).run m = .ok op65a2 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 26 = 0x65a2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop65a2 m b

theorem at2_38 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 38)).run m = .ok op65a2 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 38 = 0x65a2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop65a2 m b

theorem at3_26 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 26)).run m = .ok op65a2 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 26 = 0x65a2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop65a2 m b

theorem at0_40 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 40)).run m = .ok op618c m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 40 = 0x618c#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop618c m b

theorem at1_28 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 28)).run m = .ok op618c m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 28 = 0x618c#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop618c m b

theorem at2_40 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 40)).run m = .ok op618c m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 40 = 0x618c#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop618c m b

theorem at3_28 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 28)).run m = .ok op618c m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 28 = 0x618c#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop618c m b

theorem at0_42 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 42)).run m = .ok op000808b7 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 42 = 0x808b7#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop000808b7 m b

theorem at0_56 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 56)).run m = .ok op000808b7 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 56 = 0x808b7#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop000808b7 m b

theorem at1_30 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 30)).run m = .ok op000808b7 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 30 = 0x808b7#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop000808b7 m b

theorem at1_44 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 44)).run m = .ok op000808b7 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 44 = 0x808b7#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop000808b7 m b

theorem at0_46 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 46)).run m = .ok op13088893 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 46 = 0x13088893#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop13088893 m b

theorem at1_34 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 34)).run m = .ok op13088893 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 34 = 0x13088893#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop13088893 m b

theorem at2_44 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .minimal hi lo rh rl) 44)).run m = .ok op13088893 m := by
  have eq : wordAt (linkedByte true .minimal hi lo rh rl) 44 = 0x13088893#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop13088893 m b

theorem at3_32 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .minimal hi lo rh rl) 32)).run m = .ok op13088893 m := by
  have eq : wordAt (linkedByte false .minimal hi lo rh rl) 32 = 0x13088893#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop13088893 m b

theorem at0_50 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 50)).run m = .ok op98aa m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 50 = 0x98aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop98aa m b

theorem at0_64 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 64)).run m = .ok op98aa m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 64 = 0x98aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop98aa m b

theorem at1_38 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 38)).run m = .ok op98aa m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 38 = 0x98aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop98aa m b

theorem at1_52 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 52)).run m = .ok op98aa m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 52 = 0x98aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop98aa m b

theorem at2_48 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 48)).run m = .ok op98aa m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 48 = 0x98aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop98aa m b

theorem at2_60 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 60)).run m = .ok op98aa m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 60 = 0x98aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop98aa m b

theorem at3_36 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 36)).run m = .ok op98aa m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 36 = 0x98aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop98aa m b

theorem at3_48 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 48)).run m = .ok op98aa m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 48 = 0x98aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop98aa m b

theorem at0_52 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 52)).run m = .ok op0008b303 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 52 = 0x8b303#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0008b303 m b

theorem at1_40 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 40)).run m = .ok op0008b303 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 40 = 0x8b303#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0008b303 m b

theorem at2_50 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .minimal hi lo rh rl) 50)).run m = .ok op0008b303 m := by
  have eq : wordAt (linkedByte true .minimal hi lo rh rl) 50 = 0x8b303#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0008b303 m b

theorem at3_38 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .minimal hi lo rh rl) 38)).run m = .ok op0008b303 m := by
  have eq : wordAt (linkedByte false .minimal hi lo rh rl) 38 = 0x8b303#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0008b303 m b

theorem at0_60 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 60)).run m = .ok op12888893 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 60 = 0x12888893#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop12888893 m b

theorem at1_48 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 48)).run m = .ok op12888893 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 48 = 0x12888893#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop12888893 m b

theorem at2_56 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .minimal hi lo rh rl) 56)).run m = .ok op12888893 m := by
  have eq : wordAt (linkedByte true .minimal hi lo rh rl) 56 = 0x12888893#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop12888893 m b

theorem at3_44 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .minimal hi lo rh rl) 44)).run m = .ok op12888893 m := by
  have eq : wordAt (linkedByte false .minimal hi lo rh rl) 44 = 0x12888893#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop12888893 m b

theorem at0_66 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 66)).run m = .ok op0008b283 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 66 = 0x8b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0008b283 m b

theorem at1_54 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 54)).run m = .ok op0008b283 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 54 = 0x8b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0008b283 m b

theorem at2_62 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .minimal hi lo rh rl) 62)).run m = .ok op0008b283 m := by
  have eq : wordAt (linkedByte true .minimal hi lo rh rl) 62 = 0x8b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0008b283 m b

theorem at3_50 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .minimal hi lo rh rl) 50)).run m = .ok op0008b283 m := by
  have eq : wordAt (linkedByte false .minimal hi lo rh rl) 50 = 0x8b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0008b283 m b

theorem at0_70 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 70)).run m = .ok op92aa m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 70 = 0x92aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop92aa m b

theorem at1_58 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 58)).run m = .ok op92aa m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 58 = 0x92aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop92aa m b

theorem at2_66 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 66)).run m = .ok op92aa m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 66 = 0x92aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop92aa m b

theorem at3_54 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 54)).run m = .ok op92aa m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 54 = 0x92aa#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop92aa m b

theorem at0_72 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 72)).run m = .ok op059e m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 72 = 0x59e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop059e m b

theorem at1_60 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 60)).run m = .ok op059e m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 60 = 0x59e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop059e m b

theorem at2_68 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 68)).run m = .ok op059e m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 68 = 0x59e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop059e m b

theorem at3_56 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 56)).run m = .ok op059e m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 56 = 0x59e#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop059e m b

theorem at0_74 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 74)).run m = .ok op92ae m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 74 = 0x92ae#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop92ae m b

theorem at1_62 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 62)).run m = .ok op92ae m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 62 = 0x92ae#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop92ae m b

theorem at2_70 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 70)).run m = .ok op92ae m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 70 = 0x92ae#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop92ae m b

theorem at3_58 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 58)).run m = .ok op92ae m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 58 = 0x92ae#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop92ae m b

theorem at0_76 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 76)).run m = .ok op0502b283 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 76 = 0x502b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0502b283 m b

theorem at1_64 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 64)).run m = .ok op0502b283 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 64 = 0x502b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0502b283 m b

theorem at2_72 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .minimal hi lo rh rl) 72)).run m = .ok op0502b283 m := by
  have eq : wordAt (linkedByte true .minimal hi lo rh rl) 72 = 0x502b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0502b283 m b

theorem at3_60 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .minimal hi lo rh rl) 60)).run m = .ok op0502b283 m := by
  have eq : wordAt (linkedByte false .minimal hi lo rh rl) 60 = 0x502b283#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0502b283 m b

theorem at0_80 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 80)).run m = .ok op04000313 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 80 = 0x4000313#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop04000313 m b

theorem at2_76 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .minimal hi lo rh rl) 76)).run m = .ok op04000313 m := by
  have eq : wordAt (linkedByte true .minimal hi lo rh rl) 76 = 0x4000313#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop04000313 m b

theorem at0_84 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 84)).run m = .ok op026282b3 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 84 = 0x26282b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop026282b3 m b

theorem at2_80 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .minimal hi lo rh rl) 80)).run m = .ok op026282b3 m := by
  have eq : wordAt (linkedByte true .minimal hi lo rh rl) 80 = 0x26282b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop026282b3 m b

theorem at0_88 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 88)).run m = .ok op7302 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 88 = 0x7302#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7302 m b

theorem at2_84 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 84)).run m = .ok op7302 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 84 = 0x7302#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7302 m b

theorem at0_90 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 90)).run m = .ok op0262d2b3 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 90 = 0x262d2b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0262d2b3 m b

theorem at1_76 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 76)).run m = .ok op0262d2b3 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 76 = 0x262d2b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0262d2b3 m b

theorem at2_86 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .minimal hi lo rh rl) 86)).run m = .ok op0262d2b3 m := by
  have eq : wordAt (linkedByte true .minimal hi lo rh rl) 86 = 0x262d2b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0262d2b3 m b

theorem at3_72 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .minimal hi lo rh rl) 72)).run m = .ok op0262d2b3 m := by
  have eq : wordAt (linkedByte false .minimal hi lo rh rl) 72 = 0x262d2b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0262d2b3 m b

theorem at0_94 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 94)).run m = .ok op0022d293 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 94 = 0x22d293#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0022d293 m b

theorem at2_90 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .minimal hi lo rh rl) 90)).run m = .ok op0022d293 m := by
  have eq : wordAt (linkedByte true .minimal hi lo rh rl) 90 = 0x22d293#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop0022d293 m b

theorem at0_98 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 98)).run m = .ok op6e42 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 98 = 0x6e42#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6e42 m b

theorem at1_86 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 86)).run m = .ok op6e42 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 86 = 0x6e42#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6e42 m b

theorem at2_94 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 94)).run m = .ok op6e42 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 94 = 0x6e42#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6e42 m b

theorem at3_82 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 82)).run m = .ok op6e42 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 82 = 0x6e42#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6e42 m b

theorem at0_100 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .mainnet hi lo rh rl) 100)).run m = .ok op005e3023 m := by
  have eq : wordAt (linkedByte true .mainnet hi lo rh rl) 100 = 0x5e3023#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop005e3023 m b

theorem at1_88 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 88)).run m = .ok op005e3023 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 88 = 0x5e3023#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop005e3023 m b

theorem at2_96 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte true .minimal hi lo rh rl) 96)).run m = .ok op005e3023 m := by
  have eq : wordAt (linkedByte true .minimal hi lo rh rl) 96 = 0x5e3023#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop005e3023 m b

theorem at3_84 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .minimal hi lo rh rl) 84)).run m = .ok op005e3023 m := by
  have eq : wordAt (linkedByte false .minimal hi lo rh rl) 84 = 0x5e3023#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop005e3023 m b

theorem at0_104 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 104)).run m = .ok op4501 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 104 = 0x4501#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop4501 m b

theorem at1_92 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 92)).run m = .ok op4501 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 92 = 0x4501#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop4501 m b

theorem at2_100 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 100)).run m = .ok op4501 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 100 = 0x4501#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop4501 m b

theorem at3_88 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 88)).run m = .ok op4501 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 88 = 0x4501#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop4501 m b

theorem at0_106 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 106)).run m = .ok op70c2 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 106 = 0x70c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop70c2 m b

theorem at2_102 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 102)).run m = .ok op70c2 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 102 = 0x70c2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop70c2 m b

theorem at0_108 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 108)).run m = .ok op6121 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 108 = 0x6121#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6121 m b

theorem at2_104 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 104)).run m = .ok op6121 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 104 = 0x6121#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6121 m b

theorem at0_110 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .mainnet hi lo rh rl) 110)).run m = .ok op8082 m := by
  have eq : halfAt (linkedByte true .mainnet hi lo rh rl) 110 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop8082 m b

theorem at1_98 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 98)).run m = .ok op8082 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 98 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop8082 m b

theorem at2_106 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 106)).run m = .ok op8082 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 106 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop8082 m b

theorem at3_94 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 94)).run m = .ok op8082 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 94 = 0x8082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop8082 m b

theorem at1_0 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 0)).run m = .ok op7179 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 0 = 0x7179#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7179 m b

theorem at3_0 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 0)).run m = .ok op7179 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 0 = 0x7179#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7179 m b

theorem at1_2 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 2)).run m = .ok opf006 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 2 = 0xf006#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopf006 m b

theorem at3_2 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 2)).run m = .ok opf006 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 2 = 0xf006#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopf006 m b

theorem at1_22 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 22)).run m = .ok ope521 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 22 = 0xe521#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope521 m b

theorem at1_68 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 68)).run m = .ok op3b9ad337 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 68 = 0x3b9ad337#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop3b9ad337 m b

theorem at3_64 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .minimal hi lo rh rl) 64)).run m = .ok op3b9ad337 m := by
  have eq : wordAt (linkedByte false .minimal hi lo rh rl) 64 = 0x3b9ad337#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop3b9ad337 m b

theorem at1_72 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 72)).run m = .ok opa0030313 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 72 = 0xa0030313#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopa0030313 m b

theorem at3_68 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .minimal hi lo rh rl) 68)).run m = .ok opa0030313 m := by
  have eq : wordAt (linkedByte false .minimal hi lo rh rl) 68 = 0xa0030313#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decopa0030313 m b

theorem at1_80 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 80)).run m = .ok op63e2 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 80 = 0x63e2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop63e2 m b

theorem at3_76 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 76)).run m = .ok op63e2 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 76 = 0x63e2#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop63e2 m b

theorem at1_82 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .mainnet hi lo rh rl) 82)).run m = .ok op027282b3 m := by
  have eq : wordAt (linkedByte false .mainnet hi lo rh rl) 82 = 0x27282b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop027282b3 m b

theorem at3_78 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode (wordAt (linkedByte false .minimal hi lo rh rl) 78)).run m = .ok op027282b3 m := by
  have eq : wordAt (linkedByte false .minimal hi lo rh rl) 78 = 0x27282b3#32 := by
    simp (config := {decide := true}) only [wordAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop027282b3 m b

theorem at1_94 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 94)).run m = .ok op7082 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 94 = 0x7082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7082 m b

theorem at3_90 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 90)).run m = .ok op7082 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 90 = 0x7082#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop7082 m b

theorem at1_96 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .mainnet hi lo rh rl) 96)).run m = .ok op6145 m := by
  have eq : halfAt (linkedByte false .mainnet hi lo rh rl) 96 = 0x6145#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6145 m b

theorem at3_92 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 92)).run m = .ok op6145 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 92 = 0x6145#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6145 m b

theorem at2_22 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 22)).run m = .ok ope921 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 22 = 0xe921#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope921 m b

theorem at2_42 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 42)).run m = .ok op6885 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 42 = 0x6885#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6885 m b

theorem at2_54 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte true .minimal hi lo rh rl) 54)).run m = .ok op6885 m := by
  have eq : halfAt (linkedByte true .minimal hi lo rh rl) 54 = 0x6885#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6885 m b

theorem at3_30 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 30)).run m = .ok op6885 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 30 = 0x6885#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6885 m b

theorem at3_42 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 42)).run m = .ok op6885 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 42 = 0x6885#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decop6885 m b

theorem at3_22 (m : SailMachine) (b : ScalarBoard m)
    (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    (ext_decode_compressed (halfAt (linkedByte false .minimal hi lo rh rl) 22)).run m = .ok ope131 m := by
  have eq : halfAt (linkedByte false .minimal hi lo rh rl) 22 = 0xe131#16 := by
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  rw [eq]
  exact decope131 m b

end Lantern.Proofs.RISCV64.ValidatorReward
