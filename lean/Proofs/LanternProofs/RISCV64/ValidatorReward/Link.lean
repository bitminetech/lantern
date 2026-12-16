import LanternProofs.RISCV64.ValidatorReward.At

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


open _root_.Lantern.RISCV64.lantern_get_total_active_balance
  (auipcWord jalrWord iAuipc iJalr dec_auipc dec_jalr)
private theorem combineBytes (w : BitVec 32) :
    (((w.extractLsb' 24 8).append (w.extractLsb' 16 8)).append
      (w.extractLsb' 8 8)).append (w.extractLsb' 0 8) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [_root_.Lantern.Proofs.RISCV64.BaseReward.getLsbD_bvAppend, BitVec.getLsbD_extractLsb']
  have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hcases with hc | hc | hc | hc
  · simp [show i < 8 by omega]
  · simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]


theorem linked14 (k : Bool) (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    wordAt (linkedByte k p hi lo rh rl) 14 = auipcWord hi ∧
    isRVC (halfAt (linkedByte k p hi lo rh rl) 14) = false := by
  refine ⟨combineBytes _,?_⟩
  change (((( (auipcWord hi).extractLsb' 8 8).append ((auipcWord hi).extractLsb' 0 8)).extractLsb' 0 2) != 3#2) = false
  have h : (((auipcWord hi).extractLsb' 8 8).append ((auipcWord hi).extractLsb' 0 8)).extractLsb' 0 2 = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb',_root_.Lantern.Proofs.RISCV64.BaseReward.getLsbD_bvAppend]
    have q : k = 0 ∨ k = 1 := by omega
    rcases q with rfl|rfl <;>
      simp [auipcWord]
  rw [h]; decide

theorem decode14 (k : Bool) (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12)
    (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (wordAt (linkedByte k p hi lo rh rl) 14)).run m = .ok (iAuipc hi) m := by
  rw [(linked14 k p hi lo rh rl).1]
  exact dec_auipc _ m b

theorem linked18 (k : Bool) (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    wordAt (linkedByte k p hi lo rh rl) 18 = jalrWord lo ∧
    isRVC (halfAt (linkedByte k p hi lo rh rl) 18) = false := by
  refine ⟨combineBytes _,?_⟩
  change (((( (jalrWord lo).extractLsb' 8 8).append ((jalrWord lo).extractLsb' 0 8)).extractLsb' 0 2) != 3#2) = false
  have h : (((jalrWord lo).extractLsb' 8 8).append ((jalrWord lo).extractLsb' 0 8)).extractLsb' 0 2 = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb',_root_.Lantern.Proofs.RISCV64.BaseReward.getLsbD_bvAppend]
    have q : k = 0 ∨ k = 1 := by omega
    rcases q with rfl|rfl <;>
      simp [jalrWord]
  rw [h]; decide

theorem decode18 (k : Bool) (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12)
    (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (wordAt (linkedByte k p hi lo rh rl) 18)).run m = .ok (iJalr lo) m := by
  rw [(linked18 k p hi lo rh rl).1]
  exact dec_jalr _ m b

theorem linked28 (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    wordAt (linkedByte true p hi lo rh rl) 28 = auipcWord rh ∧
    isRVC (halfAt (linkedByte true p hi lo rh rl) 28) = false := by
  refine ⟨combineBytes _,?_⟩
  change (((( (auipcWord rh).extractLsb' 8 8).append ((auipcWord rh).extractLsb' 0 8)).extractLsb' 0 2) != 3#2) = false
  have h : (((auipcWord rh).extractLsb' 8 8).append ((auipcWord rh).extractLsb' 0 8)).extractLsb' 0 2 = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb',_root_.Lantern.Proofs.RISCV64.BaseReward.getLsbD_bvAppend]
    have q : k = 0 ∨ k = 1 := by omega
    rcases q with rfl|rfl <;>
      simp [auipcWord]
  rw [h]; decide

theorem decode28 (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12)
    (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (wordAt (linkedByte true p hi lo rh rl) 28)).run m = .ok (iAuipc rh) m := by
  rw [(linked28 p hi lo rh rl).1]
  exact dec_auipc _ m b

theorem linked32 (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12) :
    wordAt (linkedByte true p hi lo rh rl) 32 = jalrWord rl ∧
    isRVC (halfAt (linkedByte true p hi lo rh rl) 32) = false := by
  refine ⟨combineBytes _,?_⟩
  change (((( (jalrWord rl).extractLsb' 8 8).append ((jalrWord rl).extractLsb' 0 8)).extractLsb' 0 2) != 3#2) = false
  have h : (((jalrWord rl).extractLsb' 8 8).append ((jalrWord rl).extractLsb' 0 8)).extractLsb' 0 2 = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb',_root_.Lantern.Proofs.RISCV64.BaseReward.getLsbD_bvAppend]
    have q : k = 0 ∨ k = 1 := by omega
    rcases q with rfl|rfl <;>
      simp [jalrWord]
  rw [h]; decide

theorem decode32 (p : Preset) (hi : BitVec 20) (lo : BitVec 12) (rh : BitVec 20) (rl : BitVec 12)
    (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (wordAt (linkedByte true p hi lo rh rl) 32)).run m = .ok (iJalr rl) m := by
  rw [(linked32 p hi lo rh rl).1]
  exact dec_jalr _ m b

end Lantern.Proofs.RISCV64.ValidatorReward
