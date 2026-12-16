import LanternProofs.RISCV64.ProposerReward.At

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


theorem linked8 (hi : BitVec 20) (lo : BitVec 12) :
    wordAt (linkedByte hi lo) 8 = auipcWord hi ∧
    isRVC (halfAt (linkedByte hi lo) 8) = false := by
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

theorem decode8 (hi : BitVec 20) (lo : BitVec 12)
    (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (wordAt (linkedByte hi lo) 8)).run m = .ok (iAuipc hi) m := by
  rw [(linked8 hi lo).1]
  exact dec_auipc _ m b

theorem linked12 (hi : BitVec 20) (lo : BitVec 12) :
    wordAt (linkedByte hi lo) 12 = jalrWord lo ∧
    isRVC (halfAt (linkedByte hi lo) 12) = false := by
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

theorem decode12 (hi : BitVec 20) (lo : BitVec 12)
    (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode (wordAt (linkedByte hi lo) 12)).run m = .ok (iJalr lo) m := by
  rw [(linked12 hi lo).1]
  exact dec_jalr _ m b

end Lantern.Proofs.RISCV64.ProposerReward
