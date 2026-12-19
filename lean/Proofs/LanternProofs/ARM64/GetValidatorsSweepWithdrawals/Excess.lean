import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def excessLog (e : Env) (_a : Args) : List Event := [
    ev e 96,
    ev e 97]


theorem runExcess (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e 96 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx))
    (g6 : get s 6 = addr (ceilingAt m a idx)) :
    ∃ t, Ready e (if amount.toNat ≤ ceilingAt m a idx then 157 else 98) t ∧
      Segment e s t (excessLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (amount.toNat) ∧
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (ceilingAt m a idx) := by
  let s96 := s
  have h96 : Ready e 96 s96 := h
  have b96 : s96.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s97,h97,p96,flags96,m96,r96⟩ := compareStep ha h96 (by decide) 6 1 rfl
  have b97 : s97.mem.read8 = s.mem.read8 := by rw [m96]
  obtain ⟨s98,h98,p97,m97,r97⟩ := branch ha h97 (by decide) (j:=157) .CS 240
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (amount.toNat ≤ ceilingAt m a idx)
    (by rw [flags96];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [g6,addrVal (capLt _ _ _),g1,addrVal (UInt64.toNat_lt _)])
  have b98 : s98.mem.read8 = s.mem.read8 := by rw [m97];exact b97
  exact ⟨_,
    h98,
    (p96.join p97),
    b98,
    (by rw [r97 0, r96 0, g0]),
    (by rw [r97 2, r96 2, g2]),
    (by rw [r97 4, r96 4, g4]),
    (by rw [r97 11, r96 11, g11]),
    (by rw [r97 9, r96 9, g9]),
    (by rw [r97 10, r96 10, g10]),
    (by rw [r97 12, r96 12, g12]),
    (by rw [r97 13, r96 13, g13]),
    (by rw [r97 5, r96 5, g5]),
    (by rw [r97 7, r96 7, g7]),
    (by rw [r97 1, r96 1, g1]),
    (by rw [r97 3, r96 3, g3]),
    (by rw [r97 6, r96 6, g6])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
