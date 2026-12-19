import LanternProofs.ValidatorSweepMatching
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

def countLog (e : Env) (_a : Args) : List Event := [
    ev e 28,
    ev e 29]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 28 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g8 : get s 8 = addr (k)) :
    ∃ t, Ready e (if a.validators ≤ k then 165 else 30) t ∧
      Segment e s t (countLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s28 := s
  have h28 : Ready e 28 s28 := h
  have b28 : s28.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s29,h29,p28,flags28,m28,r28⟩ := compareStep ha h28 (by decide) 8 10 rfl
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28]
  obtain ⟨s30,h30,p29,m29,r29⟩ := branch ha h29 (by decide) (j:=165) .CS 544
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.validators ≤ k)
    (by rw [flags28];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [g8,addrVal hk,g10,addrVal he.validatorsLt])
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29];exact b29
  exact ⟨_,
    h30,
    (p28.join p29),
    b30,
    (by rw [r29 0, r28 0, g0]),
    (by rw [r29 2, r28 2, g2]),
    (by rw [r29 4, r28 4, g4]),
    (by rw [r29 11, r28 11, g11]),
    (by rw [r29 9, r28 9, g9]),
    (by rw [r29 10, r28 10, g10]),
    (by rw [r29 12, r28 12, g12]),
    (by rw [r29 13, r28 13, g13]),
    (by rw [r29 5, r28 5, g5])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
