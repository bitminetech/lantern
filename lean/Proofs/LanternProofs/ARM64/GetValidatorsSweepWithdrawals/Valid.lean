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

def validLog (e : Env) (_a : Args) : List Event := [
    ev e 34,
    ev e 35]


theorem runValid (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hi : idx < 2^64)
    (h : Ready e 34 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e (if a.validators ≤ idx then 171 else 36) t ∧
      Segment e s t (validLog e a) ∧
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
  let s34 := s
  have h34 : Ready e 34 s34 := h
  have b34 : s34.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s35,h35,p34,flags34,m34,r34⟩ := compareStep ha h34 (by decide) 5 10 rfl
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34]
  obtain ⟨s36,h36,p35,m35,r35⟩ := branch ha h35 (by decide) (j:=171) .CS 544
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.validators ≤ idx)
    (by rw [flags34];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [g5,addrVal hi,g10,addrVal he.validatorsLt])
  have b36 : s36.mem.read8 = s.mem.read8 := by rw [m35];exact b35
  exact ⟨_,
    h36,
    (p34.join p35),
    b36,
    (by rw [r35 0, r34 0, g0]),
    (by rw [r35 2, r34 2, g2]),
    (by rw [r35 4, r34 4, g4]),
    (by rw [r35 11, r34 11, g11]),
    (by rw [r35 9, r34 9, g9]),
    (by rw [r35 10, r34 10, g10]),
    (by rw [r35 12, r34 12, g12]),
    (by rw [r35 13, r34 13, g13]),
    (by rw [r35 5, r34 5, g5])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
