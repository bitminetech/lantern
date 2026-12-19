import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def countLog (e : Env) (_a : Args) : List Event := [
    ev e 25,
    ev e 26]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 25 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g8 : get s 8 = addr (k)) :
    ∃ t, Ready e (if a.builders ≤ k then 140 else 27) t ∧
      Segment e s t (countLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) := by
  let s25 := s
  have h25 : Ready e 25 s25 := h
  have b25 : s25.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s26,h26,p25,flags25,m25,r25⟩ := compareStep ha h25 (by decide) 8 10 rfl
  have b26 : s26.mem.read8 = s.mem.read8 := by rw [m25]
  obtain ⟨s27,h27,p26,m26,r26⟩ := branch ha h26 (by decide) (j:=140) .CS 456
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.builders ≤ k)
    (by rw [flags25];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [g8,addrVal hk,g10,addrVal he.buildersLt])
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26];exact b26
  exact ⟨_,
    h27,
    (p25.join p26),
    b27,
    (by rw [r26 0, r25 0, g0]),
    (by rw [r26 2, r25 2, g2]),
    (by rw [r26 4, r25 4, g4]),
    (by rw [r26 11, r25 11, g11]),
    (by rw [r26 9, r25 9, g9]),
    (by rw [r26 10, r25 10, g10]),
    (by rw [r26 12, r25 12, g12]),
    (by rw [r26 13, r25 13, g13]),
    (by rw [r26 5, r25 5, g5])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
