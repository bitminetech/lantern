import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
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

def validLog (e : Env) (a : Args) (k : Nat) : List Event := [
    ev e 38 (rd (pending a k) 8),
    ev e 39,
    ev e 40]


theorem runValid (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hq : k < a.queued)
    (h : Ready e 38 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k)) :
    ∃ t, Ready e (if a.validators ≤ target m a k then 166 else 41) t ∧
      Segment e s t (validLog e a k) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) ∧
      get t 7 = addr (target m a k) := by
  let s38 := s
  have h38 : Ready e 38 s38 := h
  have b38 : s38.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s39,h39,p38,x38,r38,m38⟩ := readAt ha h38 (by decide) 7 5 0 (by decide) rfl
    (inRead ha h38 (pendingSpan he hq (off:=0) (by decide) (by decide)).fit (pendingSpan he hq (off:=0) (by decide) (by decide)).rd)
    (by rw [g5];exact BitVec.add_zero _) (target m a k) (by rw [b38];exact (read.read he (pendingSpan he hq (off:=0) (by decide) (by decide)).toInput).trans rfl)
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38]
  obtain ⟨s40,h40,p39,flags39,m39,r39⟩ := compareStep ha h39 (by decide) 7 10 rfl
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39];exact b39
  obtain ⟨s41,h41,p40,m40,r40⟩ := branch ha h40 (by decide) (j:=166) .CS 504
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.validators ≤ target m a k)
    (by rw [flags39];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [x38,addrVal (show target m a k < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),r38 10 (by decide) (by decide),g10,addrVal he.validatorsLt])
  have b41 : s41.mem.read8 = s.mem.read8 := by rw [m40];exact b40
  exact ⟨_,
    h41,
    ((p38.join p39).join p40),
    b41,
    (by rw [r40 0, r39 0, r38 0 (by decide) (by decide), g0]),
    (by rw [r40 2, r39 2, r38 2 (by decide) (by decide), g2]),
    (by rw [r40 4, r39 4, r38 4 (by decide) (by decide), g4]),
    (by rw [r40 11, r39 11, r38 11 (by decide) (by decide), g11]),
    (by rw [r40 9, r39 9, r38 9 (by decide) (by decide), g9]),
    (by rw [r40 10, r39 10, r38 10 (by decide) (by decide), g10]),
    (by rw [r40 12, r39 12, r38 12 (by decide) (by decide), g12]),
    (by rw [r40 13, r39 13, r38 13 (by decide) (by decide), g13]),
    (by rw [r40 5, r39 5, r38 5 (by decide) (by decide), g5]),
    (by rw [r40 7, r39 7, x38])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
