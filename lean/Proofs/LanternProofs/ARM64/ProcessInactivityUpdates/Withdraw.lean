import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def withdrawLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 53 (rd (source a idx+120) 8),
    ev e 54,
    ev e 55]


theorem runWithdraw (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx)
    (hi : idx < a.validators)
    (h : Ready e 53 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if withdraw a idx ≤ current a then 70 else 56) t ∧
      Segment e s t (withdrawLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) := by
  let s53 := s
  have h53 : Ready e 53 s53 := h
  have b53 : s53.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s54,h54,p53,x53,r53,m53⟩ := readAt ha h53 (by decide) 8 0 120 (by decide) rfl
    (inRead ha h53 (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).rd)
    (by rw [g0];exact (BitVec.ofNat_add (source a idx) 120).symm) (withdraw a idx) (by rw [b53];exact (read.read (Nat.le_of_lt hi) (itemAligned he hi (off:=120) (by decide) (by decide)).toInput).trans (rowValues he hi).2.2.1)
  have b54 : s54.mem.read8 = s.mem.read8 := by rw [m53]
  obtain ⟨s55,h55,p54,flags54,m54,r54⟩ := compareStep ha h54 (by decide) 4 8 rfl
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54];exact b54
  obtain ⟨s56,h56,p55,m55,r55⟩ := branch ha h55 (by decide) (j:=70) .CS 60
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (withdraw a idx ≤ current a)
    (by rw [flags54];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [r53 4 (by decide) (by decide),g4,x53,addrVal (currentLt a),addrVal (show withdraw a idx < 2^64 by rw [← (rowValues he hi).2.2.1];exact GetIndexForNewBuilder.u64At_lt _ _)])
  have b56 : s56.mem.read8 = s.mem.read8 := by rw [m55];exact b55
  exact ⟨_,
    h56,
    ((p53.join p54).join p55),
    b56,
    (by rw [r55 0, r54 0, r53 0 (by decide) (by decide), g0]),
    (by rw [r55 1, r54 1, r53 1 (by decide) (by decide), g1]),
    (by rw [r55 2, r54 2, r53 2 (by decide) (by decide), g2]),
    (by rw [r55 3, r54 3, r53 3 (by decide) (by decide), g3]),
    (by rw [r55 4, r54 4, r53 4 (by decide) (by decide), g4]),
    (by rw [r55 5, r54 5, r53 5 (by decide) (by decide), g5]),
    (by rw [r55 6, r54 6, r53 6 (by decide) (by decide), g6]),
    (by rw [r55 7, r54 7, r53 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
