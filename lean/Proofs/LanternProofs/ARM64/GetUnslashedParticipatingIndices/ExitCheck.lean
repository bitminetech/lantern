import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def exitcheckLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 41 (rd (source a idx+112) 8),
    ev e 42,
    ev e 43]


theorem runExitCheck (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8)
    (hi : idx < a.validators)
    (h : Ready e 41 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (atFlag a idx))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e (if exitAt m a idx ≤ a.epoch then 54 else 44) t ∧
      Segment e s t (exitcheckLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (atFlag a idx) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (j) := by
  let s41 := s
  have h41 : Ready e 41 s41 := h
  have b41 : s41.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s42,h42,p41,x41,r41,m41⟩ := readAt ha h41 (by decide) 8 0 112 (by decide) rfl
    (inRead ha h41 (itemAligned he hi (off:=112) (by decide) (by decide)).fit (itemAligned he hi (off:=112) (by decide) (by decide)).rd)
    (by rw [g0];exact (BitVec.ofNat_add (source a idx) 112).symm) (exitAt m a idx) (by rw [b41];exact (read.read he (itemAligned he hi (off:=112) (by decide) (by decide)).toInput).trans rfl)
  have b42 : s42.mem.read8 = s.mem.read8 := by rw [m41]
  obtain ⟨s43,h43,p42,flags42,m42,r42⟩ := compareStep ha h42 (by decide) 2 8 rfl
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42];exact b42
  obtain ⟨s44,h44,p43,m43,r43⟩ := branch ha h43 (by decide) (j:=54) .CS 44
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (exitAt m a idx ≤ a.epoch)
    (by rw [flags42];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [r41 2 (by decide) (by decide),g2,x41,addrVal he.epochLt,addrVal (show exitAt m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43];exact b43
  exact ⟨_,
    h44,
    ((p41.join p42).join p43),
    b44,
    (by rw [r43 0, r42 0, r41 0 (by decide) (by decide), g0]),
    (by rw [r43 1, r42 1, r41 1 (by decide) (by decide), g1]),
    (by rw [r43 2, r42 2, r41 2 (by decide) (by decide), g2]),
    (by rw [r43 3, r42 3, r41 3 (by decide) (by decide), g3]),
    (by rw [r43 4, r42 4, r41 4 (by decide) (by decide), g4]),
    (by rw [r43 5, r42 5, r41 5 (by decide) (by decide), g5]),
    (by rw [r43 6, r42 6, r41 6 (by decide) (by decide), g6]),
    (by rw [r43 7, r42 7, r41 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
