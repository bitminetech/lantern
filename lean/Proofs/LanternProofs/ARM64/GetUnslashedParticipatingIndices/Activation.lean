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

def activationLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 38 (rd (source a idx+104) 8),
    ev e 39,
    ev e 40]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8)
    (hi : idx < a.validators)
    (h : Ready e 38 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (atFlag a idx))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e (if a.epoch < activation m a idx then 54 else 41) t ∧
      Segment e s t (activationLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (atFlag a idx) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (j) := by
  let s38 := s
  have h38 : Ready e 38 s38 := h
  have b38 : s38.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s39,h39,p38,x38,r38,m38⟩ := readAt ha h38 (by decide) 8 0 104 (by decide) rfl
    (inRead ha h38 (itemAligned he hi (off:=104) (by decide) (by decide)).fit (itemAligned he hi (off:=104) (by decide) (by decide)).rd)
    (by rw [g0];exact (BitVec.ofNat_add (source a idx) 104).symm) (activation m a idx) (by rw [b38];exact (read.read he (itemAligned he hi (off:=104) (by decide) (by decide)).toInput).trans rfl)
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38]
  obtain ⟨s40,h40,p39,flags39,m39,r39⟩ := compareStep ha h39 (by decide) 2 8 rfl
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39];exact b39
  obtain ⟨s41,h41,p40,m40,r40⟩ := branch ha h40 (by decide) (j:=54) .CC 56
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.epoch < activation m a idx)
    (by rw [flags39,subZero,r38 2 (by decide) (by decide),g2,x38,addrVal he.epochLt,addrVal (show activation m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b41 : s41.mem.read8 = s.mem.read8 := by rw [m40];exact b40
  exact ⟨_,
    h41,
    ((p38.join p39).join p40),
    b41,
    (by rw [r40 0, r39 0, r38 0 (by decide) (by decide), g0]),
    (by rw [r40 1, r39 1, r38 1 (by decide) (by decide), g1]),
    (by rw [r40 2, r39 2, r38 2 (by decide) (by decide), g2]),
    (by rw [r40 3, r39 3, r38 3 (by decide) (by decide), g3]),
    (by rw [r40 4, r39 4, r38 4 (by decide) (by decide), g4]),
    (by rw [r40 5, r39 5, r38 5 (by decide) (by decide), g5]),
    (by rw [r40 6, r39 6, r38 6 (by decide) (by decide), g6]),
    (by rw [r40 7, r39 7, r38 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
