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

def testLog (e : Env) (_a : Args) : List Event := [
    ev e 36,
    ev e 37]


theorem runTest (ha : admitted e m a) (he : Entry m a)
    (hi : idx < 2^64)
    (h : Ready e 36 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (atFlag a idx))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e (if a.validators ≤ idx then 58 else 38) t ∧
      Segment e s t (testLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (atFlag a idx) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (j) := by
  let s36 := s
  have h36 : Ready e 36 s36 := h
  have b36 : s36.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s37,h37,p36,flags36,m36,r36⟩ := compareStep ha h36 (by decide) 6 5 rfl
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36]
  obtain ⟨s38,h38,p37,m37,r37⟩ := branch ha h37 (by decide) (j:=58) .CS 84
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.validators ≤ idx)
    (by rw [flags36];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [g6,g5,addrVal hi,addrVal he.validatorsLt])
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37];exact b37
  exact ⟨_,
    h38,
    (p36.join p37),
    b38,
    (by rw [r37 0, r36 0, g0]),
    (by rw [r37 1, r36 1, g1]),
    (by rw [r37 2, r36 2, g2]),
    (by rw [r37 3, r36 3, g3]),
    (by rw [r37 4, r36 4, g4]),
    (by rw [r37 5, r36 5, g5]),
    (by rw [r37 6, r36 6, g6]),
    (by rw [r37 7, r36 7, g7])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
