import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Logs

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


variable {path : Tape}

theorem inspect (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8) (hi : idx < a.validators)
    (h : Ready e 38 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (atFlag a idx))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e (if picked m a idx then 50 else 54) t ∧
      Segment e s t (eventsLog e a (check m a idx)) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (atFlag a idx) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (j) := by
  unfold check
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runActivation ha he read hi h g0 g1 g2 g3 g4 g5 g6 g7
  by_cases c1 : a.epoch < activation m a idx
  · rw [ite_eq_left c1] at h1 ⊢
    have take : picked m a idx = false := by simp [picked,active,Nat.not_le.mpr c1]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨s1,h1,p1,by rw [b1],v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩
  rw [ite_eq_right c1] at h1 ⊢
  have read1 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s1.mem.read8 := by rw [b1];exact read
  obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7⟩ := runExitCheck ha he read1 hi h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  by_cases c2 : exitAt m a idx ≤ a.epoch
  · rw [ite_eq_left c2] at h2 ⊢
    have take : picked m a idx = false := by simp [picked,active,Nat.not_lt.mpr c2]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7⟩
  rw [ite_eq_right c2] at h2 ⊢
  have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read8 := by rw [b2,b1];exact read
  obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩ := runSlashed ha he read2 hi h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7
  by_cases c3 : slashed m a idx ≠ 0
  · rw [ite_eq_left c3] at h3 ⊢
    have take : picked m a idx = false := by simp [picked,eligible,c3]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩
  rw [ite_eq_right c3] at h3 ⊢
  have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read8 := by rw [b3,b2,b1];exact read
  obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩ := runFlag ha he read3 hi h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_7
  by_cases c4 : ¬ ((flags m a idx >>> a.bit) &&& 1) = 1
  · rw [ite_eq_left c4] at h4
    have take : picked m a idx = false := by simp only [picked,active,eligible,Nat.le_of_not_lt c1,Nat.lt_of_not_ge c2,Classical.byContradiction c3,c4,decide_true,decide_false,Bool.and_true,Bool.and_false]
    simp only [take,Bool.false_eq_true,↓reduceIte]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩
  rw [ite_eq_right c4] at h4
  have take : picked m a idx = true := by simp only [picked,active,eligible,Nat.le_of_not_lt c1,Nat.lt_of_not_ge c2,Classical.byContradiction c3,Classical.byContradiction c4,decide_true,decide_false,Bool.and_true,Bool.and_false]
  simp only [take,Bool.false_eq_true,↓reduceIte]
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by rw [b4,b3,b2,b1],v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
