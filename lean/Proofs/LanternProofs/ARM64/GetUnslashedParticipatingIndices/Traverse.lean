import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Inspect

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

theorem traverseAll (ha : admitted e m a) (he : Entry m a) (room : extent a ≤ a.room)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8) (fuel : idx+n = a.validators) (le : j ≤ idx)
    (h : Ready e 36 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (atFlag a idx))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e 60 t ∧
      Segment e s t (eventsLog e a (scan m a n idx j)) ∧
      Filled a s.mem.read8 t.mem.read8 j (indices m a idx n) ∧
      get t 0 = addr (0) := by
  have bound := he.validatorsLt
  induction n generalizing idx j s with
  | zero =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runTest ha he (by omega) h g0 g1 g2 g3 g4 g5 g6 g7
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨s2,h2,p2,b2⟩ := runFinish ha he room (by omega) h1 v1_4 v1_7
    obtain ⟨s3,h3,p3,b3,v3_0⟩ := runDone ha h2
    rw [b1,← b3] at b2
    have empty : indices m a idx 0 = [] := by simp [indices]
    rw [empty,scan]
    exact ⟨s3,h3,p1.join (p2.join (p3)),Filled.endList b2,v3_0⟩
  | succ n ih =>
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runTest ha he (by omega) h g0 g1 g2 g3 g4 g5 g6 g7
    have hi : idx < a.validators := by omega
    have hj : j < a.validators := by omega
    rw [ite_eq_right (by omega)] at h1
    have read1 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s1.mem.read8 := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7⟩ := inspect ha he read1 hi h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
    have read2 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s2.mem.read8 := by rw [b2,b1];exact read
    rw [scan,indicesStep]
    by_cases yes : picked m a idx = true
    · rw [ite_eq_left yes] at h2
      simp only [yes,↓reduceIte,Bool.false_eq_true]
      obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩ := runEmit ha he hi room hj h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7
      obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7⟩ := runBump ha he h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_7
      obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3,v5_4,v5_5,v5_6,v5_7⟩ := runNext ha he h4 v4_0 v4_1 v4_2 v4_3 v4_4 v4_5 v4_6 v4_7
      have read5 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s5.mem.read8 := by rw [b5,b4];exact read2.step (destSpan he room hj) b3
      obtain ⟨s6,h6,p6,b6,v6_0⟩ := ih (idx:=idx+1) (j:=j+1) read5 (by omega) (by omega) h5 v5_0 v5_1 v5_2 v5_3 v5_4 v5_5 v5_6 v5_7
      rw [b5,b4] at b6
      rw [b2,b1] at b3
      rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
      exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),Filled.cons he room hj hi b3 b6,v6_0⟩
    · rw [ite_eq_right yes] at h2
      simp only [yes,↓reduceIte,Bool.false_eq_true]
      obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7⟩ := runNext ha he h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7
      have read3 : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s3.mem.read8 := by rw [b3,b2,b1];exact read
      obtain ⟨s6,h6,p6,b6,v6_0⟩ := ih (idx:=idx+1) (j:=j) read3 (by omega) (by omega) h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_7
      rw [b3,b2,b1] at b6
      rw [show eventsLog e a (.test :: _) = testLog e a ++ eventsLog e a _ from rfl,appLog]
      exact ⟨s6,h6,p1.join (p2.join (p3.join (p6))),b6,v6_0⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
