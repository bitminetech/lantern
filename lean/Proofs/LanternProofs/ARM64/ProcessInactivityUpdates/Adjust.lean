import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Logs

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

variable {path : Tape}

theorem adjust (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx) (hi : idx < a.validators) (el : eligible a idx = true)
    (h : Ready e (if hit a idx then 47 else 56) s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if bad a idx then 80 else 64) t ∧
      Segment e s t (eventsLog e a (changeScore a idx)) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) ∧
      (¬bad a idx → get t 8 = addr (scored a idx)) := by
  by_cases yes : hit a idx = true
  · rw [ite_eq_left yes] at h
    unfold changeScore
    rw [ite_eq_left yes]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7,v1_8⟩ := runHit ha he read hi h g0 g1 g2 g3 g4 g5 g6 g7
    have dec : scored a idx = (a.scores idx).toNat-1 := by rw [scored,ite_eq_left yes]
    have test : bad a idx ↔ biasPtr a = 0 := by
      rw [bad,ptrFail,dec]
      have := (a.scores idx).toNat_lt
      exact ⟨fun h => h.2.resolve_right (by omega),fun h => ⟨el,.inl h⟩⟩
    by_cases c1 : (a.scores idx).toNat = 0
    · rw [ite_eq_left c1] at h1
      rw [ite_eq_left c1]
      obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7,v2_8⟩ := runCheckHit ha he h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8
      have ht : Ready e (if bad a idx then 80 else 64) s2 := by simp only [test];exact h2
      exact ⟨s2,ht,p1.join (p2),by rw [b2,b1],v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7,by intro _;rw [dec,v2_8,c1]⟩
    rw [ite_eq_right c1] at h1
    rw [ite_eq_right c1]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7,v2_8⟩ := runDec ha he c1 h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7,v3_8⟩ := runCheckHit ha he h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7 v2_8
    have ht : Ready e (if bad a idx then 80 else 64) s3 := by simp only [test];exact h3
    exact ⟨s3,ht,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7,by intro _;rw [dec,v3_8]⟩
  rw [ite_eq_right yes] at h
  unfold changeScore
  rw [ite_eq_right yes]
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runMiss ha he h g0 g1 g2 g3 g4 g5 g6 g7
  have sum : scored a idx = (a.scores idx).toNat+a.bias.toNat := by rw [scored,ite_eq_right yes]
  by_cases c1 : biasPtr a = 0
  · rw [ite_eq_left c1] at h1
    have err : bad a idx := ⟨el,.inl (ptrFail.mp c1)⟩
    rw [ite_eq_left err,ite_eq_left c1]
    exact ⟨s1,h1,p1,by rw [b1],v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7,fun no => (no err).elim⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1,sum]
  have read1 : Progress m a s1.mem.read8 idx := by rw [b1];exact read
  obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7,v2_8⟩ := runAdd ha he read1 hi c1 h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  by_cases c2 : 2^64 ≤ (a.scores idx).toNat+a.bias.toNat
  · rw [ite_eq_left c2] at h2
    have err : bad a idx := ⟨el,.inr (by rw [sum];exact c2)⟩
    rw [ite_eq_left err,ite_eq_left c2]
    exact ⟨s2,h2,p1.join (p2),by rw [b2,b1],v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7,fun no => (no err).elim⟩
  rw [ite_eq_right c2] at h2
  have ok : ¬bad a idx := by rw [bad,sum,← ptrFail];exact fun h => h.2.elim c1 c2
  rw [ite_eq_right ok,ite_eq_right c2]
  obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7,v3_8⟩ := runAdvance ha he h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7 v2_8
  exact ⟨s3,h3,p1.join (p2.join (p3)),by rw [b3,b2,b1],v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7,fun _ => v3_8⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
