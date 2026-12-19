import LanternProofs.ARM64.ProcessInactivityUpdates.Inspect
import LanternProofs.InactivitySchedule
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Adjust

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

theorem doRow (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 idx) (hi : idx < a.validators) (nz : current a ≠ 0)
    (h : Ready e 36 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (biasPtr a))
    (g2 : get s 2 = addr (recovery a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (current a))
    (g5 : get s 5 = addr (atFlag a idx))
    (g6 : get s 6 = addr (dest a idx))
    (g7 : get s 7 = addr (a.validators - idx)) :
    ∃ t, Ready e (if bad a idx then 80 else 70) t ∧
      Segment e s t (eventsLog e a (check a idx ++ visit a idx)) ∧
      Progress m a t.mem.read8 (if bad a idx then idx else idx+1) ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a idx) ∧
      get t 6 = addr (dest a idx) ∧
      get t 7 = addr (a.validators - idx) := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := inspect ha he read hi h g0 g1 g2 g3 g4 g5 g6 g7
  have read1 : Progress m a s1.mem.read8 idx := by rw [b1];exact read
  unfold visit
  by_cases el : eligible a idx = true
  · rw [ite_eq_left el] at h1 ⊢
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7,score⟩ := adjust ha he read1 hi el h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
    by_cases err : bad a idx
    · simp only [ite_eq_left err,List.append_nil,appLog] at h2 ⊢
      have read2 : Progress m a s2.mem.read8 idx := by rw [b2,b1];exact read
      exact ⟨s2,h2,p1.join (p2),read2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_6,v2_7⟩
    simp only [ite_eq_right err,appLog] at h2 ⊢
    have lim : scored a idx < 2^64 := Nat.lt_of_not_ge (fun large => err ⟨el,.inr large⟩)
    have eq : updated a idx = scored a idx - recovery a := by simp [updated,nz,el]
    have small : updated a idx < 2^64 := by omega
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_6,v3_7,v3_8⟩ := runRecover ha he lim h2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7 (score err)
    unfold writeScore
    by_cases ge : recovery a ≤ scored a idx
    · rw [ite_eq_left ge] at h3 ⊢
      obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7,v4_8⟩ := runSub ha he ge h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_7 v3_8
      have val : get s4 8 = addr (updated a idx) := by rw [v4_8,eq]
      obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3,v5_4,v5_5,v5_6,v5_7⟩ := runStore ha he hi small h4 v4_0 v4_1 v4_2 v4_3 v4_4 v4_5 v4_6 v4_7 val
      rw [b4,b3,b2] at b5
      exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),read1.push he hi b5,v5_0,v5_1,v5_2,v5_3,v5_4,v5_5,v5_6,v5_7⟩
    · rw [ite_eq_right ge] at h3 ⊢
      obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_7,v4_8⟩ := runClamp ha he h3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_6 v3_7
      have val : get s4 8 = addr (updated a idx) := by rw [v4_8,eq,Nat.sub_eq_zero_of_le (by omega)]
      obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3,v5_4,v5_5,v5_6,v5_7⟩ := runStore ha he hi small h4 v4_0 v4_1 v4_2 v4_3 v4_4 v4_5 v4_6 v4_7 val
      rw [b4,b3,b2] at b5
      exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),read1.push he hi b5,v5_0,v5_1,v5_2,v5_3,v5_4,v5_5,v5_6,v5_7⟩
  have ok : ¬bad a idx := fun h => el h.1
  simp only [ite_eq_right el,ite_eq_right ok,List.append_nil] at h1 ⊢
  exact ⟨s1,h1,p1,read1.skip (by simpa using el),v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
