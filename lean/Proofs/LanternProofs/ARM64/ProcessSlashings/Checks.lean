import LanternProofs.SlashingPenaltySchedule
import LanternProofs.ARM64.ProcessSlashings.Logs

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Proofs.ProcessSlashings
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
variable {acc : Nat} {xs : Array UInt64}

variable {path : Tape}

theorem checkDue (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 xs) (hi : idx < a.validators)
    (h : Ready e 68 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000)) :
    ∃ t, Ready e (if selected a idx then 74 else 90) t ∧
      Segment e s t (eventsLog e a (checks a idx)) ∧
      Progress m a t.mem.read8 xs ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) := by
  obtain ⟨s1,h1,p1,b1,v1_3,v1_1,v1_4,v1_0,v1_5,v1_6,v1_7,v1_11⟩ := runFlag ha he (read.read he hi (off:=88) (by decide) (by decide)) hi h g3 g1 g4 g0 g5 g6 g7 g11
  unfold checks
  by_cases c1 : slashed a idx = false
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    rw [show selected a idx = false by simp [selected,c1]]
    have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
    exact ⟨s1,h1,p1,read1,v1_3,v1_1,v1_4,v1_0,v1_5,v1_6,v1_7,v1_11⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  have read1 : Progress m a s1.mem.read8 xs := by rw [b1];exact read
  obtain ⟨s2,h2,p2,b2,v2_3,v2_1,v2_4,v2_0,v2_5,v2_6,v2_7,v2_11⟩ := runDue ha he ((read1.read he hi (off:=120) (by decide) (by decide)).trans (withdrawRead he idx hi)) hi h1 v1_3 v1_1 v1_4 v1_0 v1_5 v1_6 v1_7 v1_11
  by_cases c2 : withdraw a idx ≠ due a
  · rw [ite_eq_left c2] at h2
    rw [show selected a idx = false by simp [selected,c1,c2]]
    have read2 : Progress m a s2.mem.read8 xs := by rw [b2,b1];exact read
    exact ⟨s2,h2,p1.join (p2),read2,v2_3,v2_1,v2_4,v2_0,v2_5,v2_6,v2_7,v2_11⟩
  rw [ite_eq_right c2] at h2
  rw [show selected a idx = true by simp [selected,c1,show withdraw a idx = due a by omega]]
  have read2 : Progress m a s2.mem.read8 xs := by rw [b2,b1];exact read
  exact ⟨s2,h2,p1.join (p2),read2,v2_3,v2_1,v2_4,v2_0,v2_5,v2_6,v2_7,v2_11⟩

end Lantern.Proofs.ARM64.ProcessSlashings
