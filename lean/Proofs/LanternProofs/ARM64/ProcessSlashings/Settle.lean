import LanternProofs.SlashingPenaltySchedule
import LanternProofs.ARM64.ProcessSlashings.Groups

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

theorem settleAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (orig : s.mem.read8 = m)
    (h : Ready e 27 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (total a)) :
    ∃ t, Ready e (returnAt (scaledEnd a)) t ∧
      Segment e s t (eventsLog e a (settle a)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_3,v1_10,v1_7,v1_8⟩ := runFloor ha he ok h g0 g3 g10 g7
  unfold settle
  by_cases c1 : 1000000000 ≤ total a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_3,v2_10,v2_7,v2_4,v2_1,v2_8⟩ := runSetup ha he h1 v1_0 v1_3 v1_10 (by rw [stake,Nat.max_eq_right c1];exact v1_7)
    have o2 : s2.mem.read8 = m := by rw [b2,b1,orig]
    have ht : Ready e (if 0 < window a.preset then 37 else 43) s2 := by rw [ite_eq_left (by have := bounds he;omega)];exact h2
    obtain ⟨s3,h3,p3,b3,res⟩ := groupAll ha he en ok (grouped a) (acc:=0) (by decide) (by rw [Nat.zero_add,show 4*(window a.preset / 4) = window a.preset by have := grouped a;omega];rfl) o2 ht v2_0 v2_3 v2_10 v2_7 v2_4 v2_1 v2_8
    exact ⟨s3,h3,p1.join (p2.join (p3)),b3,res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,v2_0,v2_3,v2_10,v2_7⟩ := runRaise ha he h1 v1_0 v1_3 v1_10 v1_8
  obtain ⟨s3,h3,p3,b3,v3_0,v3_3,v3_10,v3_7,v3_4,v3_1,v3_8⟩ := runSetup ha he h2 v2_0 v2_3 v2_10 (by rw [stake,Nat.max_eq_left (by omega)];exact v2_7)
  have o3 : s3.mem.read8 = m := by rw [b3,b2,b1,orig]
  have ht : Ready e (if 0 < window a.preset then 37 else 43) s3 := by rw [ite_eq_left (by have := bounds he;omega)];exact h3
  obtain ⟨s4,h4,p4,b4,res⟩ := groupAll ha he en ok (grouped a) (acc:=0) (by decide) (by rw [Nat.zero_add,show 4*(window a.preset / 4) = window a.preset by have := grouped a;omega];rfl) o3 ht v3_0 v3_3 v3_10 v3_7 v3_4 v3_1 v3_8
  exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,res⟩

end Lantern.Proofs.ARM64.ProcessSlashings
