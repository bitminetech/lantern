import LanternProofs.PayloadIndexSchedule
import LanternProofs.ARM64.GetIndexedPayloadAttestation.WalkBits

namespace Lantern.Proofs.ARM64.GetIndexedPayloadAttestation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.GetIndexedPayloadAttestation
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
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

theorem walkGroups (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (hit : available a)
    (fuel : j+n = groups a.preset)
    (read : Progress m a s.mem.read8 (pos a j 0))
    (h : Ready e (if j < groups a.preset then 26 else 40) s)
    (g0 : get s 0 = addr (seat a (pos a j 0)))
    (g1 : get s 1 = addr (maskAddr a j))
    (g2 : get s 2 = addr (cell a (selected a (pos a j 0)).length))
    (g3 : get s 3 = addr (a.out))
    (g6 : get s 6 = addr (groups a.preset - j)) :
    ∃ t, Ready e 40 t ∧
      Segment e s t (eventsLog e a (collect a n j)) ∧
      Progress m a t.mem.read8 (pos a (groups a.preset) 0) ∧
      get t 0 = addr (seat a (pos a (groups a.preset) 0)) ∧
      get t 1 = addr (maskAddr a (groups a.preset)) ∧
      get t 2 = addr (cell a (selected a (pos a (groups a.preset) 0)).length) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (groups a.preset-(groups a.preset)) := by
  induction n generalizing s j with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst j
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact ⟨s,h,fun _ _ w => w,read,g0,g1,g2,g3,g6⟩
  | succ n ih =>
    have hj : j < groups a.preset := by omega
    rw [ite_eq_left hj] at h
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_6,v1_4,v1_5⟩ := runLoad ha he read.frame hj h g0 g1 g2 g3 g6
    have read1 : Progress m a s1.mem.read8 (pos a j 0) := by rw [b1];exact read
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_6⟩ := walkBits ha he en hit hj (k:=0) (n:=bits a.preset) (by omega) read1 (by rw [ite_eq_left (sizes a).2.2.1];exact h1) v1_0 v1_1 v1_2 v1_3 v1_6 (by rw [mask,Nat.shiftRight_zero];exact v1_4) v1_5
    rw [posEnd] at b2 v2_0 v2_2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_6⟩ := runBump ha he hj h2 v2_0 v2_1 v2_2 v2_3 v2_6
    have read3 : Progress m a s3.mem.read8 (pos a (j+1) 0) := by rw [b3];exact b2
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_6⟩ := ih (by omega) read3 h3 v3_0 v3_1 v3_2 v3_3 v3_6
    rw [collect,appLog,appLog]
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),b4,v4_0,v4_1,v4_2,v4_3,v4_6⟩

end Lantern.Proofs.ARM64.GetIndexedPayloadAttestation
