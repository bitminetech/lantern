import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Logs

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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

variable {acc : Nat}

variable {path : Tape}

theorem rotateAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (rot : Rotating m a s.mem.read8 idx) (fuel : idx+n = 7*slots a)
    (h : Ready e (if idx < 7*slots a then 80 else 87) s)
    (g0 : get s 0 = addr (pay a idx))
    (g1 : get s 1 = addr (pay a (7*slots a + idx)))
    (g2 : get s 2 = addr (7*slots a - idx))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e 89 t ∧
      Segment e s t (eventsLog e a (rotation n idx)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  induction n generalizing idx s with
  | zero =>
    rw [ite_eq_right (by omega)] at h
    obtain ⟨s1,h1,p1,b1,v1_0⟩ := runDone ha he h g3
    have eq : idx = 7*slots a := by omega
    rw [eq] at rot
    obtain ⟨fr,res⟩ := finish he en ok rot b1
    exact ⟨s1,h1,p1,fr,by rw [v1_0];exact res⟩
  | succ n ih =>
    have hi : idx < 7*slots a := by omega
    rw [ite_eq_left hi] at h
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_8⟩ := runRead ha he (rot.read hi) hi h g0 g1 g2 g3
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3⟩ := runWrite ha he hi h1 v1_0 v1_1 v1_2 v1_3 v1_8
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3⟩ := runClear ha he hi h2 v2_0 v2_1 v2_2 v2_3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3⟩ := runRotate ha he hi h3 v3_0 v3_1 v3_2 v3_3
    rw [b1] at b2
    have nx := rot.push he en hi b2 b3
    rw [← b4] at nx
    obtain ⟨s5,h5,p5,b5,res⟩ := ih nx (by omega) h4 v4_0 v4_1 v4_2 v4_3
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,res⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
