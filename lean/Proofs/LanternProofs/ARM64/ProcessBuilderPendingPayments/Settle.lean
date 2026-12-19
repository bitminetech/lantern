import LanternProofs.BuilderPaymentsSchedule
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Release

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

theorem settleAll (ha : admitted e m a) (he : Entry m a) (en : sufficient a) (ok : total a < 2^64)
    (orig : s.mem.read8 = m)
    (h : Ready e 42 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g7 : get s 7 = addr (total a)) :
    ∃ t, Ready e 89 t ∧
      Segment e s t (eventsLog e a (settle a)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_3,v1_5,v1_6,v1_11,v1_7,v1_8⟩ := runFloor ha he ok h g0 g3 g5 g6 g11 g7
  unfold settle
  by_cases c1 : 1000000000 ≤ total a
  · rw [ite_eq_left c1] at h1
    rw [ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_3,v2_5,v2_6,v2_11,v2_8,v2_4⟩ := runScale ha he ok h1 v1_0 v1_3 v1_5 v1_6 v1_11 v1_7
    obtain ⟨s3,h3,p3,b3,v3_0,v3_3,v3_5,v3_6,v3_11,v3_4⟩ := runDivide ha he ok h2 v2_0 v2_3 v2_5 v2_6 v2_11 v2_8 v2_4
    have eq : scaled a (total a) / 10 = quorum a := by
      unfold quorum BuilderPaymentQuorum.quorum scaled unit slots
      rw [Nat.max_eq_right c1,Nat.mul_comm]
    rw [eq] at v3_4
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_6,v4_11⟩ := runWindow ha he h3 v3_0 v3_3 v3_5 v3_6 v3_11 v3_4
    have o4 : s4.mem.read8 = m := by rw [b4,b3,b2,b1,orig]
    have pre : Progress m a s4.mem.read8 0 := by rw [o4];exact Lantern.Proofs.ProcessBuilderPendingPayments.begin he
    have ht : Ready e (if 0 < slots a then 57 else 75) s4 := by rw [ite_eq_left (by have := slotBounds a;omega)];exact h4
    obtain ⟨s5,h5,p5,b5,res⟩ := releaseAll ha he en ok pre (Nat.zero_add _) ht v4_0 v4_1 v4_2 v4_3 v4_4 v4_5 v4_6 v4_11
    exact ⟨s5,h5,p1.join (p2.join (p3.join (p4.join (p5)))),b5,res⟩
  rw [ite_eq_right c1] at h1
  rw [ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,v2_0,v2_3,v2_5,v2_6,v2_11,v2_7⟩ := runRaise ha he h1 v1_0 v1_3 v1_5 v1_6 v1_11 v1_8
  obtain ⟨s3,h3,p3,b3,v3_0,v3_3,v3_5,v3_6,v3_11,v3_8,v3_4⟩ := runScale ha he (show 1000000000 < 2^64 by decide) h2 v2_0 v2_3 v2_5 v2_6 v2_11 v2_7
  obtain ⟨s4,h4,p4,b4,v4_0,v4_3,v4_5,v4_6,v4_11,v4_4⟩ := runDivide ha he (show 1000000000 < 2^64 by decide) h3 v3_0 v3_3 v3_5 v3_6 v3_11 v3_8 v3_4
  have eq : scaled a 1000000000 / 10 = quorum a := by
    unfold quorum BuilderPaymentQuorum.quorum scaled unit slots
    rw [Nat.max_eq_left (by omega),Nat.mul_comm]
  rw [eq] at v4_4
  obtain ⟨s5,h5,p5,b5,v5_0,v5_1,v5_2,v5_3,v5_4,v5_5,v5_6,v5_11⟩ := runWindow ha he h4 v4_0 v4_3 v4_5 v4_6 v4_11 v4_4
  have o5 : s5.mem.read8 = m := by rw [b5,b4,b3,b2,b1,orig]
  have pre : Progress m a s5.mem.read8 0 := by rw [o5];exact Lantern.Proofs.ProcessBuilderPendingPayments.begin he
  have ht : Ready e (if 0 < slots a then 57 else 75) s5 := by rw [ite_eq_left (by have := slotBounds a;omega)];exact h5
  obtain ⟨s6,h6,p6,b6,res⟩ := releaseAll ha he en ok pre (Nat.zero_add _) ht v5_0 v5_1 v5_2 v5_3 v5_4 v5_5 v5_6 v5_11
  exact ⟨s6,h6,p1.join (p2.join (p3.join (p4.join (p5.join (p6))))),b6,res⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
