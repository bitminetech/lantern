import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Logs

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.GetBuilderWithdrawals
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

theorem sweep (ha : admitted e m a) (he : Entry m a) (idx n : Nat)
    (bound : idx+n = count a)
    (h : Ready e 27 s) (orig : Bank m a (5 + idx*6) s.mem.read8)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (a.first + idx))
    (g2 : get s 2 = addr (n))
    (g3 : get s 3 = addr (dest a idx)) :
    ∃ t, Ready e 46 t ∧
      Segment e s t (loopLog e a idx n) ∧
      Result m a (get t 0).toNat t.mem.read8 ∧
      (∀ q, ¬Writable a q → t.mem.read8 q = m q) := by
  induction n generalizing idx s with
  | zero =>
    rw [loopLog]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3⟩ := runTest ha (by have := countLt a;omega) h orig g0 g1 g2 g3
    rw [ite_eq_left rfl] at h1
    rw [show 5 + idx*6 = total a by unfold total;omega] at b1
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runDone ha h1 b1
    refine ⟨s2,h2,p1.join p2,?_,b2.frame⟩
    rw [v2_0];exact b2.finish he
  | succ n ih =>
    have hi : idx < count a := by omega
    rw [loopLog]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3⟩ := runTest ha (by have := countLt a;omega) h orig g0 g1 g2 g3
    rw [ite_eq_right (Nat.succ_ne_zero _)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3⟩ := runPair ha he hi h1 b1 v1_0 v1_1 v1_2 v1_3
    obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3⟩ := runBytes ha he hi h2 b2 v2_0 v2_1 v2_2 v2_3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3⟩ := runNext ha h3 b3 v3_0 v3_1 v3_2 v3_3
    rw [show 5 + idx*6+6 = 5+(idx+1)*6 by omega] at b4
    obtain ⟨t,ht,pw,res,frame⟩ := ih (idx+1) (by omega) h4 b4 v4_0 v4_1 v4_2 v4_3
    exact ⟨t,ht,p1.join (p2.join (p3.join (p4.join pw))),res,frame⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
