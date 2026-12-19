import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Writer

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.AddBuilderToRegistry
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

open GetIndexForNewBuilder (findRem)

theorem scan (ha : admitted e m a) (he : Entry m a) (idx n : Nat)
    (bound : idx+n = a.count) (found : index m a = findRem m a.scan idx n)
    (h : Ready e 8 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g7 : get s 7 = addr (field a))
    (g8 : get s 8 = addr (pos a idx))
    (g6 : get s 6 = addr (now m a))
    (g9 : get s 9 = addr (n)) :
    ∃ t, Ready e (returnAt m a) t ∧
      Segment e s t (scanLog e m a idx n) ∧
      result m a (get t 0).toNat t.mem.read8 ∧
      (∀ q, ¬Writable a q → t.mem.read8 q = m q) := by
  induction n generalizing idx s with
  | zero =>
    rw [findRem] at found
    have eq : idx = a.count := by omega
    subst eq
    rw [scanLog]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_7,v1_8,v1_6,v1_9⟩ := runTest ha (by have := incLt he;omega) h orig g0 g1 g2 g3 g4 g5 g7 g8 g6 g9
    rw [ite_eq_left rfl] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_7,v2_8⟩ := runRoom ha he h1 b1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_7 v1_8
    by_cases ok : enough m a
    · rw [ite_eq_right ((canAppend found).mp ok)] at h2
      rw [returnAt,ite_eq_left ok,ite_eq_left ok]
      have same : pos a a.count = target m a := by rw [target,found]
      rw [same] at v2_8
      obtain ⟨s3,h3,p3,b3,v3_1,v3_2,v3_3,v3_4,v3_5,v3_8⟩ := runExtend ha he found ok h2 b2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_7 v2_8
      obtain ⟨t,ht,pw,res,frame⟩ := writer ha he h3 b3 v3_1 v3_2 v3_3 v3_4 v3_5 v3_8
      exact ⟨t,ht,p1.join (p2.join (p3.join pw)),res,frame⟩
    · rw [ite_eq_left (show gap a < 96 from by exact Decidable.byContradiction (fun h => ok ((canAppend found).mpr h)))] at h2
      rw [returnAt,ite_eq_right ok,ite_eq_right ok]
      obtain ⟨s3,h3,p3,b3,v3_0⟩ := runFail ha h2 b2
      refine ⟨s3,h3,p1.join (p2.join p3),?_,fun q _ => congrFun b3 q⟩
      rw [v3_0,result,ite_eq_right ok]
      exact ⟨rfl,b3⟩
  | succ n ih =>
    have hi : idx < a.count := by omega
    rw [scanStep he] at found
    rw [scanLog]
    obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_7,v1_8,v1_6,v1_9⟩ := runTest ha (by have := incLt he;omega) h orig g0 g1 g2 g3 g4 g5 g7 g8 g6 g9
    rw [ite_eq_right (Nat.succ_ne_zero _)] at h1
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3,v2_4,v2_5,v2_7,v2_8,v2_6,v2_9⟩ := runDue ha he hi h1 b1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_7 v1_8 v1_6 v1_9
    by_cases late : now m a < due m a idx
    · rw [ite_eq_left late] at h2
      rw [ite_eq_left late]
      rw [ite_eq_right (by omega)] at found
      obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_7,v4_8,v4_6,v4_9⟩ := runNext ha h2 b2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_7 v2_8 v2_6 v2_9
      obtain ⟨t,ht,pw,res,frame⟩ := ih (idx+1) (by omega) found h4 b4 v4_0 v4_1 v4_2 v4_3 v4_4 v4_5 v4_7 v4_8 v4_6 v4_9
      exact ⟨t,ht,p1.join (p2.join (p4.join pw)),res,frame⟩
    · rw [ite_eq_right late] at h2
      rw [ite_eq_right late]
      obtain ⟨s3,h3,p3,b3,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5,v3_7,v3_8,v3_6,v3_9⟩ := runBalance ha he hi h2 b2 v2_0 v2_1 v2_2 v2_3 v2_4 v2_5 v2_7 v2_8 v2_6 v2_9
      by_cases empty : funds m a idx = 0
      · rw [ite_eq_left empty] at h3
        rw [ite_eq_left (And.intro (Nat.le_of_not_gt late) empty)] at found
        have bank := reuse he (show index m a < a.count by omega)
        rw [returnAt,ite_eq_left bank.ready,ite_eq_left empty]
        have bank3 : Bank m a 0 s3.mem.read8 := by rw [b3];exact bank
        rw [show pos a idx = target m a by rw [target,found]] at v3_8
        obtain ⟨t,ht,pw,res,frame⟩ := writer ha he h3 bank3 v3_1 v3_2 v3_3 v3_4 v3_5 v3_8
        exact ⟨t,ht,p1.join (p2.join (p3.join pw)),res,frame⟩
      · rw [ite_eq_right empty] at h3
        rw [ite_eq_right empty]
        rw [ite_eq_right (by omega)] at found
        obtain ⟨s4,h4,p4,b4,v4_0,v4_1,v4_2,v4_3,v4_4,v4_5,v4_7,v4_8,v4_6,v4_9⟩ := runNext ha h3 b3 v3_0 v3_1 v3_2 v3_3 v3_4 v3_5 v3_7 v3_8 v3_6 v3_9
        obtain ⟨t,ht,pw,res,frame⟩ := ih (idx+1) (by omega) found h4 b4 v4_0 v4_1 v4_2 v4_3 v4_4 v4_5 v4_7 v4_8 v4_6 v4_9
        exact ⟨t,ht,p1.join (p2.join (p3.join (p4.join pw))),res,frame⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
