import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Loop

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


theorem checked (ha : admitted e m a) (he : Entry m a) (valid : ¬limit a < a.used)
    (h : Ready e 12 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.number))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (field a))
    (g2 : get s 2 = addr (count a)) :
    ∃ t, Ready e (returnAt a) t ∧
      Segment e s t (checkedLog e a) ∧
      Result m a (get t 0).toNat t.mem.read8 ∧
      (∀ q, ¬Writable a q → t.mem.read8 q = m q) := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_3,v1_5,v1_2⟩ := runCheck ha he h orig g0 g1 g3 g5 g2
  unfold checkedLog
  by_cases bad : room a < count a
  · rw [ite_eq_left bad] at h1
    rw [ite_eq_left bad]
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runOverflow ha h1 b1
    rw [returnAt,ite_eq_right valid,ite_eq_left bad]
    refine ⟨s2,h2,p1.join p2,?_,fun q _ => congrFun b2 q⟩
    rw [v2_0]
    unfold room at bad
    have ov : ¬a.first+count a < 2^64 := by omega
    refine ⟨by rw [mark,ite_eq_left (Nat.le_of_not_gt valid),ite_eq_right ov];rfl,?_,agreement he⟩
    rw [ite_eq_right (show ¬good a by unfold good;omega)]
    exact b2
  · rw [ite_eq_right bad] at h1
    rw [ite_eq_right bad]
    have ok : good a := by have := he.firstLt;unfold good;unfold room at bad;omega
    have bank : Bank m a 0 s1.mem.read8 := by rw [b1];exact initial ok m
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_2,v2_3⟩ := runStart ha he h1 bank v1_0 v1_1 v1_3 v1_5 v1_2
    rw [returnAt,ite_eq_right valid,ite_eq_right bad]
    obtain ⟨t,ht,pw,res,frame⟩ := sweep ha he 0 (count a) (Nat.zero_add _) h2 b2 v2_0 v2_1 v2_2 v2_3
    exact ⟨t,ht,p1.join (p2.join pw),res,frame⟩

theorem selected (ha : admitted e m a) (he : Entry m a) (valid : ¬limit a < a.used)
    (h : Ready e 4 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.number))
    (g2 : get s 2 = addr (limit a))
    (g3 : get s 3 = addr (a.out))
    (g4 : get s 4 = addr (a.used)) :
    ∃ t, Ready e (returnAt a) t ∧
      Segment e s t (selectedLog e a) ∧
      Result m a (get t 0).toNat t.mem.read8 ∧
      (∀ q, ¬Writable a q → t.mem.read8 q = m q) := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_5,v1_4⟩ := runQueue ha he valid h orig g0 g1 g2 g3 g4
  unfold selectedLog
  by_cases bad : space a < a.queued
  · rw [ite_eq_left bad] at h1
    rw [ite_eq_left bad]
    rw [show space a = count a from (Nat.min_eq_left (Nat.le_of_lt bad)).symm] at v1_2
    obtain ⟨t,ht,pw,res,frame⟩ := checked ha he valid h1 b1 v1_0 v1_1 v1_3 v1_5 v1_2
    exact ⟨t,ht,p1.join pw,res,frame⟩
  · rw [ite_eq_right bad] at h1
    rw [ite_eq_right bad]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_1,v2_3,v2_5,v2_2⟩ := runTrim ha h1 b1 v1_0 v1_1 v1_3 v1_5 v1_4
    have held : get s2 2 = addr (count a) := v2_2.trans (congrArg addr (Nat.min_eq_right (Nat.le_of_not_gt bad)).symm)
    obtain ⟨t,ht,pw,res,frame⟩ := checked ha he valid h2 b2 v2_0 v2_1 v2_3 v2_5 held
    exact ⟨t,ht,p1.join (p2.join pw),res,frame⟩

theorem route (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.number))
    (g2 : get s 2 = addr (a.prior))
    (g3 : get s 3 = addr (a.out)) :
    ∃ t, Ready e (returnAt a) t ∧
      Segment e s t (routeLog e a) ∧
      Result m a (get t 0).toNat t.mem.read8 ∧
      (∀ q, ¬Writable a q → t.mem.read8 q = m q) := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4⟩ := runGate ha he h orig g0 g1 g2 g3
  unfold routeLog
  by_cases invalid : limit a < a.used
  · rw [ite_eq_left invalid] at h1
    rw [ite_eq_left invalid]
    obtain ⟨s2,h2,p2,b2,v2_0⟩ := runInvalid ha h1 b1
    rw [returnAt,ite_eq_left invalid]
    refine ⟨s2,h2,p1.join p2,?_,fun q _ => congrFun b2 q⟩
    rw [v2_0]
    refine ⟨by rw [mark,ite_eq_right (Nat.not_le_of_gt invalid)];rfl,?_,agreement he⟩
    rw [ite_eq_right (show ¬good a by unfold good;omega)]
    exact b2
  · rw [ite_eq_right invalid] at h1
    rw [ite_eq_right invalid]
    obtain ⟨t,ht,pw,res,frame⟩ := selected ha he invalid h1 b1 v1_0 v1_1 v1_2 v1_3 v1_4
    exact ⟨t,ht,p1.join pw,res,frame⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
