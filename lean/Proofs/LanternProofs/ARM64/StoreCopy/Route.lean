import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Relocate

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

theorem reject (ha : admitted e m a) (he : Entry m a) (no : ¬sufficient a)
    (orig : s.mem.read8 = m)
    (h : Ready e 103 s) :
    ∃ t, Ready e 104 t ∧
      Segment e s t (eventsLog e a ([.bad])) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0⟩ := runBad ha h
  refine ⟨s1,h1,p1,?_,?_⟩
  · rw [b1,orig];exact fun _ _ => rfl
  · rw [b1,orig,v1_0]
    refine ⟨fitsRoom_iff he,?_⟩
    rw [ite_eq_right no]
    exact ⟨rfl,rfl⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt}
    (sched : Schedule 64 a last path)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.store))
    (g1 : get s 1 = addr (a.room))
    (g2 : get s 2 = addr (a.out)) :
    ∃ t, Ready e (returnAt last) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  cases sched with
  | blocks stop =>
    have no : ¬sufficient a := by rw [tests he];omega
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_5,v1_4⟩ := runBlocks ha he orig h g0 g1 g2
    rw [ite_eq_left stop] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o1 h1
    exact ⟨s8,h8,p1.join (p8),b8,res⟩
  | count b stop =>
    have no : ¬sufficient a := by rw [tests he];omega
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_5,v1_4⟩ := runBlocks ha he orig h g0 g1 g2
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_5,v2_4⟩ := runCount ha he o1 h1 v1_0 v1_2 v1_5 v1_4
    rw [ite_eq_left stop] at h2
    have o2 : s2.mem.read8 = m := by rw [b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o2 h2
    exact ⟨s8,h8,p1.join (p2.join (p8)),b8,res⟩
  | mul b c stop =>
    have no : ¬sufficient a := by rw [tests he];omega
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_5,v1_4⟩ := runBlocks ha he orig h g0 g1 g2
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_5,v2_4⟩ := runCount ha he o1 h1 v1_0 v1_2 v1_5 v1_4
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_5,v3_4,v3_8⟩ := runMultiply ha he h2 v2_0 v2_2 v2_5 v2_4
    rw [ite_eq_left stop] at h3
    have o3 : s3.mem.read8 = m := by rw [b3,b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o3 h3
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p8))),b8,res⟩
  | add b c j stop =>
    have no : ¬sufficient a := by rw [tests he];unfold offsetOf at *;omega
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_5,v1_4⟩ := runBlocks ha he orig h g0 g1 g2
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_5,v2_4⟩ := runCount ha he o1 h1 v1_0 v1_2 v1_5 v1_4
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_5,v3_4,v3_8⟩ := runMultiply ha he h2 v2_0 v2_2 v2_5 v2_4
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_5,v4_6,v4_8⟩ := runOffset ha he j h3 v3_0 v3_2 v3_5 v3_4 v3_8
    rw [ite_eq_left stop] at h4
    have o4 : s4.mem.read8 = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o4 h4
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p8)))),b8,res⟩
  | offset b c j k stop =>
    have no : ¬sufficient a := by rw [tests he];unfold offsetOf at *;omega
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_5,v1_4⟩ := runBlocks ha he orig h g0 g1 g2
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_5,v2_4⟩ := runCount ha he o1 h1 v1_0 v1_2 v1_5 v1_4
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_5,v3_4,v3_8⟩ := runMultiply ha he h2 v2_0 v2_2 v2_5 v2_4
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_5,v4_6,v4_8⟩ := runOffset ha he j h3 v3_0 v3_2 v3_5 v3_4 v3_8
    rw [ite_eq_right (by omega)] at h4
    have o4 : s4.mem.read8 = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨s5,h5,p5,b5,v5_0,v5_2,v5_5,v5_6,v5_8,v5_3⟩ := runHeader ha he o4 k h4 v4_0 v4_2 v4_5 v4_6 v4_8
    rw [ite_eq_left stop] at h5
    have o5 : s5.mem.read8 = m := by rw [b5,b4,b3,b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o5 h5
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p8))))),b8,res⟩
  | space b c j k l stop =>
    have no : ¬sufficient a := by rw [tests he];unfold offsetOf at *;omega
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_5,v1_4⟩ := runBlocks ha he orig h g0 g1 g2
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_5,v2_4⟩ := runCount ha he o1 h1 v1_0 v1_2 v1_5 v1_4
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_5,v3_4,v3_8⟩ := runMultiply ha he h2 v2_0 v2_2 v2_5 v2_4
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_5,v4_6,v4_8⟩ := runOffset ha he j h3 v3_0 v3_2 v3_5 v3_4 v3_8
    rw [ite_eq_right (by omega)] at h4
    have o4 : s4.mem.read8 = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨s5,h5,p5,b5,v5_0,v5_2,v5_5,v5_6,v5_8,v5_3⟩ := runHeader ha he o4 k h4 v4_0 v4_2 v4_5 v4_6 v4_8
    rw [ite_eq_right (by omega)] at h5
    obtain ⟨s6,h6,p6,b6,v6_0,v6_2,v6_5,v6_6,v6_8⟩ := runCapacity ha he l h5 v5_0 v5_2 v5_5 v5_6 v5_8 v5_3
    rw [ite_eq_left stop] at h6
    have o6 : s6.mem.read8 = m := by rw [b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := reject ha he no o6 h6
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p8)))))),b8,res⟩
  | ok en =>
    obtain ⟨b,c,j,k,l,z⟩ := (tests he).mp en
    change offsetOf a < 2^64 at k
    change offsetOf a ≤ a.capacity at l
    obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_5,v1_4⟩ := runBlocks ha he orig h g0 g1 g2
    rw [ite_eq_right (by omega)] at h1
    have o1 : s1.mem.read8 = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_0,v2_2,v2_5,v2_4⟩ := runCount ha he o1 h1 v1_0 v1_2 v1_5 v1_4
    rw [ite_eq_right (by omega)] at h2
    obtain ⟨s3,h3,p3,b3,v3_0,v3_2,v3_5,v3_4,v3_8⟩ := runMultiply ha he h2 v2_0 v2_2 v2_5 v2_4
    rw [ite_eq_right (by omega)] at h3
    obtain ⟨s4,h4,p4,b4,v4_0,v4_2,v4_5,v4_6,v4_8⟩ := runOffset ha he j h3 v3_0 v3_2 v3_5 v3_4 v3_8
    rw [ite_eq_right (by omega)] at h4
    have o4 : s4.mem.read8 = m := by rw [b4,b3,b2,b1,orig]
    obtain ⟨s5,h5,p5,b5,v5_0,v5_2,v5_5,v5_6,v5_8,v5_3⟩ := runHeader ha he o4 k h4 v4_0 v4_2 v4_5 v4_6 v4_8
    rw [ite_eq_right (by omega)] at h5
    obtain ⟨s6,h6,p6,b6,v6_0,v6_2,v6_5,v6_6,v6_8⟩ := runCapacity ha he l h5 v5_0 v5_2 v5_5 v5_6 v5_8 v5_3
    rw [ite_eq_right (by omega)] at h6
    obtain ⟨s7,h7,p7,b7,v7_0,v7_2,v7_5,v7_6,v7_8,v7_7,v7_1,v7_3⟩ := runSetup ha he h6 v6_0 v6_2 v6_5 v6_6 v6_8
    have o7 : s7.mem.read8 = m := by rw [b7,b6,b5,b4,b3,b2,b1,orig]
    obtain ⟨s8,h8,p8,b8,res⟩ := relocate ha he en o7 h7 v7_0 v7_2 v7_5 v7_6 v7_8 v7_7 v7_1 v7_3
    exact ⟨s8,h8,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8))))))),b8,res⟩

end Lantern.Proofs.ARM64.StoreCopy
