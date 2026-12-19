import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.ARM64.WeighJustificationAndFinalization.EarlyRules

namespace Lantern.Proofs.ARM64.WeighJustificationAndFinalization

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.WeighJustificationAndFinalization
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



open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}


variable {path : Tape}

theorem finishMarkCurrent (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = complete a) (yes : enoughCurr a = true)
    (h : Ready e 51 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (current a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMarkCurrent a).1) t ∧
      Segment e s t (eventsLog e a ((viaMarkCurrent a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runMarkCurrent ha he h g0 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishBegin ha he o1 agree h1 v1_0 (by rw [pick,ite_eq_left yes];exact v1_2) v1_4 v1_5 (by rw [Lantern.Proofs.WeighJustificationAndFinalization.bits,ite_eq_left yes];exact v1_6) v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCurrentLimit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = if 2^64 ≤ firstSlot a (current a)+history a then .error overflow else complete a) (yes : enoughCurr a = true)
    (h : Ready e 48 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (current a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a))
    (g8 : get s 8 = addr (firstSlot a (current a))) :
    ∃ t, Ready e (returnAt (viaCurrentLimit a).1) t ∧
      Segment e s t (eventsLog e a ((viaCurrentLimit a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runCurrentLimit ha he h g0 g2 g4 g5 g6 g7 g8
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ firstSlot a (current a)+history a
  · rw [ite_eq_left c1] at h1
    rw [viaCurrentLimit,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCurrentLimit,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMarkCurrent ha he o1 agree yes h1 v1_0 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCurrentSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = check a (enoughCurr a) (current a) (complete a)) (yes : enoughCurr a = true)
    (h : Ready e 42 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (prevPick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaCurrentSlot a).1) t ∧
      Segment e s t (eventsLog e a ((viaCurrentSlot a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_5,v1_6,v1_7,v1_8⟩ := runCurrentSlot ha he orig h g0 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  rw [check,ite_eq_left yes] at agree
  by_cases c1 : a.slot.toNat ≤ firstSlot a (current a)
  · rw [ite_eq_left c1] at h1
    rw [viaCurrentSlot,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishSlotError ha he o1 (.inr ⟨rfl,(firstSlot a (current a)).toUInt64,agree⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCurrentSlot,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCurrentLimit ha he o1 agree yes h1 v1_0 v1_2 v1_4 v1_5 v1_6 v1_7 v1_8
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCurrentTest (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (ht : 2*a.total.toNat < 2^64) (small : 3*a.right.toNat < 2^64) (agree : ref a = check a (enoughCurr a) (current a) (complete a))
    (h : Ready e 40 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (prevPick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a))
    (g8 : get s 8 = addr ((a.right.toNat+a.right.toNat)+a.right.toNat)) :
    ∃ t, Ready e (returnAt (viaCurrentTest a).1) t ∧
      Segment e s t (eventsLog e a ((viaCurrentTest a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runCurrentTest ha he (by constructor <;> omega) h g0 g1 g2 g4 g5 g6 g7 g8
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : (a.right.toNat+a.right.toNat)+a.right.toNat < (a.total.toNat+a.total.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaCurrentTest,ite_eq_left c1]
    have no : ¬ enoughCurr a = true := by unfold enoughCurr;rw [decide_eq_true_eq];omega
    rw [check,ite_eq_right no] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishBegin ha he o1 agree h1 v1_0 (by rw [pick,ite_eq_right no];exact v1_2) v1_4 v1_5 (by rw [Lantern.Proofs.WeighJustificationAndFinalization.bits,ite_eq_right no];exact v1_6) v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCurrentTest,ite_eq_right c1]
  have yes : enoughCurr a = true := by unfold enoughCurr;apply decide_eq_true;omega
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCurrentSlot ha he o1 agree yes h1 v1_0 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishTripleRight (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = second a) (small : (a.right.toNat+a.right.toNat) < 2^64)
    (h : Ready e 38 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (prevPick a))
    (g3 : get s 3 = addr (a.right.toNat))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a))
    (g8 : get s 8 = addr ((a.right.toNat+a.right.toNat))) :
    ∃ t, Ready e (returnAt (viaTripleRight a).1) t ∧
      Segment e s t (eventsLog e a ((viaTripleRight a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7,v1_8⟩ := runTripleRight ha he small h g0 g1 g2 g3 g4 g5 g6 g7 g8
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.right.toNat+a.right.toNat)+a.right.toNat
  · rw [ite_eq_left c1] at h1
    rw [viaTripleRight,ite_eq_left c1]
    rw [second,ite_eq_left (by omega)] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaTripleRight,ite_eq_right c1]
  rw [second,ite_eq_right (by omega)] at agree
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCurrentTest ha he o1 ht (by omega) agree h1 v1_0 v1_1 v1_2 v1_4 v1_5 v1_6 v1_7 v1_8
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishDoubleRight (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = second a)
    (h : Ready e 34 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (prevPick a))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaDoubleRight a).1) t ∧
      Segment e s t (eventsLog e a ((viaDoubleRight a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7,v1_8⟩ := runDoubleRight ha he orig h g0 g1 g2 g3 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.right.toNat+a.right.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaDoubleRight,ite_eq_left c1]
    rw [second,ite_eq_left (by omega)] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaDoubleRight,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishTripleRight ha he o1 ht agree (Nat.lt_of_not_le c1) h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
