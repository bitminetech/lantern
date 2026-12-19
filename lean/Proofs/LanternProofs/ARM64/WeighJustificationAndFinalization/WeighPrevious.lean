import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.ARM64.WeighJustificationAndFinalization.WeighCurrent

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

theorem finishMarkPrevious (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = second a) (yes : enoughPrev a = true)
    (h : Ready e 32 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (previous a))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (shifted a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMarkPrevious a).1) t ∧
      Segment e s t (eventsLog e a ((viaMarkPrevious a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runMarkPrevious ha he h g0 g1 g2 g3 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishDoubleRight ha he o1 ht agree h1 v1_0 v1_1 (by rw [prevPick,ite_eq_left yes];exact v1_2) v1_3 v1_4 v1_5 (by rw [before,ite_eq_left yes];exact v1_6) v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishPreviousLimit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = if 2^64 ≤ firstSlot a (previous a)+history a then .error overflow else second a) (yes : enoughPrev a = true)
    (h : Ready e 29 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (previous a))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (shifted a))
    (g7 : get s 7 = addr (header a))
    (g8 : get s 8 = addr (firstSlot a (previous a))) :
    ∃ t, Ready e (returnAt (viaPreviousLimit a).1) t ∧
      Segment e s t (eventsLog e a ((viaPreviousLimit a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runPreviousLimit ha he h g0 g1 g2 g3 g4 g5 g6 g7 g8
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ firstSlot a (previous a)+history a
  · rw [ite_eq_left c1] at h1
    rw [viaPreviousLimit,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaPreviousLimit,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMarkPrevious ha he o1 ht agree yes h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishPreviousSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a)) (yes : enoughPrev a = true)
    (h : Ready e 24 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (previous a))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (shifted a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaPreviousSlot a).1) t ∧
      Segment e s t (eventsLog e a ((viaPreviousSlot a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7,v1_8⟩ := runPreviousSlot ha he orig h g0 g1 g2 g3 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  rw [check,ite_eq_left yes] at agree
  by_cases c1 : a.slot.toNat ≤ firstSlot a (previous a)
  · rw [ite_eq_left c1] at h1
    rw [viaPreviousSlot,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishSlotError ha he o1 (.inr ⟨rfl,(firstSlot a (previous a)).toUInt64,agree⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaPreviousSlot,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨s2,h2,p2,b2,res⟩ := finishPreviousLimit ha he o1 ht agree yes h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7 v1_8
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishBack (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a)) (yes : enoughPrev a = true) (nz : current a ≠ 0)
    (h : Ready e 23 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (current a))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (shifted a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaBack a).1) t ∧
      Segment e s t (eventsLog e a ((viaBack a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runBack ha he nz h g0 g1 g2 g3 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishPreviousSlot ha he o1 ht agree yes h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishGenesis (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a)) (yes : enoughPrev a = true)
    (h : Ready e 20 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (0))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (shifted a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaGenesis a).1) t ∧
      Segment e s t (eventsLog e a ((viaGenesis a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runGenesis ha he h g0 g1 g2 g3 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : current a = 0
  · rw [ite_eq_left c1] at h1
    rw [viaGenesis,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishPreviousSlot ha he o1 ht agree yes h1 v1_0 v1_1 (by rw [v1_2,previous,c1]) v1_3 v1_4 v1_5 v1_6 v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaGenesis,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishBack ha he o1 ht agree yes c1 h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishThreshold (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (ht : 2*a.total.toNat < 2^64) (small : 3*a.left.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a))
    (h : Ready e 9 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g8 : get s 8 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ t, Ready e (returnAt (viaThreshold a).1) t ∧
      Segment e s t (eventsLog e a ((viaThreshold a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runThreshold ha he (by constructor <;> omega) orig h g0 g1 g3 g4 g8
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : (a.left.toNat+a.left.toNat)+a.left.toNat < (a.total.toNat+a.total.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaThreshold,ite_eq_left c1]
    have no : ¬ enoughPrev a = true := by unfold enoughPrev;rw [decide_eq_true_eq];omega
    rw [check,ite_eq_right no] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishDoubleRight ha he o1 ht agree h1 v1_0 v1_1 (by rw [prevPick,ite_eq_right no];exact v1_2) v1_3 v1_4 v1_5 (by rw [before,ite_eq_right no];exact v1_6) v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaThreshold,ite_eq_right c1]
  have yes : enoughPrev a = true := by unfold enoughPrev;apply decide_eq_true;omega
  obtain ⟨s2,h2,p2,b2,res⟩ := finishGenesis ha he o1 ht agree yes h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
