import LanternProofs.JustificationChoice
import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.ARM64.WeighJustificationAndFinalization.LateRules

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

theorem finishSelect1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining2 a) (onMask : ¬ (bits a &&& 6) ≠ 6) (yes : ¬ (a.words 1).toNat+2 ≠ current a)
    (h : Ready e 74 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen1 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaSelect1 a).1) t ∧
      Segment e s t (eventsLog e a ((viaSelect1 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runSelect1 ha he h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMask2 ha he o1 agree h1 v1_0 (by rw [hit1 a onMask yes];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCompare1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining2 a) (onMask : ¬ (bits a &&& 6) ≠ 6) (small : (a.words 1).toNat+2 < 2^64)
    (h : Ready e 72 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen1 a))
    (g2 : get s 2 = addr (pick a))
    (g3 : get s 3 = addr ((a.words 1).toNat+2))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaCompare1 a).1) t ∧
      Segment e s t (eventsLog e a ((viaCompare1 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runCompare1 ha he small h g0 g1 g2 g3 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : (a.words 1).toNat+2 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare1,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask2 ha he o1 agree h1 v1_0 (by rw [mismatch1 a c1];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare1,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishSelect1 ha he o1 agree onMask c1 h1 v1_0 v1_1 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishAdd1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining1 a) (onMask : ¬ (bits a &&& 6) ≠ 6)
    (h : Ready e 69 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen1 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaAdd1 a).1) t ∧
      Segment e s t (eventsLog e a ((viaAdd1 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runAdd1 ha he orig h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 1).toNat+2
  · rw [ite_eq_left c1] at h1
    rw [viaAdd1,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail1 a onMask c1)⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd1,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCompare1 ha he o1 (agree.trans (valid1 a c1)) onMask (Nat.lt_of_not_le c1) h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMask1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining1 a)
    (h : Ready e 65 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen1 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMask1 a).1) t ∧
      Segment e s t (eventsLog e a ((viaMask1 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runMask1 ha he h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 6) ≠ 6
  · rw [ite_eq_left c1] at h1
    rw [viaMask1,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask2 ha he o1 (agree.trans (skip1 a c1).1) h1 v1_0 (by rw [(skip1 a c1).2];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask1,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishAdd1 ha he o1 agree c1 h1 v1_0 v1_1 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishSelect0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining1 a) (onMask : ¬ (bits a &&& 14) ≠ 14) (yes : ¬ (a.words 1).toNat+3 ≠ current a)
    (h : Ready e 63 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen0 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaSelect0 a).1) t ∧
      Segment e s t (eventsLog e a ((viaSelect0 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runSelect0 ha he h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMask1 ha he o1 agree h1 v1_0 (by rw [hit0 a onMask yes];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCompare0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining1 a) (onMask : ¬ (bits a &&& 14) ≠ 14) (small : (a.words 1).toNat+3 < 2^64)
    (h : Ready e 61 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen0 a))
    (g2 : get s 2 = addr (pick a))
    (g3 : get s 3 = addr ((a.words 1).toNat+3))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaCompare0 a).1) t ∧
      Segment e s t (eventsLog e a ((viaCompare0 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runCompare0 ha he small h g0 g1 g2 g3 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : (a.words 1).toNat+3 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare0,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask1 ha he o1 agree h1 v1_0 (by rw [mismatch0 a c1];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare0,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishSelect0 ha he o1 agree onMask c1 h1 v1_0 v1_1 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishAdd0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining0 a) (onMask : ¬ (bits a &&& 14) ≠ 14)
    (h : Ready e 58 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen0 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaAdd0 a).1) t ∧
      Segment e s t (eventsLog e a ((viaAdd0 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runAdd0 ha he orig h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 1).toNat+3
  · rw [ite_eq_left c1] at h1
    rw [viaAdd0,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail0 a onMask c1)⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd0,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCompare0 ha he o1 (agree.trans (valid0 a c1)) onMask (Nat.lt_of_not_le c1) h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMask0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining0 a)
    (h : Ready e 54 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen0 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMask0 a).1) t ∧
      Segment e s t (eventsLog e a ((viaMask0 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runMask0 ha he h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 14) ≠ 14
  · rw [ite_eq_left c1] at h1
    rw [viaMask0,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask1 ha he o1 (agree.trans (skip0 a c1).1) h1 v1_0 (by rw [(skip0 a c1).2];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask0,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishAdd0 ha he o1 agree c1 h1 v1_0 v1_1 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishBegin (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = complete a)
    (h : Ready e 53 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaBegin a).1) t ∧
      Segment e s t (eventsLog e a ((viaBegin a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runBegin ha he h g0 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMask0 ha he o1 agree h1 v1_0 v1_1 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
