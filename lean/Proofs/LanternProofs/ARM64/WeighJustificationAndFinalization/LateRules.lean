import LanternProofs.JustificationChoice
import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.ARM64.WeighJustificationAndFinalization.PublishFinal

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

theorem finishSelect3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining4 a) (onMask : ¬ (bits a &&& 3) ≠ 3) (yes : ¬ (a.words 6).toNat+1 ≠ current a)
    (h : Ready e 96 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen3 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaSelect3 a).1) t ∧
      Segment e s t (eventsLog e a ((viaSelect3 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runSelect3 ha he h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  have prog : Progress m a s1.mem.read8 0 := by rw [o1];exact beginWrite he
  obtain ⟨s2,h2,p2,b2,res⟩ := finishFinal ha he prog agree h1 v1_0 (by rw [sourceEq,hit3 a onMask yes];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCompare3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining4 a) (onMask : ¬ (bits a &&& 3) ≠ 3) (small : (a.words 6).toNat+1 < 2^64)
    (h : Ready e 94 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen3 a))
    (g2 : get s 2 = addr (pick a))
    (g3 : get s 3 = addr ((a.words 6).toNat+1))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaCompare3 a).1) t ∧
      Segment e s t (eventsLog e a ((viaCompare3 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runCompare3 ha he small h g0 g1 g2 g3 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : (a.words 6).toNat+1 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare3,ite_eq_left c1]
    have prog : Progress m a s1.mem.read8 0 := by rw [o1];exact beginWrite he
    obtain ⟨s2,h2,p2,b2,res⟩ := finishFinal ha he prog agree h1 v1_0 (by rw [sourceEq,mismatch3 a c1];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare3,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishSelect3 ha he o1 agree onMask c1 h1 v1_0 v1_1 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishAdd3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining3 a) (onMask : ¬ (bits a &&& 3) ≠ 3)
    (h : Ready e 91 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen3 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaAdd3 a).1) t ∧
      Segment e s t (eventsLog e a ((viaAdd3 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runAdd3 ha he orig h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 6).toNat+1
  · rw [ite_eq_left c1] at h1
    rw [viaAdd3,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail3 a onMask c1)⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd3,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCompare3 ha he o1 (agree.trans (valid3 a c1)) onMask (Nat.lt_of_not_le c1) h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMask3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining3 a)
    (h : Ready e 87 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen3 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMask3 a).1) t ∧
      Segment e s t (eventsLog e a ((viaMask3 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runMask3 ha he h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 3) ≠ 3
  · rw [ite_eq_left c1] at h1
    rw [viaMask3,ite_eq_left c1]
    have prog : Progress m a s1.mem.read8 0 := by rw [o1];exact beginWrite he
    obtain ⟨s2,h2,p2,b2,res⟩ := finishFinal ha he prog (agree.trans (skip3 a c1).1) h1 v1_0 (by rw [sourceEq,(skip3 a c1).2];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask3,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishAdd3 ha he o1 agree c1 h1 v1_0 v1_1 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishSelect2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining3 a) (onMask : ¬ (bits a &&& 7) ≠ 7) (yes : ¬ (a.words 6).toNat+2 ≠ current a)
    (h : Ready e 85 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen2 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaSelect2 a).1) t ∧
      Segment e s t (eventsLog e a ((viaSelect2 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runSelect2 ha he h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMask3 ha he o1 agree h1 v1_0 (by rw [hit2 a onMask yes];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCompare2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining3 a) (onMask : ¬ (bits a &&& 7) ≠ 7) (small : (a.words 6).toNat+2 < 2^64)
    (h : Ready e 83 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen2 a))
    (g2 : get s 2 = addr (pick a))
    (g3 : get s 3 = addr ((a.words 6).toNat+2))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaCompare2 a).1) t ∧
      Segment e s t (eventsLog e a ((viaCompare2 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runCompare2 ha he small h g0 g1 g2 g3 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : (a.words 6).toNat+2 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare2,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask3 ha he o1 agree h1 v1_0 (by rw [mismatch2 a c1];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare2,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishSelect2 ha he o1 agree onMask c1 h1 v1_0 v1_1 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishAdd2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining2 a) (onMask : ¬ (bits a &&& 7) ≠ 7)
    (h : Ready e 80 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen2 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaAdd2 a).1) t ∧
      Segment e s t (eventsLog e a ((viaAdd2 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5,v1_6,v1_7⟩ := runAdd2 ha he orig h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 6).toNat+2
  · rw [ite_eq_left c1] at h1
    rw [viaAdd2,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail2 a onMask c1)⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd2,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCompare2 ha he o1 (agree.trans (valid2 a c1)) onMask (Nat.lt_of_not_le c1) h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMask2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (agree : ref a = remaining2 a)
    (h : Ready e 76 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (chosen2 a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMask2 a).1) t ∧
      Segment e s t (eventsLog e a ((viaMask2 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_5,v1_6,v1_7⟩ := runMask2 ha he h g0 g1 g2 g4 g5 g6 g7
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 7) ≠ 7
  · rw [ite_eq_left c1] at h1
    rw [viaMask2,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask3 ha he o1 (agree.trans (skip2 a c1).1) h1 v1_0 (by rw [(skip2 a c1).2];exact v1_1) v1_2 v1_4 v1_5 v1_6 v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask2,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishAdd2 ha he o1 agree c1 h1 v1_0 v1_1 v1_2 v1_4 v1_5 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
