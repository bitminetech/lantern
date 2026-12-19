import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.ARM64.WeighJustificationAndFinalization.WeighPrevious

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

theorem finishTwiceTotal (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (small : 3*a.left.toNat < 2^64)
    (h : Ready e 6 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.totalPtr))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g8 : get s 8 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ t, Ready e (returnAt (viaTwiceTotal a).1) t ∧
      Segment e s t (eventsLog e a ((viaTwiceTotal a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_3,v1_4,v1_8⟩ := runTwiceTotal ha he orig h g0 g1 g3 g4 g8
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.total.toNat+a.total.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaTwiceTotal,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,by rw [reference,decision,ite_eq_left (by omega)];rfl⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaTwiceTotal,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishThreshold ha he o1 (by omega) small (by rw [reference,decision,ite_eq_right (by omega)]) h1 v1_0 v1_1 v1_3 v1_4 v1_8
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishTripleLeft (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (small : (a.left.toNat+a.left.toNat) < 2^64)
    (h : Ready e 4 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.totalPtr))
    (g2 : get s 2 = addr (a.left.toNat))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g8 : get s 8 = addr ((a.left.toNat+a.left.toNat))) :
    ∃ t, Ready e (returnAt (viaTripleLeft a).1) t ∧
      Segment e s t (eventsLog e a ((viaTripleLeft a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_3,v1_4,v1_8⟩ := runTripleLeft ha he small h g0 g1 g2 g3 g4 g8
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.left.toNat+a.left.toNat)+a.left.toNat
  · rw [ite_eq_left c1] at h1
    rw [viaTripleLeft,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,by rw [reference,decision,ite_eq_left (by omega)];rfl⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaTripleLeft,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishTwiceTotal ha he o1 (by omega) h1 v1_0 v1_1 v1_3 v1_4 v1_8
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishDoubleLeft (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 0 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.totalPtr))
    (g2 : get s 2 = addr (a.prevPtr))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (returnAt (viaDoubleLeft a).1) t ∧
      Segment e s t (eventsLog e a ((viaDoubleLeft a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_3,v1_4,v1_8⟩ := runDoubleLeft ha he orig h g0 g1 g2 g3 g4
  have o1 : s1.mem.read8 = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.left.toNat+a.left.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaDoubleLeft,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,by rw [reference,decision,ite_eq_left (by omega)];rfl⟩) h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaDoubleLeft,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishTripleLeft ha he o1 (by omega) h1 v1_0 v1_1 v1_2 v1_3 v1_4 v1_8
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e 0 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.totalPtr))
    (g2 : get s 2 = addr (a.prevPtr))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (returnAt last) t ∧
      Segment e s t (eventsLog e a (path)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  cases sched
  exact finishDoubleLeft ha he orig h g0 g1 g2 g3 g4

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
