import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.ARM64.WeighJustificationAndFinalization.PublishCurrent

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

theorem finishNew (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 11) (agree : ref a = .ok (updated a))
    (h : Ready e 121 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaNew a).1) t ∧
      Segment e s t (eventsLog e a ((viaNew a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_7⟩ := runNew ha he h g0 g2 g4 g7
  have pub1 : Progress m a s1.mem.read8 11 := by rw [b1];exact pub
  by_cases c1 : pick a = 0
  · rw [ite_eq_left c1] at h1
    rw [viaNew,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishDone ha he (pub1.unchangedCurrent c1) agree h1 v1_4
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaNew,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishEpoch ha he pub1 agree c1 h1 v1_0 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMove4 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 10) (agree : ref a = .ok (updated a))
    (h : Ready e 119 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMove4 a).1) t ∧
      Segment e s t (eventsLog e a ((viaMove4 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_7⟩ := runMove4 ha he (pub.old 10 (by decide) (by decide)) h g0 g2 g4 g7
  have pub1 := Progress.advance he pub 5 (by decide) (by decide) b1 (by rfl)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishNew ha he pub1 agree h1 v1_0 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMove3 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 9) (agree : ref a = .ok (updated a))
    (h : Ready e 117 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMove3 a).1) t ∧
      Segment e s t (eventsLog e a ((viaMove3 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_7⟩ := runMove3 ha he (pub.old 9 (by decide) (by decide)) h g0 g2 g4 g7
  have pub1 := Progress.advance he pub 4 (by decide) (by decide) b1 (by rfl)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMove4 ha he pub1 agree h1 v1_0 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMove2 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 8) (agree : ref a = .ok (updated a))
    (h : Ready e 115 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMove2 a).1) t ∧
      Segment e s t (eventsLog e a ((viaMove2 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_7⟩ := runMove2 ha he (pub.old 8 (by decide) (by decide)) h g0 g2 g4 g7
  have pub1 := Progress.advance he pub 3 (by decide) (by decide) b1 (by rfl)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMove3 ha he pub1 agree h1 v1_0 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMove1 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 7) (agree : ref a = .ok (updated a))
    (h : Ready e 113 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMove1 a).1) t ∧
      Segment e s t (eventsLog e a ((viaMove1 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_7⟩ := runMove1 ha he (pub.old 7 (by decide) (by decide)) h g0 g2 g4 g7
  have pub1 := Progress.advance he pub 2 (by decide) (by decide) b1 (by rfl)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMove2 ha he pub1 agree h1 v1_0 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMove0 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 6) (agree : ref a = .ok (updated a))
    (h : Ready e 111 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaMove0 a).1) t ∧
      Segment e s t (eventsLog e a ((viaMove0 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_7⟩ := runMove0 ha he (pub.old 6 (by decide) (by decide)) h g0 g2 g4 g7
  have pub1 := Progress.advance he pub 1 (by decide) (by decide) b1 (by rfl)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMove1 ha he pub1 agree h1 v1_0 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishWriteBits (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 5) (agree : ref a = .ok (updated a))
    (h : Ready e 110 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaWriteBits a).1) t ∧
      Segment e s t (eventsLog e a ((viaWriteBits a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_7⟩ := runWriteBits ha he h g0 g2 g4 g6 g7
  have pub1 := Progress.advance he pub 0 (by decide) (by decide) b1 (by exact (nat64 (show bits a < 2^64 by have := bitsBound a;omega)).symm)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMove0 ha he pub1 agree h1 v1_0 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
