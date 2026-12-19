import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.ARM64.WeighJustificationAndFinalization.PublishPrevious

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

theorem finishCommit4 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 4) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e 108 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaCommit4 a).1) t ∧
      Segment e s t (eventsLog e a ((viaCommit4 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  have small := srcOK nz
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_6,v1_7⟩ := runCommit4 ha he nz (pub.old (finalIndex a+4) (by omega) (by unfold order;split <;> omega)) h g0 g1 g2 g4 g6 g7
  have pub1 := Progress.advance he pub 15 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishWriteBits ha he pub1 agree h1 v1_0 v1_2 v1_4 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCommit3 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 3) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e 106 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaCommit3 a).1) t ∧
      Segment e s t (eventsLog e a ((viaCommit3 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  have small := srcOK nz
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_6,v1_7⟩ := runCommit3 ha he nz (pub.old (finalIndex a+3) (by omega) (by unfold order;split <;> omega)) h g0 g1 g2 g4 g6 g7
  have pub1 := Progress.advance he pub 14 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCommit4 ha he pub1 agree nz h1 v1_0 v1_1 v1_2 v1_4 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCommit2 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 2) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e 104 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaCommit2 a).1) t ∧
      Segment e s t (eventsLog e a ((viaCommit2 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  have small := srcOK nz
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_6,v1_7⟩ := runCommit2 ha he nz (pub.old (finalIndex a+2) (by omega) (by unfold order;split <;> omega)) h g0 g1 g2 g4 g6 g7
  have pub1 := Progress.advance he pub 13 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCommit3 ha he pub1 agree nz h1 v1_0 v1_1 v1_2 v1_4 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCommit1 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 1) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e 102 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaCommit1 a).1) t ∧
      Segment e s t (eventsLog e a ((viaCommit1 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  have small := srcOK nz
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_6,v1_7⟩ := runCommit1 ha he nz (pub.old (finalIndex a+1) (by omega) (by unfold order;split <;> omega)) h g0 g1 g2 g4 g6 g7
  have pub1 := Progress.advance he pub 12 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCommit2 ha he pub1 agree nz h1 v1_0 v1_1 v1_2 v1_4 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCommit0 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 0) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e 100 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaCommit0 a).1) t ∧
      Segment e s t (eventsLog e a ((viaCommit0 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  have small := srcOK nz
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_6,v1_7⟩ := runCommit0 ha he nz (pub.old (finalIndex a+0) (by omega) (by unfold order;split <;> omega)) h g0 g1 g2 g4 g6 g7
  have pub1 := Progress.advance he pub 11 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCommit1 ha he pub1 agree nz h1 v1_0 v1_1 v1_2 v1_4 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishFinal (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 0) (agree : ref a = .ok (updated a))
    (h : Ready e 98 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaFinal a).1) t ∧
      Segment e s t (eventsLog e a ((viaFinal a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_1,v1_2,v1_4,v1_6,v1_7⟩ := runFinal ha he h g0 g1 g2 g4 g5 g6 g7
  have pub1 : Progress m a s1.mem.read8 0 := by rw [b1];exact pub
  by_cases c1 : source a = 0
  · rw [ite_eq_left c1] at h1
    rw [viaFinal,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishWriteBits ha he (pub1.unchangedFinal c1) agree h1 v1_0 v1_2 v1_4 v1_6 v1_7
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaFinal,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCommit0 ha he pub1 agree c1 h1 v1_0 v1_1 v1_2 v1_4 v1_6 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
