import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.ARM64.WeighJustificationAndFinalization.Terminal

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

theorem finishRoot3 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 15) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e 135 s)
    (g2 : get s 2 = addr (rowBase a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaRoot3 a).1) t ∧
      Segment e s t (eventsLog e a ((viaRoot3 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_2,v1_4,v1_7⟩ := runRoot3 ha he (pub.roots _ (indexLt a) 3 (by decide)) h g2 g4 g7
  have pub1 := Progress.advance he pub 10 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishDone ha he pub1 agree h1 v1_4
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishRoot2 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 14) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e 133 s)
    (g2 : get s 2 = addr (rowBase a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaRoot2 a).1) t ∧
      Segment e s t (eventsLog e a ((viaRoot2 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_2,v1_4,v1_7⟩ := runRoot2 ha he (pub.roots _ (indexLt a) 2 (by decide)) h g2 g4 g7
  have pub1 := Progress.advance he pub 9 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishRoot3 ha he pub1 agree nz h1 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishRoot1 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 13) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e 131 s)
    (g2 : get s 2 = addr (rowBase a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaRoot1 a).1) t ∧
      Segment e s t (eventsLog e a ((viaRoot1 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_2,v1_4,v1_7⟩ := runRoot1 ha he (pub.roots _ (indexLt a) 1 (by decide)) h g2 g4 g7
  have pub1 := Progress.advance he pub 8 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishRoot2 ha he pub1 agree nz h1 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishRoot0 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 12) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e 129 s)
    (g2 : get s 2 = addr (rowBase a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaRoot0 a).1) t ∧
      Segment e s t (eventsLog e a ((viaRoot0 a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_2,v1_4,v1_7⟩ := runRoot0 ha he (pub.roots _ (indexLt a) 0 (by decide)) h g2 g4 g7
  have pub1 := Progress.advance he pub 7 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishRoot1 ha he pub1 agree nz h1 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishLocate (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 12) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e 125 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (chosen a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaLocate a).1) t ∧
      Segment e s t (eventsLog e a ((viaLocate a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_2,v1_4,v1_7⟩ := runLocate ha he h g0 g2 g4 g7
  have pub1 : Progress m a s1.mem.read8 12 := by rw [b1];exact pub
  obtain ⟨s2,h2,p2,b2,res⟩ := finishRoot0 ha he pub1 agree nz h1 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishEpoch (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 11) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e 123 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (returnAt (viaEpoch a).1) t ∧
      Segment e s t (eventsLog e a ((viaEpoch a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0,v1_2,v1_4,v1_7⟩ := runEpoch ha he nz h g0 g2 g4 g7
  have pub1 := Progress.advance he pub 6 (by decide) (by decide) b1 (by simp [target,nz,nat64 (chosenLt a)])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishLocate ha he pub1 agree nz h1 v1_0 v1_2 v1_4 v1_7
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
