import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.ARM64.WeighJustificationAndFinalization.Logs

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

theorem finishDone (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read8 16) (agree : ref a = .ok (updated a))
    (h : Ready e 137 s)
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (returnAt (viaDone a).1) t ∧
      Segment e s t (eventsLog e a ((viaDone a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0⟩ := runDone ha he h g4
  obtain ⟨frame,res⟩ := successResult he pub agree b1
  exact ⟨s1,h1,p1,frame,by rw [v1_0];exact res⟩

theorem finishSlotError (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (bad : Failure a 2)
    (h : Ready e 141 s)
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (returnAt (viaSlotError a).1) t ∧
      Segment e s t (eventsLog e a ((viaSlotError a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0⟩ := runSlotError ha he h g4
  rw [orig] at b1
  obtain ⟨frame,res⟩ := errorResult he bad b1 (by decide)
  exact ⟨s1,h1,p1,frame,by rw [v1_0];exact res⟩

theorem finishOverflow (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m) (bad : Failure a 4)
    (h : Ready e 145 s)
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e (returnAt (viaOverflow a).1) t ∧
      Segment e s t (eventsLog e a ((viaOverflow a).2)) ∧
      Unchanged m a t.mem.read8 ∧
      Result m a (get t 0).toNat t.mem.read8 := by
  obtain ⟨s1,h1,p1,b1,v1_0⟩ := runOverflow ha he h g4
  rw [orig] at b1
  obtain ⟨frame,res⟩ := errorResult he bad b1 (by decide)
  exact ⟨s1,h1,p1,frame,by rw [v1_0];exact res⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
