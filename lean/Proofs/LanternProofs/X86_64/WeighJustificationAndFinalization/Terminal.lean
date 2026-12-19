import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.Logs

namespace Lantern.Proofs.X86_64.WeighJustificationAndFinalization

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.WeighJustificationAndFinalization
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}


variable {path : Tape}

theorem finishDone (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 16) (agree : ref a = .ok (updated a))
    (h : Ready e a s 522)
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (returnAt (viaDone a).1) ∧
      Segment e s t (eventsLog e a ((viaDone a).2)) (eventsData e a ((viaDone a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rax⟩ := runDone ha he h gr8
  obtain ⟨frame,res⟩ := successResult he pub agree b1
  exact ⟨s1,h1,p1,frame,by rw [v1_rax];exact res⟩

theorem finishSlotError (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (bad : Failure a 2)
    (h : Ready e a s 540)
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (returnAt (viaSlotError a).1) ∧
      Segment e s t (eventsLog e a ((viaSlotError a).2)) (eventsData e a ((viaSlotError a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rax⟩ := runSlotError ha he h gr8
  rw [orig] at b1
  obtain ⟨frame,res⟩ := errorResult he bad b1 (by decide)
  exact ⟨s1,h1,p1,frame,by rw [v1_rax];exact res⟩

theorem finishOverflow (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (bad : Failure a 4)
    (h : Ready e a s 558)
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (returnAt (viaOverflow a).1) ∧
      Segment e s t (eventsLog e a ((viaOverflow a).2)) (eventsData e a ((viaOverflow a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rax⟩ := runOverflow ha he h gr8
  rw [orig] at b1
  obtain ⟨frame,res⟩ := errorResult he bad b1 (by decide)
  exact ⟨s1,h1,p1,frame,by rw [v1_rax];exact res⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
