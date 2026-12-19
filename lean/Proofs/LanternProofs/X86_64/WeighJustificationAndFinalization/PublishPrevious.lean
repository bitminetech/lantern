import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.PublishCurrent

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

theorem finishNew (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 11) (agree : ref a = .ok (updated a))
    (h : Ready e a s 446)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaNew a).1) ∧
      Segment e s t (eventsLog e a ((viaNew a).2)) (eventsData e a ((viaNew a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r11⟩ := runNew ha he h grdi grdx gr8 gr11
  have pub1 : Progress m a s1.mem.read 11 := by rw [b1];exact pub
  by_cases c1 : pick a = 0
  · rw [ite_eq_left c1] at h1
    rw [viaNew,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishDone ha he (pub1.unchangedCurrent c1) agree h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaNew,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishEpoch ha he pub1 agree c1 h1 v1_rdi v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMove4 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 10) (agree : ref a = .ok (updated a))
    (h : Ready e a s 438)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMove4 a).1) ∧
      Segment e s t (eventsLog e a ((viaMove4 a).2)) (eventsData e a ((viaMove4 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r11⟩ := runMove4 ha he (pub.old 10 (by decide) (by decide)) h grdi grdx gr8 gr11
  have pub1 := Progress.advance he pub 5 (by decide) (by decide) b1 (by rfl)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishNew ha he pub1 agree h1 v1_rdi v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMove3 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 9) (agree : ref a = .ok (updated a))
    (h : Ready e a s 430)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMove3 a).1) ∧
      Segment e s t (eventsLog e a ((viaMove3 a).2)) (eventsData e a ((viaMove3 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r11⟩ := runMove3 ha he (pub.old 9 (by decide) (by decide)) h grdi grdx gr8 gr11
  have pub1 := Progress.advance he pub 4 (by decide) (by decide) b1 (by rfl)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMove4 ha he pub1 agree h1 v1_rdi v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMove2 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 8) (agree : ref a = .ok (updated a))
    (h : Ready e a s 422)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMove2 a).1) ∧
      Segment e s t (eventsLog e a ((viaMove2 a).2)) (eventsData e a ((viaMove2 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r11⟩ := runMove2 ha he (pub.old 8 (by decide) (by decide)) h grdi grdx gr8 gr11
  have pub1 := Progress.advance he pub 3 (by decide) (by decide) b1 (by rfl)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMove3 ha he pub1 agree h1 v1_rdi v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMove1 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 7) (agree : ref a = .ok (updated a))
    (h : Ready e a s 414)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMove1 a).1) ∧
      Segment e s t (eventsLog e a ((viaMove1 a).2)) (eventsData e a ((viaMove1 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r11⟩ := runMove1 ha he (pub.old 7 (by decide) (by decide)) h grdi grdx gr8 gr11
  have pub1 := Progress.advance he pub 2 (by decide) (by decide) b1 (by rfl)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMove2 ha he pub1 agree h1 v1_rdi v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMove0 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 6) (agree : ref a = .ok (updated a))
    (h : Ready e a s 406)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMove0 a).1) ∧
      Segment e s t (eventsLog e a ((viaMove0 a).2)) (eventsData e a ((viaMove0 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r11⟩ := runMove0 ha he (pub.old 6 (by decide) (by decide)) h grdi grdx gr8 gr11
  have pub1 := Progress.advance he pub 1 (by decide) (by decide) b1 (by rfl)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMove1 ha he pub1 agree h1 v1_rdi v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishWriteBits (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 5) (agree : ref a = .ok (updated a))
    (h : Ready e a s 403)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaWriteBits a).1) ∧
      Segment e s t (eventsLog e a ((viaWriteBits a).2)) (eventsData e a ((viaWriteBits a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r11⟩ := runWriteBits ha he h grdi grdx gr8 gr10 gr11
  have pub1 := Progress.advance he pub 0 (by decide) (by decide) b1 (by exact (nat64 (show bits a < 2^64 by have := bitsBound a;omega)).symm)
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMove0 ha he pub1 agree h1 v1_rdi v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
