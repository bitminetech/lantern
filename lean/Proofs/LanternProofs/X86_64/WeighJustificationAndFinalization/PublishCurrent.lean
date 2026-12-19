import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.Terminal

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

theorem finishRoot3 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 15) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a s 511)
    (grdx : s.regs.get .rdx = addr (rowBase a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaRoot3 a).1) ∧
      Segment e s t (eventsLog e a ((viaRoot3 a).2)) (eventsData e a ((viaRoot3 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdx,v1_r8,v1_r11⟩ := runRoot3 ha he (pub.roots _ (indexLt a) 3 (by decide)) h grdx gr8 gr11
  have pub1 := Progress.advance he pub 10 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishDone ha he pub1 agree h1 v1_r8
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishRoot2 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 14) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a s 500)
    (grdx : s.regs.get .rdx = addr (rowBase a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaRoot2 a).1) ∧
      Segment e s t (eventsLog e a ((viaRoot2 a).2)) (eventsData e a ((viaRoot2 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdx,v1_r8,v1_r11⟩ := runRoot2 ha he (pub.roots _ (indexLt a) 2 (by decide)) h grdx gr8 gr11
  have pub1 := Progress.advance he pub 9 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishRoot3 ha he pub1 agree nz h1 v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishRoot1 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 13) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a s 489)
    (grdx : s.regs.get .rdx = addr (rowBase a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaRoot1 a).1) ∧
      Segment e s t (eventsLog e a ((viaRoot1 a).2)) (eventsData e a ((viaRoot1 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdx,v1_r8,v1_r11⟩ := runRoot1 ha he (pub.roots _ (indexLt a) 1 (by decide)) h grdx gr8 gr11
  have pub1 := Progress.advance he pub 8 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishRoot2 ha he pub1 agree nz h1 v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishRoot0 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 12) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a s 478)
    (grdx : s.regs.get .rdx = addr (rowBase a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaRoot0 a).1) ∧
      Segment e s t (eventsLog e a ((viaRoot0 a).2)) (eventsData e a ((viaRoot0 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdx,v1_r8,v1_r11⟩ := runRoot0 ha he (pub.roots _ (indexLt a) 0 (by decide)) h grdx gr8 gr11
  have pub1 := Progress.advance he pub 7 (by decide) (by decide) b1 (by simp [target,nz])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishRoot1 ha he pub1 agree nz h1 v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishLocate (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 12) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a s 460)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (chosen a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaLocate a).1) ∧
      Segment e s t (eventsLog e a ((viaLocate a).2)) (eventsData e a ((viaLocate a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdx,v1_r8,v1_r11⟩ := runLocate ha he h grdi grdx gr8 gr11
  have pub1 : Progress m a s1.mem.read 12 := by rw [b1];exact pub
  obtain ⟨s2,h2,p2,b2,res⟩ := finishRoot0 ha he pub1 agree nz h1 v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishEpoch (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 11) (agree : ref a = .ok (updated a)) (nz : pick a ≠ 0)
    (h : Ready e a s 452)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaEpoch a).1) ∧
      Segment e s t (eventsLog e a ((viaEpoch a).2)) (eventsData e a ((viaEpoch a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r11⟩ := runEpoch ha he nz h grdi grdx gr8 gr11
  have pub1 := Progress.advance he pub 6 (by decide) (by decide) b1 (by simp [target,nz,nat64 (chosenLt a)])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishLocate ha he pub1 agree nz h1 v1_rdi v1_rdx v1_r8 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
