import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.PublishPrevious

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

theorem finishCommit4 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 4) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e a s 395)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaCommit4 a).1) ∧
      Segment e s t (eventsLog e a ((viaCommit4 a).2)) (eventsData e a ((viaCommit4 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  have small := srcOK nz
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r10,v1_r11⟩ := runCommit4 ha he nz (pub.old (finalIndex a+4) (by omega) (by unfold order;split <;> omega)) h grdi grsi grdx gr8 gr10 gr11
  have pub1 := Progress.advance he pub 15 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishWriteBits ha he pub1 agree h1 v1_rdi v1_rdx v1_r8 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCommit3 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 3) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e a s 387)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaCommit3 a).1) ∧
      Segment e s t (eventsLog e a ((viaCommit3 a).2)) (eventsData e a ((viaCommit3 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  have small := srcOK nz
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r10,v1_r11⟩ := runCommit3 ha he nz (pub.old (finalIndex a+3) (by omega) (by unfold order;split <;> omega)) h grdi grsi grdx gr8 gr10 gr11
  have pub1 := Progress.advance he pub 14 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCommit4 ha he pub1 agree nz h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCommit2 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 2) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e a s 379)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaCommit2 a).1) ∧
      Segment e s t (eventsLog e a ((viaCommit2 a).2)) (eventsData e a ((viaCommit2 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  have small := srcOK nz
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r10,v1_r11⟩ := runCommit2 ha he nz (pub.old (finalIndex a+2) (by omega) (by unfold order;split <;> omega)) h grdi grsi grdx gr8 gr10 gr11
  have pub1 := Progress.advance he pub 13 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCommit3 ha he pub1 agree nz h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCommit1 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 1) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e a s 371)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaCommit1 a).1) ∧
      Segment e s t (eventsLog e a ((viaCommit1 a).2)) (eventsData e a ((viaCommit1 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  have small := srcOK nz
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r10,v1_r11⟩ := runCommit1 ha he nz (pub.old (finalIndex a+1) (by omega) (by unfold order;split <;> omega)) h grdi grsi grdx gr8 gr10 gr11
  have pub1 := Progress.advance he pub 12 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCommit2 ha he pub1 agree nz h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCommit0 (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 0) (agree : ref a = .ok (updated a)) (nz : source a ≠ 0)
    (h : Ready e a s 364)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaCommit0 a).1) ∧
      Segment e s t (eventsLog e a ((viaCommit0 a).2)) (eventsData e a ((viaCommit0 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  have small := srcOK nz
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r10,v1_r11⟩ := runCommit0 ha he nz (pub.old (finalIndex a+0) (by omega) (by unfold order;split <;> omega)) h grdi grsi grdx gr8 gr10 gr11
  have pub1 := Progress.advance he pub 11 (by decide) (by decide) b1 (by simp [target])
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCommit1 ha he pub1 agree nz h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishFinal (ha : admitted e m a) (he : Entry m a)
    (pub : Progress m a s.mem.read 0) (agree : ref a = .ok (updated a))
    (h : Ready e a s 358)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (source a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaFinal a).1) ∧
      Segment e s t (eventsLog e a ((viaFinal a).2)) (eventsData e a ((viaFinal a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r10,v1_r11⟩ := runFinal ha he h grdi grsi grdx gr8 gr9 gr10 gr11
  have pub1 : Progress m a s1.mem.read 0 := by rw [b1];exact pub
  by_cases c1 : source a = 0
  · rw [ite_eq_left c1] at h1
    rw [viaFinal,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishWriteBits ha he (pub1.unchangedFinal c1) agree h1 v1_rdi v1_rdx v1_r8 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaFinal,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCommit0 ha he pub1 agree c1 h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
