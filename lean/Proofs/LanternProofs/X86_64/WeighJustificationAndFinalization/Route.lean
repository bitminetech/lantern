import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.WeighPrevious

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

theorem finishTwiceTotal (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (small : 3*a.left.toNat < 2^64)
    (h : Ready e a s 24)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.totalPtr))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (grax : s.regs.get .rax = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ t, Ready e a t (returnAt (viaTwiceTotal a).1) ∧
      Segment e s t (eventsLog e a ((viaTwiceTotal a).2)) (eventsData e a ((viaTwiceTotal a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rcx,v1_r8,v1_rax⟩ := runTwiceTotal ha he orig h grdi grsi grcx gr8 grax
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.total.toNat+a.total.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaTwiceTotal,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,by rw [reference,decision,ite_eq_left (by omega)];rfl⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaTwiceTotal,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishThreshold ha he o1 (by omega) small (by rw [reference,decision,ite_eq_right (by omega)]) h1 v1_rdi v1_rsi v1_rcx v1_r8 v1_rax
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishTripleLeft (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (small : (a.left.toNat+a.left.toNat) < 2^64)
    (h : Ready e a s 15)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.totalPtr))
    (grdx : s.regs.get .rdx = addr (a.left.toNat))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (grax : s.regs.get .rax = addr ((a.left.toNat+a.left.toNat))) :
    ∃ t, Ready e a t (returnAt (viaTripleLeft a).1) ∧
      Segment e s t (eventsLog e a ((viaTripleLeft a).2)) (eventsData e a ((viaTripleLeft a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rcx,v1_r8,v1_rax⟩ := runTripleLeft ha he small h grdi grsi grdx grcx gr8 grax
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.left.toNat+a.left.toNat)+a.left.toNat
  · rw [ite_eq_left c1] at h1
    rw [viaTripleLeft,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,by rw [reference,decision,ite_eq_left (by omega)];rfl⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaTripleLeft,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishTwiceTotal ha he o1 (by omega) h1 v1_rdi v1_rsi v1_rcx v1_r8 v1_rax
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishDoubleLeft (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 0)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.totalPtr))
    (grdx : s.regs.get .rdx = addr (a.prevPtr))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (returnAt (viaDoubleLeft a).1) ∧
      Segment e s t (eventsLog e a ((viaDoubleLeft a).2)) (eventsData e a ((viaDoubleLeft a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_rax⟩ := runDoubleLeft ha he orig h grdi grsi grdx grcx gr8
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.left.toNat+a.left.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaDoubleLeft,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,by rw [reference,decision,ite_eq_left (by omega)];rfl⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaDoubleLeft,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishTripleLeft ha he o1 (by omega) h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_rax
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} (sched : Schedule a last path)
    (h : Ready e a s 0) (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.totalPtr))
    (grdx : s.regs.get .rdx = addr (a.prevPtr))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t (returnAt last) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  cases sched
  exact finishDoubleLeft ha he orig h grdi grsi grdx grcx gr8

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
