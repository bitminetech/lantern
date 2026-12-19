import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.EarlyRules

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

theorem finishMarkCurrent (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = complete a) (yes : enoughCurr a = true)
    (h : Ready e a s 187)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMarkCurrent a).1) ∧
      Segment e s t (eventsLog e a ((viaMarkCurrent a).2)) (eventsData e a ((viaMarkCurrent a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runMarkCurrent ha he h grdi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishBegin ha he o1 agree h1 v1_rdi (by rw [pick,ite_eq_left yes];exact v1_rdx) v1_r8 v1_r9 (by rw [Lantern.Proofs.WeighJustificationAndFinalization.bits,ite_eq_left yes];exact v1_r10) v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCurrentLimit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = if 2^64 ≤ firstSlot a (current a)+history a then .error overflow else complete a) (yes : enoughCurr a = true)
    (h : Ready e a s 175)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a))
    (grax : s.regs.get .rax = addr (firstSlot a (current a))) :
    ∃ t, Ready e a t (returnAt (viaCurrentLimit a).1) ∧
      Segment e s t (eventsLog e a ((viaCurrentLimit a).2)) (eventsData e a ((viaCurrentLimit a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runCurrentLimit ha he h grdi grdx gr8 gr9 gr10 gr11 grax
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ firstSlot a (current a)+history a
  · rw [ite_eq_left c1] at h1
    rw [viaCurrentLimit,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCurrentLimit,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMarkCurrent ha he o1 agree yes h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCurrentSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = check a (enoughCurr a) (current a) (complete a)) (yes : enoughCurr a = true)
    (h : Ready e a s 155)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (prevPick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaCurrentSlot a).1) ∧
      Segment e s t (eventsLog e a ((viaCurrentSlot a).2)) (eventsData e a ((viaCurrentSlot a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11,v1_rax⟩ := runCurrentSlot ha he orig h grdi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  rw [check,ite_eq_left yes] at agree
  by_cases c1 : a.slot.toNat ≤ firstSlot a (current a)
  · rw [ite_eq_left c1] at h1
    rw [viaCurrentSlot,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishSlotError ha he o1 (.inr ⟨rfl,(firstSlot a (current a)).toUInt64,agree⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCurrentSlot,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCurrentLimit ha he o1 agree yes h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11 v1_rax
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCurrentTest (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (ht : 2*a.total.toNat < 2^64) (small : 3*a.right.toNat < 2^64) (agree : ref a = check a (enoughCurr a) (current a) (complete a))
    (h : Ready e a s 150)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (prevPick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a))
    (grax : s.regs.get .rax = addr ((a.right.toNat+a.right.toNat)+a.right.toNat)) :
    ∃ t, Ready e a t (returnAt (viaCurrentTest a).1) ∧
      Segment e s t (eventsLog e a ((viaCurrentTest a).2)) (eventsData e a ((viaCurrentTest a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runCurrentTest ha he (by constructor <;> omega) h grdi grsi grdx gr8 gr9 gr10 gr11 grax
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : (a.right.toNat+a.right.toNat)+a.right.toNat < (a.total.toNat+a.total.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaCurrentTest,ite_eq_left c1]
    have no : ¬ enoughCurr a = true := by unfold enoughCurr;rw [decide_eq_true_eq];omega
    rw [check,ite_eq_right no] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishBegin ha he o1 agree h1 v1_rdi (by rw [pick,ite_eq_right no];exact v1_rdx) v1_r8 v1_r9 (by rw [Lantern.Proofs.WeighJustificationAndFinalization.bits,ite_eq_right no];exact v1_r10) v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCurrentTest,ite_eq_right c1]
  have yes : enoughCurr a = true := by unfold enoughCurr;apply decide_eq_true;omega
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCurrentSlot ha he o1 agree yes h1 v1_rdi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishTripleRight (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = second a) (small : (a.right.toNat+a.right.toNat) < 2^64)
    (h : Ready e a s 141)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (prevPick a))
    (grcx : s.regs.get .rcx = addr (a.right.toNat))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a))
    (grax : s.regs.get .rax = addr ((a.right.toNat+a.right.toNat))) :
    ∃ t, Ready e a t (returnAt (viaTripleRight a).1) ∧
      Segment e s t (eventsLog e a ((viaTripleRight a).2)) (eventsData e a ((viaTripleRight a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11,v1_rax⟩ := runTripleRight ha he small h grdi grsi grdx grcx gr8 gr9 gr10 gr11 grax
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.right.toNat+a.right.toNat)+a.right.toNat
  · rw [ite_eq_left c1] at h1
    rw [viaTripleRight,ite_eq_left c1]
    rw [second,ite_eq_left (by omega)] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaTripleRight,ite_eq_right c1]
  rw [second,ite_eq_right (by omega)] at agree
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCurrentTest ha he o1 ht (by omega) agree h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11 v1_rax
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishDoubleRight (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = second a)
    (h : Ready e a s 126)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (prevPick a))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (before a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaDoubleRight a).1) ∧
      Segment e s t (eventsLog e a ((viaDoubleRight a).2)) (eventsData e a ((viaDoubleRight a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11,v1_rax⟩ := runDoubleRight ha he orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.right.toNat+a.right.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaDoubleRight,ite_eq_left c1]
    rw [second,ite_eq_left (by omega)] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaDoubleRight,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishTripleRight ha he o1 ht agree (Nat.lt_of_not_le c1) h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11 v1_rax
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
