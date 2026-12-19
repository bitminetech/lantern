import LanternProofs.JustificationChoice
import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.PublishFinal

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

theorem finishSelect3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining4 a) (onMask : ¬ (bits a &&& 3) ≠ 3) (yes : ¬ (a.words 6).toNat+1 ≠ current a)
    (h : Ready e a s 351)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen3 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaSelect3 a).1) ∧
      Segment e s t (eventsLog e a ((viaSelect3 a).2)) (eventsData e a ((viaSelect3 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runSelect3 ha he h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  have prog : Progress m a s1.mem.read 0 := by rw [o1];exact beginWrite he
  obtain ⟨s2,h2,p2,b2,res⟩ := finishFinal ha he prog agree h1 v1_rdi (by rw [sourceEq,hit3 a onMask yes];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCompare3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining4 a) (onMask : ¬ (bits a &&& 3) ≠ 3) (small : (a.words 6).toNat+1 < 2^64)
    (h : Ready e a s 346)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen3 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (grcx : s.regs.get .rcx = addr ((a.words 6).toNat+1))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaCompare3 a).1) ∧
      Segment e s t (eventsLog e a ((viaCompare3 a).2)) (eventsData e a ((viaCompare3 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runCompare3 ha he small h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : (a.words 6).toNat+1 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare3,ite_eq_left c1]
    have prog : Progress m a s1.mem.read 0 := by rw [o1];exact beginWrite he
    obtain ⟨s2,h2,p2,b2,res⟩ := finishFinal ha he prog agree h1 v1_rdi (by rw [sourceEq,mismatch3 a c1];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare3,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishSelect3 ha he o1 agree onMask c1 h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishAdd3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining3 a) (onMask : ¬ (bits a &&& 3) ≠ 3)
    (h : Ready e a s 332)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen3 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaAdd3 a).1) ∧
      Segment e s t (eventsLog e a ((viaAdd3 a).2)) (eventsData e a ((viaAdd3 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runAdd3 ha he orig h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 6).toNat+1
  · rw [ite_eq_left c1] at h1
    rw [viaAdd3,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail3 a onMask c1)⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd3,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCompare3 ha he o1 (agree.trans (valid3 a c1)) onMask (Nat.lt_of_not_le c1) h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMask3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining3 a)
    (h : Ready e a s 319)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen3 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMask3 a).1) ∧
      Segment e s t (eventsLog e a ((viaMask3 a).2)) (eventsData e a ((viaMask3 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runMask3 ha he h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 3) ≠ 3
  · rw [ite_eq_left c1] at h1
    rw [viaMask3,ite_eq_left c1]
    have prog : Progress m a s1.mem.read 0 := by rw [o1];exact beginWrite he
    obtain ⟨s2,h2,p2,b2,res⟩ := finishFinal ha he prog (agree.trans (skip3 a c1).1) h1 v1_rdi (by rw [sourceEq,(skip3 a c1).2];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask3,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishAdd3 ha he o1 agree c1 h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishSelect2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining3 a) (onMask : ¬ (bits a &&& 7) ≠ 7) (yes : ¬ (a.words 6).toNat+2 ≠ current a)
    (h : Ready e a s 312)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen2 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaSelect2 a).1) ∧
      Segment e s t (eventsLog e a ((viaSelect2 a).2)) (eventsData e a ((viaSelect2 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runSelect2 ha he h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMask3 ha he o1 agree h1 v1_rdi (by rw [hit2 a onMask yes];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCompare2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining3 a) (onMask : ¬ (bits a &&& 7) ≠ 7) (small : (a.words 6).toNat+2 < 2^64)
    (h : Ready e a s 307)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen2 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (grcx : s.regs.get .rcx = addr ((a.words 6).toNat+2))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaCompare2 a).1) ∧
      Segment e s t (eventsLog e a ((viaCompare2 a).2)) (eventsData e a ((viaCompare2 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runCompare2 ha he small h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : (a.words 6).toNat+2 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare2,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask3 ha he o1 agree h1 v1_rdi (by rw [mismatch2 a c1];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare2,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishSelect2 ha he o1 agree onMask c1 h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishAdd2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining2 a) (onMask : ¬ (bits a &&& 7) ≠ 7)
    (h : Ready e a s 293)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen2 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaAdd2 a).1) ∧
      Segment e s t (eventsLog e a ((viaAdd2 a).2)) (eventsData e a ((viaAdd2 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runAdd2 ha he orig h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 6).toNat+2
  · rw [ite_eq_left c1] at h1
    rw [viaAdd2,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail2 a onMask c1)⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd2,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCompare2 ha he o1 (agree.trans (valid2 a c1)) onMask (Nat.lt_of_not_le c1) h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMask2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining2 a)
    (h : Ready e a s 280)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen2 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMask2 a).1) ∧
      Segment e s t (eventsLog e a ((viaMask2 a).2)) (eventsData e a ((viaMask2 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runMask2 ha he h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 7) ≠ 7
  · rw [ite_eq_left c1] at h1
    rw [viaMask2,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask3 ha he o1 (agree.trans (skip2 a c1).1) h1 v1_rdi (by rw [(skip2 a c1).2];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask2,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishAdd2 ha he o1 agree c1 h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
