import LanternProofs.JustificationChoice
import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.LateRules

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

theorem finishSelect1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining2 a) (onMask : ¬ (bits a &&& 6) ≠ 6) (yes : ¬ (a.words 1).toNat+2 ≠ current a)
    (h : Ready e a s 273)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen1 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaSelect1 a).1) ∧
      Segment e s t (eventsLog e a ((viaSelect1 a).2)) (eventsData e a ((viaSelect1 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runSelect1 ha he h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMask2 ha he o1 agree h1 v1_rdi (by rw [hit1 a onMask yes];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCompare1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining2 a) (onMask : ¬ (bits a &&& 6) ≠ 6) (small : (a.words 1).toNat+2 < 2^64)
    (h : Ready e a s 268)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen1 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (grcx : s.regs.get .rcx = addr ((a.words 1).toNat+2))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaCompare1 a).1) ∧
      Segment e s t (eventsLog e a ((viaCompare1 a).2)) (eventsData e a ((viaCompare1 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runCompare1 ha he small h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : (a.words 1).toNat+2 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare1,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask2 ha he o1 agree h1 v1_rdi (by rw [mismatch1 a c1];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare1,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishSelect1 ha he o1 agree onMask c1 h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishAdd1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining1 a) (onMask : ¬ (bits a &&& 6) ≠ 6)
    (h : Ready e a s 254)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen1 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaAdd1 a).1) ∧
      Segment e s t (eventsLog e a ((viaAdd1 a).2)) (eventsData e a ((viaAdd1 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runAdd1 ha he orig h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 1).toNat+2
  · rw [ite_eq_left c1] at h1
    rw [viaAdd1,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail1 a onMask c1)⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd1,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCompare1 ha he o1 (agree.trans (valid1 a c1)) onMask (Nat.lt_of_not_le c1) h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMask1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining1 a)
    (h : Ready e a s 241)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen1 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMask1 a).1) ∧
      Segment e s t (eventsLog e a ((viaMask1 a).2)) (eventsData e a ((viaMask1 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runMask1 ha he h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 6) ≠ 6
  · rw [ite_eq_left c1] at h1
    rw [viaMask1,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask2 ha he o1 (agree.trans (skip1 a c1).1) h1 v1_rdi (by rw [(skip1 a c1).2];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask1,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishAdd1 ha he o1 agree c1 h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishSelect0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining1 a) (onMask : ¬ (bits a &&& 14) ≠ 14) (yes : ¬ (a.words 1).toNat+3 ≠ current a)
    (h : Ready e a s 234)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen0 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaSelect0 a).1) ∧
      Segment e s t (eventsLog e a ((viaSelect0 a).2)) (eventsData e a ((viaSelect0 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runSelect0 ha he h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMask1 ha he o1 agree h1 v1_rdi (by rw [hit0 a onMask yes];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishCompare0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining1 a) (onMask : ¬ (bits a &&& 14) ≠ 14) (small : (a.words 1).toNat+3 < 2^64)
    (h : Ready e a s 229)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen0 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (grcx : s.regs.get .rcx = addr ((a.words 1).toNat+3))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaCompare0 a).1) ∧
      Segment e s t (eventsLog e a ((viaCompare0 a).2)) (eventsData e a ((viaCompare0 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runCompare0 ha he small h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : (a.words 1).toNat+3 ≠ current a
  · rw [ite_eq_left c1] at h1
    rw [viaCompare0,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask1 ha he o1 agree h1 v1_rdi (by rw [mismatch0 a c1];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaCompare0,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishSelect0 ha he o1 agree onMask c1 h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishAdd0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining0 a) (onMask : ¬ (bits a &&& 14) ≠ 14)
    (h : Ready e a s 215)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen0 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaAdd0 a).1) ∧
      Segment e s t (eventsLog e a ((viaAdd0 a).2)) (eventsData e a ((viaAdd0 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runAdd0 ha he orig h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ (a.words 1).toNat+3
  · rw [ite_eq_left c1] at h1
    rw [viaAdd0,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree.trans (fail0 a onMask c1)⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaAdd0,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishCompare0 ha he o1 (agree.trans (valid0 a c1)) onMask (Nat.lt_of_not_le c1) h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishMask0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = remaining0 a)
    (h : Ready e a s 202)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (chosen0 a))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMask0 a).1) ∧
      Segment e s t (eventsLog e a ((viaMask0 a).2)) (eventsData e a ((viaMask0 a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runMask0 ha he h grdi grsi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : (bits a &&& 14) ≠ 14
  · rw [ite_eq_left c1] at h1
    rw [viaMask0,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishMask1 ha he o1 (agree.trans (skip0 a c1).1) h1 v1_rdi (by rw [(skip0 a c1).2];exact v1_rsi) v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaMask0,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishAdd0 ha he o1 agree c1 h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishBegin (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (agree : ref a = complete a)
    (h : Ready e a s 195)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (pick a))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (bits a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaBegin a).1) ∧
      Segment e s t (eventsLog e a ((viaBegin a).2)) (eventsData e a ((viaBegin a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runBegin ha he h grdi grdx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMask0 ha he o1 agree h1 v1_rdi v1_rsi v1_rdx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
