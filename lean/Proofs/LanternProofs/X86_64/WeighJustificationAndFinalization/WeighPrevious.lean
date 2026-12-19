import LanternProofs.JustificationMemory
import LanternProofs.JustificationSchedule
import LanternProofs.X86_64.WeighJustificationAndFinalization.WeighCurrent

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

theorem finishMarkPrevious (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = second a) (yes : enoughPrev a = true)
    (h : Ready e a s 118)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (previous a))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (shifted a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaMarkPrevious a).1) ∧
      Segment e s t (eventsLog e a ((viaMarkPrevious a).2)) (eventsData e a ((viaMarkPrevious a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runMarkPrevious ha he h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishDoubleRight ha he o1 ht agree h1 v1_rdi v1_rsi (by rw [prevPick,ite_eq_left yes];exact v1_rdx) v1_rcx v1_r8 v1_r9 (by rw [before,ite_eq_left yes];exact v1_r10) v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishPreviousLimit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = if 2^64 ≤ firstSlot a (previous a)+history a then .error overflow else second a) (yes : enoughPrev a = true)
    (h : Ready e a s 106)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (previous a))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (shifted a))
    (gr11 : s.regs.get .r11 = addr (header a))
    (grax : s.regs.get .rax = addr (firstSlot a (previous a))) :
    ∃ t, Ready e a t (returnAt (viaPreviousLimit a).1) ∧
      Segment e s t (eventsLog e a ((viaPreviousLimit a).2)) (eventsData e a ((viaPreviousLimit a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runPreviousLimit ha he h grdi grsi grdx grcx gr8 gr9 gr10 gr11 grax
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : 2^64 ≤ firstSlot a (previous a)+history a
  · rw [ite_eq_left c1] at h1
    rw [viaPreviousLimit,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishOverflow ha he o1 (.inl ⟨rfl,agree⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaPreviousLimit,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨s2,h2,p2,b2,res⟩ := finishMarkPrevious ha he o1 ht agree yes h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishPreviousSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a)) (yes : enoughPrev a = true)
    (h : Ready e a s 89)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (previous a))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (shifted a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaPreviousSlot a).1) ∧
      Segment e s t (eventsLog e a ((viaPreviousSlot a).2)) (eventsData e a ((viaPreviousSlot a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11,v1_rax⟩ := runPreviousSlot ha he orig h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  rw [check,ite_eq_left yes] at agree
  by_cases c1 : a.slot.toNat ≤ firstSlot a (previous a)
  · rw [ite_eq_left c1] at h1
    rw [viaPreviousSlot,ite_eq_left c1]
    rw [ite_eq_left c1] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishSlotError ha he o1 (.inr ⟨rfl,(firstSlot a (previous a)).toUInt64,agree⟩) h1 v1_r8
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaPreviousSlot,ite_eq_right c1]
  rw [ite_eq_right c1] at agree
  obtain ⟨s2,h2,p2,b2,res⟩ := finishPreviousLimit ha he o1 ht agree yes h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11 v1_rax
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishBack (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a)) (yes : enoughPrev a = true) (nz : current a ≠ 0)
    (h : Ready e a s 85)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (current a))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (shifted a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaBack a).1) ∧
      Segment e s t (eventsLog e a ((viaBack a).2)) (eventsData e a ((viaBack a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runBack ha he nz h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishPreviousSlot ha he o1 ht agree yes h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishGenesis (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (ht : 2*a.total.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a)) (yes : enoughPrev a = true)
    (h : Ready e a s 76)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (0))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (shifted a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t (returnAt (viaGenesis a).1) ∧
      Segment e s t (eventsLog e a ((viaGenesis a).2)) (eventsData e a ((viaGenesis a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runGenesis ha he h grdi grsi grdx grcx gr8 gr9 gr10 gr11
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : current a = 0
  · rw [ite_eq_left c1] at h1
    rw [viaGenesis,ite_eq_left c1]
    obtain ⟨s2,h2,p2,b2,res⟩ := finishPreviousSlot ha he o1 ht agree yes h1 v1_rdi v1_rsi (by rw [v1_rdx,previous,c1]) v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaGenesis,ite_eq_right c1]
  obtain ⟨s2,h2,p2,b2,res⟩ := finishBack ha he o1 ht agree yes c1 h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

theorem finishThreshold (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m) (ht : 2*a.total.toNat < 2^64) (small : 3*a.left.toNat < 2^64) (agree : ref a = check a (enoughPrev a) (previous a) (second a))
    (h : Ready e a s 36)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (grax : s.regs.get .rax = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ t, Ready e a t (returnAt (viaThreshold a).1) ∧
      Segment e s t (eventsLog e a ((viaThreshold a).2)) (eventsData e a ((viaThreshold a).2)) ∧
      Unchanged m a t.mem.read ∧
      Result m a (t.regs.get .rax).toNat t.mem.read := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx,v1_r8,v1_r9,v1_r10,v1_r11⟩ := runThreshold ha he (by constructor <;> omega) orig h grdi grsi grcx gr8 grax
  have o1 : s1.mem.read = m := by rw [b1,orig]
  by_cases c1 : (a.left.toNat+a.left.toNat)+a.left.toNat < (a.total.toNat+a.total.toNat)
  · rw [ite_eq_left c1] at h1
    rw [viaThreshold,ite_eq_left c1]
    have no : ¬ enoughPrev a = true := by unfold enoughPrev;rw [decide_eq_true_eq];omega
    rw [check,ite_eq_right no] at agree
    obtain ⟨s2,h2,p2,b2,res⟩ := finishDoubleRight ha he o1 ht agree h1 v1_rdi v1_rsi (by rw [prevPick,ite_eq_right no];exact v1_rdx) v1_rcx v1_r8 v1_r9 (by rw [before,ite_eq_right no];exact v1_r10) v1_r11
    exact ⟨s2,h2,p1.join p2,b2,res⟩
  rw [ite_eq_right c1] at h1
  rw [viaThreshold,ite_eq_right c1]
  have yes : enoughPrev a = true := by unfold enoughPrev;apply decide_eq_true;omega
  obtain ⟨s2,h2,p2,b2,res⟩ := finishGenesis ha he o1 ht agree yes h1 v1_rdi v1_rsi v1_rdx v1_rcx v1_r8 v1_r9 v1_r10 v1_r11
  exact ⟨s2,h2,p1.join p2,b2,res⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
