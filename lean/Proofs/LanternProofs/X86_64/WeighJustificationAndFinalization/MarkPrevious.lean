import LanternProofs.JustificationSpans
import LanternProofs.X86_64.WeighJustificationAndFinalization.CpuLemmas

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
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def markpreviousLog (e : Env) (_a : Args) : Log := [
    entry e 118 i118,
    entry e 122 i122]

def markpreviousData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runMarkPrevious (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 118)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)))
    (grdx : s.regs.get .rdx = addr (previous a))
    (grcx : s.regs.get .rcx = addr (a.currPtr))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (current a))
    (gr10 : s.regs.get .r10 = addr (shifted a))
    (gr11 : s.regs.get .r11 = addr (header a)) :
    ∃ t, Ready e a t 126 ∧
      Segment e s t (markpreviousLog e a) (markpreviousData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr ((a.total.toNat+a.total.toNat)) ∧
      t.regs.get .rdx = addr (previous a+1) ∧
      t.regs.get .rcx = addr (a.currPtr) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (current a) ∧
      t.regs.get .r10 = addr (shifted a ||| 2) ∧
      t.regs.get .r11 = addr (header a) := by
  let s118 := s
  have h118 : Ready e a s118 118 := h
  have b118 : s118.mem.read = s.mem.read := rfl
  generalize st118 : step i118 s118 = s122
  obtain ⟨pc118,l118,df118,m118,cf118,d118,r118⟩ := exec118 h118.live st118.symm
  have p118 := single ha h118 i118 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st118.symm (xs:=[]) rfl
  have h122 : Ready e a s122 122 := h118.move pc118 l118 df118 m118 .rdx (by simp [sysvCalleeSaved])
    r118 (by rw [r118 _ (by decide)];exact h118.slot)
  have x118 : s122.regs.get .rdx = addr (previous a+1) := by rw [d118,grdx];exact plusAddr (previous a) (1) (previous a+1) (by rfl)
  have b122 : s122.mem.read = s.mem.read := by rw [m118]
  generalize st122 : step i122 s122 = s126
  obtain ⟨pc122,l122,df122,m122,d122,r122⟩ := exec122 h122.live st122.symm
  have p122 := single ha h122 i122 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st122.symm (xs:=[]) rfl
  have h126 : Ready e a s126 126 := h122.move pc122 l122 df122 m122 .r10 (by simp [sysvCalleeSaved])
    r122 (by rw [r122 _ (by decide)];exact h122.slot)
  have x122 : s126.regs.get .r10 = addr (shifted a ||| 2) := by rw [d122,r118 .r10 (by decide),gr10];exact orAddr (shifted a) 2
  have b126 : s126.mem.read = s.mem.read := by rw [m122];exact b122
  exact ⟨_,
    h126,
    (p118.join p122),
    b126,
    (by rw [r122 .rdi (by decide), r118 .rdi (by decide), grdi]),
    (by rw [r122 .rsi (by decide), r118 .rsi (by decide), grsi]),
    (by rw [r122 .rdx (by decide), x118]),
    (by rw [r122 .rcx (by decide), r118 .rcx (by decide), grcx]),
    (by rw [r122 .r8 (by decide), r118 .r8 (by decide), gr8]),
    (by rw [r122 .r9 (by decide), r118 .r9 (by decide), gr9]),
    x122,
    (by rw [r122 .r11 (by decide), r118 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.WeighJustificationAndFinalization
