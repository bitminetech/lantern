import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}
def nextLog (e : Env) (_a : Args) : Log := [
    entry e 144 i144,
    entry e 148 i148,
    entry e 152 i152]

def nextData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runNext (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e a s 144)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a)) :
    ∃ t, Ready e a t 29 ∧
      Segment e s t (nextLog e a) (nextData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a (idx+1)) ∧
      t.regs.get .rdx = addr (a.count-(idx+1)) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) := by
  let s144 := s
  have h144 : Ready e a s144 144 := h
  have b144 : s144.mem.read = s.mem.read := rfl
  generalize st144 : step i144 s144 = s148
  obtain ⟨pc144,l144,df144,m144,d144,r144⟩ := exec144 h144.live st144.symm
  have p144 := single ha h144 i144 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st144.symm (xs:=[]) rfl
  have h148 : Ready e a s148 148 := h144.move pc144 l144 df144 m144 .rsi (by simp [sysvCalleeSaved])
    r144 (by rw [r144 _ (by decide)];exact h144.slot)
  have x144 : s148.regs.get .rsi = addr (ticket a (idx+1)) := by rw [d144,grsi];exact ticketNext a idx
  have b148 : s148.mem.read = s.mem.read := by rw [m144]
  generalize st148 : step i148 s148 = s152
  obtain ⟨pc148,l148,df148,m148,d148,r148⟩ := exec148 h148.live st148.symm
  have p148 := single ha h148 i148 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st148.symm (xs:=[]) rfl
  have h152 : Ready e a s152 152 := h148.move pc148 l148 df148 m148 .rdx (by simp [sysvCalleeSaved])
    r148 (by rw [r148 _ (by decide)];exact h148.slot)
  have x148 : s152.regs.get .rdx = addr (a.count-(idx+1)) := by rw [d148,r144 .rdx (by decide),grdx,decLeft hi]
  have b152 : s152.mem.read = s.mem.read := by rw [m148];exact b148
  obtain ⟨s154,h154,p152,m152,r152⟩ := back152 ha h152
  have b154 : s154.mem.read = s.mem.read := by rw [m152];exact b152
  exact ⟨_,
    h154,
    ((p144.join p148).join p152),
    b154,
    (by rw [r152, r148 .rdi (by decide), r144 .rdi (by decide), grdi]),
    (by rw [r152, r148 .rsi (by decide), x144]),
    (by rw [r152, x148]),
    (by rw [r152, r148 .rcx (by decide), r144 .rcx (by decide), grcx]),
    (by rw [r152, r148 .r8 (by decide), r144 .r8 (by decide), gr8])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
