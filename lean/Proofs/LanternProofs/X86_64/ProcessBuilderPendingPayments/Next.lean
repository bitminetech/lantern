import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def nextLog (e : Env) (_a : Args) : Log := [
    entry e 148 i148,
    entry e 155 i155,
    entry e 159 i159]

def nextData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runNext (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e a s 148)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr8 : s.regs.get .r8 = addr (a.validators - idx))
    (grsi : s.regs.get .rsi = addr (record a idx))
    (grdx : s.regs.get .rdx = addr (current a))
    (gr11 : s.regs.get .r11 = addr (acc)) :
    ∃ t, Ready e a t 112 ∧
      Segment e s t (nextLog e a) (nextData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r9 = addr (entryAt a a.count) ∧
      t.regs.get .r10 = addr (a.count) ∧
      t.regs.get .r8 = addr (a.validators-(idx+1)) ∧
      t.regs.get .rsi = addr (record a (idx+1)) ∧
      t.regs.get .rdx = addr (current a) ∧
      t.regs.get .r11 = addr (acc) := by
  let s148 := s
  have h148 : Ready e a s148 148 := h
  have b148 : s148.mem.read = s.mem.read := rfl
  generalize st148 : step i148 s148 = s155
  obtain ⟨pc148,l148,df148,m148,d148,r148⟩ := exec148 h148.live st148.symm
  have p148 := single ha h148 i148 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st148.symm (xs:=[]) rfl
  have h155 : Ready e a s155 155 := h148.move pc148 l148 df148 m148 .rsi (by simp [sysvCalleeSaved])
    r148 (by rw [r148 _ (by decide)];exact h148.slot)
  have x148 : s155.regs.get .rsi = addr (record a (idx+1)) := by rw [d148,grsi];exact plusAddr (record a idx) (128) (record a (idx+1)) (by unfold record;omega)
  have b155 : s155.mem.read = s.mem.read := by rw [m148]
  generalize st155 : step i155 s155 = s159
  obtain ⟨pc155,l155,df155,m155,d155,r155⟩ := exec155 h155.live st155.symm
  have p155 := single ha h155 i155 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st155.symm (xs:=[]) rfl
  have h159 : Ready e a s159 159 := h155.move pc155 l155 df155 m155 .r8 (by simp [sysvCalleeSaved])
    r155 (by rw [r155 _ (by decide)];exact h155.slot)
  have x155 : s159.regs.get .r8 = addr (a.validators-(idx+1)) := by rw [d155,r148 .r8 (by decide),gr8,decLeft hi]
  have b159 : s159.mem.read = s.mem.read := by rw [m155];exact b155
  obtain ⟨s161,h161,p159,m159,r159⟩ := back159 ha h159
  have b161 : s161.mem.read = s.mem.read := by rw [m159];exact b159
  exact ⟨_,
    h161,
    ((p148.join p155).join p159),
    b161,
    (by rw [r159, r155 .rdi (by decide), r148 .rdi (by decide), grdi]),
    (by rw [r159, r155 .rcx (by decide), r148 .rcx (by decide), grcx]),
    (by rw [r159, r155 .r9 (by decide), r148 .r9 (by decide), gr9]),
    (by rw [r159, r155 .r10 (by decide), r148 .r10 (by decide), gr10]),
    (by rw [r159, x155]),
    (by rw [r159, r155 .rsi (by decide), x148]),
    (by rw [r159, r155 .rdx (by decide), r148 .rdx (by decide), grdx]),
    (by rw [r159, r155 .r11 (by decide), r148 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
