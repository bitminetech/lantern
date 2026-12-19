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
def advanceLog (e : Env) (_a : Args) : Log := [
    entry e 265 i265,
    entry e 269 i269]

def advanceData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runAdvance (ha : admitted e m a) (_he : Entry m a)
    (_hi : idx < slots a)
    (h : Ready e a s 265)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k)) :
    ∃ t, Ready e a t 273 ∧
      Segment e s t (advanceLog e a) (advanceData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+(k+1))) ∧
      t.regs.get .r10 = addr (a.count+(k+1)) := by
  let s265 := s
  have h265 : Ready e a s265 265 := h
  have b265 : s265.mem.read = s.mem.read := rfl
  generalize st265 : step i265 s265 = s269
  obtain ⟨pc265,l265,df265,m265,d265,r265⟩ := exec265 h265.live st265.symm
  have p265 := single ha h265 i265 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st265.symm (xs:=[]) rfl
  have h269 : Ready e a s269 269 := h265.move pc265 l265 df265 m265 .r9 (by simp [sysvCalleeSaved])
    r265 (by rw [r265 _ (by decide)];exact h265.slot)
  have x265 : s269.regs.get .r9 = addr (entryAt a (a.count+(k+1))) := by rw [d265,gr9];exact plusAddr (entryAt a (a.count+k)) (40) (entryAt a (a.count+(k+1))) (by unfold entryAt;omega)
  have b269 : s269.mem.read = s.mem.read := by rw [m265]
  generalize st269 : step i269 s269 = s273
  obtain ⟨pc269,l269,df269,m269,d269,r269⟩ := exec269 h269.live st269.symm
  have p269 := single ha h269 i269 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st269.symm (xs:=[]) rfl
  have h273 : Ready e a s273 273 := h269.move pc269 l269 df269 m269 .r10 (by simp [sysvCalleeSaved])
    r269 (by rw [r269 _ (by decide)];exact h269.slot)
  have x269 : s273.regs.get .r10 = addr (a.count+(k+1)) := by rw [d269,r265 .r10 (by decide),gr10];exact plusAddr (a.count+k) (1) (a.count+(k+1)) (by omega)
  have b273 : s273.mem.read = s.mem.read := by rw [m269];exact b269
  exact ⟨_,
    h273,
    (p265.join p269),
    b273,
    (by rw [r269 .rdi (by decide), r265 .rdi (by decide), grdi]),
    (by rw [r269 .rsi (by decide), r265 .rsi (by decide), grsi]),
    (by rw [r269 .rdx (by decide), r265 .rdx (by decide), grdx]),
    (by rw [r269 .rcx (by decide), r265 .rcx (by decide), grcx]),
    (by rw [r269 .r8 (by decide), r265 .r8 (by decide), gr8]),
    (by rw [r269 .r9 (by decide), x265]),
    x269⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
