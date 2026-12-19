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
def bumpLog (e : Env) (_a : Args) : Log := [
    entry e 273 i273,
    entry e 277 i277,
    entry e 281 i281,
    entry e 284 i284]

def bumpData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBump (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < slots a)
    (h : Ready e a s 273)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k)) :
    ∃ t, Ready e a t (if idx+1 < slots a then 218 else 286) ∧
      Segment e s t (bumpLog e a) (bumpData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7*(idx+1))) ∧
      t.regs.get .rdx = addr (slots a-(idx+1)) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) := by
  let s273 := s
  have h273 : Ready e a s273 273 := h
  have b273 : s273.mem.read = s.mem.read := rfl
  generalize st273 : step i273 s273 = s277
  obtain ⟨pc273,l273,df273,m273,d273,r273⟩ := exec273 h273.live st273.symm
  have p273 := single ha h273 i273 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st273.symm (xs:=[]) rfl
  have h277 : Ready e a s277 277 := h273.move pc273 l273 df273 m273 .rsi (by simp [sysvCalleeSaved])
    r273 (by rw [r273 _ (by decide)];exact h273.slot)
  have x273 : s277.regs.get .rsi = addr (pay a (7*(idx+1))) := by rw [d273,grsi];exact plusAddr (pay a (7 * idx)) (56) (pay a (7*(idx+1))) (by unfold pay;omega)
  have b277 : s277.mem.read = s.mem.read := by rw [m273]
  generalize st277 : step i277 s277 = s281
  obtain ⟨pc277,l277,df277,m277,d277,r277⟩ := exec277 h277.live st277.symm
  have p277 := single ha h277 i277 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st277.symm (xs:=[]) rfl
  have h281 : Ready e a s281 281 := h277.move pc277 l277 df277 m277 .rdx (by simp [sysvCalleeSaved])
    r277 (by rw [r277 _ (by decide)];exact h277.slot)
  have x277 : s281.regs.get .rdx = addr (slots a-(idx+1)) := by rw [d277,r273 .rdx (by decide),grdx,decLeft hi]
  have b281 : s281.mem.read = s.mem.read := by rw [m277];exact b277
  generalize st281 : step i281 s281 = s284
  obtain ⟨pc281,l281,df281,m281,zf281,r281⟩ := exec281 h281.live st281.symm
  have p281 := single ha h281 i281 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st281.symm (xs:=[]) rfl
  have h284 : Ready e a s284 284 := h281.store pc281 l281 df281 r281 (by unfold Frame;rw [m281];exact h281.frame) rfl
  have b284 : s284.mem.read = s.mem.read := by rw [m281];exact b281
  obtain ⟨s286,h286,p284,m284,r284⟩ := branch284 ha h284 (idx+1 < slots a) (by
      simp only [Cc.eval,zf281];rw [x277];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact nonzero hi (by have := slotBounds a;omega))
  have b286 : s286.mem.read = s.mem.read := by rw [m284];exact b284
  exact ⟨_,
    h286,
    (((p273.join p277).join p281).join p284),
    b286,
    (by rw [r284, r281, r277 .rdi (by decide), r273 .rdi (by decide), grdi]),
    (by rw [r284, r281, r277 .rsi (by decide), x273]),
    (by rw [r284, r281, x277]),
    (by rw [r284, r281, r277 .rcx (by decide), r273 .rcx (by decide), grcx]),
    (by rw [r284, r281, r277 .r8 (by decide), r273 .r8 (by decide), gr8]),
    (by rw [r284, r281, r277 .r9 (by decide), r273 .r9 (by decide), gr9]),
    (by rw [r284, r281, r277 .r10 (by decide), r273 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
