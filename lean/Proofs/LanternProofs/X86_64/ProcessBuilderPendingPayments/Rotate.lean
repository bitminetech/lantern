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
def rotateLog (e : Env) (_a : Args) : Log := [
    entry e 318 i318,
    entry e 322 i322,
    entry e 326 i326,
    entry e 330 i330,
    entry e 333 i333]

def rotateData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runRotate (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < 7*slots a)
    (h : Ready e a s 318)
    (grdi : s.regs.get .rdi = addr (pay a idx))
    (grsi : s.regs.get .rsi = addr (pay a (7*slots a + idx)))
    (grdx : s.regs.get .rdx = addr (7*slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (0)) :
    ∃ t, Ready e a t (if idx+1 < 7*slots a then 309 else 335) ∧
      Segment e s t (rotateLog e a) (rotateData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (pay a (idx+1)) ∧
      t.regs.get .rsi = addr (pay a (7*slots a+(idx+1))) ∧
      t.regs.get .rdx = addr (7*slots a-(idx+1)) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (0) := by
  let s318 := s
  have h318 : Ready e a s318 318 := h
  have b318 : s318.mem.read = s.mem.read := rfl
  generalize st318 : step i318 s318 = s322
  obtain ⟨pc318,l318,df318,m318,d318,r318⟩ := exec318 h318.live st318.symm
  have p318 := single ha h318 i318 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st318.symm (xs:=[]) rfl
  have h322 : Ready e a s322 322 := h318.move pc318 l318 df318 m318 .rsi (by simp [sysvCalleeSaved])
    r318 (by rw [r318 _ (by decide)];exact h318.slot)
  have x318 : s322.regs.get .rsi = addr (pay a (7*slots a+(idx+1))) := by rw [d318,grsi];exact plusAddr (pay a (7*slots a + idx)) (8) (pay a (7*slots a+(idx+1))) (by unfold pay;omega)
  have b322 : s322.mem.read = s.mem.read := by rw [m318]
  generalize st322 : step i322 s322 = s326
  obtain ⟨pc322,l322,df322,m322,d322,r322⟩ := exec322 h322.live st322.symm
  have p322 := single ha h322 i322 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st322.symm (xs:=[]) rfl
  have h326 : Ready e a s326 326 := h322.move pc322 l322 df322 m322 .rdi (by simp [sysvCalleeSaved])
    r322 (by rw [r322 _ (by decide)];exact h322.slot)
  have x322 : s326.regs.get .rdi = addr (pay a (idx+1)) := by rw [d322,r318 .rdi (by decide),grdi];exact plusAddr (pay a idx) (8) (pay a (idx+1)) (by unfold pay;omega)
  have b326 : s326.mem.read = s.mem.read := by rw [m322];exact b322
  generalize st326 : step i326 s326 = s330
  obtain ⟨pc326,l326,df326,m326,d326,r326⟩ := exec326 h326.live st326.symm
  have p326 := single ha h326 i326 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st326.symm (xs:=[]) rfl
  have h330 : Ready e a s330 330 := h326.move pc326 l326 df326 m326 .rdx (by simp [sysvCalleeSaved])
    r326 (by rw [r326 _ (by decide)];exact h326.slot)
  have x326 : s330.regs.get .rdx = addr (7*slots a-(idx+1)) := by rw [d326,r322 .rdx (by decide),r318 .rdx (by decide),grdx,decLeft hi]
  have b330 : s330.mem.read = s.mem.read := by rw [m326];exact b326
  generalize st330 : step i330 s330 = s333
  obtain ⟨pc330,l330,df330,m330,zf330,r330⟩ := exec330 h330.live st330.symm
  have p330 := single ha h330 i330 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st330.symm (xs:=[]) rfl
  have h333 : Ready e a s333 333 := h330.store pc330 l330 df330 r330 (by unfold Frame;rw [m330];exact h330.frame) rfl
  have b333 : s333.mem.read = s.mem.read := by rw [m330];exact b330
  obtain ⟨s335,h335,p333,m333,r333⟩ := branch333 ha h333 (idx+1 < 7*slots a) (by
      simp only [Cc.eval,zf330];rw [x326];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact nonzero hi (by have := slotBounds a;omega))
  have b335 : s335.mem.read = s.mem.read := by rw [m333];exact b333
  exact ⟨_,
    h335,
    ((((p318.join p322).join p326).join p330).join p333),
    b335,
    (by rw [r333, r330, r326 .rdi (by decide), x322]),
    (by rw [r333, r330, r326 .rsi (by decide), r322 .rsi (by decide), x318]),
    (by rw [r333, r330, x326]),
    (by rw [r333, r330, r326 .rcx (by decide), r322 .rcx (by decide), r318 .rcx (by decide), grcx]),
    (by rw [r333, r330, r326 .r8 (by decide), r322 .r8 (by decide), r318 .r8 (by decide), gr8])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
