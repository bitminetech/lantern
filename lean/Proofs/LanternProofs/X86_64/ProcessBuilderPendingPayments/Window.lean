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
def windowLog (e : Env) (a : Args) : Log := [
    entry e 205 (i205 a.preset),
    entry e 210 i210,
    entry e 213 (i213 a.preset)]

def windowData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runWindow (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 205)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (entryAt a a.count))
    (gr10 : s.regs.get .r10 = addr (a.count))
    (gr8 : s.regs.get .r8 = addr (quorum a)) :
    ∃ t, Ready e a t 218 ∧
      Segment e s t (windowLog e a) (windowData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7*0)) ∧
      t.regs.get .rdx = addr (slots a-0) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+0)) ∧
      t.regs.get .r10 = addr (a.count+0) := by
  let s205 := s
  have h205 : Ready e a s205 205 := h
  have b205 : s205.mem.read = s.mem.read := rfl
  generalize st205 : step (i205 a.preset) s205 = s210
  obtain ⟨pc205,l205,df205,m205,d205,r205⟩ := exec205 a.preset h205.live st205.symm
  have p205 := single ha h205 (i205 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st205.symm (xs:=[]) rfl
  have h210 : Ready e a s210 210 := h205.move pc205 l205 df205 m205 .rsi (by simp [sysvCalleeSaved])
    r205 (by rw [r205 _ (by decide)];exact h205.slot)
  have x205 : s210.regs.get .rsi = addr (payOffset a.preset) := by rw [d205];generalize a.preset = pr;cases pr <;> rfl
  have b210 : s210.mem.read = s.mem.read := by rw [m205]
  generalize st210 : step i210 s210 = s213
  obtain ⟨pc210,l210,df210,m210,d210,r210⟩ := exec210 h210.live st210.symm
  have p210 := single ha h210 i210 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st210.symm (xs:=[]) rfl
  have h213 : Ready e a s213 213 := h210.move pc210 l210 df210 m210 .rsi (by simp [sysvCalleeSaved])
    r210 (by rw [r210 _ (by decide)];exact h210.slot)
  have x210 : s213.regs.get .rsi = addr (pay a (7*0)) := by rw [d210,x205,r205 .rdi (by decide),grdi];exact plusAddr (payOffset a.preset) (a.state) (pay a (7*0)) (by unfold pay;omega)
  have b213 : s213.mem.read = s.mem.read := by rw [m210];exact b210
  generalize st213 : step (i213 a.preset) s213 = s218
  obtain ⟨pc213,l213,df213,m213,d213,r213⟩ := exec213 a.preset h213.live st213.symm
  have p213 := single ha h213 (i213 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st213.symm (xs:=[]) rfl
  have h218 : Ready e a s218 218 := h213.move pc213 l213 df213 m213 .rdx (by simp [sysvCalleeSaved])
    r213 (by rw [r213 _ (by decide)];exact h213.slot)
  have x213 : s218.regs.get .rdx = addr (slots a) := by rw [d213];unfold slots;generalize a.preset = pr;cases pr <;> rfl
  have b218 : s218.mem.read = s.mem.read := by rw [m213];exact b213
  exact ⟨_,
    h218,
    ((p205.join p210).join p213),
    b218,
    (by rw [r213 .rdi (by decide), r210 .rdi (by decide), r205 .rdi (by decide), grdi]),
    (by rw [r213 .rsi (by decide), x210]),
    (by rw [x213] <;> rfl),
    (by rw [r213 .rcx (by decide), r210 .rcx (by decide), r205 .rcx (by decide), grcx]),
    (by rw [r213 .r8 (by decide), r210 .r8 (by decide), r205 .r8 (by decide), gr8]),
    (by rw [r213 .r9 (by decide),r210 .r9 (by decide),r205 .r9 (by decide),gr9] <;> rfl),
    (by rw [r213 .r10 (by decide),r210 .r10 (by decide),r205 .r10 (by decide),gr10] <;> rfl)⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
