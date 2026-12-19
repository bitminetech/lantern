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
def shortLog (e : Env) (_a : Args) : Log := [
    entry e 352 i352]

def shortData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runShort (ha : admitted e m a)
    (h : Ready e a s 352) :
    ∃ t, Ready e a t 357 ∧
      Segment e s t (shortLog e a) (shortData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (1) := by
  let s352 := s
  have h352 : Ready e a s352 352 := h
  have b352 : s352.mem.read = s.mem.read := rfl
  generalize st352 : step i352 s352 = s357
  obtain ⟨pc352,l352,df352,m352,d352,r352⟩ := exec352 h352.live st352.symm
  have p352 := single ha h352 i352 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st352.symm (xs:=[]) rfl
  have h357 : Ready e a s357 357 := h352.move pc352 l352 df352 m352 .rax (by simp [sysvCalleeSaved])
    r352 (by rw [r352 _ (by decide)];exact h352.slot)
  have x352 : s357.regs.get .rax = addr (1) := by exact d352
  have b357 : s357.mem.read = s.mem.read := by rw [m352]
  exact ⟨_,
    h357,
    p352,
    b357,
    x352⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
