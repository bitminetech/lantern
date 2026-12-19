import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

def badLog (e : Env) (_a : Args) : Log := [
    entry e 497 i497]

def badData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBad (ha : admitted e m a)
    (h : Ready e a s 497) :
    ∃ t, Ready e a t 502 ∧
      Segment e s t (badLog e a) (badData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (31) := by
  let s497 := s
  have h497 : Ready e a s497 497 := h
  have b497 : s497.mem.read = s.mem.read := rfl
  generalize st497 : step i497 s497 = s502
  obtain ⟨pc497,l497,df497,m497,d497,r497⟩ := exec497 h497.live st497.symm
  have p497 := single ha h497 i497 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st497.symm (xs:=[]) rfl
  have h502 : Ready e a s502 502 := h497.move pc497 l497 df497 m497 .rax (by simp [sysvCalleeSaved])
    r497 (by rw [r497 _ (by decide)];exact h497.slot)
  have x497 : s502.regs.get .rax = addr (31) := by exact d497
  have b502 : s502.mem.read = s.mem.read := by rw [m497]
  exact ⟨_,
    h502,
    p497,
    b502,
    x497⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
