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

def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 491 i491]

def invalidData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e a s 491) :
    ∃ t, Ready e a t 496 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (13) := by
  let s491 := s
  have h491 : Ready e a s491 491 := h
  have b491 : s491.mem.read = s.mem.read := rfl
  generalize st491 : step i491 s491 = s496
  obtain ⟨pc491,l491,df491,m491,d491,r491⟩ := exec491 h491.live st491.symm
  have p491 := single ha h491 i491 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st491.symm (xs:=[]) rfl
  have h496 : Ready e a s496 496 := h491.move pc491 l491 df491 m491 .rax (by simp [sysvCalleeSaved])
    r491 (by rw [r491 _ (by decide)];exact h491.slot)
  have x491 : s496.regs.get .rax = addr (13) := by exact d491
  have b496 : s496.mem.read = s.mem.read := by rw [m491]
  exact ⟨_,
    h496,
    p491,
    b496,
    x491⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
