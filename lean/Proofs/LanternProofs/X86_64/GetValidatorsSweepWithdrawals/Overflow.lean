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

def overflowLog (e : Env) (_a : Args) : Log := [
    entry e 503 i503]

def overflowData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runOverflow (ha : admitted e m a)
    (h : Ready e a s 503) :
    ∃ t, Ready e a t 508 ∧
      Segment e s t (overflowLog e a) (overflowData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (4) := by
  let s503 := s
  have h503 : Ready e a s503 503 := h
  have b503 : s503.mem.read = s.mem.read := rfl
  generalize st503 : step i503 s503 = s508
  obtain ⟨pc503,l503,df503,m503,d503,r503⟩ := exec503 h503.live st503.symm
  have p503 := single ha h503 i503 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st503.symm (xs:=[]) rfl
  have h508 : Ready e a s508 508 := h503.move pc503 l503 df503 m503 .rax (by simp [sysvCalleeSaved])
    r503 (by rw [r503 _ (by decide)];exact h503.slot)
  have x503 : s508.regs.get .rax = addr (4) := by exact d503
  have b508 : s508.mem.read = s.mem.read := by rw [m503]
  exact ⟨_,
    h508,
    p503,
    b508,
    x503⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
