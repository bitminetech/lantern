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

def doneLog (e : Env) (_a : Args) : Log := [
    entry e 482 i482]

def doneData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runDone (ha : admitted e m a)
    (h : Ready e a s 482) :
    ∃ t, Ready e a t 484 ∧
      Segment e s t (doneLog e a) (doneData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (0) := by
  let s482 := s
  have h482 : Ready e a s482 482 := h
  have b482 : s482.mem.read = s.mem.read := rfl
  generalize st482 : step i482 s482 = s484
  obtain ⟨pc482,l482,df482,m482,d482,r482⟩ := exec482 h482.live st482.symm
  have p482 := single ha h482 i482 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st482.symm (xs:=[]) rfl
  have h484 : Ready e a s484 484 := h482.move pc482 l482 df482 m482 .rax (by simp [sysvCalleeSaved])
    r482 (by rw [r482 _ (by decide)];exact h482.slot)
  have x482 : s484.regs.get .rax = addr (0) := by exact d482
  have b484 : s484.mem.read = s.mem.read := by rw [m482]
  exact ⟨_,
    h484,
    p482,
    b484,
    x482⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
