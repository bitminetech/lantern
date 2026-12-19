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

def shortLog (e : Env) (_a : Args) : Log := [
    entry e 485 i485]

def shortData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runShort (ha : admitted e m a)
    (h : Ready e a s 485) :
    ∃ t, Ready e a t 490 ∧
      Segment e s t (shortLog e a) (shortData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (1) := by
  let s485 := s
  have h485 : Ready e a s485 485 := h
  have b485 : s485.mem.read = s.mem.read := rfl
  generalize st485 : step i485 s485 = s490
  obtain ⟨pc485,l485,df485,m485,d485,r485⟩ := exec485 h485.live st485.symm
  have p485 := single ha h485 i485 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st485.symm (xs:=[]) rfl
  have h490 : Ready e a s490 490 := h485.move pc485 l485 df485 m485 .rax (by simp [sysvCalleeSaved])
    r485 (by rw [r485 _ (by decide)];exact h485.slot)
  have x485 : s490.regs.get .rax = addr (1) := by exact d485
  have b490 : s490.mem.read = s.mem.read := by rw [m485]
  exact ⟨_,
    h490,
    p485,
    b490,
    x485⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
