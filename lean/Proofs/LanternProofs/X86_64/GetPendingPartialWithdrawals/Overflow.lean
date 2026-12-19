import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)

def overflowLog (e : Env) (_a : Args) : Log := [
    entry e 477 i477]

def overflowData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runOverflow (ha : admitted e m a)
    (h : Ready e a s 477) :
    ∃ t, Ready e a t 482 ∧
      Segment e s t (overflowLog e a) (overflowData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (4) := by
  let s477 := s
  have h477 : Ready e a s477 477 := h
  have b477 : s477.mem.read = s.mem.read := rfl
  generalize st477 : step i477 s477 = s482
  obtain ⟨pc477,l477,df477,m477,d477,r477⟩ := exec477 h477.live st477.symm
  have p477 := single ha h477 i477 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st477.symm (xs:=[]) rfl
  have h482 : Ready e a s482 482 := h477.move pc477 l477 df477 m477 .rax (by simp [sysvCalleeSaved])
    r477 (by rw [r477 _ (by decide)];exact h477.slot)
  have x477 : s482.regs.get .rax = addr (4) := by exact d477
  have b482 : s482.mem.read = s.mem.read := by rw [m477]
  exact ⟨_,
    h482,
    p477,
    b482,
    x477⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
