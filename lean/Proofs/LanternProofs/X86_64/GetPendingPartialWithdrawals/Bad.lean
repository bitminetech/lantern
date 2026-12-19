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

def badLog (e : Env) (_a : Args) : Log := [
    entry e 471 i471]

def badData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBad (ha : admitted e m a)
    (h : Ready e a s 471) :
    ∃ t, Ready e a t 476 ∧
      Segment e s t (badLog e a) (badData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (31) := by
  let s471 := s
  have h471 : Ready e a s471 471 := h
  have b471 : s471.mem.read = s.mem.read := rfl
  generalize st471 : step i471 s471 = s476
  obtain ⟨pc471,l471,df471,m471,d471,r471⟩ := exec471 h471.live st471.symm
  have p471 := single ha h471 i471 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st471.symm (xs:=[]) rfl
  have h476 : Ready e a s476 476 := h471.move pc471 l471 df471 m471 .rax (by simp [sysvCalleeSaved])
    r471 (by rw [r471 _ (by decide)];exact h471.slot)
  have x471 : s476.regs.get .rax = addr (31) := by exact d471
  have b476 : s476.mem.read = s.mem.read := by rw [m471]
  exact ⟨_,
    h476,
    p471,
    b476,
    x471⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
