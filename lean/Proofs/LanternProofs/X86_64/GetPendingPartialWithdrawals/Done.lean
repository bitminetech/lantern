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

def doneLog (e : Env) (_a : Args) : Log := [
    entry e 456 i456]

def doneData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runDone (ha : admitted e m a)
    (h : Ready e a s 456) :
    ∃ t, Ready e a t 458 ∧
      Segment e s t (doneLog e a) (doneData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (0) := by
  let s456 := s
  have h456 : Ready e a s456 456 := h
  have b456 : s456.mem.read = s.mem.read := rfl
  generalize st456 : step i456 s456 = s458
  obtain ⟨pc456,l456,df456,m456,d456,r456⟩ := exec456 h456.live st456.symm
  have p456 := single ha h456 i456 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st456.symm (xs:=[]) rfl
  have h458 : Ready e a s458 458 := h456.move pc456 l456 df456 m456 .rax (by simp [sysvCalleeSaved])
    r456 (by rw [r456 _ (by decide)];exact h456.slot)
  have x456 : s458.regs.get .rax = addr (0) := by exact d456
  have b458 : s458.mem.read = s.mem.read := by rw [m456]
  exact ⟨_,
    h458,
    p456,
    b458,
    x456⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
