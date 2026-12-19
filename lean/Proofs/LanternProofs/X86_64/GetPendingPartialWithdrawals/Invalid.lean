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

def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 465 i465]

def invalidData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runInvalid (ha : admitted e m a)
    (h : Ready e a s 465) :
    ∃ t, Ready e a t 470 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (13) := by
  let s465 := s
  have h465 : Ready e a s465 465 := h
  have b465 : s465.mem.read = s.mem.read := rfl
  generalize st465 : step i465 s465 = s470
  obtain ⟨pc465,l465,df465,m465,d465,r465⟩ := exec465 h465.live st465.symm
  have p465 := single ha h465 i465 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st465.symm (xs:=[]) rfl
  have h470 : Ready e a s470 470 := h465.move pc465 l465 df465 m465 .rax (by simp [sysvCalleeSaved])
    r465 (by rw [r465 _ (by decide)];exact h465.slot)
  have x465 : s470.regs.get .rax = addr (13) := by exact d465
  have b470 : s470.mem.read = s.mem.read := by rw [m465]
  exact ⟨_,
    h470,
    p465,
    b470,
    x465⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
