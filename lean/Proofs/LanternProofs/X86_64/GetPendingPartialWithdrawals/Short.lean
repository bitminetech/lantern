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

def shortLog (e : Env) (_a : Args) : Log := [
    entry e 459 i459]

def shortData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runShort (ha : admitted e m a)
    (h : Ready e a s 459) :
    ∃ t, Ready e a t 464 ∧
      Segment e s t (shortLog e a) (shortData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (1) := by
  let s459 := s
  have h459 : Ready e a s459 459 := h
  have b459 : s459.mem.read = s.mem.read := rfl
  generalize st459 : step i459 s459 = s464
  obtain ⟨pc459,l459,df459,m459,d459,r459⟩ := exec459 h459.live st459.symm
  have p459 := single ha h459 i459 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st459.symm (xs:=[]) rfl
  have h464 : Ready e a s464 464 := h459.move pc459 l459 df459 m459 .rax (by simp [sysvCalleeSaved])
    r459 (by rw [r459 _ (by decide)];exact h459.slot)
  have x459 : s464.regs.get .rax = addr (1) := by exact d459
  have b464 : s464.mem.read = s.mem.read := by rw [m459]
  exact ⟨_,
    h464,
    p459,
    b464,
    x459⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
