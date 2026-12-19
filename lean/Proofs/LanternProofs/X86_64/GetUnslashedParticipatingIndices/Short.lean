import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.X86_64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetUnslashedParticipatingIndices
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def shortLog (e : Env) (_a : Args) : Log := [
    entry e 213 i213]

def shortData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runShort (ha : admitted e m a)
    (h : Ready e a s 213) :
    ∃ t, Ready e a t 218 ∧
      Segment e s t (shortLog e a) (shortData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (1) := by
  let s213 := s
  have h213 : Ready e a s213 213 := h
  have b213 : s213.mem.read = s.mem.read := rfl
  generalize st213 : step i213 s213 = s218
  obtain ⟨pc213,l213,df213,m213,d213,r213⟩ := exec213 h213.live st213.symm
  have p213 := single ha h213 i213 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st213.symm (xs:=[]) rfl
  have h218 : Ready e a s218 218 := h213.move pc213 l213 df213 m213 .rax (by simp [sysvCalleeSaved])
    r213 (by rw [r213 _ (by decide)];exact h213.slot)
  have x213 : s218.regs.get .rax = addr (1) := by exact d213
  have b218 : s218.mem.read = s.mem.read := by rw [m213]
  exact ⟨_,
    h218,
    p213,
    b218,
    x213⟩

end Lantern.Proofs.X86_64.GetUnslashedParticipatingIndices
