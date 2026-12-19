import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.X86_64.AddValidatorToRegistry.Scalar10
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Octet

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

open Lantern.Reference.ForkDataRoot (Wrote)

def pathSmallLog (e : Env) (_a : Args) : Log := [
    entry e 471 i471]

def pathSmallData (_e : Env) (_a : Args) : List DataAccess := [
    ]

theorem runSmall (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 471)
    (orig : s.mem.read = m) :
    ∃ t, Ready e a t 476 ∧
      Segment e s t (pathSmallLog e a) (pathSmallData e a) ∧
      t.mem.read = m ∧
      t.regs.get .rax = addr (1) := by
  let s0 := s
  have h0 : Ready e a s0 471 := h
  have b0 : s0.mem.read = m := orig
  generalize st0 : step i471 s0 = s1
  obtain ⟨pc0,l0,df0,m0,d0,r0⟩ := exec471 h0.live st0.symm
  have p0 := single ha h0 i471 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st0.symm
    (xs:=[]) rfl
  have h1 : Ready e a s1 476 := h0.move pc0 l0 df0 m0 .rax (by simp [sysvCalleeSaved])
    r0 (by rw [r0 _ (by decide)];exact h0.slot)
  have x0 : s1.regs.get .rax = addr (1) := by rw [d0];rfl
  have b1 : s1.mem.read = m := by rw [m0];exact b0
  exact ⟨_,
    h1,
    p0,
    b1,
    by rw [x0]⟩

end Lantern.Proofs.X86_64.AddValidatorToRegistry
