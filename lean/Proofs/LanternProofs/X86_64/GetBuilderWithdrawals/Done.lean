import LanternProofs.GetBuilderWithdrawals
import LanternProofs.X86_64.GetBuilderWithdrawals.Branches

namespace Lantern.Proofs.X86_64.GetBuilderWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuilderWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}

def doneLog (e : Env) (_a : Args) : Log := [
    entry e 182 i182]

def doneData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runDone (ha : admitted e m a)
    (h : Ready e a s 182) (orig : Bank m a (total a) s.mem.read) :
    ∃ t, Ready e a t 184 ∧
      Segment e s t (doneLog e a) (doneData e a) ∧
      Bank m a (total a) t.mem.read ∧
      t.regs.get .rax = addr (0) := by
  let s182 := s
  have h182 : Ready e a s182 182 := h
  have b182 : Bank m a (total a) s182.mem.read := orig
  generalize st182 : step i182 s182 = s184
  obtain ⟨pc182,l182,df182,m182,d182,r182⟩ := exec182 h182.live st182.symm
  have p182 := single ha h182 i182 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st182.symm (xs:=[]) rfl
  have h184 : Ready e a s184 184 := h182.move pc182 l182 df182 m182 .rax (by simp [sysvCalleeSaved])
    r182 (by rw [r182 _ (by decide)];exact h182.slot)
  have x182 : s184.regs.get .rax = addr (0) := by exact d182
  have b184 : Bank m a (total a) s184.mem.read := by rw [m182];exact b182
  exact ⟨_,
    h184,
    p182,
    b184,
    x182⟩

end Lantern.Proofs.X86_64.GetBuilderWithdrawals
