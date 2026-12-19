import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.X86_64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessInactivityUpdates
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def shortLog (e : Env) (_a : Args) : Log := [
    entry e 269 i269]

def shortData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runShort (ha : admitted e m a)
    (h : Ready e a s 269) :
    ∃ t, Ready e a t 274 ∧
      Segment e s t (shortLog e a) (shortData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (1) := by
  let s269 := s
  have h269 : Ready e a s269 269 := h
  have b269 : s269.mem.read = s.mem.read := rfl
  generalize st269 : step i269 s269 = s274
  obtain ⟨pc269,l269,df269,m269,d269,r269⟩ := exec269 h269.live st269.symm
  have p269 := single ha h269 i269 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st269.symm (xs:=[]) rfl
  have h274 : Ready e a s274 274 := h269.move pc269 l269 df269 m269 .rax (by simp [sysvCalleeSaved])
    r269 (by rw [r269 _ (by decide)];exact h269.slot)
  have x269 : s274.regs.get .rax = addr (1) := by exact d269
  have b274 : s274.mem.read = s.mem.read := by rw [m269]
  exact ⟨_,
    h274,
    p269,
    b274,
    x269⟩

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
