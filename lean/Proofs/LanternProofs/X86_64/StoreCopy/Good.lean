import LanternProofs.StoreResizeArithmetic
import LanternProofs.X86_64.StoreCopy.CpuLemmas

namespace Lantern.Proofs.X86_64.StoreCopy

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.StoreCopy
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def goodLog (e : Env) (_a : Args) : Log := [
    entry e 247 i247]

def goodData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runGood (ha : admitted e m a)
    (h : Ready e a s 247) :
    ∃ t, Ready e a t 249 ∧
      Segment e s t (goodLog e a) (goodData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (0) := by
  let s247 := s
  have h247 : Ready e a s247 247 := h
  have b247 : s247.mem.read = s.mem.read := rfl
  generalize st247 : step i247 s247 = s249
  obtain ⟨pc247,l247,df247,m247,d247,r247⟩ := exec247 h247.live st247.symm
  have p247 := single ha h247 i247 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st247.symm (xs:=[]) rfl
  have h249 : Ready e a s249 249 := h247.move pc247 l247 df247 m247 .rax (by simp [sysvCalleeSaved])
    r247 (by rw [r247 _ (by decide)];exact h247.slot)
  have x247 : s249.regs.get .rax = addr (0) := by exact d247
  have b249 : s249.mem.read = s.mem.read := by rw [m247]
  exact ⟨_,
    h249,
    p247,
    b249,
    x247⟩

end Lantern.Proofs.X86_64.StoreCopy
