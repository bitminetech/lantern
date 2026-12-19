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
def badLog (e : Env) (_a : Args) : Log := [
    entry e 250 i250]

def badData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runBad (ha : admitted e m a)
    (h : Ready e a s 250) :
    ∃ t, Ready e a t 255 ∧
      Segment e s t (badLog e a) (badData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rax = addr (1) := by
  let s250 := s
  have h250 : Ready e a s250 250 := h
  have b250 : s250.mem.read = s.mem.read := rfl
  generalize st250 : step i250 s250 = s255
  obtain ⟨pc250,l250,df250,m250,d250,r250⟩ := exec250 h250.live st250.symm
  have p250 := single ha h250 i250 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st250.symm (xs:=[]) rfl
  have h255 : Ready e a s255 255 := h250.move pc250 l250 df250 m250 .rax (by simp [sysvCalleeSaved])
    r250 (by rw [r250 _ (by decide)];exact h250.slot)
  have x250 : s255.regs.get .rax = addr (1) := by exact d250
  have b255 : s255.mem.read = s.mem.read := by rw [m250]
  exact ⟨_,
    h255,
    p250,
    b255,
    x250⟩

end Lantern.Proofs.X86_64.StoreCopy
