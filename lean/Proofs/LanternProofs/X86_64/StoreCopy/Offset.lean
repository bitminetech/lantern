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
def offsetLog (e : Env) (_a : Args) : Log := [
    entry e 53 i53,
    entry e 59 i59]

def offsetData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runOffset (ha : admitted e m a) (_he : Entry m a)
    (small : allocated a < 2^64)
    (h : Ready e a s 53)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (grax : s.regs.get .rax = addr (allocated a)) :
    ∃ t, Ready e a t (if 2^64 ≤ offsetOf a then 250 else 65) ∧
      Segment e s t (offsetLog e a) (offsetData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .rax = addr (offsetOf a) := by
  let s53 := s
  have h53 : Ready e a s53 53 := h
  have b53 : s53.mem.read = s.mem.read := rfl
  generalize st53 : step i53 s53 = s59
  obtain ⟨pc53,l53,df53,m53,cf53,d53,r53⟩ := exec53 h53.live st53.symm
  have p53 := single ha h53 i53 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st53.symm (xs:=[]) rfl
  have h59 : Ready e a s59 59 := h53.move pc53 l53 df53 m53 .rax (by simp [sysvCalleeSaved])
    r53 (by rw [r53 _ (by decide)];exact h53.slot)
  have x53 : s59.regs.get .rax = addr (offsetOf a) := by rw [d53,grax];exact plusAddr _ 2224 _ rfl
  have b59 : s59.mem.read = s.mem.read := by rw [m53]
  obtain ⟨s65,h65,p59,m59,r59⟩ := branch59 ha h59 (2^64 ≤ offsetOf a) (by
      simp only [Cc.eval,cf53,decide_eq_true_eq];rw [grax,addrVal small];rfl)
  have b65 : s65.mem.read = s.mem.read := by rw [m59];exact b59
  exact ⟨_,
    h65,
    (p53.join p59),
    b65,
    (by rw [r59, r53 .r9 (by decide), gr9]),
    (by rw [r59, r53 .r8 (by decide), gr8]),
    (by rw [r59, r53 .r10 (by decide), gr10]),
    (by rw [r59, x53])⟩

end Lantern.Proofs.X86_64.StoreCopy
