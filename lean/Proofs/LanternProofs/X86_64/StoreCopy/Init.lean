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
def initLog (e : Env) (_a : Args) : Log := [
    entry e 210 i210,
    entry e 215 i215]

def initData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runInit (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a s 210)
    (gr10 : s.regs.get .r10 = addr (a.validators-a.count))
    (grdi : s.regs.get .rdi = addr (cell a a.count)) :
    ∃ t, Ready e a t 222 ∧
      Segment e s t (initLog e a) (initData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r10 = addr (a.validators-a.count) ∧
      t.regs.get .rdi = addr (cell a a.count) ∧
      t.regs.get .rax = addr (0) ∧
      t.regs.get .rcx = addr (2^64-1) := by
  let s210 := s
  have h210 : Ready e a s210 210 := h
  have b210 : s210.mem.read = s.mem.read := rfl
  generalize st210 : step i210 s210 = s215
  obtain ⟨pc210,l210,df210,m210,d210,r210⟩ := exec210 h210.live st210.symm
  have p210 := single ha h210 i210 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st210.symm (xs:=[]) rfl
  have h215 : Ready e a s215 215 := h210.move pc210 l210 df210 m210 .rax (by simp [sysvCalleeSaved])
    r210 (by rw [r210 _ (by decide)];exact h210.slot)
  have x210 : s215.regs.get .rax = addr (0) := by exact d210
  have b215 : s215.mem.read = s.mem.read := by rw [m210]
  generalize st215 : step i215 s215 = s222
  obtain ⟨pc215,l215,df215,m215,d215,r215⟩ := exec215 h215.live st215.symm
  have p215 := single ha h215 i215 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st215.symm (xs:=[]) rfl
  have h222 : Ready e a s222 222 := h215.move pc215 l215 df215 m215 .rcx (by simp [sysvCalleeSaved])
    r215 (by rw [r215 _ (by decide)];exact h215.slot)
  have x215 : s222.regs.get .rcx = addr (18446744073709551615) := by exact d215
  have b222 : s222.mem.read = s.mem.read := by rw [m215];exact b215
  exact ⟨_,
    h222,
    (p210.join p215),
    b222,
    (by rw [r215 .r10 (by decide), r210 .r10 (by decide), gr10]),
    (by rw [r215 .rdi (by decide), r210 .rdi (by decide), grdi]),
    (by rw [r215 .rax (by decide), x210]),
    (by rw [x215])⟩

end Lantern.Proofs.X86_64.StoreCopy
