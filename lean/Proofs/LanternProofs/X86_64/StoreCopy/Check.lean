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
def checkLog (e : Env) (_a : Args) : Log := [
    entry e 205 i205,
    entry e 208 i208]

def checkData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e a s 205)
    (gr10 : s.regs.get .r10 = addr (a.validators-a.count))
    (grdi : s.regs.get .rdi = addr (cell a a.count)) :
    ∃ t, Ready e a t (if a.count = a.validators then 247 else 210) ∧
      Segment e s t (checkLog e a) (checkData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r10 = addr (a.validators-a.count) ∧
      t.regs.get .rdi = addr (cell a a.count) := by
  let s205 := s
  have h205 : Ready e a s205 205 := h
  have b205 : s205.mem.read = s.mem.read := rfl
  generalize st205 : step i205 s205 = s208
  obtain ⟨pc205,l205,df205,m205,zf205,r205⟩ := exec205 h205.live st205.symm
  have p205 := single ha h205 i205 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st205.symm (xs:=[]) rfl
  have h208 : Ready e a s208 208 := h205.store pc205 l205 df205 r205 (by unfold Frame;rw [m205];exact h205.frame) rfl
  have b208 : s208.mem.read = s.mem.read := by rw [m205]
  obtain ⟨s210,h210,p208,m208,r208⟩ := branch208 ha h208 (a.count = a.validators) (by
      simp only [Cc.eval,zf205];rw [gr10];rw [beq_iff_eq];exact more he en)
  have b210 : s210.mem.read = s.mem.read := by rw [m208];exact b208
  exact ⟨_,
    h210,
    (p205.join p208),
    b210,
    (by rw [r208, r205, gr10]),
    (by rw [r208, r205, grdi])⟩

end Lantern.Proofs.X86_64.StoreCopy
