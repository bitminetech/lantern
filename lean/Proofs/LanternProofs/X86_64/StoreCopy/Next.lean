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
def nextLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 237 i237,
    entry e 241 i241,
    entry e 245 i245]

def nextData (_e : Env) (_a : Args) (_idx : Nat) : List DataAccess := [
    ]


theorem runNext (ha : admitted e m a) (he : Entry m a)
    (_en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e a s 237)
    (gr10 : s.regs.get .r10 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (cell a idx))
    (grax : s.regs.get .rax = addr (0))
    (grcx : s.regs.get .rcx = addr (2^64-1)) :
    ∃ t, Ready e a t (if idx+1 < a.validators then 222 else 247) ∧
      Segment e s t (nextLog e a idx) (nextData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r10 = addr (a.validators-(idx+1)) ∧
      t.regs.get .rdi = addr (cell a (idx+1)) ∧
      t.regs.get .rax = addr (0) ∧
      t.regs.get .rcx = addr (2^64-1) := by
  let s237 := s
  have h237 : Ready e a s237 237 := h
  have b237 : s237.mem.read = s.mem.read := rfl
  generalize st237 : step i237 s237 = s241
  obtain ⟨pc237,l237,df237,m237,d237,r237⟩ := exec237 h237.live st237.symm
  have p237 := single ha h237 i237 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st237.symm (xs:=[]) rfl
  have h241 : Ready e a s241 241 := h237.move pc237 l237 df237 m237 .rdi (by simp [sysvCalleeSaved])
    r237 (by rw [r237 _ (by decide)];exact h237.slot)
  have x237 : s241.regs.get .rdi = addr (cell a (idx+1)) := by rw [d237,grdi];exact plusAddr _ 32 _ (by unfold cell StoreSize.validatorStride;omega)
  have b241 : s241.mem.read = s.mem.read := by rw [m237]
  generalize st241 : step i241 s241 = s245
  obtain ⟨pc241,l241,df241,m241,zf241,d241,r241⟩ := exec241 h241.live st241.symm
  have p241 := single ha h241 i241 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st241.symm (xs:=[]) rfl
  have h245 : Ready e a s245 245 := h241.move pc241 l241 df241 m241 .r10 (by simp [sysvCalleeSaved])
    r241 (by rw [r241 _ (by decide)];exact h241.slot)
  have x241 : s245.regs.get .r10 = addr (a.validators-(idx+1)) := by rw [d241,r237 .r10 (by decide),gr10,decLeft hi]
  have b245 : s245.mem.read = s.mem.read := by rw [m241];exact b241
  obtain ⟨s247,h247,p245,m245,r245⟩ := branch245 ha h245 (idx+1 < a.validators) (by
      simp only [Cc.eval,zf241];rw [← d241,x241];rw [Bool.not_eq_true',beq_eq_false_iff_ne];exact nonzero hi (by have := bounds he;omega))
  have b247 : s247.mem.read = s.mem.read := by rw [m245];exact b245
  exact ⟨_,
    h247,
    ((p237.join p241).join p245),
    b247,
    (by rw [r245, x241]),
    (by rw [r245, r241 .rdi (by decide), x237]),
    (by rw [r245, r241 .rax (by decide), r237 .rax (by decide), grax]),
    (by rw [r245, r241 .rcx (by decide), r237 .rcx (by decide), grcx])⟩

end Lantern.Proofs.X86_64.StoreCopy
