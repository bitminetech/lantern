import LanternProofs.PayloadIndexArithmetic
import LanternProofs.X86_64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def tailLog (e : Env) (_a : Args) : Log := [
    entry e 241 i241,
    entry e 244 i244]

def tailData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runTail (ha : admitted e m a)
    (h : Ready e a s 241)
    (grdi : s.regs.get .rdi = addr (a.out+168))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 248 ∧
      Segment e s t (tailLog e a) (tailData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.out+168) ∧
      t.regs.get .rsi = addr (a.out+16) := by
  let s241 := s
  have h241 : Ready e a s241 241 := h
  have b241 : s241.mem.read = s.mem.read := rfl
  generalize st241 : step i241 s241 = s244
  obtain ⟨pc241,l241,df241,m241,d241,r241⟩ := exec241 h241.live st241.symm
  have p241 := single ha h241 i241 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st241.symm (xs:=[]) rfl
  have h244 : Ready e a s244 244 := h241.move pc241 l241 df241 m241 .rsi (by simp [sysvCalleeSaved])
    r241 (by rw [r241 _ (by decide)];exact h241.slot)
  have x241 : s244.regs.get .rsi = addr (a.out) := by rw [d241,grcx]
  have b244 : s244.mem.read = s.mem.read := by rw [m241]
  generalize st244 : step i244 s244 = s248
  obtain ⟨pc244,l244,df244,m244,d244,r244⟩ := exec244 h244.live st244.symm
  have p244 := single ha h244 i244 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st244.symm (xs:=[]) rfl
  have h248 : Ready e a s248 248 := h244.move pc244 l244 df244 m244 .rsi (by simp [sysvCalleeSaved])
    r244 (by rw [r244 _ (by decide)];exact h244.slot)
  have x244 : s248.regs.get .rsi = addr (a.out+16) := by rw [d244,x241];exact plusAddr _ 16 _ rfl
  have b248 : s248.mem.read = s.mem.read := by rw [m244];exact b244
  exact ⟨_,
    h248,
    (p241.join p244),
    b248,
    (by rw [r244 .rdi (by decide), r241 .rdi (by decide), grdi]),
    x244⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
