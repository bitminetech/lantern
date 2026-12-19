import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.X86_64.ProcessBuilderExitRequest.Extra

namespace Lantern.Proofs.X86_64.ProcessBuilderExitRequest

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderExitRequest
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def validLog (e : Env) (_a : Args) : Log := [
    entry e 229 i229,
    entry e 231 i231]

def validData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runValid (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.valid))
    (h : Ready e a s 229)
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t 234 ∧
      Segment e s t (validLog e a) (validData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (0) ∧
      t.regs.get .rax = addr (0) := by
  let s229 := s
  have h229 : Ready e a s229 229 := h
  have b229 : s229.mem.read = s.mem.read := rfl
  generalize st229 : step i229 s229 = s231
  obtain ⟨pc229,l229,df229,m229,d229,r229⟩ := exec229 h229.live st229.symm
  have p229 := single ha h229 i229 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st229.symm (xs:=[]) rfl
  have h231 : Ready e a s231 231 := h229.move pc229 l229 df229 m229 .rax (by simp [sysvCalleeSaved])
    r229 (by rw [r229 _ (by decide)];exact h229.slot)
  have x229 : s231.regs.get .rax = addr (0) := by exact d229
  have b231 : s231.mem.read = s.mem.read := by rw [m229]
  generalize st231 : step i231 s231 = s234
  obtain ⟨pc231,l231,df231,m231,r231⟩ := exec231 h231.live st231.symm
  have loc231 : s231.regs.get .r8 = addr (a.out) := by rw [r229 .r8 (by decide),gr8]
  erw [loc231] at m231
  have p231 := single ha h231 i231 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st231.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i231,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc231)
  obtain ⟨fr231,data231,same231⟩ := publish (t:=s234) h231.frame (outSpan he).fit
    (outSpan he).wr (n:=0) (by decide) (by rw [m231,x229])
  have wr231 : Wrote s231.mem.read s234.mem.read (a.out) 8 (0) := ⟨data231.2,same231⟩
  have h234 : Ready e a s234 234 := h231.store pc231 l231 df231 r231 fr231 rfl
  rw [b231] at wr231
  have b234 := wr231
  exact ⟨_,
    h234,
    (p229.join p231),
    b234,
    (by rw [r231, x229])⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
