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

def invalidLog (e : Env) (_a : Args) : Log := [
    entry e 235 i235,
    entry e 240 i240,
    entry e 243 i243]

def invalidData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runInvalid (ha : admitted e m a) (he : Entry m a)
    (_hp : permitted a (.invalid))
    (_orig : s.mem.read = m)
    (h : Ready e a s 235)
    (gr8 : s.regs.get .r8 = addr (a.out)) :
    ∃ t, Ready e a t 245 ∧
      Segment e s t (invalidLog e a) (invalidData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (4) ∧
      t.regs.get .rax = addr (0) := by
  let s235 := s
  have h235 : Ready e a s235 235 := h
  have b235 : s235.mem.read = s.mem.read := rfl
  generalize st235 : step i235 s235 = s240
  obtain ⟨pc235,l235,df235,m235,d235,r235⟩ := exec235 h235.live st235.symm
  have p235 := single ha h235 i235 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st235.symm (xs:=[]) rfl
  have h240 : Ready e a s240 240 := h235.move pc235 l235 df235 m235 .rax (by simp [sysvCalleeSaved])
    r235 (by rw [r235 _ (by decide)];exact h235.slot)
  have x235 : s240.regs.get .rax = addr (4) := by exact d235
  have b240 : s240.mem.read = s.mem.read := by rw [m235]
  generalize st240 : step i240 s240 = s243
  obtain ⟨pc240,l240,df240,m240,r240⟩ := exec240 h240.live st240.symm
  have loc240 : s240.regs.get .r8 = addr (a.out) := by rw [r235 .r8 (by decide),gr8]
  erw [loc240] at m240
  have p240 := single ha h240 i240 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st240.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i240,Ea.addr,Ea.offset,Scale.toVal,rd,wr,Size.bytes];exact loc240)
  obtain ⟨fr240,data240,same240⟩ := publish (t:=s243) h240.frame (outSpan he).fit
    (outSpan he).wr (n:=4) (by decide) (by rw [m240,x235])
  have wr240 : Wrote s240.mem.read s243.mem.read (a.out) 8 (4) := ⟨data240.2,same240⟩
  have h243 : Ready e a s243 243 := h240.store pc240 l240 df240 r240 fr240 rfl
  rw [b240] at wr240
  have b243 := wr240
  generalize st243 : step i243 s243 = s245
  obtain ⟨pc243,l243,df243,m243,d243,r243⟩ := exec243 h243.live st243.symm
  have p243 := single ha h243 i243 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st243.symm (xs:=[]) rfl
  have h245 : Ready e a s245 245 := h243.move pc243 l243 df243 m243 .rax (by simp [sysvCalleeSaved])
    r243 (by rw [r243 _ (by decide)];exact h243.slot)
  have x243 : s245.regs.get .rax = addr (0) := by exact d243
  have b245 : Wrote s.mem.read s245.mem.read (a.out) 8 (4) := by rw [m243];exact b243
  exact ⟨_,
    h245,
    ((p235.join p240).join p243),
    b245,
    x243⟩

end Lantern.Proofs.X86_64.ProcessBuilderExitRequest
