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
def fixthirdLog (e : Env) (_a : Args) : Log := [
    entry e 136 i136]

def fixthirdData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out+288) 8]


theorem runFixThird (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e a s 136)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (gr11 : s.regs.get .r11 = addr (offsetOf a))
    (grdi : s.regs.get .rdi = addr (a.out+2224)) :
    ∃ t, Ready e a t 143 ∧
      Segment e s t (fixthirdLog e a) (fixthirdData e a) ∧
      Wrote s.mem.read t.mem.read (a.out+288) 8 (a.validators) ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .r11 = addr (offsetOf a) ∧
      t.regs.get .rdi = addr (a.out+2224) := by
  let s136 := s
  have h136 : Ready e a s136 136 := h
  have b136 : s136.mem.read = s.mem.read := rfl
  generalize st136 : step i136 s136 = s143
  obtain ⟨pc136,l136,df136,m136,r136⟩ := exec136 h136.live st136.symm
  have loc136 : s136.regs.get .r8 + 288 = addr (a.out+288) := by rw [gr8];apply plusAddr (y:=288);omega
  erw [loc136] at m136
  have p136 := single ha h136 i136 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st136.symm
    (xs:=[wr (a.out+288) 8]) (by simp [accessOf,dataAccesses,operandAccess,i136,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc136)
  obtain ⟨fr136,data136,same136⟩ := publish (t:=s143) h136.frame (outSpan he en (off:=288) (by decide) (by decide) (by decide)).fit
    (outSpan he en (off:=288) (by decide) (by decide) (by decide)).wr (n:=a.validators) (by have := bounds he;omega) (by rw [m136,gr10])
  have wr136 : Wrote s136.mem.read s143.mem.read (a.out+288) 8 (a.validators) := ⟨data136.2,same136⟩
  have h143 : Ready e a s143 143 := h136.store pc136 l136 df136 r136 fr136 rfl
  rw [b136] at wr136
  have b143 := wr136
  exact ⟨_,
    h143,
    p136,
    b143,
    (by rw [r136, gr9]),
    (by rw [r136, gr8]),
    (by rw [r136, gr10]),
    (by rw [r136, gr11]),
    (by rw [r136, grdi])⟩

end Lantern.Proofs.X86_64.StoreCopy
