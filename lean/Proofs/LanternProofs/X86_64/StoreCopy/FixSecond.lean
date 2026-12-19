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
def fixsecondLog (e : Env) (_a : Args) : Log := [
    entry e 129 i129]

def fixsecondData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out+280) 8]


theorem runFixSecond (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e a s 129)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (gr11 : s.regs.get .r11 = addr (offsetOf a))
    (grdi : s.regs.get .rdi = addr (a.out+2224)) :
    ∃ t, Ready e a t 136 ∧
      Segment e s t (fixsecondLog e a) (fixsecondData e a) ∧
      Wrote s.mem.read t.mem.read (a.out+280) 8 (offsetOf a) ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .r11 = addr (offsetOf a) ∧
      t.regs.get .rdi = addr (a.out+2224) := by
  let s129 := s
  have h129 : Ready e a s129 129 := h
  have b129 : s129.mem.read = s.mem.read := rfl
  generalize st129 : step i129 s129 = s136
  obtain ⟨pc129,l129,df129,m129,r129⟩ := exec129 h129.live st129.symm
  have loc129 : s129.regs.get .r8 + 280 = addr (a.out+280) := by rw [gr8];apply plusAddr (y:=280);omega
  erw [loc129] at m129
  have p129 := single ha h129 i129 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st129.symm
    (xs:=[wr (a.out+280) 8]) (by simp [accessOf,dataAccesses,operandAccess,i129,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc129)
  obtain ⟨fr129,data129,same129⟩ := publish (t:=s136) h129.frame (outSpan he en (off:=280) (by decide) (by decide) (by decide)).fit
    (outSpan he en (off:=280) (by decide) (by decide) (by decide)).wr (n:=offsetOf a) (by have := enough en;have := bounds he;unfold offsetOf;omega) (by rw [m129,gr11])
  have wr129 : Wrote s129.mem.read s136.mem.read (a.out+280) 8 (offsetOf a) := ⟨data129.2,same129⟩
  have h136 : Ready e a s136 136 := h129.store pc129 l129 df129 r129 fr129 rfl
  rw [b129] at wr129
  have b136 := wr129
  exact ⟨_,
    h136,
    p129,
    b136,
    (by rw [r129, gr9]),
    (by rw [r129, gr8]),
    (by rw [r129, gr10]),
    (by rw [r129, gr11]),
    (by rw [r129, grdi])⟩

end Lantern.Proofs.X86_64.StoreCopy
