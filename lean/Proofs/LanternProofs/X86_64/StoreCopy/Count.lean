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
def countLog (e : Env) (_a : Args) : Log := [
    entry e 26 i26,
    entry e 33 i33]

def countData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.store+288) 8]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 26)
    (gr9 : s.regs.get .r9 = addr (a.store))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (a.validators))
    (grax : s.regs.get .rax = addr (a.nodes)) :
    ∃ t, Ready e a t (if a.validators < a.count then 250 else 39) ∧
      Segment e s t (countLog e a) (countData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .r9 = addr (a.store) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r10 = addr (a.validators) ∧
      t.regs.get .rax = addr (a.nodes) := by
  let s26 := s
  have h26 : Ready e a s26 26 := h
  have b26 : s26.mem.read = s.mem.read := rfl
  generalize st26 : step i26 s26 = s33
  obtain ⟨pc26,l26,df26,m26,cf26,zf26,r26⟩ := exec26 h26.live st26.symm
  have loc26 : s26.regs.get .r9 + 288 = addr (a.store+288) := by rw [gr9];apply plusAddr (y:=288);omega

  have p26 := single ha h26 i26 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st26.symm
    (xs:=[rd (a.store+288) 8]) (by simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc26)
  have h33 : Ready e a s33 33 := h26.store pc26 l26 df26 r26 (by unfold Frame;rw [m26];exact h26.frame) rfl
  have b33 : s33.mem.read = s.mem.read := by rw [m26]
  obtain ⟨s39,h39,p33,m33,r33⟩ := branch33 ha h33 (a.validators < a.count) (by
      simp only [Cc.eval,cf26,decide_eq_true_eq];erw [gr10,loc26,readWord (s:=s26) (storeSpan he (off:=288) (by decide) (by decide)).fit (v:=a.count) (by rw [b26,orig];exact he.count),addrVal (by have := bounds he;omega : a.validators < 2^64),addrVal (by have := bounds he;omega : a.count < 2^64)])
  have b39 : s39.mem.read = s.mem.read := by rw [m33];exact b33
  exact ⟨_,
    h39,
    (p26.join p33),
    b39,
    (by rw [r33, r26, gr9]),
    (by rw [r33, r26, gr8]),
    (by rw [r33, r26, gr10]),
    (by rw [r33, r26, grax])⟩

end Lantern.Proofs.X86_64.StoreCopy
