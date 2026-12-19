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
def blank0Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 222 i222]

def blank0Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (cell a idx) 8]


theorem runBlank0 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e a s 222)
    (gr10 : s.regs.get .r10 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (cell a idx))
    (grax : s.regs.get .rax = addr (0))
    (grcx : s.regs.get .rcx = addr (2^64-1)) :
    ∃ t, Ready e a t 225 ∧
      Segment e s t (blank0Log e a idx) (blank0Data e a idx) ∧
      Wrote s.mem.read t.mem.read (cell a idx) 8 (0) ∧
      t.regs.get .r10 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (cell a idx) ∧
      t.regs.get .rax = addr (0) ∧
      t.regs.get .rcx = addr (2^64-1) := by
  let s222 := s
  have h222 : Ready e a s222 222 := h
  have b222 : s222.mem.read = s.mem.read := rfl
  generalize st222 : step i222 s222 = s225
  obtain ⟨pc222,l222,df222,m222,r222⟩ := exec222 h222.live st222.symm
  have loc222 : s222.regs.get .rdi = addr (cell a idx) := by rw [grdi]
  erw [loc222] at m222
  have p222 := single ha h222 i222 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st222.symm
    (xs:=[wr (cell a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i222,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc222)
  obtain ⟨fr222,data222,same222⟩ := publish (t:=s225) h222.frame (cellSpan he en hi (off:=0) (by decide) (by decide)).fit
    (cellSpan he en hi (off:=0) (by decide) (by decide)).wr (n:=0) (by decide) (by rw [m222,grax,Nat.add_zero])
  have wr222 : Wrote s222.mem.read s225.mem.read (cell a idx) 8 (0) := ⟨data222.2,same222⟩
  have h225 : Ready e a s225 225 := h222.store pc222 l222 df222 r222 fr222 rfl
  rw [b222] at wr222
  have b225 := wr222
  exact ⟨_,
    h225,
    p222,
    b225,
    (by rw [r222, gr10]),
    (by rw [r222, grdi]),
    (by rw [r222, grax]),
    (by rw [r222, grcx])⟩

end Lantern.Proofs.X86_64.StoreCopy
