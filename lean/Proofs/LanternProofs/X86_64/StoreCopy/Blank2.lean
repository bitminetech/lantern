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
def blank2Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 229 i229]

def blank2Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (cell a idx+16) 8]


theorem runBlank2 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e a s 229)
    (gr10 : s.regs.get .r10 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (cell a idx))
    (grax : s.regs.get .rax = addr (0))
    (grcx : s.regs.get .rcx = addr (2^64-1)) :
    ∃ t, Ready e a t 233 ∧
      Segment e s t (blank2Log e a idx) (blank2Data e a idx) ∧
      Wrote s.mem.read t.mem.read (cell a idx+16) 8 (0) ∧
      t.regs.get .r10 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (cell a idx) ∧
      t.regs.get .rax = addr (0) ∧
      t.regs.get .rcx = addr (2^64-1) := by
  let s229 := s
  have h229 : Ready e a s229 229 := h
  have b229 : s229.mem.read = s.mem.read := rfl
  generalize st229 : step i229 s229 = s233
  obtain ⟨pc229,l229,df229,m229,r229⟩ := exec229 h229.live st229.symm
  have loc229 : s229.regs.get .rdi + 16 = addr (cell a idx+16) := by rw [grdi];apply plusAddr (y:=16);omega
  erw [loc229] at m229
  have p229 := single ha h229 i229 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st229.symm
    (xs:=[wr (cell a idx+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i229,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc229)
  obtain ⟨fr229,data229,same229⟩ := publish (t:=s233) h229.frame (cellSpan he en hi (off:=16) (by decide) (by decide)).fit
    (cellSpan he en hi (off:=16) (by decide) (by decide)).wr (n:=0) (by decide) (by rw [m229,grax])
  have wr229 : Wrote s229.mem.read s233.mem.read (cell a idx+16) 8 (0) := ⟨data229.2,same229⟩
  have h233 : Ready e a s233 233 := h229.store pc229 l229 df229 r229 fr229 rfl
  rw [b229] at wr229
  have b233 := wr229
  exact ⟨_,
    h233,
    p229,
    b233,
    (by rw [r229, gr10]),
    (by rw [r229, grdi]),
    (by rw [r229, grax]),
    (by rw [r229, grcx])⟩

end Lantern.Proofs.X86_64.StoreCopy
