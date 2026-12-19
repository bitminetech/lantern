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
def blank1Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 225 i225]

def blank1Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (cell a idx+8) 8]


theorem runBlank1 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e a s 225)
    (gr10 : s.regs.get .r10 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (cell a idx))
    (grax : s.regs.get .rax = addr (0))
    (grcx : s.regs.get .rcx = addr (2^64-1)) :
    ∃ t, Ready e a t 229 ∧
      Segment e s t (blank1Log e a idx) (blank1Data e a idx) ∧
      Wrote s.mem.read t.mem.read (cell a idx+8) 8 (2^64-1) ∧
      t.regs.get .r10 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (cell a idx) ∧
      t.regs.get .rax = addr (0) ∧
      t.regs.get .rcx = addr (2^64-1) := by
  let s225 := s
  have h225 : Ready e a s225 225 := h
  have b225 : s225.mem.read = s.mem.read := rfl
  generalize st225 : step i225 s225 = s229
  obtain ⟨pc225,l225,df225,m225,r225⟩ := exec225 h225.live st225.symm
  have loc225 : s225.regs.get .rdi + 8 = addr (cell a idx+8) := by rw [grdi];apply plusAddr (y:=8);omega
  erw [loc225] at m225
  have p225 := single ha h225 i225 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st225.symm
    (xs:=[wr (cell a idx+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i225,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc225)
  obtain ⟨fr225,data225,same225⟩ := publish (t:=s229) h225.frame (cellSpan he en hi (off:=8) (by decide) (by decide)).fit
    (cellSpan he en hi (off:=8) (by decide) (by decide)).wr (n:=2^64-1) (by decide) (by rw [m225,grcx])
  have wr225 : Wrote s225.mem.read s229.mem.read (cell a idx+8) 8 (2^64-1) := ⟨data225.2,same225⟩
  have h229 : Ready e a s229 229 := h225.store pc225 l225 df225 r225 fr225 rfl
  rw [b225] at wr225
  have b229 := wr225
  exact ⟨_,
    h229,
    p225,
    b229,
    (by rw [r225, gr10]),
    (by rw [r225, grdi]),
    (by rw [r225, grax]),
    (by rw [r225, grcx])⟩

end Lantern.Proofs.X86_64.StoreCopy
