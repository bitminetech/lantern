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
def blank3Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 233 i233]

def blank3Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (cell a idx+24) 8]


theorem runBlank3 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hi : idx < a.validators)
    (h : Ready e a s 233)
    (gr10 : s.regs.get .r10 = addr (a.validators - idx))
    (grdi : s.regs.get .rdi = addr (cell a idx))
    (grax : s.regs.get .rax = addr (0))
    (grcx : s.regs.get .rcx = addr (2^64-1)) :
    ∃ t, Ready e a t 237 ∧
      Segment e s t (blank3Log e a idx) (blank3Data e a idx) ∧
      Wrote s.mem.read t.mem.read (cell a idx+24) 8 (0) ∧
      t.regs.get .r10 = addr (a.validators - idx) ∧
      t.regs.get .rdi = addr (cell a idx) ∧
      t.regs.get .rax = addr (0) ∧
      t.regs.get .rcx = addr (2^64-1) := by
  let s233 := s
  have h233 : Ready e a s233 233 := h
  have b233 : s233.mem.read = s.mem.read := rfl
  generalize st233 : step i233 s233 = s237
  obtain ⟨pc233,l233,df233,m233,r233⟩ := exec233 h233.live st233.symm
  have loc233 : s233.regs.get .rdi + 24 = addr (cell a idx+24) := by rw [grdi];apply plusAddr (y:=24);omega
  erw [loc233] at m233
  have p233 := single ha h233 i233 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st233.symm
    (xs:=[wr (cell a idx+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i233,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc233)
  obtain ⟨fr233,data233,same233⟩ := publish (t:=s237) h233.frame (cellSpan he en hi (off:=24) (by decide) (by decide)).fit
    (cellSpan he en hi (off:=24) (by decide) (by decide)).wr (n:=0) (by decide) (by rw [m233,grax])
  have wr233 : Wrote s233.mem.read s237.mem.read (cell a idx+24) 8 (0) := ⟨data233.2,same233⟩
  have h237 : Ready e a s237 237 := h233.store pc233 l233 df233 r233 fr233 rfl
  rw [b233] at wr233
  have b237 := wr233
  exact ⟨_,
    h237,
    p233,
    b237,
    (by rw [r233, gr10]),
    (by rw [r233, grdi]),
    (by rw [r233, grax]),
    (by rw [r233, grcx])⟩

end Lantern.Proofs.X86_64.StoreCopy
