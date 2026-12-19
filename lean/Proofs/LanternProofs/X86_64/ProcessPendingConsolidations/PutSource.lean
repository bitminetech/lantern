import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.X86_64.ProcessPendingConsolidations.Branches

namespace Lantern.Proofs.X86_64.ProcessPendingConsolidations

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessPendingConsolidations
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessPendingConsolidations
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
variable {j : Nat}
def putsourceLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 191 i191]

def putsourceData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    wr (ticket a j) 8]


theorem runPutSource (ha : admitted e m a) (he : Entry m a)
    (hj : j < a.count)
    (h : Ready e a s 191)
    (grdi : s.regs.get .rdi = addr (ticket a j))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (grax : s.regs.get .rax = addr (src a idx)) :
    ∃ t, Ready e a t 194 ∧
      Segment e s t (putsourceLog e a j) (putsourceData e a j) ∧
      Wrote s.mem.read t.mem.read (ticket a j) 8 (src a idx) ∧
      t.regs.get .rdi = addr (ticket a j) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) := by
  let s191 := s
  have h191 : Ready e a s191 191 := h
  have b191 : s191.mem.read = s.mem.read := rfl
  generalize st191 : step i191 s191 = s194
  obtain ⟨pc191,l191,df191,m191,r191⟩ := exec191 h191.live st191.symm
  have loc191 : s191.regs.get .rdi = addr (ticket a j) := by rw [grdi]
  erw [loc191] at m191
  have p191 := single ha h191 i191 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st191.symm
    (xs:=[wr (ticket a j) 8]) (by simp [accessOf,dataAccesses,operandAccess,i191,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc191)
  obtain ⟨fr191,data191,same191⟩ := publish (t:=s194) h191.frame (copySpan he hj (off:=0) (by decide)).fit
    (copySpan he hj (off:=0) (by decide)).wr (n:=src a idx) (srcLt ..) (by rw [m191,grax];rfl)
  have wr191 : Wrote s191.mem.read s194.mem.read (ticket a j) 8 (src a idx) := ⟨data191.2,same191⟩
  have h194 : Ready e a s194 194 := h191.store pc191 l191 df191 r191 fr191 rfl
  rw [b191] at wr191
  have b194 := wr191
  exact ⟨_,
    h194,
    p191,
    b194,
    (by rw [r191, grdi]),
    (by rw [r191, grsi]),
    (by rw [r191, grdx]),
    (by rw [r191, grcx])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
