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
def puttargetLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 198 i198]

def puttargetData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    wr (ticket a j+8) 8]


theorem runPutTarget (ha : admitted e m a) (he : Entry m a)
    (hj : j < a.count)
    (h : Ready e a s 198)
    (grdi : s.regs.get .rdi = addr (ticket a j))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (grax : s.regs.get .rax = addr (dst a idx)) :
    ∃ t, Ready e a t 202 ∧
      Segment e s t (puttargetLog e a j) (puttargetData e a j) ∧
      Wrote s.mem.read t.mem.read (ticket a j+8) 8 (dst a idx) ∧
      t.regs.get .rdi = addr (ticket a j) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) := by
  let s198 := s
  have h198 : Ready e a s198 198 := h
  have b198 : s198.mem.read = s.mem.read := rfl
  generalize st198 : step i198 s198 = s202
  obtain ⟨pc198,l198,df198,m198,r198⟩ := exec198 h198.live st198.symm
  have loc198 : s198.regs.get .rdi + 8 = addr (ticket a j+8) := by rw [grdi];exact (BitVec.ofNat_add (ticket a j) 8).symm
  erw [loc198] at m198
  have p198 := single ha h198 i198 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st198.symm
    (xs:=[wr (ticket a j+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i198,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc198)
  obtain ⟨fr198,data198,same198⟩ := publish (t:=s202) h198.frame (copySpan he hj (off:=8) (by decide)).fit
    (copySpan he hj (off:=8) (by decide)).wr (n:=dst a idx) (dstLt ..) (by rw [m198,grax])
  have wr198 : Wrote s198.mem.read s202.mem.read (ticket a j+8) 8 (dst a idx) := ⟨data198.2,same198⟩
  have h202 : Ready e a s202 202 := h198.store pc198 l198 df198 r198 fr198 rfl
  rw [b198] at wr198
  have b202 := wr198
  exact ⟨_,
    h202,
    p198,
    b202,
    (by rw [r198, grdi]),
    (by rw [r198, grsi]),
    (by rw [r198, grdx]),
    (by rw [r198, grcx])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
