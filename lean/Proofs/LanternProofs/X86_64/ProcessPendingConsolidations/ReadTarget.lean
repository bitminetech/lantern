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
def readtargetLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 194 i194]

def readtargetData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (ticket a idx+8) 8]


theorem runReadTarget (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (ticket a idx+8) = dst a idx)
    (hi : idx < a.count)
    (h : Ready e a s 194)
    (grdi : s.regs.get .rdi = addr (ticket a j))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 198 ∧
      Segment e s t (readtargetLog e a idx) (readtargetData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (ticket a j) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rax = addr (dst a idx) := by
  let s194 := s
  have h194 : Ready e a s194 194 := h
  have b194 : s194.mem.read = s.mem.read := rfl
  generalize st194 : step i194 s194 = s198
  obtain ⟨pc194,l194,df194,m194,d194,r194⟩ := exec194 h194.live st194.symm
  have loc194 : s194.regs.get .rsi + 8 = addr (ticket a idx+8) := by rw [grsi];exact (BitVec.ofNat_add (ticket a idx) 8).symm
  erw [loc194] at d194
  have p194 := single ha h194 i194 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st194.symm
    (xs:=[rd (ticket a idx+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i194,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc194)
  have h198 : Ready e a s198 198 := h194.move pc194 l194 df194 m194 .rax (by simp [sysvCalleeSaved])
    r194 (by rw [r194 _ (by decide)];exact h194.slot)
  have x194 : s198.regs.get .rax = addr (dst a idx) := by exact d194.trans (readWord (s:=s194) (ticketSpan he hi (off:=8) (by decide)).fit (show u64At s194.mem.read (ticket a idx+8) = dst a idx from by rw [b194];exact load))
  have b198 : s198.mem.read = s.mem.read := by rw [m194]
  exact ⟨_,
    h198,
    p194,
    b198,
    (by rw [r194 .rdi (by decide), grdi]),
    (by rw [r194 .rsi (by decide), grsi]),
    (by rw [r194 .rdx (by decide), grdx]),
    (by rw [r194 .rcx (by decide), grcx]),
    x194⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
