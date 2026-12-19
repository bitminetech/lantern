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
def creditLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 132 i132]

def creditData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (cell a (dst a idx)) 8]


theorem runCredit (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (small : credit a idx xs < 2^64)
    (h : Ready e a s 132)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a))
    (gr11 : s.regs.get .r11 = addr (cell a (src a idx)))
    (gr9 : s.regs.get .r9 = addr (cell a (dst a idx)))
    (grax : s.regs.get .rax = addr (moved a idx xs))
    (gr10 : s.regs.get .r10 = addr (credit a idx xs)) :
    ∃ t, Ready e a t 135 ∧
      Segment e s t (creditLog e a idx) (creditData e a idx) ∧
      Wrote s.mem.read t.mem.read (cell a (dst a idx)) 8 (credit a idx xs) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) ∧
      t.regs.get .r11 = addr (cell a (src a idx)) ∧
      t.regs.get .r9 = addr (cell a (dst a idx)) ∧
      t.regs.get .rax = addr (moved a idx xs) := by
  let s132 := s
  have h132 : Ready e a s132 132 := h
  have b132 : s132.mem.read = s.mem.read := rfl
  generalize st132 : step i132 s132 = s135
  obtain ⟨pc132,l132,df132,m132,r132⟩ := exec132 h132.live st132.symm
  have loc132 : s132.regs.get .r9 = addr (cell a (dst a idx)) := by rw [gr9]
  erw [loc132] at m132
  have p132 := single ha h132 i132 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st132.symm
    (xs:=[wr (cell a (dst a idx)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i132,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc132)
  obtain ⟨fr132,data132,same132⟩ := publish (t:=s135) h132.frame (cellSpan he (he.indices idx hi).2).fit
    (cellSpan he (he.indices idx hi).2).wr (n:=credit a idx xs) small (by rw [m132,gr10])
  have wr132 : Wrote s132.mem.read s135.mem.read (cell a (dst a idx)) 8 (credit a idx xs) := ⟨data132.2,same132⟩
  have h135 : Ready e a s135 135 := h132.store pc132 l132 df132 r132 fr132 rfl
  rw [b132] at wr132
  have b135 := wr132
  exact ⟨_,
    h135,
    p132,
    b135,
    (by rw [r132, grdi]),
    (by rw [r132, grsi]),
    (by rw [r132, grdx]),
    (by rw [r132, grcx]),
    (by rw [r132, gr8]),
    (by rw [r132, gr11]),
    (by rw [r132, gr9]),
    (by rw [r132, grax])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
