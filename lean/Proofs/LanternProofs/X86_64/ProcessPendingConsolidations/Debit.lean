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
def debitLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 141 i141]

def debitData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (cell a (src a idx)) 8]


theorem runDebit (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e a s 141)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a))
    (gr11 : s.regs.get .r11 = addr (cell a (src a idx)))
    (_gr9 : s.regs.get .r9 = addr (cell a (dst a idx)))
    (_grax : s.regs.get .rax = addr (moved a idx xs))
    (gr10 : s.regs.get .r10 = addr (debit a idx xs)) :
    ∃ t, Ready e a t 144 ∧
      Segment e s t (debitLog e a idx) (debitData e a idx) ∧
      Wrote s.mem.read t.mem.read (cell a (src a idx)) 8 (debit a idx xs) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) := by
  let s141 := s
  have h141 : Ready e a s141 141 := h
  have b141 : s141.mem.read = s.mem.read := rfl
  generalize st141 : step i141 s141 = s144
  obtain ⟨pc141,l141,df141,m141,r141⟩ := exec141 h141.live st141.symm
  have loc141 : s141.regs.get .r11 = addr (cell a (src a idx)) := by rw [gr11]
  erw [loc141] at m141
  have p141 := single ha h141 i141 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st141.symm
    (xs:=[wr (cell a (src a idx)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i141,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc141)
  obtain ⟨fr141,data141,same141⟩ := publish (t:=s144) h141.frame (cellSpan he (he.indices idx hi).1).fit
    (cellSpan he (he.indices idx hi).1).wr (n:=debit a idx xs) (debitLt ..) (by rw [m141,gr10])
  have wr141 : Wrote s141.mem.read s144.mem.read (cell a (src a idx)) 8 (debit a idx xs) := ⟨data141.2,same141⟩
  have h144 : Ready e a s144 144 := h141.store pc141 l141 df141 r141 fr141 rfl
  rw [b141] at wr141
  have b144 := wr141
  exact ⟨_,
    h144,
    p141,
    b144,
    (by rw [r141, grdi]),
    (by rw [r141, grsi]),
    (by rw [r141, grdx]),
    (by rw [r141, grcx]),
    (by rw [r141, gr8])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
