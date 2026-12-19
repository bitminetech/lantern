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
def readsourceLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 188 i188]

def readsourceData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (ticket a idx) 8]


theorem runReadSource (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (ticket a idx) = src a idx)
    (hi : idx < a.count)
    (h : Ready e a s 188)
    (grdi : s.regs.get .rdi = addr (ticket a j))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t 191 ∧
      Segment e s t (readsourceLog e a idx) (readsourceData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (ticket a j) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rax = addr (src a idx) := by
  let s188 := s
  have h188 : Ready e a s188 188 := h
  have b188 : s188.mem.read = s.mem.read := rfl
  generalize st188 : step i188 s188 = s191
  obtain ⟨pc188,l188,df188,m188,d188,r188⟩ := exec188 h188.live st188.symm
  have loc188 : s188.regs.get .rsi = addr (ticket a idx) := by rw [grsi]
  erw [loc188] at d188
  have p188 := single ha h188 i188 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st188.symm
    (xs:=[rd (ticket a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i188,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc188)
  have h191 : Ready e a s191 191 := h188.move pc188 l188 df188 m188 .rax (by simp [sysvCalleeSaved])
    r188 (by rw [r188 _ (by decide)];exact h188.slot)
  have x188 : s191.regs.get .rax = addr (src a idx) := by exact d188.trans (readWord (s:=s188) (ticketSpan he hi (off:=0) (by decide)).fit (show u64At s188.mem.read (ticket a idx) = src a idx from by rw [b188];exact load))
  have b191 : s191.mem.read = s.mem.read := by rw [m188]
  exact ⟨_,
    h191,
    p188,
    b191,
    (by rw [r188 .rdi (by decide), grdi]),
    (by rw [r188 .rsi (by decide), grsi]),
    (by rw [r188 .rdx (by decide), grdx]),
    (by rw [r188 .rcx (by decide), grcx]),
    x188⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
