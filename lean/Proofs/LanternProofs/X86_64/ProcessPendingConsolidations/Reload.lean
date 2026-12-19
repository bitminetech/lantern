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
def reloadLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 135 i135,
    entry e 138 i138]

def reloadData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (cell a (src a idx)) 8]


theorem runReload (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (cell a (src a idx)) = bal xs (src a idx))
    (hi : idx < a.count)
    (h : Ready e a s 135)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a))
    (gr11 : s.regs.get .r11 = addr (cell a (src a idx)))
    (gr9 : s.regs.get .r9 = addr (cell a (dst a idx)))
    (grax : s.regs.get .rax = addr (moved a idx xs)) :
    ∃ t, Ready e a t 141 ∧
      Segment e s t (reloadLog e a idx) (reloadData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) ∧
      t.regs.get .r11 = addr (cell a (src a idx)) ∧
      t.regs.get .r9 = addr (cell a (dst a idx)) ∧
      t.regs.get .rax = addr (moved a idx xs) ∧
      t.regs.get .r10 = addr (debit a idx xs) := by
  let s135 := s
  have h135 : Ready e a s135 135 := h
  have b135 : s135.mem.read = s.mem.read := rfl
  generalize st135 : step i135 s135 = s138
  obtain ⟨pc135,l135,df135,m135,d135,r135⟩ := exec135 h135.live st135.symm
  have loc135 : s135.regs.get .r11 = addr (cell a (src a idx)) := by rw [gr11]
  erw [loc135] at d135
  have p135 := single ha h135 i135 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st135.symm
    (xs:=[rd (cell a (src a idx)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i135,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc135)
  have h138 : Ready e a s138 138 := h135.move pc135 l135 df135 m135 .r10 (by simp [sysvCalleeSaved])
    r135 (by rw [r135 _ (by decide)];exact h135.slot)
  have x135 : s138.regs.get .r10 = addr (bal xs (src a idx)) := by exact d135.trans (readWord (s:=s135) (cellSpan he (he.indices idx hi).1).fit (show u64At s135.mem.read (cell a (src a idx)) = bal xs (src a idx) from by rw [b135];exact load))
  have b138 : s138.mem.read = s.mem.read := by rw [m135]
  generalize st138 : step i138 s138 = s141
  obtain ⟨pc138,l138,df138,m138,d138,r138⟩ := exec138 h138.live st138.symm
  have p138 := single ha h138 i138 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st138.symm (xs:=[]) rfl
  have h141 : Ready e a s141 141 := h138.move pc138 l138 df138 m138 .r10 (by simp [sysvCalleeSaved])
    r138 (by rw [r138 _ (by decide)];exact h138.slot)
  have x138 : s141.regs.get .r10 = addr (debit a idx xs) := by rw [d138,x135,r135 .rax (by decide),grax,addrDiff (movedLe ..)];rfl
  have b141 : s141.mem.read = s.mem.read := by rw [m138];exact b138
  exact ⟨_,
    h141,
    (p135.join p138),
    b141,
    (by rw [r138 .rdi (by decide), r135 .rdi (by decide), grdi]),
    (by rw [r138 .rsi (by decide), r135 .rsi (by decide), grsi]),
    (by rw [r138 .rdx (by decide), r135 .rdx (by decide), grdx]),
    (by rw [r138 .rcx (by decide), r135 .rcx (by decide), grcx]),
    (by rw [r138 .r8 (by decide), r135 .r8 (by decide), gr8]),
    (by rw [r138 .r11 (by decide), r135 .r11 (by decide), gr11]),
    (by rw [r138 .r9 (by decide), r135 .r9 (by decide), gr9]),
    (by rw [r138 .rax (by decide), r135 .rax (by decide), grax]),
    x138⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
