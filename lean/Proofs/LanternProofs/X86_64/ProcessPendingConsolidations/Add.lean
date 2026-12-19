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
def addLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 124 i124,
    entry e 127 i127,
    entry e 130 i130]

def addData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (cell a (dst a idx)) 8]


theorem runAdd (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read xs)
    (hi : idx < a.count)
    (h : Ready e a s 124)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (ticket a idx))
    (grdx : s.regs.get .rdx = addr (a.count - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (following a))
    (gr11 : s.regs.get .r11 = addr (cell a (src a idx)))
    (gr9 : s.regs.get .r9 = addr (cell a (dst a idx)))
    (grax : s.regs.get .rax = addr (moved a idx xs)) :
    ∃ t, Ready e a t (if 2^64 ≤ credit a idx xs then 226 else 132) ∧
      Segment e s t (addLog e a idx) (addData e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (ticket a idx) ∧
      t.regs.get .rdx = addr (a.count - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (following a) ∧
      t.regs.get .r11 = addr (cell a (src a idx)) ∧
      t.regs.get .r9 = addr (cell a (dst a idx)) ∧
      t.regs.get .rax = addr (moved a idx xs) ∧
      t.regs.get .r10 = addr (credit a idx xs) := by
  let s124 := s
  have h124 : Ready e a s124 124 := h
  have b124 : s124.mem.read = s.mem.read := rfl
  generalize st124 : step i124 s124 = s127
  obtain ⟨pc124,l124,df124,m124,d124,r124⟩ := exec124 h124.live st124.symm
  have loc124 : s124.regs.get .r9 = addr (cell a (dst a idx)) := by rw [gr9]
  erw [loc124] at d124
  have p124 := single ha h124 i124 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st124.symm
    (xs:=[rd (cell a (dst a idx)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i124,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc124)
  have h127 : Ready e a s127 127 := h124.move pc124 l124 df124 m124 .r10 (by simp [sysvCalleeSaved])
    r124 (by rw [r124 _ (by decide)];exact h124.slot)
  have x124 : s127.regs.get .r10 = addr (bal xs (dst a idx)) := by exact d124.trans (readWord (s:=s124) (cellSpan he (he.indices idx hi).2).fit (show u64At s124.mem.read (cell a (dst a idx)) = bal xs (dst a idx) from by rw [b124];exact read.stored.2 _ (he.indices idx hi).2))
  have b127 : s127.mem.read = s.mem.read := by rw [m124]
  generalize st127 : step i127 s127 = s130
  obtain ⟨pc127,l127,df127,m127,cf127,d127,r127⟩ := exec127 h127.live st127.symm
  have p127 := single ha h127 i127 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st127.symm (xs:=[]) rfl
  have h130 : Ready e a s130 130 := h127.move pc127 l127 df127 m127 .r10 (by simp [sysvCalleeSaved])
    r127 (by rw [r127 _ (by decide)];exact h127.slot)
  have x127 : s130.regs.get .r10 = addr (credit a idx xs) := by rw [d127,x124,r124 .rax (by decide),grax];exact (BitVec.ofNat_add (bal xs (dst a idx)) (moved a idx xs)).symm
  have b130 : s130.mem.read = s.mem.read := by rw [m127];exact b127
  obtain ⟨s132,h132,p130,m130,r130⟩ := branch130 ha h130 (2^64 ≤ credit a idx xs) (by
      simp only [Cc.eval,cf127,decide_eq_true_eq];erw [x124,r124 .rax (by decide),grax,addrVal (balLt ..),addrVal (movedLt ..),credit])
  have b132 : s132.mem.read = s.mem.read := by rw [m130];exact b130
  exact ⟨_,
    h132,
    ((p124.join p127).join p130),
    b132,
    (by rw [r130, r127 .rdi (by decide), r124 .rdi (by decide), grdi]),
    (by rw [r130, r127 .rsi (by decide), r124 .rsi (by decide), grsi]),
    (by rw [r130, r127 .rdx (by decide), r124 .rdx (by decide), grdx]),
    (by rw [r130, r127 .rcx (by decide), r124 .rcx (by decide), grcx]),
    (by rw [r130, r127 .r8 (by decide), r124 .r8 (by decide), gr8]),
    (by rw [r130, r127 .r11 (by decide), r124 .r11 (by decide), gr11]),
    (by rw [r130, r127 .r9 (by decide), r124 .r9 (by decide), gr9]),
    (by rw [r130, r127 .rax (by decide), r124 .rax (by decide), grax]),
    (by rw [r130, x127])⟩

end Lantern.Proofs.X86_64.ProcessPendingConsolidations
