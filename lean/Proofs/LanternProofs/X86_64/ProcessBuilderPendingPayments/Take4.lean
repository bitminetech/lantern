import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.X86_64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.X86_64.ProcessBuilderPendingPayments

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessBuilderPendingPayments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {acc : Nat}
def take4Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 257 i257]

def take4Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (pay a (7 * idx+1+4)) 8]


theorem runTake4 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (pay a (7 * idx+1+4)) = (a.words (7 * idx+1+4)).toNat)
    (_hi : idx < slots a)
    (h : Ready e a s 257)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k)) :
    ∃ t, Ready e a t 261 ∧
      Segment e s t (take4Log e a idx) (take4Data e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) ∧
      t.regs.get .rax = addr ((a.words (7 * idx+1+4)).toNat) := by
  let s257 := s
  have h257 : Ready e a s257 257 := h
  have b257 : s257.mem.read = s.mem.read := rfl
  generalize st257 : step i257 s257 = s261
  obtain ⟨pc257,l257,df257,m257,d257,r257⟩ := exec257 h257.live st257.symm
  have loc257 : s257.regs.get .rsi + 40 = addr (pay a (7 * idx+1+4)) := by rw [grsi];apply plusAddr (y:=40);unfold pay;omega
  erw [loc257] at d257
  have p257 := single ha h257 i257 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st257.symm
    (xs:=[rd (pay a (7 * idx+1+4)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i257,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc257)
  have h261 : Ready e a s261 261 := h257.move pc257 l257 df257 m257 .rax (by simp [sysvCalleeSaved])
    r257 (by rw [r257 _ (by decide)];exact h257.slot)
  have x257 : s261.regs.get .rax = addr ((a.words (7 * idx+1+4)).toNat) := by exact d257.trans (readWord (s:=s257) (paySpan he (i:=7 * idx+1+4) (by omega)).fit (show u64At s257.mem.read (pay a (7 * idx+1+4)) = (a.words (7 * idx+1+4)).toNat from by rw [b257];exact load))
  have b261 : s261.mem.read = s.mem.read := by rw [m257]
  exact ⟨_,
    h261,
    p257,
    b261,
    (by rw [r257 .rdi (by decide), grdi]),
    (by rw [r257 .rsi (by decide), grsi]),
    (by rw [r257 .rdx (by decide), grdx]),
    (by rw [r257 .rcx (by decide), grcx]),
    (by rw [r257 .r8 (by decide), gr8]),
    (by rw [r257 .r9 (by decide), gr9]),
    (by rw [r257 .r10 (by decide), gr10]),
    x257⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
