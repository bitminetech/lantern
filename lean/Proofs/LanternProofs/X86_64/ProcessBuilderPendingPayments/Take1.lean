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
def take1Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 233 i233]

def take1Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (pay a (7 * idx+1+1)) 8]


theorem runTake1 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (pay a (7 * idx+1+1)) = (a.words (7 * idx+1+1)).toNat)
    (_hi : idx < slots a)
    (h : Ready e a s 233)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k)) :
    ∃ t, Ready e a t 237 ∧
      Segment e s t (take1Log e a idx) (take1Data e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) ∧
      t.regs.get .rax = addr ((a.words (7 * idx+1+1)).toNat) := by
  let s233 := s
  have h233 : Ready e a s233 233 := h
  have b233 : s233.mem.read = s.mem.read := rfl
  generalize st233 : step i233 s233 = s237
  obtain ⟨pc233,l233,df233,m233,d233,r233⟩ := exec233 h233.live st233.symm
  have loc233 : s233.regs.get .rsi + 16 = addr (pay a (7 * idx+1+1)) := by rw [grsi];apply plusAddr (y:=16);unfold pay;omega
  erw [loc233] at d233
  have p233 := single ha h233 i233 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st233.symm
    (xs:=[rd (pay a (7 * idx+1+1)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i233,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc233)
  have h237 : Ready e a s237 237 := h233.move pc233 l233 df233 m233 .rax (by simp [sysvCalleeSaved])
    r233 (by rw [r233 _ (by decide)];exact h233.slot)
  have x233 : s237.regs.get .rax = addr ((a.words (7 * idx+1+1)).toNat) := by exact d233.trans (readWord (s:=s233) (paySpan he (i:=7 * idx+1+1) (by omega)).fit (show u64At s233.mem.read (pay a (7 * idx+1+1)) = (a.words (7 * idx+1+1)).toNat from by rw [b233];exact load))
  have b237 : s237.mem.read = s.mem.read := by rw [m233]
  exact ⟨_,
    h237,
    p233,
    b237,
    (by rw [r233 .rdi (by decide), grdi]),
    (by rw [r233 .rsi (by decide), grsi]),
    (by rw [r233 .rdx (by decide), grdx]),
    (by rw [r233 .rcx (by decide), grcx]),
    (by rw [r233 .r8 (by decide), gr8]),
    (by rw [r233 .r9 (by decide), gr9]),
    (by rw [r233 .r10 (by decide), gr10]),
    x233⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
