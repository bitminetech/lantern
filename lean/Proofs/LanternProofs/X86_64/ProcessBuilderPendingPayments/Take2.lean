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
def take2Log (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 241 i241]

def take2Data (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    rd (pay a (7 * idx+1+2)) 8]


theorem runTake2 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read (pay a (7 * idx+1+2)) = (a.words (7 * idx+1+2)).toNat)
    (_hi : idx < slots a)
    (h : Ready e a s 241)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k)) :
    ∃ t, Ready e a t 245 ∧
      Segment e s t (take2Log e a idx) (take2Data e a idx) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) ∧
      t.regs.get .rax = addr ((a.words (7 * idx+1+2)).toNat) := by
  let s241 := s
  have h241 : Ready e a s241 241 := h
  have b241 : s241.mem.read = s.mem.read := rfl
  generalize st241 : step i241 s241 = s245
  obtain ⟨pc241,l241,df241,m241,d241,r241⟩ := exec241 h241.live st241.symm
  have loc241 : s241.regs.get .rsi + 24 = addr (pay a (7 * idx+1+2)) := by rw [grsi];apply plusAddr (y:=24);unfold pay;omega
  erw [loc241] at d241
  have p241 := single ha h241 i241 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st241.symm
    (xs:=[rd (pay a (7 * idx+1+2)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i241,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc241)
  have h245 : Ready e a s245 245 := h241.move pc241 l241 df241 m241 .rax (by simp [sysvCalleeSaved])
    r241 (by rw [r241 _ (by decide)];exact h241.slot)
  have x241 : s245.regs.get .rax = addr ((a.words (7 * idx+1+2)).toNat) := by exact d241.trans (readWord (s:=s241) (paySpan he (i:=7 * idx+1+2) (by omega)).fit (show u64At s241.mem.read (pay a (7 * idx+1+2)) = (a.words (7 * idx+1+2)).toNat from by rw [b241];exact load))
  have b245 : s245.mem.read = s.mem.read := by rw [m241]
  exact ⟨_,
    h245,
    p241,
    b245,
    (by rw [r241 .rdi (by decide), grdi]),
    (by rw [r241 .rsi (by decide), grsi]),
    (by rw [r241 .rdx (by decide), grdx]),
    (by rw [r241 .rcx (by decide), grcx]),
    (by rw [r241 .r8 (by decide), gr8]),
    (by rw [r241 .r9 (by decide), gr9]),
    (by rw [r241 .r10 (by decide), gr10]),
    x241⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
