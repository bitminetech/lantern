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
def writeLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 312 i312]

def writeData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (pay a idx) 8]


theorem runWrite (ha : admitted e m a) (he : Entry m a)
    (_hi : idx < 7*slots a)
    (h : Ready e a s 312)
    (grdi : s.regs.get .rdi = addr (pay a idx))
    (grsi : s.regs.get .rsi = addr (pay a (7*slots a + idx)))
    (grdx : s.regs.get .rdx = addr (7*slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (0))
    (grax : s.regs.get .rax = addr ((a.words (7*slots a + idx)).toNat)) :
    ∃ t, Ready e a t 315 ∧
      Segment e s t (writeLog e a idx) (writeData e a idx) ∧
      Wrote s.mem.read t.mem.read (pay a idx) 8 ((a.words (7*slots a + idx)).toNat) ∧
      t.regs.get .rdi = addr (pay a idx) ∧
      t.regs.get .rsi = addr (pay a (7*slots a + idx)) ∧
      t.regs.get .rdx = addr (7*slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (0) := by
  let s312 := s
  have h312 : Ready e a s312 312 := h
  have b312 : s312.mem.read = s.mem.read := rfl
  generalize st312 : step i312 s312 = s315
  obtain ⟨pc312,l312,df312,m312,r312⟩ := exec312 h312.live st312.symm
  have loc312 : s312.regs.get .rdi = addr (pay a idx) := by rw [grdi]
  erw [loc312] at m312
  have p312 := single ha h312 i312 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st312.symm
    (xs:=[wr (pay a idx) 8]) (by simp [accessOf,dataAccesses,operandAccess,i312,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc312)
  obtain ⟨fr312,data312,same312⟩ := publish (t:=s315) h312.frame (paySpan he (i:=idx) (by omega)).fit
    (paySpan he (i:=idx) (by omega)).wr (n:=(a.words (7*slots a + idx)).toNat) (a.words (7*slots a + idx)).toNat_lt (by rw [m312,grax])
  have wr312 : Wrote s312.mem.read s315.mem.read (pay a idx) 8 ((a.words (7*slots a + idx)).toNat) := ⟨data312.2,same312⟩
  have h315 : Ready e a s315 315 := h312.store pc312 l312 df312 r312 fr312 rfl
  rw [b312] at wr312
  have b315 := wr312
  exact ⟨_,
    h315,
    p312,
    b315,
    (by rw [r312, grdi]),
    (by rw [r312, grsi]),
    (by rw [r312, grdx]),
    (by rw [r312, grcx]),
    (by rw [r312, gr8])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
