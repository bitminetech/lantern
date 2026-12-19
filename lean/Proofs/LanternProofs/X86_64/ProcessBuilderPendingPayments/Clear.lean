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
def clearLog (e : Env) (_a : Args) (_idx : Nat) : Log := [
    entry e 315 i315]

def clearData (_e : Env) (a : Args) (idx : Nat) : List DataAccess := [
    wr (pay a (7*slots a + idx)) 8]


theorem runClear (ha : admitted e m a) (he : Entry m a)
    (_hi : idx < 7*slots a)
    (h : Ready e a s 315)
    (grdi : s.regs.get .rdi = addr (pay a idx))
    (grsi : s.regs.get .rsi = addr (pay a (7*slots a + idx)))
    (grdx : s.regs.get .rdx = addr (7*slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (0)) :
    ∃ t, Ready e a t 318 ∧
      Segment e s t (clearLog e a idx) (clearData e a idx) ∧
      Wrote s.mem.read t.mem.read (pay a (7*slots a + idx)) 8 (0) ∧
      t.regs.get .rdi = addr (pay a idx) ∧
      t.regs.get .rsi = addr (pay a (7*slots a + idx)) ∧
      t.regs.get .rdx = addr (7*slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (0) := by
  let s315 := s
  have h315 : Ready e a s315 315 := h
  have b315 : s315.mem.read = s.mem.read := rfl
  generalize st315 : step i315 s315 = s318
  obtain ⟨pc315,l315,df315,m315,r315⟩ := exec315 h315.live st315.symm
  have loc315 : s315.regs.get .rsi = addr (pay a (7*slots a + idx)) := by rw [grsi]
  erw [loc315] at m315
  have p315 := single ha h315 i315 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st315.symm
    (xs:=[wr (pay a (7*slots a + idx)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i315,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc315)
  obtain ⟨fr315,data315,same315⟩ := publish (t:=s318) h315.frame (paySpan he (i:=(7*slots a + idx)) (by omega)).fit
    (paySpan he (i:=(7*slots a + idx)) (by omega)).wr (n:=0) (by decide) (by rw [m315,gr8])
  have wr315 : Wrote s315.mem.read s318.mem.read (pay a (7*slots a + idx)) 8 (0) := ⟨data315.2,same315⟩
  have h318 : Ready e a s318 318 := h315.store pc315 l315 df315 r315 fr315 rfl
  rw [b315] at wr315
  have b318 := wr315
  exact ⟨_,
    h318,
    p315,
    b318,
    (by rw [r315, grdi]),
    (by rw [r315, grsi]),
    (by rw [r315, grdx]),
    (by rw [r315, grcx]),
    (by rw [r315, gr8])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
