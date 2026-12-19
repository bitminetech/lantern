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
def countLog (e : Env) (a : Args) : Log := [
    entry e 286 (i286 a.preset)]

def countData (_e : Env) (a : Args) : List DataAccess := [
    wr (header a+8) 8]


theorem runCount (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (h : Ready e a s 286)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (grsi : s.regs.get .rsi = addr (pay a (7*slots a)))
    (gr10 : s.regs.get .r10 = addr (finalCount a)) :
    ∃ t, Ready e a t 293 ∧
      Segment e s t (countLog e a) (countData e a) ∧
      Wrote s.mem.read t.mem.read (header a+8) 8 (finalCount a) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (pay a (7*slots a)) := by
  let s286 := s
  have h286 : Ready e a s286 286 := h
  have b286 : s286.mem.read = s.mem.read := rfl
  generalize st286 : step (i286 a.preset) s286 = s293
  obtain ⟨pc286,l286,df286,m286,r286⟩ := exec286 a.preset h286.live st286.symm
  have loc286 : s286.regs.get .rdi + addr (payOffset a.preset + 112*BuilderPaymentQuorum.slots a.preset + 8) = addr (header a+8) := by rw [grdi];apply plusAddr;unfold header pay slots;omega
  erw [loc286] at m286
  have p286 := single ha h286 (i286 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st286.symm
    (xs:=[wr (header a+8) 8]) (by generalize a.preset = pr at loc286 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i286,Ea.addr,Ea.offset,rd,wr,Size.bytes,payOffset,GetTotalActiveBalance.validatorsOffset,BuilderPaymentQuorum.slots,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc286 ⊢ <;> exact loc286)
  obtain ⟨fr286,data286,same286⟩ := publish (t:=s293) h286.frame (countSpan he).fit
    (countSpan he).wr (n:=finalCount a) (finalLt he en) (by rw [m286,gr10])
  have wr286 : Wrote s286.mem.read s293.mem.read (header a+8) 8 (finalCount a) := ⟨data286.2,same286⟩
  have h293 : Ready e a s293 293 := h286.store pc286 l286 df286 r286 fr286 rfl
  rw [b286] at wr286
  have b293 := wr286
  exact ⟨_,
    h293,
    p286,
    b293,
    (by rw [r286, grdi]),
    (by rw [r286, grcx]),
    (by rw [r286, grsi])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
