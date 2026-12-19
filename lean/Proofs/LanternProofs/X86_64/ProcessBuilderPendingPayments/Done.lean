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
def doneLog (e : Env) (_a : Args) : Log := [
    entry e 335 i335,
    entry e 338 i338]

def doneData (_e : Env) (a : Args) : List DataAccess := [
    wr (a.out) 8]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 335)
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (0)) :
    ∃ t, Ready e a t 340 ∧
      Segment e s t (doneLog e a) (doneData e a) ∧
      Wrote s.mem.read t.mem.read (a.out) 8 (0) ∧
      t.regs.get .rax = addr (0) := by
  let s335 := s
  have h335 : Ready e a s335 335 := h
  have b335 : s335.mem.read = s.mem.read := rfl
  generalize st335 : step i335 s335 = s338
  obtain ⟨pc335,l335,df335,m335,r335⟩ := exec335 h335.live st335.symm
  have loc335 : s335.regs.get .rcx = addr (a.out) := by rw [grcx]
  erw [loc335] at m335
  have p335 := single ha h335 i335 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st335.symm
    (xs:=[wr (a.out) 8]) (by simp [accessOf,dataAccesses,operandAccess,i335,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc335)
  obtain ⟨fr335,data335,same335⟩ := publish (t:=s338) h335.frame (outSpan he).fit
    (outSpan he).wr (n:=0) (by decide) (by rw [m335,gr8])
  have wr335 : Wrote s335.mem.read s338.mem.read (a.out) 8 (0) := ⟨data335.2,same335⟩
  have h338 : Ready e a s338 338 := h335.store pc335 l335 df335 r335 fr335 rfl
  rw [b335] at wr335
  have b338 := wr335
  generalize st338 : step i338 s338 = s340
  obtain ⟨pc338,l338,df338,m338,d338,r338⟩ := exec338 h338.live st338.symm
  have p338 := single ha h338 i338 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st338.symm (xs:=[]) rfl
  have h340 : Ready e a s340 340 := h338.move pc338 l338 df338 m338 .rax (by simp [sysvCalleeSaved])
    r338 (by rw [r338 _ (by decide)];exact h338.slot)
  have x338 : s340.regs.get .rax = addr (0) := by exact d338
  have b340 : Wrote s.mem.read s340.mem.read (a.out) 8 (0) := by rw [m338];exact b338
  exact ⟨_,
    h340,
    (p335.join p338),
    b340,
    x338⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
