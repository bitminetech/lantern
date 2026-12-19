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
def put0Log (e : Env) (_a : Args) (_k : Nat) : Log := [
    entry e 230 i230]

def put0Data (_e : Env) (a : Args) (k : Nat) : List DataAccess := [
    wr (entryAt a (a.count+k)+8*0) 8]


theorem runPut0 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e a s 230)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k))
    (grax : s.regs.get .rax = addr ((a.words (7 * idx+1+0)).toNat)) :
    ∃ t, Ready e a t 233 ∧
      Segment e s t (put0Log e a k) (put0Data e a k) ∧
      Wrote s.mem.read t.mem.read (entryAt a (a.count+k)+8*0) 8 ((a.words (7 * idx+1+0)).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) := by
  let s230 := s
  have h230 : Ready e a s230 230 := h
  have b230 : s230.mem.read = s.mem.read := rfl
  generalize st230 : step i230 s230 = s233
  obtain ⟨pc230,l230,df230,m230,r230⟩ := exec230 h230.live st230.symm
  have loc230 : s230.regs.get .r9 = addr (entryAt a (a.count+k)+8*0) := by rw [gr9];rfl
  erw [loc230] at m230
  have p230 := single ha h230 i230 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st230.symm
    (xs:=[wr (entryAt a (a.count+k)+8*0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i230,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc230)
  obtain ⟨fr230,data230,same230⟩ := publish (t:=s233) h230.frame (dstSpan he en hk (j:=0) (by decide)).fit
    (dstSpan he en hk (j:=0) (by decide)).wr (n:=(a.words (7 * idx+1+0)).toNat) (a.words (7 * idx+1+0)).toNat_lt (by rw [m230,grax])
  have wr230 : Wrote s230.mem.read s233.mem.read (entryAt a (a.count+k)+8*0) 8 ((a.words (7 * idx+1+0)).toNat) := ⟨data230.2,same230⟩
  have h233 : Ready e a s233 233 := h230.store pc230 l230 df230 r230 fr230 rfl
  rw [b230] at wr230
  have b233 := wr230
  exact ⟨_,
    h233,
    p230,
    b233,
    (by rw [r230, grdi]),
    (by rw [r230, grsi]),
    (by rw [r230, grdx]),
    (by rw [r230, grcx]),
    (by rw [r230, gr8]),
    (by rw [r230, gr9]),
    (by rw [r230, gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
