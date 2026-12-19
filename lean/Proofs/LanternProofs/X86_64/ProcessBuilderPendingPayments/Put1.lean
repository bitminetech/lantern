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
def put1Log (e : Env) (_a : Args) (_k : Nat) : Log := [
    entry e 237 i237]

def put1Data (_e : Env) (a : Args) (k : Nat) : List DataAccess := [
    wr (entryAt a (a.count+k)+8*1) 8]


theorem runPut1 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e a s 237)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k))
    (grax : s.regs.get .rax = addr ((a.words (7 * idx+1+1)).toNat)) :
    ∃ t, Ready e a t 241 ∧
      Segment e s t (put1Log e a k) (put1Data e a k) ∧
      Wrote s.mem.read t.mem.read (entryAt a (a.count+k)+8*1) 8 ((a.words (7 * idx+1+1)).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) := by
  let s237 := s
  have h237 : Ready e a s237 237 := h
  have b237 : s237.mem.read = s.mem.read := rfl
  generalize st237 : step i237 s237 = s241
  obtain ⟨pc237,l237,df237,m237,r237⟩ := exec237 h237.live st237.symm
  have loc237 : s237.regs.get .r9 + 8 = addr (entryAt a (a.count+k)+8*1) := by rw [gr9];apply plusAddr (y:=8);omega
  erw [loc237] at m237
  have p237 := single ha h237 i237 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st237.symm
    (xs:=[wr (entryAt a (a.count+k)+8*1) 8]) (by simp [accessOf,dataAccesses,operandAccess,i237,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc237)
  obtain ⟨fr237,data237,same237⟩ := publish (t:=s241) h237.frame (dstSpan he en hk (j:=1) (by decide)).fit
    (dstSpan he en hk (j:=1) (by decide)).wr (n:=(a.words (7 * idx+1+1)).toNat) (a.words (7 * idx+1+1)).toNat_lt (by rw [m237,grax])
  have wr237 : Wrote s237.mem.read s241.mem.read (entryAt a (a.count+k)+8*1) 8 ((a.words (7 * idx+1+1)).toNat) := ⟨data237.2,same237⟩
  have h241 : Ready e a s241 241 := h237.store pc237 l237 df237 r237 fr237 rfl
  rw [b237] at wr237
  have b241 := wr237
  exact ⟨_,
    h241,
    p237,
    b241,
    (by rw [r237, grdi]),
    (by rw [r237, grsi]),
    (by rw [r237, grdx]),
    (by rw [r237, grcx]),
    (by rw [r237, gr8]),
    (by rw [r237, gr9]),
    (by rw [r237, gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
