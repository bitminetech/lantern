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
def put3Log (e : Env) (_a : Args) (_k : Nat) : Log := [
    entry e 253 i253]

def put3Data (_e : Env) (a : Args) (k : Nat) : List DataAccess := [
    wr (entryAt a (a.count+k)+8*3) 8]


theorem runPut3 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e a s 253)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k))
    (grax : s.regs.get .rax = addr ((a.words (7 * idx+1+3)).toNat)) :
    ∃ t, Ready e a t 257 ∧
      Segment e s t (put3Log e a k) (put3Data e a k) ∧
      Wrote s.mem.read t.mem.read (entryAt a (a.count+k)+8*3) 8 ((a.words (7 * idx+1+3)).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) := by
  let s253 := s
  have h253 : Ready e a s253 253 := h
  have b253 : s253.mem.read = s.mem.read := rfl
  generalize st253 : step i253 s253 = s257
  obtain ⟨pc253,l253,df253,m253,r253⟩ := exec253 h253.live st253.symm
  have loc253 : s253.regs.get .r9 + 24 = addr (entryAt a (a.count+k)+8*3) := by rw [gr9];apply plusAddr (y:=24);omega
  erw [loc253] at m253
  have p253 := single ha h253 i253 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st253.symm
    (xs:=[wr (entryAt a (a.count+k)+8*3) 8]) (by simp [accessOf,dataAccesses,operandAccess,i253,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc253)
  obtain ⟨fr253,data253,same253⟩ := publish (t:=s257) h253.frame (dstSpan he en hk (j:=3) (by decide)).fit
    (dstSpan he en hk (j:=3) (by decide)).wr (n:=(a.words (7 * idx+1+3)).toNat) (a.words (7 * idx+1+3)).toNat_lt (by rw [m253,grax])
  have wr253 : Wrote s253.mem.read s257.mem.read (entryAt a (a.count+k)+8*3) 8 ((a.words (7 * idx+1+3)).toNat) := ⟨data253.2,same253⟩
  have h257 : Ready e a s257 257 := h253.store pc253 l253 df253 r253 fr253 rfl
  rw [b253] at wr253
  have b257 := wr253
  exact ⟨_,
    h257,
    p253,
    b257,
    (by rw [r253, grdi]),
    (by rw [r253, grsi]),
    (by rw [r253, grdx]),
    (by rw [r253, grcx]),
    (by rw [r253, gr8]),
    (by rw [r253, gr9]),
    (by rw [r253, gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
