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
def put2Log (e : Env) (_a : Args) (_k : Nat) : Log := [
    entry e 245 i245]

def put2Data (_e : Env) (a : Args) (k : Nat) : List DataAccess := [
    wr (entryAt a (a.count+k)+8*2) 8]


theorem runPut2 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e a s 245)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k))
    (grax : s.regs.get .rax = addr ((a.words (7 * idx+1+2)).toNat)) :
    ∃ t, Ready e a t 249 ∧
      Segment e s t (put2Log e a k) (put2Data e a k) ∧
      Wrote s.mem.read t.mem.read (entryAt a (a.count+k)+8*2) 8 ((a.words (7 * idx+1+2)).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) := by
  let s245 := s
  have h245 : Ready e a s245 245 := h
  have b245 : s245.mem.read = s.mem.read := rfl
  generalize st245 : step i245 s245 = s249
  obtain ⟨pc245,l245,df245,m245,r245⟩ := exec245 h245.live st245.symm
  have loc245 : s245.regs.get .r9 + 16 = addr (entryAt a (a.count+k)+8*2) := by rw [gr9];apply plusAddr (y:=16);omega
  erw [loc245] at m245
  have p245 := single ha h245 i245 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st245.symm
    (xs:=[wr (entryAt a (a.count+k)+8*2) 8]) (by simp [accessOf,dataAccesses,operandAccess,i245,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc245)
  obtain ⟨fr245,data245,same245⟩ := publish (t:=s249) h245.frame (dstSpan he en hk (j:=2) (by decide)).fit
    (dstSpan he en hk (j:=2) (by decide)).wr (n:=(a.words (7 * idx+1+2)).toNat) (a.words (7 * idx+1+2)).toNat_lt (by rw [m245,grax])
  have wr245 : Wrote s245.mem.read s249.mem.read (entryAt a (a.count+k)+8*2) 8 ((a.words (7 * idx+1+2)).toNat) := ⟨data245.2,same245⟩
  have h249 : Ready e a s249 249 := h245.store pc245 l245 df245 r245 fr245 rfl
  rw [b245] at wr245
  have b249 := wr245
  exact ⟨_,
    h249,
    p245,
    b249,
    (by rw [r245, grdi]),
    (by rw [r245, grsi]),
    (by rw [r245, grdx]),
    (by rw [r245, grcx]),
    (by rw [r245, gr8]),
    (by rw [r245, gr9]),
    (by rw [r245, gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
