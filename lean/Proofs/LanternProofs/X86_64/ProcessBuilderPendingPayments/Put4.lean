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
def put4Log (e : Env) (_a : Args) (_k : Nat) : Log := [
    entry e 261 i261]

def put4Data (_e : Env) (a : Args) (k : Nat) : List DataAccess := [
    wr (entryAt a (a.count+k)+8*4) 8]


theorem runPut4 (ha : admitted e m a) (he : Entry m a)
    (en : sufficient a)
    (hk : k < slots a)
    (h : Ready e a s 261)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (pay a (7 * idx)))
    (grdx : s.regs.get .rdx = addr (slots a - idx))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr8 : s.regs.get .r8 = addr (quorum a))
    (gr9 : s.regs.get .r9 = addr (entryAt a (a.count+k)))
    (gr10 : s.regs.get .r10 = addr (a.count+k))
    (grax : s.regs.get .rax = addr ((a.words (7 * idx+1+4)).toNat)) :
    ∃ t, Ready e a t 265 ∧
      Segment e s t (put4Log e a k) (put4Data e a k) ∧
      Wrote s.mem.read t.mem.read (entryAt a (a.count+k)+8*4) 8 ((a.words (7 * idx+1+4)).toNat) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (pay a (7 * idx)) ∧
      t.regs.get .rdx = addr (slots a - idx) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (quorum a) ∧
      t.regs.get .r9 = addr (entryAt a (a.count+k)) ∧
      t.regs.get .r10 = addr (a.count+k) := by
  let s261 := s
  have h261 : Ready e a s261 261 := h
  have b261 : s261.mem.read = s.mem.read := rfl
  generalize st261 : step i261 s261 = s265
  obtain ⟨pc261,l261,df261,m261,r261⟩ := exec261 h261.live st261.symm
  have loc261 : s261.regs.get .r9 + 32 = addr (entryAt a (a.count+k)+8*4) := by rw [gr9];apply plusAddr (y:=32);omega
  erw [loc261] at m261
  have p261 := single ha h261 i261 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st261.symm
    (xs:=[wr (entryAt a (a.count+k)+8*4) 8]) (by simp [accessOf,dataAccesses,operandAccess,i261,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc261)
  obtain ⟨fr261,data261,same261⟩ := publish (t:=s265) h261.frame (dstSpan he en hk (j:=4) (by decide)).fit
    (dstSpan he en hk (j:=4) (by decide)).wr (n:=(a.words (7 * idx+1+4)).toNat) (a.words (7 * idx+1+4)).toNat_lt (by rw [m261,grax])
  have wr261 : Wrote s261.mem.read s265.mem.read (entryAt a (a.count+k)+8*4) 8 ((a.words (7 * idx+1+4)).toNat) := ⟨data261.2,same261⟩
  have h265 : Ready e a s265 265 := h261.store pc261 l261 df261 r261 fr261 rfl
  rw [b261] at wr261
  have b265 := wr261
  exact ⟨_,
    h265,
    p261,
    b265,
    (by rw [r261, grdi]),
    (by rw [r261, grsi]),
    (by rw [r261, grdx]),
    (by rw [r261, grcx]),
    (by rw [r261, gr8]),
    (by rw [r261, gr9]),
    (by rw [r261, gr10])⟩

end Lantern.Proofs.X86_64.ProcessBuilderPendingPayments
