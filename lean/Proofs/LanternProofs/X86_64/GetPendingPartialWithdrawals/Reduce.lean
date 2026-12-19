import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.X86_64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetPendingPartialWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetPendingPartialWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def reduceLog (e : Env) (_a : Args) (_k : Nat) : Log := [
    entry e 337 i337,
    entry e 340 i340,
    entry e 344 i344,
    entry e 347 i347]

def reduceData (_e : Env) (a : Args) (k : Nat) : List DataAccess := [
    rd (pending a k+8) 8]


theorem runReduce (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hq : k < a.queued)
    {amount : UInt64}
    (more : 32000000000 < amount.toNat)
    (h : Ready e a s 337)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (32000000000)) :
    ∃ t, Ready e a t (if (amount-32000000000).toNat ≤ requested m a k then 352 else 349) ∧
      Segment e s t (reduceLog e a k) (reduceData e a k) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr ((amount-32000000000).toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .rax = addr (requested m a k) := by
  let s337 := s
  have h337 : Ready e a s337 337 := h
  have b337 : s337.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st337 : step i337 s337 = s340
  obtain ⟨pc337,l337,df337,m337,d337,r337⟩ := exec337 h337.live st337.symm
  have p337 := single ha h337 i337 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st337.symm (xs:=[]) rfl
  have h340 : Ready e a s340 340 := h337.move pc337 l337 df337 m337 .rsi (by simp [sysvCalleeSaved])
    r337 (by rw [r337 _ (by decide)];exact h337.slot)
  have x337 : s340.regs.get .rsi = addr ((amount-32000000000).toNat) := by rw [d337,grsi,gr10,lessWord more]
  have b340 : s340.mem.read = s.mem.read := by rw [m337]
  generalize st340 : step i340 s340 = s344
  obtain ⟨pc340,l340,df340,m340,d340,r340⟩ := exec340 h340.live st340.symm
  have loc340 : s340.regs.get .r9 + 8 = addr (pending a k+8) := by rw [r337 .r9 (by decide),gr9];exact (BitVec.ofNat_add (pending a k) 8).symm
  erw [loc340] at d340
  have p340 := single ha h340 i340 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st340.symm
    (xs:=[rd (pending a k+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i340,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc340)
  have h344 : Ready e a s344 344 := h340.move pc340 l340 df340 m340 .rax (by simp [sysvCalleeSaved])
    r340 (by rw [r340 _ (by decide)];exact h340.slot)
  have x340 : s344.regs.get .rax = addr (requested m a k) := by exact d340.trans (readWord (s:=s340) (pendingSpan he hq (off:=8) (by decide) (by decide)).fit (show u64At s340.mem.read (pending a k+8) = requested m a k from by rw [b340];exact (read.read he (pendingSpan he hq (off:=8) (by decide) (by decide)).toInput).trans rfl))
  have b344 : s344.mem.read = s.mem.read := by rw [m340];exact b340
  generalize st344 : step i344 s344 = s347
  obtain ⟨pc344,l344,df344,m344,cf344,zf344,r344⟩ := exec344 h344.live st344.symm
  have p344 := single ha h344 i344 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st344.symm (xs:=[]) rfl
  have h347 : Ready e a s347 347 := h344.store pc344 l344 df344 r344 (by unfold Frame;rw [m344];exact h344.frame) rfl
  have b347 : s347.mem.read = s.mem.read := by rw [m344];exact b344
  obtain ⟨s349,h349,p347,m347,r347⟩ := branch347 ha h347 ((amount-32000000000).toNat ≤ requested m a k) (by
      simp [Cc.eval,cf344];rw [x340,addrVal (show requested m a k < 2^64 from GetIndexForNewBuilder.u64At_lt _ _),r340 .rsi (by decide),x337,addrVal (UInt64.toNat_lt _)])
  have b349 : s349.mem.read = s.mem.read := by rw [m347];exact b347
  exact ⟨_,
    h349,
    (((p337.join p340).join p344).join p347),
    b349,
    (by rw [r347, r344, r340 .rdi (by decide), r337 .rdi (by decide), grdi]),
    (by rw [r347, r344, r340 .rdx (by decide), r337 .rdx (by decide), grdx]),
    (by rw [r347, r344, r340 .r8 (by decide), r337 .r8 (by decide), gr8]),
    (by rw [r347, r344, r340 .r9 (by decide), r337 .r9 (by decide), gr9]),
    (by rw [r347, r344, r340 .r11 (by decide), r337 .r11 (by decide), gr11]),
    (by rw [r347, r344, r340 .rsi (by decide), x337]),
    (by rw [r347, r344, r340 .rcx (by decide), r337 .rcx (by decide), grcx]),
    (by rw [r347, r344, x340])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
