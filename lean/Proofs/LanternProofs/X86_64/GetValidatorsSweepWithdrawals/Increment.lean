import LanternProofs.ValidatorSweepMatching
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetValidatorsSweepWithdrawals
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

def incrementLog (e : Env) (_a : Args) : Log := [
    entry e 465 i465,
    entry e 469 i469,
    entry e 473 i473,
    entry e 477 i477]

def incrementData (_e : Env) (a : Args) : List DataAccess := [
    rd (a.out+8) 8,
    wr (a.out+8) 8]


theorem runIncrement (ha : admitted e m a) (he : Entry m a)
    (inc : k+1 < 2^64) (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (h : Ready e a s 465)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx)) :
    ∃ t, Ready e a t 74 ∧
      Segment e s t (incrementLog e a) (incrementData e a) ∧
      Published m a t.mem.read ws next (k+1) ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) := by
  let s465 := s
  have h465 : Ready e a s465 465 := h
  have b465 : s465.mem.read = s.mem.read := rfl
  generalize st465 : step i465 s465 = s469
  obtain ⟨pc465,l465,df465,m465,d465,r465⟩ := exec465 h465.live st465.symm
  have loc465 : s465.regs.get .r8 + 8 = addr (a.out+8) := by rw [gr8];exact (BitVec.ofNat_add (a.out) 8).symm
  rw [loc465] at d465
  have p465 := single ha h465 i465 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st465.symm
    (xs:=[rd (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i465,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc465)
  have h469 : Ready e a s469 469 := h465.move pc465 l465 df465 m465 .rax (by simp [sysvCalleeSaved])
    r465 (by rw [r465 _ (by decide)];exact h465.slot)
  have x465 : s469.regs.get .rax = addr (k) := by exact d465.trans (readWord (s:=s465) (outSpan he (off:=8) (by decide) (by decide)).fit (show u64At s465.mem.read (a.out+8) = k from by rw [b465];exact pub.done.2))
  have b469 : s469.mem.read = s.mem.read := by rw [m465]
  generalize st469 : step i469 s469 = s473
  obtain ⟨pc469,l469,df469,m469,d469,r469⟩ := exec469 h469.live st469.symm
  have p469 := single ha h469 i469 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st469.symm (xs:=[]) rfl
  have h473 : Ready e a s473 473 := h469.move pc469 l469 df469 m469 .rax (by simp [sysvCalleeSaved])
    r469 (by rw [r469 _ (by decide)];exact h469.slot)
  have x469 : s473.regs.get .rax = addr (k+1) := by rw [d469,x465];exact (BitVec.ofNat_add k 1).symm
  have b473 : s473.mem.read = s.mem.read := by rw [m469];exact b469
  generalize st473 : step i473 s473 = s477
  obtain ⟨pc473,l473,df473,m473,r473⟩ := exec473 h473.live st473.symm
  have loc473 : s473.regs.get .r8 + 8 = addr (a.out+8) := by rw [r469 .r8 (by decide),r465 .r8 (by decide),gr8];exact (BitVec.ofNat_add (a.out) 8).symm
  rw [loc473] at m473
  have p473 := single ha h473 i473 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st473.symm
    (xs:=[wr (a.out+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i473,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc473)
  obtain ⟨fr473,data473,same473⟩ := publish (t:=s477) h473.frame (outSpan he (off:=8) (by decide) (by decide)).fit
    (outSpan he (off:=8) (by decide) (by decide)).wr (n:=k+1) inc (by rw [m473,x469])
  have wr473 : Wrote s473.mem.read s477.mem.read (a.out+8) 8 (k+1) := ⟨data473.2,same473⟩
  have h477 : Ready e a s477 477 := h473.store pc473 l473 df473 r473 fr473 rfl
  rw [b473] at wr473
  have b477 := wr473
  obtain ⟨s482,h482,p477,m477,r477⟩ := back477 ha h477
  have b482 := b477
  rw [← show s482.mem.read = s477.mem.read by rw [m477]] at b482
  exact ⟨_,
    h482,
    (((p465.join p469).join p473).join p477),
    processed he pub small b482,
    (by rw [r477, r473, r469 .rdi (by decide), r465 .rdi (by decide), grdi]),
    (by rw [r477, r473, r469 .rdx (by decide), r465 .rdx (by decide), grdx]),
    (by rw [r477, r473, r469 .r8 (by decide), r465 .r8 (by decide), gr8]),
    (by rw [r477, r473, r469 .r9 (by decide), r465 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
