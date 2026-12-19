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

def waLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 206 i206,
    entry e 210 i210,
    entry e 213 i213]

def waData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (dest a j+80) 8]


theorem runWA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a s 206)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if 2^64 ≤ sum.toNat+w.amount.toNat then 503 else 219) ∧
      Segment e s t (waLog e a j) (waData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (sum.toNat+w.amount.toNat) ∧
      t.regs.get .rcx = addr (dest a j) ∧
      t.regs.get .r10 = addr (n+1) := by
  let s206 := s
  have h206 : Ready e a s206 206 := h
  have b206 : s206.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  generalize st206 : step i206 s206 = s210
  obtain ⟨pc206,l206,df206,m206,d206,r206⟩ := exec206 h206.live st206.symm
  have loc206 : s206.regs.get .rcx + 80 = addr (dest a j+80) := by rw [grcx];exact (BitVec.ofNat_add (dest a j) 80).symm
  erw [loc206] at d206
  have p206 := single ha h206 i206 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st206.symm
    (xs:=[rd (dest a j+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i206,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc206)
  have h210 : Ready e a s210 210 := h206.move pc206 l206 df206 m206 .rax (by simp [sysvCalleeSaved])
    r206 (by rw [r206 _ (by decide)];exact h206.slot)
  have x206 : s210.regs.get .rax = addr (w.amount.toNat) := by exact d206.trans (readWord (s:=s206) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)).fit (show u64At s206.mem.read (dest a j+80) = w.amount.toNat from by rw [b206];exact ahead.2.2))
  have b210 : s210.mem.read = s.mem.read := by rw [m206]
  generalize st210 : step i210 s210 = s213
  obtain ⟨pc210,l210,df210,m210,cf210,d210,r210⟩ := exec210 h210.live st210.symm
  have p210 := single ha h210 i210 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st210.symm (xs:=[]) rfl
  have h213 : Ready e a s213 213 := h210.move pc210 l210 df210 m210 .rsi (by simp [sysvCalleeSaved])
    r210 (by rw [r210 _ (by decide)];exact h210.slot)
  have x210 : s213.regs.get .rsi = addr (sum.toNat+w.amount.toNat) := by rw [d210,r206 .rsi (by decide),grsi,x206];exact (BitVec.ofNat_add sum.toNat w.amount.toNat).symm
  have b213 : s213.mem.read = s.mem.read := by rw [m210];exact b210
  obtain ⟨s219,h219,p213,m213,r213⟩ := branch213 ha h213 (2^64 ≤ sum.toNat+w.amount.toNat) (by
      simp only [Cc.eval,cf210,decide_eq_true_eq];rw [r206 .rsi (by decide),grsi,x206,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)])
  have b219 : s219.mem.read = s.mem.read := by rw [m213];exact b213
  exact ⟨_,
    h219,
    ((p206.join p210).join p213),
    b219,
    (by rw [r213, r210 .rdi (by decide), r206 .rdi (by decide), grdi]),
    (by rw [r213, r210 .rdx (by decide), r206 .rdx (by decide), grdx]),
    (by rw [r213, r210 .r8 (by decide), r206 .r8 (by decide), gr8]),
    (by rw [r213, r210 .r9 (by decide), r206 .r9 (by decide), gr9]),
    (by rw [r213, r210 .r11 (by decide), r206 .r11 (by decide), gr11]),
    (by rw [r213, x210]),
    (by rw [r213, r210 .rcx (by decide), r206 .rcx (by decide), grcx]),
    (by rw [r213, r210 .r10 (by decide), r206 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
