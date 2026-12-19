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

def waLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 222 i222,
    entry e 226 i226,
    entry e 229 i229]

def waData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (dest a j+80) 8]


theorem runWA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a s 222)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if 2^64 ≤ sum.toNat+w.amount.toNat then 477 else 235) ∧
      Segment e s t (waLog e a j) (waData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (sum.toNat+w.amount.toNat) ∧
      t.regs.get .rcx = addr (dest a j) ∧
      t.regs.get .r10 = addr (n+1) := by
  let s222 := s
  have h222 : Ready e a s222 222 := h
  have b222 : s222.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  generalize st222 : step i222 s222 = s226
  obtain ⟨pc222,l222,df222,m222,d222,r222⟩ := exec222 h222.live st222.symm
  have loc222 : s222.regs.get .rcx + 80 = addr (dest a j+80) := by rw [grcx];exact (BitVec.ofNat_add (dest a j) 80).symm
  erw [loc222] at d222
  have p222 := single ha h222 i222 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st222.symm
    (xs:=[rd (dest a j+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i222,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc222)
  have h226 : Ready e a s226 226 := h222.move pc222 l222 df222 m222 .rax (by simp [sysvCalleeSaved])
    r222 (by rw [r222 _ (by decide)];exact h222.slot)
  have x222 : s226.regs.get .rax = addr (w.amount.toNat) := by exact d222.trans (readWord (s:=s222) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)).fit (show u64At s222.mem.read (dest a j+80) = w.amount.toNat from by rw [b222];exact ahead.2.2))
  have b226 : s226.mem.read = s.mem.read := by rw [m222]
  generalize st226 : step i226 s226 = s229
  obtain ⟨pc226,l226,df226,m226,cf226,d226,r226⟩ := exec226 h226.live st226.symm
  have p226 := single ha h226 i226 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st226.symm (xs:=[]) rfl
  have h229 : Ready e a s229 229 := h226.move pc226 l226 df226 m226 .rsi (by simp [sysvCalleeSaved])
    r226 (by rw [r226 _ (by decide)];exact h226.slot)
  have x226 : s229.regs.get .rsi = addr (sum.toNat+w.amount.toNat) := by rw [d226,r222 .rsi (by decide),grsi,x222];exact (BitVec.ofNat_add sum.toNat w.amount.toNat).symm
  have b229 : s229.mem.read = s.mem.read := by rw [m226];exact b226
  obtain ⟨s235,h235,p229,m229,r229⟩ := branch229 ha h229 (2^64 ≤ sum.toNat+w.amount.toNat) (by
      simp only [Cc.eval,cf226,decide_eq_true_eq];rw [r222 .rsi (by decide),grsi,x222,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)])
  have b235 : s235.mem.read = s.mem.read := by rw [m229];exact b229
  exact ⟨_,
    h235,
    ((p222.join p226).join p229),
    b235,
    (by rw [r229, r226 .rdi (by decide), r222 .rdi (by decide), grdi]),
    (by rw [r229, r226 .rdx (by decide), r222 .rdx (by decide), grdx]),
    (by rw [r229, r226 .r8 (by decide), r222 .r8 (by decide), gr8]),
    (by rw [r229, r226 .r9 (by decide), r222 .r9 (by decide), gr9]),
    (by rw [r229, r226 .r11 (by decide), r222 .r11 (by decide), gr11]),
    (by rw [r229, x226]),
    (by rw [r229, r226 .rcx (by decide), r222 .rcx (by decide), grcx]),
    (by rw [r229, r226 .r10 (by decide), r222 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
