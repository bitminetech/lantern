import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.X86_64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetBuildersSweepWithdrawals
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def waLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 216 i216,
    entry e 220 i220,
    entry e 223 i223]

def waData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (dest a j+80) 8]


theorem runWA (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a s 216)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if 2^64 ≤ sum.toNat+w.amount.toNat then 431 else 229) ∧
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
  let s216 := s
  have h216 : Ready e a s216 216 := h
  have b216 : s216.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  generalize st216 : step i216 s216 = s220
  obtain ⟨pc216,l216,df216,m216,d216,r216⟩ := exec216 h216.live st216.symm
  have loc216 : s216.regs.get .rcx + 80 = addr (dest a j+80) := by rw [grcx];exact (BitVec.ofNat_add (dest a j) 80).symm
  rw [loc216] at d216
  have p216 := single ha h216 i216 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st216.symm
    (xs:=[rd (dest a j+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i216,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc216)
  have h220 : Ready e a s220 220 := h216.move pc216 l216 df216 m216 .rax (by simp [sysvCalleeSaved])
    r216 (by rw [r216 _ (by decide)];exact h216.slot)
  have x216 : s220.regs.get .rax = addr (w.amount.toNat) := by exact d216.trans (readWord (s:=s216) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=80) (by decide) (by decide)).fit (show u64At s216.mem.read (dest a j+80) = w.amount.toNat from by rw [b216];exact ahead.2.2))
  have b220 : s220.mem.read = s.mem.read := by rw [m216]
  generalize st220 : step i220 s220 = s223
  obtain ⟨pc220,l220,df220,m220,cf220,d220,r220⟩ := exec220 h220.live st220.symm
  have p220 := single ha h220 i220 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st220.symm (xs:=[]) rfl
  have h223 : Ready e a s223 223 := h220.move pc220 l220 df220 m220 .rsi (by simp [sysvCalleeSaved])
    r220 (by rw [r220 _ (by decide)];exact h220.slot)
  have x220 : s223.regs.get .rsi = addr (sum.toNat+w.amount.toNat) := by rw [d220,r216 .rsi (by decide),grsi,x216];exact (BitVec.ofNat_add sum.toNat w.amount.toNat).symm
  have b223 : s223.mem.read = s.mem.read := by rw [m220];exact b220
  obtain ⟨s229,h229,p223,m223,r223⟩ := branch223 ha h223 (2^64 ≤ sum.toNat+w.amount.toNat) (by
      simp only [Cc.eval,cf220,decide_eq_true_eq];rw [r216 .rsi (by decide),grsi,x216,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)])
  have b229 : s229.mem.read = s.mem.read := by rw [m223];exact b223
  exact ⟨_,
    h229,
    ((p216.join p220).join p223),
    b229,
    (by rw [r223, r220 .rdi (by decide), r216 .rdi (by decide), grdi]),
    (by rw [r223, r220 .rdx (by decide), r216 .rdx (by decide), grdx]),
    (by rw [r223, r220 .r8 (by decide), r216 .r8 (by decide), gr8]),
    (by rw [r223, r220 .r9 (by decide), r216 .r9 (by decide), gr9]),
    (by rw [r223, r220 .r11 (by decide), r216 .r11 (by decide), gr11]),
    (by rw [r223, x220]),
    (by rw [r223, r220 .rcx (by decide), r216 .rcx (by decide), grcx]),
    (by rw [r223, r220 .r10 (by decide), r216 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetBuildersSweepWithdrawals
