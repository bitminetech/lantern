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

def wkLog (e : Env) (_a : Args) (_j : Nat) : Log := [
    entry e 213 i213,
    entry e 217 i217,
    entry e 220 i220]

def wkData (_e : Env) (a : Args) (j : Nat) : List DataAccess := [
    rd (dest a j+48) 8]


theorem runWK (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {w : Withdrawal} (row : ws[j]? = some w)
    (h : Ready e a s 213)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n+1)) :
    ∃ t, Ready e a t (if w.validatorIndex ≠ named idx then 235 else 222) ∧
      Segment e s t (wkLog e a j) (wkData e a j) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (dest a j) ∧
      t.regs.get .r10 = addr (n+1) := by
  let s213 := s
  have h213 : Ready e a s213 213 := h
  have b213 : s213.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  have ahead := publishedRow pub row
  generalize st213 : step i213 s213 = s217
  obtain ⟨pc213,l213,df213,m213,d213,r213⟩ := exec213 h213.live st213.symm
  have loc213 : s213.regs.get .rcx + 48 = addr (dest a j+48) := by rw [grcx];exact (BitVec.ofNat_add (dest a j) 48).symm
  erw [loc213] at d213
  have p213 := single ha h213 i213 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st213.symm
    (xs:=[rd (dest a j+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i213,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc213)
  have h217 : Ready e a s217 217 := h213.move pc213 l213 df213 m213 .rax (by simp [sysvCalleeSaved])
    r213 (by rw [r213 _ (by decide)];exact h213.slot)
  have x213 : s217.regs.get .rax = addr (w.validatorIndex.toNat) := by exact d213.trans (readWord (s:=s213) (destSpan he (i:=j) (Nat.lt_of_lt_of_le ahead.1 small) (n:=8) (off:=48) (by decide) (by decide)).fit (show u64At s213.mem.read (dest a j+48) = w.validatorIndex.toNat from by rw [b213];exact ahead.2.1))
  have b217 : s217.mem.read = s.mem.read := by rw [m213]
  generalize st217 : step i217 s217 = s220
  obtain ⟨pc217,l217,df217,m217,cf217,zf217,r217⟩ := exec217 h217.live st217.symm
  have p217 := single ha h217 i217 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st217.symm (xs:=[]) rfl
  have h220 : Ready e a s220 220 := h217.store pc217 l217 df217 r217 (by unfold Frame;rw [m217];exact h217.frame) rfl
  have b220 : s220.mem.read = s.mem.read := by rw [m217];exact b217
  obtain ⟨s222,h222,p220,m220,r220⟩ := branch220 ha h220 (w.validatorIndex ≠ named idx) (by
      rw [show Cc.eval .ne s220.flags = !s220.flags.zf from rfl,zf217,x213,r213 .r11 (by decide),gr11];rw [different];exact tagIndex _ _)
  have b222 : s222.mem.read = s.mem.read := by rw [m220];exact b220
  exact ⟨_,
    h222,
    ((p213.join p217).join p220),
    b222,
    (by rw [r220, r217, r213 .rdi (by decide), grdi]),
    (by rw [r220, r217, r213 .rdx (by decide), grdx]),
    (by rw [r220, r217, r213 .r8 (by decide), gr8]),
    (by rw [r220, r217, r213 .r9 (by decide), gr9]),
    (by rw [r220, r217, r213 .r11 (by decide), gr11]),
    (by rw [r220, r217, r213 .rsi (by decide), grsi]),
    (by rw [r220, r217, r213 .rcx (by decide), grcx]),
    (by rw [r220, r217, r213 .r10 (by decide), gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
