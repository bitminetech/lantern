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

def wtLog (e : Env) (_a : Args) : Log := [
    entry e 208 i208,
    entry e 211 i211]

def wtData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runWT (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    (hn : n < 2^64)
    (h : Ready e a s 208)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (sum.toNat))
    (grcx : s.regs.get .rcx = addr (dest a j))
    (gr10 : s.regs.get .r10 = addr (n)) :
    ∃ t, Ready e a t (if n = 0 then 245 else 213) ∧
      Segment e s t (wtLog e a) (wtData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (sum.toNat) ∧
      t.regs.get .rcx = addr (dest a j) ∧
      t.regs.get .r10 = addr (n) := by
  let s208 := s
  have h208 : Ready e a s208 208 := h
  have b208 : s208.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st208 : step i208 s208 = s211
  obtain ⟨pc208,l208,df208,m208,zf208,r208⟩ := exec208 h208.live st208.symm
  have p208 := single ha h208 i208 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st208.symm (xs:=[]) rfl
  have h211 : Ready e a s211 211 := h208.store pc208 l208 df208 r208 (by unfold Frame;rw [m208];exact h208.frame) rfl
  have b211 : s211.mem.read = s.mem.read := by rw [m208]
  obtain ⟨s213,h213,p211,m211,r211⟩ := branch211 ha h211 (n = 0) (by
      simp only [Cc.eval,zf208,beq_iff_eq];rw [gr10];exact addrZero hn)
  have b213 : s213.mem.read = s.mem.read := by rw [m211];exact b211
  exact ⟨_,
    h213,
    (p208.join p211),
    b213,
    (by rw [r211, r208, grdi]),
    (by rw [r211, r208, grdx]),
    (by rw [r211, r208, gr8]),
    (by rw [r211, r208, gr9]),
    (by rw [r211, r208, gr11]),
    (by rw [r211, r208, grsi]),
    (by rw [r211, r208, grcx]),
    (by rw [r211, r208, gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
