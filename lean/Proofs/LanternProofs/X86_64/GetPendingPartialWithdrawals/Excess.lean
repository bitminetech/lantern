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

def excessLog (e : Env) (_a : Args) : Log := [
    entry e 332 i332,
    entry e 335 i335]

def excessData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runExcess (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a s 332)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (pending a k))
    (gr11 : s.regs.get .r11 = addr (idx))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (32000000000)) :
    ∃ t, Ready e a t (if amount.toNat ≤ 32000000000 then 435 else 337) ∧
      Segment e s t (excessLog e a) (excessData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (pending a k) ∧
      t.regs.get .r11 = addr (idx) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (32000000000) := by
  let s332 := s
  have h332 : Ready e a s332 332 := h
  have b332 : s332.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st332 : step i332 s332 = s335
  obtain ⟨pc332,l332,df332,m332,cf332,zf332,r332⟩ := exec332 h332.live st332.symm
  have p332 := single ha h332 i332 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st332.symm (xs:=[]) rfl
  have h335 : Ready e a s335 335 := h332.store pc332 l332 df332 r332 (by unfold Frame;rw [m332];exact h332.frame) rfl
  have b335 : s335.mem.read = s.mem.read := by rw [m332]
  obtain ⟨s337,h337,p335,m335,r335⟩ := branch335 ha h335 (amount.toNat ≤ 32000000000) (by
      simp [Cc.eval,cf332];rw [gr10,addrVal (by decide : 32000000000 < 2^64),grsi,addrVal (UInt64.toNat_lt _)])
  have b337 : s337.mem.read = s.mem.read := by rw [m335];exact b335
  exact ⟨_,
    h337,
    (p332.join p335),
    b337,
    (by rw [r335, r332, grdi]),
    (by rw [r335, r332, grdx]),
    (by rw [r335, r332, gr8]),
    (by rw [r335, r332, gr9]),
    (by rw [r335, r332, gr11]),
    (by rw [r335, r332, grsi]),
    (by rw [r335, r332, grcx]),
    (by rw [r335, r332, gr10])⟩

end Lantern.Proofs.X86_64.GetPendingPartialWithdrawals
