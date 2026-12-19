import LanternProofs.X86_64.GetValidatorsSweepWithdrawals.ReadFlag
import LanternProofs.ValidatorSweepAmounts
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

def excessLog (e : Env) (_a : Args) : Log := [
    entry e 358 i358,
    entry e 361 i361]

def excessData (_e : Env) (_a : Args) : List DataAccess := [
    ]


theorem runExcess (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e a s 358)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grdx : s.regs.get .rdx = addr (a.prior))
    (gr8 : s.regs.get .r8 = addr (a.out))
    (gr9 : s.regs.get .r9 = addr (idx))
    (gr11 : s.regs.get .r11 = addr ((named idx).toNat))
    (grsi : s.regs.get .rsi = addr (amount.toNat))
    (grcx : s.regs.get .rcx = addr (source a idx))
    (gr10 : s.regs.get .r10 = addr (ceilingAt m a idx)) :
    ∃ t, Ready e a t (if amount.toNat ≤ ceilingAt m a idx then 449 else 363) ∧
      Segment e s t (excessLog e a) (excessData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rdx = addr (a.prior) ∧
      t.regs.get .r8 = addr (a.out) ∧
      t.regs.get .r9 = addr (idx) ∧
      t.regs.get .r11 = addr ((named idx).toNat) ∧
      t.regs.get .rsi = addr (amount.toNat) ∧
      t.regs.get .rcx = addr (source a idx) ∧
      t.regs.get .r10 = addr (ceilingAt m a idx) := by
  let s358 := s
  have h358 : Ready e a s358 358 := h
  have b358 : s358.mem.read = s.mem.read := rfl
  have hk := pub.done.1
  have read := frame pub small
  generalize st358 : step i358 s358 = s361
  obtain ⟨pc358,l358,df358,m358,cf358,zf358,r358⟩ := exec358 h358.live st358.symm
  have p358 := single ha h358 i358 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st358.symm (xs:=[]) rfl
  have h361 : Ready e a s361 361 := h358.store pc358 l358 df358 r358 (by unfold Frame;rw [m358];exact h358.frame) rfl
  have b361 : s361.mem.read = s.mem.read := by rw [m358]
  obtain ⟨s363,h363,p361,m361,r361⟩ := branch361 ha h361 (amount.toNat ≤ ceilingAt m a idx) (by
      simp [Cc.eval,cf358];rw [gr10,addrVal (capLt _ _ _),grsi,addrVal (UInt64.toNat_lt _)])
  have b363 : s363.mem.read = s.mem.read := by rw [m361];exact b361
  exact ⟨_,
    h363,
    (p358.join p361),
    b363,
    (by rw [r361, r358, grdi]),
    (by rw [r361, r358, grdx]),
    (by rw [r361, r358, gr8]),
    (by rw [r361, r358, gr9]),
    (by rw [r361, r358, gr11]),
    (by rw [r361, r358, grsi]),
    (by rw [r361, r358, grcx]),
    (by rw [r361, r358, gr10])⟩

end Lantern.Proofs.X86_64.GetValidatorsSweepWithdrawals
