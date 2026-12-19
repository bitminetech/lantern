import LanternProofs.ValidatorSweepMatching

namespace Lantern.Proofs.GetValidatorsSweepWithdrawals

open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Reference.GetBuilderWithdrawals (Answer)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (Withdrawal AccessorError TransitionError appendWithdrawal liftAccessor liftArith)
open EthLib.Base.Uint64 (addChecked)
open Lantern.Models
set_option maxHeartbeats 360000
set_option maxRecDepth 24000

variable {a : Args} {m b : Memory} {pos idx k j n : Nat} {next amount sum : UInt64}
  {ws : Array Withdrawal} {w : Withdrawal} {xs : List Withdrawal}


open AddBuilderToRegistry (addrVal)

theorem prefixLt (m : Memory) (a : Args) (idx : Nat) : prefixByte m a idx < 2^64 := by
  have h := oneLt m (source a idx+48)
  rw [prefixRead] at h
  omega

theorem lastLt (a : Args) : lastPrefix a.era < 2^64 := by cases a.era <;> decide

theorem sameAddr {p q : Nat} (hp : p < 2^64) (hq : q < 2^64) : addr p = addr q ↔ p = q := by
  rw [← BitVec.toNat_inj,addrVal hp,addrVal hq]

theorem wordEq {p q : Nat} (hp : p < 2^64) (hq : q < 2^64) :
    (addr p - addr q == 0) = true ↔ p = q := by
  rw [beq_iff_eq,← sameAddr hp hq]
  bv_omega

theorem notEq {p q : Nat} (hp : p < 2^64) (hq : q < 2^64) :
    (!(addr p - addr q == 0)) = true ↔ p ≠ q := by
  rw [different]
  exact not_congr (sameAddr hp hq)

theorem amountZero (v : UInt64) : addr v.toNat = 0 ↔ v = 0 := by
  rw [← UInt64.toNat_inj]
  exact sameAddr v.toNat_lt (UInt64.toNat_lt 0)

theorem netWord (safe : sum.toNat ≤ balance m a idx) :
    addr (balance m a idx) - addr sum.toNat = addr (net m a idx sum).toNat := by
  rw [netNat safe,AddBuilderToRegistry.addrDiff safe]

theorem lessWord (more : ceilingAt m a idx < amount.toNat) :
    addr amount.toNat - addr (ceilingAt m a idx) =
    addr (amount-UInt64.ofNat (ceilingAt m a idx)).toNat := by
  have eq := UInt64.toNat_ofNat_of_lt' (capLt m a idx)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,eq];omega),eq,
    AddBuilderToRegistry.addrDiff (Nat.le_of_lt more)]

end Lantern.Proofs.GetValidatorsSweepWithdrawals
