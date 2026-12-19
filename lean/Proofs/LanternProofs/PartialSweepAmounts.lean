import LanternProofs.PartialSweepMatching

namespace Lantern.Proofs.GetPendingPartialWithdrawals

open Lantern.Reference Lantern.Reference.GetPendingPartialWithdrawals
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

theorem addrIndex (i : Nat) : addr i = addr (named i).toNat := by
  change BitVec.ofNat 64 i = BitVec.ofNat 64 (UInt64.ofNat i).toNat
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  change i % 2^64 = i % (2^64) % (2^64)
  exact (Nat.mod_mod ..).symm

theorem tagIndex (w : UInt64) (i : Nat) : addr w.toNat ≠ addr i ↔ w ≠ named i := by
  rw [addrIndex i]
  exact tags _ _

theorem amountZero (v : UInt64) : addr v.toNat = 0 ↔ v = 0 := by
  rw [← UInt64.toNat_inj]
  exact sameAddr v.toNat_lt (UInt64.toNat_lt 0)

theorem netWord (safe : sum.toNat ≤ balance m a idx) :
    addr (balance m a idx) - addr sum.toNat = addr (net m a idx sum).toNat := by
  rw [netNat safe,AddBuilderToRegistry.addrDiff safe]

theorem lessWord (more : 32000000000 < amount.toNat) :
    addr amount.toNat - addr 32000000000 =
    addr (amount-32000000000).toNat := by
  have eq := show (32000000000 : UInt64).toNat = 32000000000 by decide
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le,eq];omega),eq,
    AddBuilderToRegistry.addrDiff (Nat.le_of_lt more)]

end Lantern.Proofs.GetPendingPartialWithdrawals
