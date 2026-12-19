import LanternProofs.ValidatorSweepAmounts
import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def dueLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 81 (rd (source a idx+120) 8),
    ev e 82,
    ev e 83]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (hi : idx < a.validators)
    (h : Ready e 81 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx)) :
    ∃ t, Ready e (if epoch a < due m a idx then 86 else 84) t ∧
      Segment e s t (dueLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (amount.toNat) ∧
      get t 3 = addr (source a idx) := by
  let s81 := s
  have h81 : Ready e 81 s81 := h
  have b81 : s81.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s82,h82,p81,x81,r81,m81⟩ := readAt ha h81 (by decide) 8 3 120 (by decide) rfl
    (inRead ha h81 (itemAligned he hi (off:=120) (by decide) (by decide)).fit (itemAligned he hi (off:=120) (by decide) (by decide)).rd)
    (by rw [g3];exact (BitVec.ofNat_add (source a idx) 120).symm) (due m a idx) (by rw [b81];exact (read.read he (itemAligned he hi (off:=120) (by decide) (by decide)).toInput).trans rfl)
  have b82 : s82.mem.read8 = s.mem.read8 := by rw [m81]
  obtain ⟨s83,h83,p82,flags82,m82,r82⟩ := compareStep ha h82 (by decide) 13 8 rfl
  have b83 : s83.mem.read8 = s.mem.read8 := by rw [m82];exact b82
  obtain ⟨s84,h84,p83,m83,r83⟩ := branch ha h83 (by decide) (j:=86) .CC 12
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (epoch a < due m a idx)
    (by rw [flags82,subZero,r81 13 (by decide) (by decide),g13,addrVal (clockLt he),x81,addrVal (show due m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have b84 : s84.mem.read8 = s.mem.read8 := by rw [m83];exact b83
  exact ⟨_,
    h84,
    ((p81.join p82).join p83),
    b84,
    (by rw [r83 0, r82 0, r81 0 (by decide) (by decide), g0]),
    (by rw [r83 2, r82 2, r81 2 (by decide) (by decide), g2]),
    (by rw [r83 4, r82 4, r81 4 (by decide) (by decide), g4]),
    (by rw [r83 11, r82 11, r81 11 (by decide) (by decide), g11]),
    (by rw [r83 9, r82 9, r81 9 (by decide) (by decide), g9]),
    (by rw [r83 10, r82 10, r81 10 (by decide) (by decide), g10]),
    (by rw [r83 12, r82 12, r81 12 (by decide) (by decide), g12]),
    (by rw [r83 13, r82 13, r81 13 (by decide) (by decide), g13]),
    (by rw [r83 5, r82 5, r81 5 (by decide) (by decide), g5]),
    (by rw [r83 7, r82 7, r81 7 (by decide) (by decide), g7]),
    (by rw [r83 1, r82 1, r81 1 (by decide) (by decide), g1]),
    (by rw [r83 3, r82 3, r81 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
