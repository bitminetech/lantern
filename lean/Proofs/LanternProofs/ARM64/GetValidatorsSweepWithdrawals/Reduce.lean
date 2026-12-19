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

def reduceLog (e : Env) (_a : Args) : List Event := [
    ev e 98]


theorem runReduce (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (more : ceilingAt m a idx < amount.toNat)
    (h : Ready e 98 s)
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
    (g3 : get s 3 = addr (source a idx))
    (g6 : get s 6 = addr (ceilingAt m a idx)) :
    ∃ t, Ready e 99 t ∧
      Segment e s t (reduceLog e a) ∧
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
      get t 1 = addr ((amount-UInt64.ofNat (ceilingAt m a idx)).toNat) ∧
      get t 3 = addr (source a idx) := by
  let s98 := s
  have h98 : Ready e 98 s98 := h
  have b98 : s98.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu98 : e.prog.evalInst (.addSubShift .W64 .SUB (r 1) (r 1) (r 6) .LSL 0) s98 = (put s98 1 (addr ((amount-UInt64.ofNat (ceilingAt m a idx)).toNat))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 1) (r 1) (r 6)) s98 = _;rw [subRegStep,g1,g6,lessWord more]
  obtain ⟨s99,h99,p98,x98,r98,m98⟩ := register ha h98 (by decide)
    (op:=.addSubShift .W64 .SUB (r 1) (r 1) (r 6) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu98 [] (Event.mk.injEq .. |>.mpr ⟨h98.pc,h98.sp,rfl,rfl⟩)
  have b99 : s99.mem.read8 = s.mem.read8 := by rw [m98]
  exact ⟨_,
    h99,
    p98,
    b99,
    (by rw [r98 0 (by decide) (by decide), g0]),
    (by rw [r98 2 (by decide) (by decide), g2]),
    (by rw [r98 4 (by decide) (by decide), g4]),
    (by rw [r98 11 (by decide) (by decide), g11]),
    (by rw [r98 9 (by decide) (by decide), g9]),
    (by rw [r98 10 (by decide) (by decide), g10]),
    (by rw [r98 12 (by decide) (by decide), g12]),
    (by rw [r98 13 (by decide) (by decide), g13]),
    (by rw [r98 5 (by decide) (by decide), g5]),
    (by rw [r98 7 (by decide) (by decide), g7]),
    x98,
    (by rw [r98 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
