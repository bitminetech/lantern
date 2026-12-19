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

def growLog (e : Env) (_a : Args) : List Event := [
    ev e 92]


theorem runGrow (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e 92 s)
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
    (g6 : get s 6 = addr (32000000000)) :
    ∃ t, Ready e 93 t ∧
      Segment e s t (growLog e a) ∧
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
      get t 3 = addr (source a idx) ∧
      get t 6 = addr (2048000000000) := by
  let s92 := s
  have h92 : Ready e 92 s92 := h
  have b92 : s92.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu92 : e.prog.evalInst (.bitfield .W64 .UBFM (r 6) (r 6) 58 57) s92 = (put s92 6 (addr (2048000000000))).advancePC := by
    change (put s92 6 (get s92 6 <<< (6:Nat))).advancePC = _
    rw [g6];rfl
  obtain ⟨s93,h93,p92,x92,r92,m92⟩ := register ha h92 (by decide)
    (op:=.bitfield .W64 .UBFM (r 6) (r 6) 58 57) rfl rfl rfl 6 (by decide) _ cpu92 [] (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have b93 : s93.mem.read8 = s.mem.read8 := by rw [m92]
  exact ⟨_,
    h93,
    p92,
    b93,
    (by rw [r92 0 (by decide) (by decide), g0]),
    (by rw [r92 2 (by decide) (by decide), g2]),
    (by rw [r92 4 (by decide) (by decide), g4]),
    (by rw [r92 11 (by decide) (by decide), g11]),
    (by rw [r92 9 (by decide) (by decide), g9]),
    (by rw [r92 10 (by decide) (by decide), g10]),
    (by rw [r92 12 (by decide) (by decide), g12]),
    (by rw [r92 13 (by decide) (by decide), g13]),
    (by rw [r92 5 (by decide) (by decide), g5]),
    (by rw [r92 7 (by decide) (by decide), g7]),
    (by rw [r92 1 (by decide) (by decide), g1]),
    (by rw [r92 3 (by decide) (by decide), g3]),
    x92⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
