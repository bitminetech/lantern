import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def wrapLog (e : Env) (_a : Args) : List Event := [
    ev e 135]


theorem runWrap (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 135 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a)) :
    ∃ t, Ready e 136 t ∧
      Segment e s t (wrapLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (0) := by
  let s135 := s
  have h135 : Ready e 135 s135 := h
  have b135 : s135.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu135 : e.prog.evalInst (movZ 5 0x0) s135 = (put s135 5 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s136,h136,p135,x135,r135,m135⟩ := register ha h135 (by decide)
    (op:=movZ 5 0x0) rfl rfl rfl 5 (by decide) _ cpu135 [] (Event.mk.injEq .. |>.mpr ⟨h135.pc,h135.sp,rfl,rfl⟩)
  have b136 : s136.mem.read8 = s.mem.read8 := by rw [m135]
  exact ⟨_,
    h136,
    p135,
    b136,
    (by rw [r135 0 (by decide) (by decide), g0]),
    (by rw [r135 2 (by decide) (by decide), g2]),
    (by rw [r135 4 (by decide) (by decide), g4]),
    (by rw [r135 11 (by decide) (by decide), g11]),
    (by rw [r135 9 (by decide) (by decide), g9]),
    (by rw [r135 10 (by decide) (by decide), g10]),
    (by rw [r135 12 (by decide) (by decide), g12]),
    (by rw [r135 13 (by decide) (by decide), g13]),
    x135⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
