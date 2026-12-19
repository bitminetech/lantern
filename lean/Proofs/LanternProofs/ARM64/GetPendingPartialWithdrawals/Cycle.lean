import LanternProofs.PartialSweepAmounts
import LanternProofs.GetPendingPartialWithdrawals
import LanternProofs.ARM64.GetPendingPartialWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetPendingPartialWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetPendingPartialWithdrawals
open Lantern.Proofs.GetPendingPartialWithdrawals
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

def cycleLog (e : Env) (_a : Args) : List Event := [
    ev e 155]


theorem runCycle (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 155 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k)) :
    ∃ t, Ready e 156 t ∧
      Segment e s t (cycleLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a (k+1)) := by
  let s155 := s
  have h155 : Ready e 155 s155 := h
  have b155 : s155.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu155 : e.prog.evalInst (immOp .ADD 5 5 0x18) s155 = (put s155 5 (addr (pending a (k+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g5];exact congrArg (fun w => (put s155 5 w).advancePC) (advanceQueue a k)
  obtain ⟨s156,h156,p155,x155,r155,m155⟩ := register ha h155 (by decide)
    (op:=immOp .ADD 5 5 0x18) rfl rfl rfl 5 (by decide) _ cpu155 [] (Event.mk.injEq .. |>.mpr ⟨h155.pc,h155.sp,rfl,rfl⟩)
  have b156 : s156.mem.read8 = s.mem.read8 := by rw [m155]
  exact ⟨_,
    h156,
    p155,
    b156,
    (by rw [r155 0 (by decide) (by decide), g0]),
    (by rw [r155 2 (by decide) (by decide), g2]),
    (by rw [r155 4 (by decide) (by decide), g4]),
    (by rw [r155 11 (by decide) (by decide), g11]),
    (by rw [r155 9 (by decide) (by decide), g9]),
    (by rw [r155 10 (by decide) (by decide), g10]),
    (by rw [r155 12 (by decide) (by decide), g12]),
    (by rw [r155 13 (by decide) (by decide), g13]),
    x155⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
