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

def clipLog (e : Env) (_a : Args) : List Event := [
    ev e 96]


theorem runClip (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    {amount : UInt64}
    (h : Ready e 96 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g7 : get s 7 = addr (idx))
    (_g1 : get s 1 = addr (amount.toNat))
    (g3 : get s 3 = addr (source a idx))
    (g8 : get s 8 = addr (requested m a k)) :
    ∃ t, Ready e 97 t ∧
      Segment e s t (clipLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.validators) ∧
      get t 12 = addr (a.queued) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (pending a k) ∧
      get t 7 = addr (idx) ∧
      get t 1 = addr (requested m a k) ∧
      get t 3 = addr (source a idx) := by
  let s96 := s
  have h96 : Ready e 96 s96 := h
  have b96 : s96.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu96 : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 8) .LSL 0) s96 = (put s96 1 (addr (requested m a k))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s96 1 w).advancePC) (show get s96 8 = addr (requested m a k) from g8)
  obtain ⟨s97,h97,p96,x96,r96,m96⟩ := register ha h96 (by decide)
    (op:=.logicalShift .W64 .ORR (r 1) .xzr (r 8) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu96 [] (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  have b97 : s97.mem.read8 = s.mem.read8 := by rw [m96]
  exact ⟨_,
    h97,
    p96,
    b97,
    (by rw [r96 0 (by decide) (by decide), g0]),
    (by rw [r96 2 (by decide) (by decide), g2]),
    (by rw [r96 4 (by decide) (by decide), g4]),
    (by rw [r96 11 (by decide) (by decide), g11]),
    (by rw [r96 9 (by decide) (by decide), g9]),
    (by rw [r96 10 (by decide) (by decide), g10]),
    (by rw [r96 12 (by decide) (by decide), g12]),
    (by rw [r96 13 (by decide) (by decide), g13]),
    (by rw [r96 5 (by decide) (by decide), g5]),
    (by rw [r96 7 (by decide) (by decide), g7]),
    x96,
    (by rw [r96 3 (by decide) (by decide), g3])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
