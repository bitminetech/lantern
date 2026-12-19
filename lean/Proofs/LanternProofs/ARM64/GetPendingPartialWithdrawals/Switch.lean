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

def switchLog (e : Env) (a : Args) : List Event := [
    ev e 55 (rd (a.out+32) 8),
    ev e 56]


theorem runSwitch (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 55 s)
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
    (g1 : get s 1 = addr (sum.toNat)) :
    ∃ t, Ready e 57 t ∧
      Segment e s t (switchLog e a) ∧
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
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (ws.size) := by
  let s55 := s
  have h55 : Ready e 55 s55 := h
  have b55 : s55.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s56,h56,p55,x55,r55,m55⟩ := readAt ha h55 (by decide) 6 4 32 (by decide) rfl
    (readOut ha h55 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 32).symm) (ws.size) (by rw [b55];exact pub.count.2)
  have b56 : s56.mem.read8 = s.mem.read8 := by rw [m55]
  have cpu56 : e.prog.evalInst (.logicalShift .W64 .ORR (r 3) .xzr (r 4) .LSL 0) s56 = (put s56 3 (addr (a.out))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s56 3 w).advancePC) (show get s56 4 = addr (a.out) from (by rw [r55 4 (by decide) (by decide), g4]))
  obtain ⟨s57,h57,p56,x56,r56,m56⟩ := register ha h56 (by decide)
    (op:=.logicalShift .W64 .ORR (r 3) .xzr (r 4) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu56 [] (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have b57 : s57.mem.read8 = s.mem.read8 := by rw [m56];exact b56
  exact ⟨_,
    h57,
    (p55.join p56),
    b57,
    (by rw [r56 0 (by decide) (by decide), r55 0 (by decide) (by decide), g0]),
    (by rw [r56 2 (by decide) (by decide), r55 2 (by decide) (by decide), g2]),
    (by rw [r56 4 (by decide) (by decide), r55 4 (by decide) (by decide), g4]),
    (by rw [r56 11 (by decide) (by decide), r55 11 (by decide) (by decide), g11]),
    (by rw [r56 9 (by decide) (by decide), r55 9 (by decide) (by decide), g9]),
    (by rw [r56 10 (by decide) (by decide), r55 10 (by decide) (by decide), g10]),
    (by rw [r56 12 (by decide) (by decide), r55 12 (by decide) (by decide), g12]),
    (by rw [r56 13 (by decide) (by decide), r55 13 (by decide) (by decide), g13]),
    (by rw [r56 5 (by decide) (by decide), r55 5 (by decide) (by decide), g5]),
    (by rw [r56 7 (by decide) (by decide), r55 7 (by decide) (by decide), g7]),
    (by rw [r56 1 (by decide) (by decide), r55 1 (by decide) (by decide), g1]),
    x56,
    (by rw [r56 6 (by decide) (by decide), x55])⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
