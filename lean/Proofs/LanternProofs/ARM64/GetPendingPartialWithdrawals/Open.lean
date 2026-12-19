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

def openLog (e : Env) (_a : Args) : List Event := [
    ev e 41,
    ev e 42,
    ev e 43]


theorem runOpen (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 41 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (a.queued))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (pending a k))
    (g7 : get s 7 = addr (idx)) :
    ∃ t, Ready e 44 t ∧
      Segment e s t (openLog e a) ∧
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
      get t 1 = addr (0) ∧
      get t 3 = addr (a.prior) ∧
      get t 6 = addr (a.used) := by
  let s41 := s
  have h41 : Ready e 41 s41 := h
  have b41 : s41.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu41 : e.prog.evalInst (movZ 1 0x0) s41 = (put s41 1 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s42,h42,p41,x41,r41,m41⟩ := register ha h41 (by decide)
    (op:=movZ 1 0x0) rfl rfl rfl 1 (by decide) _ cpu41 [] (Event.mk.injEq .. |>.mpr ⟨h41.pc,h41.sp,rfl,rfl⟩)
  have b42 : s42.mem.read8 = s.mem.read8 := by rw [m41]
  have cpu42 : e.prog.evalInst (.logicalShift .W64 .ORR (r 3) .xzr (r 2) .LSL 0) s42 = (put s42 3 (addr (a.prior))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s42 3 w).advancePC) (show get s42 2 = addr (a.prior) from (by rw [r41 2 (by decide) (by decide), g2]))
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := register ha h42 (by decide)
    (op:=.logicalShift .W64 .ORR (r 3) .xzr (r 2) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu42 [] (Event.mk.injEq .. |>.mpr ⟨h42.pc,h42.sp,rfl,rfl⟩)
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42];exact b42
  have cpu43 : e.prog.evalInst (.logicalShift .W64 .ORR (r 6) .xzr (r 11) .LSL 0) s43 = (put s43 6 (addr (a.used))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s43 6 w).advancePC) (show get s43 11 = addr (a.used) from (by rw [r42 11 (by decide) (by decide), r41 11 (by decide) (by decide), g11]))
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op:=.logicalShift .W64 .ORR (r 6) .xzr (r 11) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu43 [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43];exact b43
  exact ⟨_,
    h44,
    ((p41.join p42).join p43),
    b44,
    (by rw [r43 0 (by decide) (by decide), r42 0 (by decide) (by decide), r41 0 (by decide) (by decide), g0]),
    (by rw [r43 2 (by decide) (by decide), r42 2 (by decide) (by decide), r41 2 (by decide) (by decide), g2]),
    (by rw [r43 4 (by decide) (by decide), r42 4 (by decide) (by decide), r41 4 (by decide) (by decide), g4]),
    (by rw [r43 11 (by decide) (by decide), r42 11 (by decide) (by decide), r41 11 (by decide) (by decide), g11]),
    (by rw [r43 9 (by decide) (by decide), r42 9 (by decide) (by decide), r41 9 (by decide) (by decide), g9]),
    (by rw [r43 10 (by decide) (by decide), r42 10 (by decide) (by decide), r41 10 (by decide) (by decide), g10]),
    (by rw [r43 12 (by decide) (by decide), r42 12 (by decide) (by decide), r41 12 (by decide) (by decide), g12]),
    (by rw [r43 13 (by decide) (by decide), r42 13 (by decide) (by decide), r41 13 (by decide) (by decide), g13]),
    (by rw [r43 5 (by decide) (by decide), r42 5 (by decide) (by decide), r41 5 (by decide) (by decide), g5]),
    (by rw [r43 7 (by decide) (by decide), r42 7 (by decide) (by decide), r41 7 (by decide) (by decide), g7]),
    (by rw [r43 1 (by decide) (by decide), r42 1 (by decide) (by decide), x41]),
    (by rw [r43 3 (by decide) (by decide), x42]),
    x43⟩

end Lantern.Proofs.ARM64.GetPendingPartialWithdrawals
