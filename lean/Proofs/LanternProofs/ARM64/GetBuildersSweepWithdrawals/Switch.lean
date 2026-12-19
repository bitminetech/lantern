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

def switchLog (e : Env) (a : Args) : List Event := [
    ev e 48 (rd (a.out+32) 8),
    ev e 49]


theorem runSwitch (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 48 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx))
    (g7 : get s 7 = addr ((named idx).toNat))
    (g1 : get s 1 = addr (sum.toNat)) :
    ∃ t, Ready e 50 t ∧
      Segment e s t (switchLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (idx) ∧
      get t 7 = addr ((named idx).toNat) ∧
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (ws.size) := by
  let s48 := s
  have h48 : Ready e 48 s48 := h
  have b48 : s48.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := readAt ha h48 (by decide) 6 4 32 (by decide) rfl
    (readOut ha h48 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 32).symm) (ws.size) (by rw [b48];exact pub.count.2)
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48]
  have cpu49 : e.prog.evalInst (.logicalShift .W64 .ORR (r 3) .xzr (r 4) .LSL 0) s49 = (put s49 3 (addr (a.out))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s49 3 w).advancePC) (show get s49 4 = addr (a.out) from (by rw [r48 4 (by decide) (by decide), g4]))
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := register ha h49 (by decide)
    (op:=.logicalShift .W64 .ORR (r 3) .xzr (r 4) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu49 [] (Event.mk.injEq .. |>.mpr ⟨h49.pc,h49.sp,rfl,rfl⟩)
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49];exact b49
  exact ⟨_,
    h50,
    (p48.join p49),
    b50,
    (by rw [r49 0 (by decide) (by decide), r48 0 (by decide) (by decide), g0]),
    (by rw [r49 2 (by decide) (by decide), r48 2 (by decide) (by decide), g2]),
    (by rw [r49 4 (by decide) (by decide), r48 4 (by decide) (by decide), g4]),
    (by rw [r49 11 (by decide) (by decide), r48 11 (by decide) (by decide), g11]),
    (by rw [r49 9 (by decide) (by decide), r48 9 (by decide) (by decide), g9]),
    (by rw [r49 10 (by decide) (by decide), r48 10 (by decide) (by decide), g10]),
    (by rw [r49 12 (by decide) (by decide), r48 12 (by decide) (by decide), g12]),
    (by rw [r49 13 (by decide) (by decide), r48 13 (by decide) (by decide), g13]),
    (by rw [r49 5 (by decide) (by decide), r48 5 (by decide) (by decide), g5]),
    (by rw [r49 7 (by decide) (by decide), r48 7 (by decide) (by decide), g7]),
    (by rw [r49 1 (by decide) (by decide), r48 1 (by decide) (by decide), g1]),
    x49,
    (by rw [r49 6 (by decide) (by decide), x48])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
