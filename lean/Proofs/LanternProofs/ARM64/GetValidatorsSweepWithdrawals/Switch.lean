import LanternProofs.ValidatorSweepMatching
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

def switchLog (e : Env) (a : Args) : List Event := [
    ev e 51 (rd (a.out+32) 8),
    ev e 52]


theorem runSwitch (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 51 s)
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
    (g1 : get s 1 = addr (sum.toNat)) :
    ∃ t, Ready e 53 t ∧
      Segment e s t (switchLog e a) ∧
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
      get t 1 = addr (sum.toNat) ∧
      get t 3 = addr (a.out) ∧
      get t 6 = addr (ws.size) := by
  let s51 := s
  have h51 : Ready e 51 s51 := h
  have b51 : s51.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := readAt ha h51 (by decide) 6 4 32 (by decide) rfl
    (readOut ha h51 (outSpan he (off:=32) (by decide) (by decide)))
    (by rw [g4];exact (BitVec.ofNat_add (a.out) 32).symm) (ws.size) (by rw [b51];exact pub.count.2)
  have b52 : s52.mem.read8 = s.mem.read8 := by rw [m51]
  have cpu52 : e.prog.evalInst (.logicalShift .W64 .ORR (r 3) .xzr (r 4) .LSL 0) s52 = (put s52 3 (addr (a.out))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s52 3 w).advancePC) (show get s52 4 = addr (a.out) from (by rw [r51 4 (by decide) (by decide), g4]))
  obtain ⟨s53,h53,p52,x52,r52,m52⟩ := register ha h52 (by decide)
    (op:=.logicalShift .W64 .ORR (r 3) .xzr (r 4) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu52 [] (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have b53 : s53.mem.read8 = s.mem.read8 := by rw [m52];exact b52
  exact ⟨_,
    h53,
    (p51.join p52),
    b53,
    (by rw [r52 0 (by decide) (by decide), r51 0 (by decide) (by decide), g0]),
    (by rw [r52 2 (by decide) (by decide), r51 2 (by decide) (by decide), g2]),
    (by rw [r52 4 (by decide) (by decide), r51 4 (by decide) (by decide), g4]),
    (by rw [r52 11 (by decide) (by decide), r51 11 (by decide) (by decide), g11]),
    (by rw [r52 9 (by decide) (by decide), r51 9 (by decide) (by decide), g9]),
    (by rw [r52 10 (by decide) (by decide), r51 10 (by decide) (by decide), g10]),
    (by rw [r52 12 (by decide) (by decide), r51 12 (by decide) (by decide), g12]),
    (by rw [r52 13 (by decide) (by decide), r51 13 (by decide) (by decide), g13]),
    (by rw [r52 5 (by decide) (by decide), r51 5 (by decide) (by decide), g5]),
    (by rw [r52 7 (by decide) (by decide), r51 7 (by decide) (by decide), g7]),
    (by rw [r52 1 (by decide) (by decide), r51 1 (by decide) (by decide), g1]),
    x52,
    (by rw [r52 6 (by decide) (by decide), x51])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
