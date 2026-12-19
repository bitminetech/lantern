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

def openLog (e : Env) (_a : Args) : List Event := [
    ev e 36,
    ev e 37,
    ev e 38,
    ev e 39]


theorem runOpen (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (hi : idx < a.validators)
    (h : Ready e 36 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.validators))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e 40 t ∧
      Segment e s t (openLog e a) ∧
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
      get t 1 = addr (0) ∧
      get t 3 = addr (a.prior) ∧
      get t 6 = addr (a.used) := by
  let s36 := s
  have h36 : Ready e 36 s36 := h
  have b36 : s36.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu36 : e.prog.evalInst (.logicalShift .W64 .ORR (r 7) .xzr (r 5) .LSL 0) s36 = (put s36 7 (addr ((named idx).toNat))).advancePC := by
    rw [← idEq idx (Nat.lt_trans hi he.validatorsLt)];simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s36 7 w).advancePC) g5
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := register ha h36 (by decide)
    (op:=.logicalShift .W64 .ORR (r 7) .xzr (r 5) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu36 [] (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36]
  have cpu37 : e.prog.evalInst (movZ 1 0x0) s37 = (put s37 1 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s38,h38,p37,x37,r37,m37⟩ := register ha h37 (by decide)
    (op:=movZ 1 0x0) rfl rfl rfl 1 (by decide) _ cpu37 [] (Event.mk.injEq .. |>.mpr ⟨h37.pc,h37.sp,rfl,rfl⟩)
  have b38 : s38.mem.read8 = s.mem.read8 := by rw [m37];exact b37
  have cpu38 : e.prog.evalInst (.logicalShift .W64 .ORR (r 3) .xzr (r 2) .LSL 0) s38 = (put s38 3 (addr (a.prior))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s38 3 w).advancePC) (show get s38 2 = addr (a.prior) from (by rw [r37 2 (by decide) (by decide), r36 2 (by decide) (by decide), g2]))
  obtain ⟨s39,h39,p38,x38,r38,m38⟩ := register ha h38 (by decide)
    (op:=.logicalShift .W64 .ORR (r 3) .xzr (r 2) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu38 [] (Event.mk.injEq .. |>.mpr ⟨h38.pc,h38.sp,rfl,rfl⟩)
  have b39 : s39.mem.read8 = s.mem.read8 := by rw [m38];exact b38
  have cpu39 : e.prog.evalInst (.logicalShift .W64 .ORR (r 6) .xzr (r 11) .LSL 0) s39 = (put s39 6 (addr (a.used))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s39 6 w).advancePC) (show get s39 11 = addr (a.used) from (by rw [r38 11 (by decide) (by decide), r37 11 (by decide) (by decide), r36 11 (by decide) (by decide), g11]))
  obtain ⟨s40,h40,p39,x39,r39,m39⟩ := register ha h39 (by decide)
    (op:=.logicalShift .W64 .ORR (r 6) .xzr (r 11) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu39 [] (Event.mk.injEq .. |>.mpr ⟨h39.pc,h39.sp,rfl,rfl⟩)
  have b40 : s40.mem.read8 = s.mem.read8 := by rw [m39];exact b39
  exact ⟨_,
    h40,
    (((p36.join p37).join p38).join p39),
    b40,
    (by rw [r39 0 (by decide) (by decide), r38 0 (by decide) (by decide), r37 0 (by decide) (by decide), r36 0 (by decide) (by decide), g0]),
    (by rw [r39 2 (by decide) (by decide), r38 2 (by decide) (by decide), r37 2 (by decide) (by decide), r36 2 (by decide) (by decide), g2]),
    (by rw [r39 4 (by decide) (by decide), r38 4 (by decide) (by decide), r37 4 (by decide) (by decide), r36 4 (by decide) (by decide), g4]),
    (by rw [r39 11 (by decide) (by decide), r38 11 (by decide) (by decide), r37 11 (by decide) (by decide), r36 11 (by decide) (by decide), g11]),
    (by rw [r39 9 (by decide) (by decide), r38 9 (by decide) (by decide), r37 9 (by decide) (by decide), r36 9 (by decide) (by decide), g9]),
    (by rw [r39 10 (by decide) (by decide), r38 10 (by decide) (by decide), r37 10 (by decide) (by decide), r36 10 (by decide) (by decide), g10]),
    (by rw [r39 12 (by decide) (by decide), r38 12 (by decide) (by decide), r37 12 (by decide) (by decide), r36 12 (by decide) (by decide), g12]),
    (by rw [r39 13 (by decide) (by decide), r38 13 (by decide) (by decide), r37 13 (by decide) (by decide), r36 13 (by decide) (by decide), g13]),
    (by rw [r39 5 (by decide) (by decide), r38 5 (by decide) (by decide), r37 5 (by decide) (by decide), r36 5 (by decide) (by decide), g5]),
    (by rw [r39 7 (by decide) (by decide), r38 7 (by decide) (by decide), r37 7 (by decide) (by decide), x36]),
    (by rw [r39 1 (by decide) (by decide), r38 1 (by decide) (by decide), x37]),
    (by rw [r39 3 (by decide) (by decide), x38]),
    x39⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
