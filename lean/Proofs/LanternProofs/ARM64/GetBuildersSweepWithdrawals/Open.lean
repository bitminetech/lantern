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

def openLog (e : Env) (_a : Args) : List Event := [
    ev e 33,
    ev e 34,
    ev e 35,
    ev e 36]


theorem runOpen (ha : admitted e m a) (_he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 33 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (a.builders))
    (g12 : get s 12 = addr (maximum a))
    (g13 : get s 13 = addr (epoch a))
    (g5 : get s 5 = addr (idx)) :
    ∃ t, Ready e 37 t ∧
      Segment e s t (openLog e a) ∧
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
      get t 1 = addr (0) ∧
      get t 3 = addr (a.prior) ∧
      get t 6 = addr (a.used) := by
  let s33 := s
  have h33 : Ready e 33 s33 := h
  have b33 : s33.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu33 : e.prog.evalInst (.logicalImm .W64 .ORR (r 7) (r 5) 0x10000000000) s33 = (put s33 7 (addr ((named idx).toNat))).advancePC := by
    change (put s33 7 (get s33 5 ||| addr (2^40))).advancePC = _;rw [g5,flagEq]
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := register ha h33 (by decide)
    (op:=.logicalImm .W64 .ORR (r 7) (r 5) 0x10000000000) rfl rfl rfl 7 (by decide) _ cpu33 [] (Event.mk.injEq .. |>.mpr ⟨h33.pc,h33.sp,rfl,rfl⟩)
  have b34 : s34.mem.read8 = s.mem.read8 := by rw [m33]
  have cpu34 : e.prog.evalInst (movZ 1 0x0) s34 = (put s34 1 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s35,h35,p34,x34,r34,m34⟩ := register ha h34 (by decide)
    (op:=movZ 1 0x0) rfl rfl rfl 1 (by decide) _ cpu34 [] (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩)
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34];exact b34
  have cpu35 : e.prog.evalInst (.logicalShift .W64 .ORR (r 3) .xzr (r 2) .LSL 0) s35 = (put s35 3 (addr (a.prior))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s35 3 w).advancePC) (show get s35 2 = addr (a.prior) from (by rw [r34 2 (by decide) (by decide), r33 2 (by decide) (by decide), g2]))
  obtain ⟨s36,h36,p35,x35,r35,m35⟩ := register ha h35 (by decide)
    (op:=.logicalShift .W64 .ORR (r 3) .xzr (r 2) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu35 [] (Event.mk.injEq .. |>.mpr ⟨h35.pc,h35.sp,rfl,rfl⟩)
  have b36 : s36.mem.read8 = s.mem.read8 := by rw [m35];exact b35
  have cpu36 : e.prog.evalInst (.logicalShift .W64 .ORR (r 6) .xzr (r 11) .LSL 0) s36 = (put s36 6 (addr (a.used))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64];exact congrArg (fun w => (put s36 6 w).advancePC) (show get s36 11 = addr (a.used) from (by rw [r35 11 (by decide) (by decide), r34 11 (by decide) (by decide), r33 11 (by decide) (by decide), g11]))
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := register ha h36 (by decide)
    (op:=.logicalShift .W64 .ORR (r 6) .xzr (r 11) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu36 [] (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have b37 : s37.mem.read8 = s.mem.read8 := by rw [m36];exact b36
  exact ⟨_,
    h37,
    (((p33.join p34).join p35).join p36),
    b37,
    (by rw [r36 0 (by decide) (by decide), r35 0 (by decide) (by decide), r34 0 (by decide) (by decide), r33 0 (by decide) (by decide), g0]),
    (by rw [r36 2 (by decide) (by decide), r35 2 (by decide) (by decide), r34 2 (by decide) (by decide), r33 2 (by decide) (by decide), g2]),
    (by rw [r36 4 (by decide) (by decide), r35 4 (by decide) (by decide), r34 4 (by decide) (by decide), r33 4 (by decide) (by decide), g4]),
    (by rw [r36 11 (by decide) (by decide), r35 11 (by decide) (by decide), r34 11 (by decide) (by decide), r33 11 (by decide) (by decide), g11]),
    (by rw [r36 9 (by decide) (by decide), r35 9 (by decide) (by decide), r34 9 (by decide) (by decide), r33 9 (by decide) (by decide), g9]),
    (by rw [r36 10 (by decide) (by decide), r35 10 (by decide) (by decide), r34 10 (by decide) (by decide), r33 10 (by decide) (by decide), g10]),
    (by rw [r36 12 (by decide) (by decide), r35 12 (by decide) (by decide), r34 12 (by decide) (by decide), r33 12 (by decide) (by decide), g12]),
    (by rw [r36 13 (by decide) (by decide), r35 13 (by decide) (by decide), r34 13 (by decide) (by decide), r33 13 (by decide) (by decide), g13]),
    (by rw [r36 5 (by decide) (by decide), r35 5 (by decide) (by decide), r34 5 (by decide) (by decide), r33 5 (by decide) (by decide), g5]),
    (by rw [r36 7 (by decide) (by decide), r35 7 (by decide) (by decide), r34 7 (by decide) (by decide), x33]),
    (by rw [r36 1 (by decide) (by decide), r35 1 (by decide) (by decide), x34]),
    (by rw [r36 3 (by decide) (by decide), x35]),
    x36⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
