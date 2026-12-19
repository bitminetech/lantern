import LanternProofs.AddValidatorToRegistry.Checks
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Octet

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

open Lantern.Reference.ForkDataRoot (Wrote)

def pathRecordLog (e : Env) (a : Args) : List Event := [
    ev e 58,
    ev e 59,
    ev e 60,
    ev e 61 (wr (vh a+8) 8),
    ev e 62,
    ev e 63,
    ev e 64,
    ev e 65]

theorem runRecord (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 58 s)
    (bank : Bank m a 8 s.mem.read8)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g11 : get s 11 = addr (a.count+1)) :
    ∃ t, Ready e 66 t ∧
      Segment e s t (pathRecordLog e a) ∧
      Bank m a 9 t.mem.read8 ∧
      get t 0 = addr (a.key) ∧
      get t 1 = addr (a.credentials) ∧
      get t 2 = addr (a.amount) ∧
      get t 3 = addr (vhEnd a) := by
  let s0 := s
  have h0 : Ready e 58 s0 := h
  have b0 : Bank m a 8 s0.mem.read8 := bank
  have cpu0 : e.prog.evalInst (.bitfield .W64 .UBFM (r 6) (r 5) 57 56) s0 = (put s0 6 (addr (a.count*128))).advancePC := by
    change (put s0 6 (get s0 5 <<< 7)).advancePC = _
    rw [g5];exact congrArg (fun w => (put s0 6 w).advancePC) (timesAddr _ 7)
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=.bitfield .W64 .UBFM (r 6) (r 5) 57 56) rfl rfl rfl 6 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : Bank m a 8 s1.mem.read8 := by rw [m0];exact b0
  have cpu1 : e.prog.evalInst (.addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0) s1 = (put s1 7 (addr (a.state+a.val))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 7) (r 0) (r 7)) s1 = _
    rw [addRegStep,r0 0 (by decide) (by decide),g0,r0 7 (by decide) (by decide),g7]
    exact congrArg (fun w => (put s1 7 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.addSubShift .W64 .ADD (r 7) (r 0) (r 7) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : Bank m a 8 s2.mem.read8 := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .ADD (r 7) (r 7) (r 6) .LSL 0) s2 = (put s2 7 (addr (a.state+a.val+a.count*128))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 7) (r 7) (r 6)) s2 = _
    rw [addRegStep,x1,r1 6 (by decide) (by decide),x0]
    exact congrArg (fun w => (put s2 7 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .ADD (r 7) (r 7) (r 6) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : Bank m a 8 s3.mem.read8 := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,w3,r3⟩ := publish ha h3 (by decide) (countLoc he).fit (countLoc he).wr
    11 4 8 rfl (by rw [r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),r0 4 (by decide) (by decide),g4];exact plusAddr _ 8 _ rfl) (v:=a.count+1) (by have := bounds he;omega) (by change get s3 11 = _;rw [r2 11 (by decide) (by decide),r1 11 (by decide) (by decide),r0 11 (by decide) (by decide),g11])
  have b4 : Bank m a 9 s4.mem.read8 := b3.next he (by decide) w3
  have cpu4 : e.prog.evalInst (.logicalShift .W64 .ORR (r 0) .xzr (r 1) .LSL 0) s4 = (put s4 0 (addr (a.key))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 0) .xzr (r 1) .LSL 0) s4 = (put s4 0 (get s4 1)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,show s4.readReg64 .xzr = 0#64 from rfl]
    rw [mv,r3 1,r2 1 (by decide) (by decide),r1 1 (by decide) (by decide),r0 1 (by decide) (by decide),g1]
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide)
    (op:=.logicalShift .W64 .ORR (r 0) .xzr (r 1) .LSL 0) rfl rfl rfl 0 (by decide) _ cpu4 [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have b5 : Bank m a 9 s5.mem.read8 := by rw [m4];exact b4
  have cpu5 : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 2) .LSL 0) s5 = (put s5 1 (addr (a.credentials))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 1) .xzr (r 2) .LSL 0) s5 = (put s5 1 (get s5 2)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,show s5.readReg64 .xzr = 0#64 from rfl]
    rw [mv,r4 2 (by decide) (by decide),r3 2,r2 2 (by decide) (by decide),r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2]
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := register ha h5 (by decide)
    (op:=.logicalShift .W64 .ORR (r 1) .xzr (r 2) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu5 [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have b6 : Bank m a 9 s6.mem.read8 := by rw [m5];exact b5
  have cpu6 : e.prog.evalInst (.logicalShift .W64 .ORR (r 2) .xzr (r 3) .LSL 0) s6 = (put s6 2 (addr (a.amount))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 2) .xzr (r 3) .LSL 0) s6 = (put s6 2 (get s6 3)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,show s6.readReg64 .xzr = 0#64 from rfl]
    rw [mv,r5 3 (by decide) (by decide),r4 3 (by decide) (by decide),r3 3,r2 3 (by decide) (by decide),r1 3 (by decide) (by decide),r0 3 (by decide) (by decide),g3]
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := register ha h6 (by decide)
    (op:=.logicalShift .W64 .ORR (r 2) .xzr (r 3) .LSL 0) rfl rfl rfl 2 (by decide) _ cpu6 [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  have b7 : Bank m a 9 s7.mem.read8 := by rw [m6];exact b6
  have cpu7 : e.prog.evalInst (.logicalShift .W64 .ORR (r 3) .xzr (r 7) .LSL 0) s7 = (put s7 3 (addr (a.state+a.val+a.count*128))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 3) .xzr (r 7) .LSL 0) s7 = (put s7 3 (get s7 7)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,State.writeReg,State.readReg,show s7.readReg64 .xzr = 0#64 from rfl]
    rw [mv,r6 7 (by decide) (by decide),r5 7 (by decide) (by decide),r4 7 (by decide) (by decide),r3 7,x2]
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := register ha h7 (by decide)
    (op:=.logicalShift .W64 .ORR (r 3) .xzr (r 7) .LSL 0) rfl rfl rfl 3 (by decide) _ cpu7 [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have b8 : Bank m a 9 s8.mem.read8 := by rw [m7];exact b7
  exact ⟨_,
    h8,
    (((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7),
    b8,
    by rw [r7 0 (by decide) (by decide),r6 0 (by decide) (by decide),r5 0 (by decide) (by decide),x4],
    by rw [r7 1 (by decide) (by decide),r6 1 (by decide) (by decide),x5],
    by rw [r7 2 (by decide) (by decide),x6],
    by rw [x7];rfl⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
