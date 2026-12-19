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

def pathLimitLog (e : Env) (a : Args) : List Event := [
    ev e 0,
    ev e 1,
    ev e 2,
    ev e 3 (rd (vh a+8) 8),
    ev e 4,
    ev e 5]

theorem runLimit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 0 s)
    (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount)) :
    ∃ t, Ready e (if failed a 0 then 107 else 6) t ∧
      Segment e s t (pathLimitLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.credentials) ∧
      get t 3 = addr (a.amount) ∧
      get t 4 = addr (vh a) ∧
      get t 5 = addr (a.count) := by
  let s0 := s
  have h0 : Ready e 0 s0 := h
  have b0 : s0.mem.read8 = m := orig
  have cpu0 : e.prog.evalInst (movZ 4 (match profile a with | .mainPhase => 296 | .mainAltair => 296 | .mainBellatrix => 296 | .mainElectra => 296 | .mainGloas => 296 | .miniPhase => 4392 | .miniAltair => 4392 | .miniBellatrix => 4392 | .miniElectra => 4392 | .miniGloas => 4392)) s0 = (put s0 4 (addr ((validators a.preset)%65536))).advancePC := by
    rw [movZStep];unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=movZ 4 (match profile a with | .mainPhase => 296 | .mainAltair => 296 | .mainBellatrix => 296 | .mainElectra => 296 | .mainGloas => 296 | .miniPhase => 4392 | .miniAltair => 4392 | .miniBellatrix => 4392 | .miniElectra => 4392 | .miniGloas => 4392)) rfl rfl rfl 4 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : s1.mem.read8 = m := by rw [m0];exact b0
  have cpu1 : e.prog.evalInst (.moveWide .W64 .MOVK (r 4) (match profile a with | .mainPhase => 8 | .mainAltair => 8 | .mainBellatrix => 8 | .mainElectra => 8 | .mainGloas => 8 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 0 | .miniElectra => 0 | .miniGloas => 0) 16) s1 = (put s1 4 (addr (validators a.preset))).advancePC := by
    change (put s1 4 ((get s1 4 &&& ~~~((0xffff#64) <<< 16)) |||
      (((match profile a with | .mainPhase => 8 | .mainAltair => 8 | .mainBellatrix => 8 | .mainElectra => 8 | .mainGloas => 8 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 0 | .miniElectra => 0 | .miniGloas => 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x0];unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.moveWide .W64 .MOVK (r 4) (match profile a with | .mainPhase => 8 | .mainAltair => 8 | .mainBellatrix => 8 | .mainElectra => 8 | .mainGloas => 8 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 0 | .miniElectra => 0 | .miniGloas => 0) 16) rfl rfl rfl 4 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = m := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .ADD (r 4) (r 0) (r 4) .LSL 0) s2 = (put s2 4 (addr (a.state+validators a.preset))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 4) (r 0) (r 4)) s2 = _
    rw [addRegStep,r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x1]
    exact congrArg (fun w => (put s2 4 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .ADD (r 4) (r 0) (r 4) .LSL 0) rfl rfl rfl 4 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : s3.mem.read8 = m := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := readAt ha h3 (by decide) 5 4 8 (by decide) rfl
    (inRead ha h3 (countLoc he).fit (countLoc he).rd) (by rw [x2];exact plusAddr _ 8 _ rfl) (a.count) (by rw [b3];exact he.countEq)
  have b4 : s4.mem.read8 = m := by rw [m3];exact b3
  have cpu4 : e.prog.evalInst (.bitfield .W64 .UBFM (r 6) (r 5) (match profile a with | .mainPhase => 40 | .mainAltair => 40 | .mainBellatrix => 40 | .mainElectra => 40 | .mainGloas => 63 | .miniPhase => 40 | .miniAltair => 40 | .miniBellatrix => 40 | .miniElectra => 40 | .miniGloas => 63) 63) s4 = (put s4 6 ((addr a.count >>> Lantern.Reference.AddValidatorToRegistry.shift a.fork))).advancePC := by
    have step : e.prog.evalInst (.bitfield .W64 .UBFM (r 6) (r 5) (match profile a with | .mainPhase => 40 | .mainAltair => 40 | .mainBellatrix => 40 | .mainElectra => 40 | .mainGloas => 63 | .miniPhase => 40 | .miniAltair => 40 | .miniBellatrix => 40 | .miniElectra => 40 | .miniGloas => 63) 63) s4 = (put s4 6 (get s4 5 >>> Lantern.Reference.AddValidatorToRegistry.shift a.fork)).advancePC := by unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
    rw [step,x3]
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide)
    (op:=.bitfield .W64 .UBFM (r 6) (r 5) (match profile a with | .mainPhase => 40 | .mainAltair => 40 | .mainBellatrix => 40 | .mainElectra => 40 | .mainGloas => 63 | .miniPhase => 40 | .miniAltair => 40 | .miniBellatrix => 40 | .miniElectra => 40 | .miniGloas => 63) 63) rfl rfl rfl 6 (by decide) _ cpu4 [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have b5 : s5.mem.read8 = m := by rw [m4];exact b4
  obtain ⟨s6,h6,p5,m5,r5⟩ := cbnz ha h5 (by decide) (j:=107) 6 408
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (failed a 0) (by rw [x4];exact limitTest he)
  have b6 : s6.mem.read8 = m := by rw [m5];exact b5
  exact ⟨_,
    h6,
    (((((p0.join p1).join p2).join p3).join p4).join p5),
    b6,
    by rw [r5 0,r4 0 (by decide) (by decide),r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0],
    by rw [r5 1,r4 1 (by decide) (by decide),r3 1 (by decide) (by decide),r2 1 (by decide) (by decide),r1 1 (by decide) (by decide),r0 1 (by decide) (by decide),g1],
    by rw [r5 2,r4 2 (by decide) (by decide),r3 2 (by decide) (by decide),r2 2 (by decide) (by decide),r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2],
    by rw [r5 3,r4 3 (by decide) (by decide),r3 3 (by decide) (by decide),r2 3 (by decide) (by decide),r1 3 (by decide) (by decide),r0 3 (by decide) (by decide),g3],
    by rw [r5 4,r4 4 (by decide) (by decide),r3 4 (by decide) (by decide),x2];rfl,
    by rw [r5 5,r4 5 (by decide) (by decide),x3]⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
