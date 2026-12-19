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

def pathScoresLog (e : Env) (a : Args) : List Event := [
    ev e 31,
    ev e 32,
    ev e 33,
    ev e 34 (rd (a.state+boundary a.preset a.fork) 8),
    ev e 35,
    ev e 36,
    ev e 37,
    ev e 38]

theorem runScores (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e 31 s)
    (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g8 : get s 8 = addr (a.bal))
    (g9 : get s 9 = addr (ph a))
    (g10 : get s 10 = addr (a.prev))
    (g11 : get s 11 = addr (a.count+1))
    (g12 : get s 12 = addr (a.curr))
    (g13 : get s 13 = addr (a.scores)) :
    ∃ t, Ready e (if failed a 6 then 107 else 39) t ∧
      Segment e s t (pathScoresLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.credentials) ∧
      get t 3 = addr (a.amount) ∧
      get t 4 = addr (vh a) ∧
      get t 5 = addr (a.count) ∧
      get t 7 = addr (a.val) ∧
      get t 8 = addr (a.bal) ∧
      get t 9 = addr (ph a) ∧
      get t 10 = addr (a.prev) ∧
      get t 11 = addr (a.count+1) ∧
      get t 12 = addr (a.curr) ∧
      get t 13 = addr (a.scores) := by
  let s0 := s
  have h0 : Ready e 31 s0 := h
  have b0 : s0.mem.read8 = m := orig
  have cpu0 : e.prog.evalInst (movZ 6 (match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 49752 | .mainElectra => 49752 | .mainGloas => 49800 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 10328 | .miniElectra => 10328 | .miniGloas => 10376)) s0 = (put s0 6 (addr ((boundary a.preset a.fork)%65536))).advancePC := by
    rw [movZStep];unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=movZ 6 (match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 49752 | .mainElectra => 49752 | .mainGloas => 49800 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 10328 | .miniElectra => 10328 | .miniGloas => 10376)) rfl rfl rfl 6 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : s1.mem.read8 = m := by rw [m0];exact b0
  have cpu1 : e.prog.evalInst (.moveWide .W64 .MOVK (r 6) (match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 41 | .mainElectra => 41 | .mainGloas => 41 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 0 | .miniElectra => 0 | .miniGloas => 0) 16) s1 = (put s1 6 (addr (boundary a.preset a.fork))).advancePC := by
    change (put s1 6 ((get s1 6 &&& ~~~((0xffff#64) <<< 16)) |||
      (((match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 41 | .mainElectra => 41 | .mainGloas => 41 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 0 | .miniElectra => 0 | .miniGloas => 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x0];unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.moveWide .W64 .MOVK (r 6) (match profile a with | .mainPhase => 0 | .mainAltair => 0 | .mainBellatrix => 41 | .mainElectra => 41 | .mainGloas => 41 | .miniPhase => 0 | .miniAltair => 0 | .miniBellatrix => 0 | .miniElectra => 0 | .miniGloas => 0) 16) rfl rfl rfl 6 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = m := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0) s2 = (put s2 6 (addr (a.state+boundary a.preset a.fork))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 6) (r 0) (r 6)) s2 = _
    rw [addRegStep,r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0,x1]
    exact congrArg (fun w => (put s2 6 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : s3.mem.read8 = m := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := readAt ha h3 (by decide) 6 6 0 (by decide) rfl
    (inRead ha h3 (stopLoc he hf).fit (stopLoc he hf).rd) (by rw [x2];exact plusAddr _ 0 _ rfl) (a.stop) (by rw [b3];exact (he.extra hf).stopEq)
  have b4 : s4.mem.read8 = m := by rw [m3];exact b3
  have cpu4 : e.prog.evalInst (.addSubShift .W64 .SUB (r 6) (r 6) (r 13) .LSL 0) s4 = (put s4 6 (addr ((a.stop-a.scores)))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 6) (r 6) (r 13)) s4 = _
    rw [subRegStep,x3,r3 13 (by decide) (by decide),r2 13 (by decide) (by decide),r1 13 (by decide) (by decide),r0 13 (by decide) (by decide),g13]
    exact congrArg (fun w => (put s4 6 w).advancePC) (minusAddr (by have := bounds he;have := extraBounds he hf;omega))
  obtain ⟨s5,h5,p4,x4,r4,m4⟩ := register ha h4 (by decide)
    (op:=.addSubShift .W64 .SUB (r 6) (r 6) (r 13) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu4 [] (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have b5 : s5.mem.read8 = m := by rw [m4];exact b4
  have cpu5 : e.prog.evalInst (.bitfield .W64 .UBFM (r 6) (r 6) 3 63) s5 = (put s5 6 (addr ((a.stop-a.scores)/8))).advancePC := by
    change (put s5 6 (get s5 6 >>> 3)).advancePC = _
    rw [x4];exact congrArg (fun w => (put s5 6 w).advancePC) (divAddr 3 (by have := bounds he;have := extraBounds he hf;omega))
  obtain ⟨s6,h6,p5,x5,r5,m5⟩ := register ha h5 (by decide)
    (op:=.bitfield .W64 .UBFM (r 6) (r 6) 3 63) rfl rfl rfl 6 (by decide) _ cpu5 [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have b6 : s6.mem.read8 = m := by rw [m5];exact b5
  obtain ⟨s7,h7,p6,fl6,m6,r6⟩ := compareStep ha h6 (by decide) 5 6 rfl
  have b7 : s7.mem.read8 = m := by rw [m6];exact b6
  obtain ⟨s8,h8,p7,m7,r7⟩ := branch ha h7 (by decide) (j:=107) .CS 276
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (failed a 6) (by simp only [fl6,ConditionHolds,subC,decide_eq_true_eq];rw [r5 5 (by decide) (by decide),r4 5 (by decide) (by decide),r3 5 (by decide) (by decide),r2 5 (by decide) (by decide),r1 5 (by decide) (by decide),r0 5 (by decide) (by decide),g5,x5,ltAddr he.countLt,ltAddr (by have := bounds he;have := extraBounds he hf;omega)];rfl)
  have b8 : s8.mem.read8 = m := by rw [m7];exact b7
  exact ⟨_,
    h8,
    (((((((p0.join p1).join p2).join p3).join p4).join p5).join p6).join p7),
    b8,
    by rw [r7 0,r6 0,r5 0 (by decide) (by decide),r4 0 (by decide) (by decide),r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0],
    by rw [r7 1,r6 1,r5 1 (by decide) (by decide),r4 1 (by decide) (by decide),r3 1 (by decide) (by decide),r2 1 (by decide) (by decide),r1 1 (by decide) (by decide),r0 1 (by decide) (by decide),g1],
    by rw [r7 2,r6 2,r5 2 (by decide) (by decide),r4 2 (by decide) (by decide),r3 2 (by decide) (by decide),r2 2 (by decide) (by decide),r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2],
    by rw [r7 3,r6 3,r5 3 (by decide) (by decide),r4 3 (by decide) (by decide),r3 3 (by decide) (by decide),r2 3 (by decide) (by decide),r1 3 (by decide) (by decide),r0 3 (by decide) (by decide),g3],
    by rw [r7 4,r6 4,r5 4 (by decide) (by decide),r4 4 (by decide) (by decide),r3 4 (by decide) (by decide),r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),r0 4 (by decide) (by decide),g4],
    by rw [r7 5,r6 5,r5 5 (by decide) (by decide),r4 5 (by decide) (by decide),r3 5 (by decide) (by decide),r2 5 (by decide) (by decide),r1 5 (by decide) (by decide),r0 5 (by decide) (by decide),g5],
    by rw [r7 7,r6 7,r5 7 (by decide) (by decide),r4 7 (by decide) (by decide),r3 7 (by decide) (by decide),r2 7 (by decide) (by decide),r1 7 (by decide) (by decide),r0 7 (by decide) (by decide),g7],
    by rw [r7 8,r6 8,r5 8 (by decide) (by decide),r4 8 (by decide) (by decide),r3 8 (by decide) (by decide),r2 8 (by decide) (by decide),r1 8 (by decide) (by decide),r0 8 (by decide) (by decide),g8],
    by rw [r7 9,r6 9,r5 9 (by decide) (by decide),r4 9 (by decide) (by decide),r3 9 (by decide) (by decide),r2 9 (by decide) (by decide),r1 9 (by decide) (by decide),r0 9 (by decide) (by decide),g9],
    by rw [r7 10,r6 10,r5 10 (by decide) (by decide),r4 10 (by decide) (by decide),r3 10 (by decide) (by decide),r2 10 (by decide) (by decide),r1 10 (by decide) (by decide),r0 10 (by decide) (by decide),g10],
    by rw [r7 11,r6 11,r5 11 (by decide) (by decide),r4 11 (by decide) (by decide),r3 11 (by decide) (by decide),r2 11 (by decide) (by decide),r1 11 (by decide) (by decide),r0 11 (by decide) (by decide),g11],
    by rw [r7 12,r6 12,r5 12 (by decide) (by decide),r4 12 (by decide) (by decide),r3 12 (by decide) (by decide),r2 12 (by decide) (by decide),r1 12 (by decide) (by decide),r0 12 (by decide) (by decide),g12],
    by rw [r7 13,r6 13,r5 13 (by decide) (by decide),r4 13 (by decide) (by decide),r3 13 (by decide) (by decide),r2 13 (by decide) (by decide),r1 13 (by decide) (by decide),r0 13 (by decide) (by decide),g13]⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
