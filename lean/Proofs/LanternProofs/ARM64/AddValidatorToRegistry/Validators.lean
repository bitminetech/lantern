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

def pathValidatorsLog (e : Env) (a : Args) : List Event := [
    ev e 6 (rd (vh a) 8),
    ev e 7 (rd (vh a+16) 8),
    ev e 8,
    ev e 9,
    ev e 10,
    ev e 11]

theorem runValidators (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 6 s)
    (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count)) :
    ∃ t, Ready e (if failed a 1 then 107 else 12) t ∧
      Segment e s t (pathValidatorsLog e a) ∧
      t.mem.read8 = m ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.credentials) ∧
      get t 3 = addr (a.amount) ∧
      get t 4 = addr (vh a) ∧
      get t 5 = addr (a.count) ∧
      get t 7 = addr (a.val) ∧
      get t 8 = addr (a.bal) := by
  let s0 := s
  have h0 : Ready e 6 s0 := h
  have b0 : s0.mem.read8 = m := orig
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := readAt ha h0 (by decide) 7 4 0 (by decide) rfl
    (inRead ha h0 (valLoc he).fit (valLoc he).rd) (by rw [g4];exact plusAddr _ 0 _ rfl) (a.val) (by rw [b0];exact he.valEq)
  have b1 : s1.mem.read8 = m := by rw [m0];exact b0
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := readAt ha h1 (by decide) 8 4 16 (by decide) rfl
    (inRead ha h1 (balLoc he).fit (balLoc he).rd) (by rw [r0 4 (by decide) (by decide),g4];exact plusAddr _ 16 _ rfl) (a.bal) (by rw [b1];exact he.balEq)
  have b2 : s2.mem.read8 = m := by rw [m1];exact b1
  have cpu2 : e.prog.evalInst (.addSubShift .W64 .SUB (r 6) (r 8) (r 7) .LSL 0) s2 = (put s2 6 (addr ((a.bal-a.val)))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 6) (r 8) (r 7)) s2 = _
    rw [subRegStep,x1,r1 7 (by decide) (by decide),x0]
    exact congrArg (fun w => (put s2 6 w).advancePC) (minusAddr (by have := bounds he;omega))
  obtain ⟨s3,h3,p2,x2,r2,m2⟩ := register ha h2 (by decide)
    (op:=.addSubShift .W64 .SUB (r 6) (r 8) (r 7) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu2 [] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have b3 : s3.mem.read8 = m := by rw [m2];exact b2
  have cpu3 : e.prog.evalInst (.bitfield .W64 .UBFM (r 6) (r 6) 7 63) s3 = (put s3 6 (addr ((a.bal-a.val)/128))).advancePC := by
    change (put s3 6 (get s3 6 >>> 7)).advancePC = _
    rw [x2];exact congrArg (fun w => (put s3 6 w).advancePC) (divAddr 7 (by have := bounds he;omega))
  obtain ⟨s4,h4,p3,x3,r3,m3⟩ := register ha h3 (by decide)
    (op:=.bitfield .W64 .UBFM (r 6) (r 6) 7 63) rfl rfl rfl 6 (by decide) _ cpu3 [] (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  have b4 : s4.mem.read8 = m := by rw [m3];exact b3
  obtain ⟨s5,h5,p4,fl4,m4,r4⟩ := compareStep ha h4 (by decide) 5 6 rfl
  have b5 : s5.mem.read8 = m := by rw [m4];exact b4
  obtain ⟨s6,h6,p5,m5,r5⟩ := branch ha h5 (by decide) (j:=107) .CS 384
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (failed a 1) (by simp only [fl4,ConditionHolds,subC,decide_eq_true_eq];rw [r3 5 (by decide) (by decide),r2 5 (by decide) (by decide),r1 5 (by decide) (by decide),r0 5 (by decide) (by decide),g5,x3,ltAddr he.countLt,ltAddr (by have := bounds he;omega)];rfl)
  have b6 : s6.mem.read8 = m := by rw [m5];exact b5
  exact ⟨_,
    h6,
    (((((p0.join p1).join p2).join p3).join p4).join p5),
    b6,
    by rw [r5 0,r4 0,r3 0 (by decide) (by decide),r2 0 (by decide) (by decide),r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0],
    by rw [r5 1,r4 1,r3 1 (by decide) (by decide),r2 1 (by decide) (by decide),r1 1 (by decide) (by decide),r0 1 (by decide) (by decide),g1],
    by rw [r5 2,r4 2,r3 2 (by decide) (by decide),r2 2 (by decide) (by decide),r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2],
    by rw [r5 3,r4 3,r3 3 (by decide) (by decide),r2 3 (by decide) (by decide),r1 3 (by decide) (by decide),r0 3 (by decide) (by decide),g3],
    by rw [r5 4,r4 4,r3 4 (by decide) (by decide),r2 4 (by decide) (by decide),r1 4 (by decide) (by decide),r0 4 (by decide) (by decide),g4],
    by rw [r5 5,r4 5,r3 5 (by decide) (by decide),r2 5 (by decide) (by decide),r1 5 (by decide) (by decide),r0 5 (by decide) (by decide),g5],
    by rw [r5 7,r4 7,r3 7 (by decide) (by decide),r2 7 (by decide) (by decide),r1 7 (by decide) (by decide),x0],
    by rw [r5 8,r4 8,r3 8 (by decide) (by decide),r2 8 (by decide) (by decide),x1]⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
