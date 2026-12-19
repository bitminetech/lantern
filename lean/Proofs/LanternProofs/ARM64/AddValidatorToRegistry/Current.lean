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

def pathCurrentLog (e : Env) (a : Args) : List Event := [
    ev e 27 (rd (ph a+160) 8),
    ev e 28,
    ev e 29,
    ev e 30]

theorem runCurrent (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e 27 s)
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
    (g12 : get s 12 = addr (a.curr)) :
    ∃ t, Ready e (if failed a 5 then 107 else 31) t ∧
      Segment e s t (pathCurrentLog e a) ∧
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
  have h0 : Ready e 27 s0 := h
  have b0 : s0.mem.read8 = m := orig
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := readAt ha h0 (by decide) 13 9 160 (by decide) rfl
    (inRead ha h0 (scoreLoc he hf).fit (scoreLoc he hf).rd) (by rw [g9];exact plusAddr _ 160 _ rfl) (a.scores) (by rw [b0];exact (he.extra hf).scoresEq)
  have b1 : s1.mem.read8 = m := by rw [m0];exact b0
  have cpu1 : e.prog.evalInst (.addSubShift .W64 .SUB (r 6) (r 13) (r 12) .LSL 0) s1 = (put s1 6 (addr ((a.scores-a.curr)))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 6) (r 13) (r 12)) s1 = _
    rw [subRegStep,x0,r0 12 (by decide) (by decide),g12]
    exact congrArg (fun w => (put s1 6 w).advancePC) (minusAddr (by have := bounds he;have := extraBounds he hf;omega))
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=.addSubShift .W64 .SUB (r 6) (r 13) (r 12) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = m := by rw [m1];exact b1
  obtain ⟨s3,h3,p2,fl2,m2,r2⟩ := compareStep ha h2 (by decide) 5 6 rfl
  have b3 : s3.mem.read8 = m := by rw [m2];exact b2
  obtain ⟨s4,h4,p3,m3,r3⟩ := branch ha h3 (by decide) (j:=107) .CS 308
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (failed a 5) (by simp only [fl2,ConditionHolds,subC,decide_eq_true_eq];rw [r1 5 (by decide) (by decide),r0 5 (by decide) (by decide),g5,x1,ltAddr he.countLt,ltAddr (by have := bounds he;have := extraBounds he hf;omega)];rfl)
  have b4 : s4.mem.read8 = m := by rw [m3];exact b3
  exact ⟨_,
    h4,
    (((p0.join p1).join p2).join p3),
    b4,
    by rw [r3 0,r2 0,r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0],
    by rw [r3 1,r2 1,r1 1 (by decide) (by decide),r0 1 (by decide) (by decide),g1],
    by rw [r3 2,r2 2,r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2],
    by rw [r3 3,r2 3,r1 3 (by decide) (by decide),r0 3 (by decide) (by decide),g3],
    by rw [r3 4,r2 4,r1 4 (by decide) (by decide),r0 4 (by decide) (by decide),g4],
    by rw [r3 5,r2 5,r1 5 (by decide) (by decide),r0 5 (by decide) (by decide),g5],
    by rw [r3 7,r2 7,r1 7 (by decide) (by decide),r0 7 (by decide) (by decide),g7],
    by rw [r3 8,r2 8,r1 8 (by decide) (by decide),r0 8 (by decide) (by decide),g8],
    by rw [r3 9,r2 9,r1 9 (by decide) (by decide),r0 9 (by decide) (by decide),g9],
    by rw [r3 10,r2 10,r1 10 (by decide) (by decide),r0 10 (by decide) (by decide),g10],
    by rw [r3 11,r2 11,r1 11 (by decide) (by decide),r0 11 (by decide) (by decide),g11],
    by rw [r3 12,r2 12,r1 12 (by decide) (by decide),r0 12 (by decide) (by decide),g12],
    by rw [r3 13,r2 13,r1 13 (by decide) (by decide),x0]⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
