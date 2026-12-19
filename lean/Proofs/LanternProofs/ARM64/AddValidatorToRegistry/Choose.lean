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

def pathChooseLog (e : Env) (_a : Args) : List Event := [
    ev e 20,
    ev e 21,
    ev e 22]

theorem runChoose (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 20 s)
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
    (g10 : get s 10 = addr (a.prev)) :
    ∃ t, Ready e (if failed a 3 then 52 else 23) t ∧
      Segment e s t (pathChooseLog e a) ∧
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
      get t 11 = addr (a.count+1) := by
  let s0 := s
  have h0 : Ready e 20 s0 := h
  have b0 : s0.mem.read8 = m := orig
  have cpu0 : e.prog.evalInst (immOp .ADD 11 5 0x1) s0 = (put s0 11 (addr (a.count+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g5]
    exact congrArg (fun w => (put s0 11 w).advancePC) (plusAddr _ 1 _ rfl)
  obtain ⟨s1,h1,p0,x0,r0,m0⟩ := register ha h0 (by decide)
    (op:=immOp .ADD 11 5 0x1) rfl rfl rfl 11 (by decide) _ cpu0 [] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have b1 : s1.mem.read8 = m := by rw [m0];exact b0
  have cpu1 : e.prog.evalInst (movZ 6 (match profile a with | .mainPhase => 0 | .mainAltair => 1 | .mainBellatrix => 1 | .mainElectra => 1 | .mainGloas => 1 | .miniPhase => 0 | .miniAltair => 1 | .miniBellatrix => 1 | .miniElectra => 1 | .miniGloas => 1)) s1 = (put s1 6 (addr (gate a))).advancePC := by
    rw [movZStep];unfold gate;unfold profile;generalize a.preset = pp;generalize a.fork = ff;cases pp <;> cases ff <;> rfl
  obtain ⟨s2,h2,p1,x1,r1,m1⟩ := register ha h1 (by decide)
    (op:=movZ 6 (match profile a with | .mainPhase => 0 | .mainAltair => 1 | .mainBellatrix => 1 | .mainElectra => 1 | .mainGloas => 1 | .miniPhase => 0 | .miniAltair => 1 | .miniBellatrix => 1 | .miniElectra => 1 | .miniGloas => 1)) rfl rfl rfl 6 (by decide) _ cpu1 [] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩)
  have b2 : s2.mem.read8 = m := by rw [m1];exact b1
  obtain ⟨s3,h3,p2,m2,r2⟩ := cbz ha h2 (by decide) (j:=52) 6 120
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (failed a 3) (by rw [x1];exact gateTest a)
  have b3 : s3.mem.read8 = m := by rw [m2];exact b2
  exact ⟨_,
    h3,
    ((p0.join p1).join p2),
    b3,
    by rw [r2 0,r1 0 (by decide) (by decide),r0 0 (by decide) (by decide),g0],
    by rw [r2 1,r1 1 (by decide) (by decide),r0 1 (by decide) (by decide),g1],
    by rw [r2 2,r1 2 (by decide) (by decide),r0 2 (by decide) (by decide),g2],
    by rw [r2 3,r1 3 (by decide) (by decide),r0 3 (by decide) (by decide),g3],
    by rw [r2 4,r1 4 (by decide) (by decide),r0 4 (by decide) (by decide),g4],
    by rw [r2 5,r1 5 (by decide) (by decide),r0 5 (by decide) (by decide),g5],
    by rw [r2 7,r1 7 (by decide) (by decide),r0 7 (by decide) (by decide),g7],
    by rw [r2 8,r1 8 (by decide) (by decide),r0 8 (by decide) (by decide),g8],
    by rw [r2 9,r1 9 (by decide) (by decide),r0 9 (by decide) (by decide),g9],
    by rw [r2 10,r1 10 (by decide) (by decide),r0 10 (by decide) (by decide),g10],
    by rw [r2 11,r1 11 (by decide) (by decide),x0]⟩

end Lantern.Proofs.ARM64.AddValidatorToRegistry
