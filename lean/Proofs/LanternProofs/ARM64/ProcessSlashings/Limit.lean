import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.ARM64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.ARM64.ProcessSlashings

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Proofs.ProcessSlashings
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def limitLog (e : Env) (_a : Args) : List Event := [
    ev e 49]


theorem runLimit (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 49 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g7 : get s 7 = addr (stake a)) :
    ∃ t, Ready e 50 t ∧
      Segment e s t (limitLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (stake a) ∧
      get t 8 = addr (stake a) := by
  let s49 := s
  have h49 : Ready e 49 s49 := h
  have b49 : s49.mem.read8 = s.mem.read8 := rfl
  have cpu49 : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 7) .LSL 0) s49 = (put s49 8 (addr (stake a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 7) .LSL 0) s49 = (put s49 8 (get s49 7)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s49.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g7]
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := register ha h49 (by decide)
    (op:=.logicalShift .W64 .ORR (r 8) .xzr (r 7) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu49 [] (Event.mk.injEq .. |>.mpr ⟨h49.pc,h49.sp,rfl,rfl⟩)
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49]
  exact ⟨_,
    h50,
    p49,
    b50,
    (by rw [r49 0 (by decide) (by decide), g0]),
    (by rw [r49 3 (by decide) (by decide), g3]),
    (by rw [r49 10 (by decide) (by decide), g10]),
    (by rw [r49 7 (by decide) (by decide), g7]),
    x49⟩

end Lantern.Proofs.ARM64.ProcessSlashings
