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
def raiseLog (e : Env) (_a : Args) : List Event := [
    ev e 31]


theorem runRaise (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 31 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g8 : get s 8 = addr (1000000000)) :
    ∃ t, Ready e 32 t ∧
      Segment e s t (raiseLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 7 = addr (1000000000) := by
  let s31 := s
  have h31 : Ready e 31 s31 := h
  have b31 : s31.mem.read8 = s.mem.read8 := rfl
  have cpu31 : e.prog.evalInst (.logicalShift .W64 .ORR (r 7) .xzr (r 8) .LSL 0) s31 = (put s31 7 (addr (1000000000))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 7) .xzr (r 8) .LSL 0) s31 = (put s31 7 (get s31 8)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s31.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g8]
  obtain ⟨s32,h32,p31,x31,r31,m31⟩ := register ha h31 (by decide)
    (op:=.logicalShift .W64 .ORR (r 7) .xzr (r 8) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu31 [] (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩)
  have b32 : s32.mem.read8 = s.mem.read8 := by rw [m31]
  exact ⟨_,
    h32,
    p31,
    b32,
    (by rw [r31 0 (by decide) (by decide), g0]),
    (by rw [r31 3 (by decide) (by decide), g3]),
    (by rw [r31 10 (by decide) (by decide), g10]),
    x31⟩

end Lantern.Proofs.ARM64.ProcessSlashings
