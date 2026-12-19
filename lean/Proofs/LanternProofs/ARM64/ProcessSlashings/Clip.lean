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
def clipLog (e : Env) (_a : Args) : List Event := [
    ev e 87]


theorem runClip (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 87 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000))
    (g2 : get s 2 = addr (bal xs idx)) :
    ∃ t, Ready e 88 t ∧
      Segment e s t (clipLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a idx) ∧
      get t 4 = addr (a.validators - idx) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a idx) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) ∧
      get t 2 = addr (bal xs idx) ∧
      get t 8 = addr (bal xs idx) := by
  let s87 := s
  have h87 : Ready e 87 s87 := h
  have b87 : s87.mem.read8 = s.mem.read8 := rfl
  have cpu87 : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) s87 = (put s87 8 (addr (bal xs idx))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) s87 = (put s87 8 (get s87 2)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s87.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g2]
  obtain ⟨s88,h88,p87,x87,r87,m87⟩ := register ha h87 (by decide)
    (op:=.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu87 [] (Event.mk.injEq .. |>.mpr ⟨h87.pc,h87.sp,rfl,rfl⟩)
  have b88 : s88.mem.read8 = s.mem.read8 := by rw [m87]
  exact ⟨_,
    h88,
    p87,
    b88,
    (by rw [r87 3 (by decide) (by decide), g3]),
    (by rw [r87 1 (by decide) (by decide), g1]),
    (by rw [r87 4 (by decide) (by decide), g4]),
    (by rw [r87 0 (by decide) (by decide), g0]),
    (by rw [r87 5 (by decide) (by decide), g5]),
    (by rw [r87 6 (by decide) (by decide), g6]),
    (by rw [r87 7 (by decide) (by decide), g7]),
    (by rw [r87 11 (by decide) (by decide), g11]),
    (by rw [r87 2 (by decide) (by decide), g2]),
    x87⟩

end Lantern.Proofs.ARM64.ProcessSlashings
