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
def advanceLog (e : Env) (_a : Args) : List Event := [
    ev e 90,
    ev e 91,
    ev e 92,
    ev e 93]


theorem runAdvance (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e 90 s)
    (g3 : get s 3 = addr (a.out))
    (g1 : get s 1 = addr (record a idx))
    (g4 : get s 4 = addr (a.validators - idx))
    (g0 : get s 0 = addr (due a))
    (g5 : get s 5 = addr (cell a idx))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000)) :
    ∃ t, Ready e 67 t ∧
      Segment e s t (advanceLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a (idx+1)) ∧
      get t 4 = addr (a.validators-(idx+1)) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a (idx+1)) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) := by
  let s90 := s
  have h90 : Ready e 90 s90 := h
  have b90 : s90.mem.read8 = s.mem.read8 := rfl
  have cpu90 : e.prog.evalInst (immOp .ADD 1 1 0x80) s90 = (put s90 1 (addr (record a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s90 1 w).advancePC) (plusAddr (record a idx) (128) (record a (idx+1)) (by unfold record;omega))
  obtain ⟨s91,h91,p90,x90,r90,m90⟩ := register ha h90 (by decide)
    (op:=immOp .ADD 1 1 0x80) rfl rfl rfl 1 (by decide) _ cpu90 [] (Event.mk.injEq .. |>.mpr ⟨h90.pc,h90.sp,rfl,rfl⟩)
  have b91 : s91.mem.read8 = s.mem.read8 := by rw [m90]
  have cpu91 : e.prog.evalInst (immOp .ADD 5 5 0x8) s91 = (put s91 5 (addr (cell a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r90 5 (by decide) (by decide),g5];exact congrArg (fun w => (put s91 5 w).advancePC) (plusAddr (cell a idx) (8) (cell a (idx+1)) (by unfold cell;omega))
  obtain ⟨s92,h92,p91,x91,r91,m91⟩ := register ha h91 (by decide)
    (op:=immOp .ADD 5 5 0x8) rfl rfl rfl 5 (by decide) _ cpu91 [] (Event.mk.injEq .. |>.mpr ⟨h91.pc,h91.sp,rfl,rfl⟩)
  have b92 : s92.mem.read8 = s.mem.read8 := by rw [m91];exact b91
  have cpu92 : e.prog.evalInst (immOp .SUB 4 4 0x1) s92 = (put s92 4 (addr (a.validators-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 4 4 1) s92 = (put s92 4 (get s92 4 - 1)).advancePC := by
      change (put s92 4 (AddWithCarry64 (get s92 4) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r91 4 (by decide) (by decide),r90 4 (by decide) (by decide),g4,decLeft hi]
  obtain ⟨s93,h93,p92,x92,r92,m92⟩ := register ha h92 (by decide)
    (op:=immOp .SUB 4 4 0x1) rfl rfl rfl 4 (by decide) _ cpu92 [] (Event.mk.injEq .. |>.mpr ⟨h92.pc,h92.sp,rfl,rfl⟩)
  have b93 : s93.mem.read8 = s.mem.read8 := by rw [m92];exact b92
  obtain ⟨s94,h94,p93,m93,r93⟩ := back93 ha h93
  have b94 : s94.mem.read8 = s.mem.read8 := by rw [m93];exact b93
  exact ⟨_,
    h94,
    (((p90.join p91).join p92).join p93),
    b94,
    (by rw [r93 3, r92 3 (by decide) (by decide), r91 3 (by decide) (by decide), r90 3 (by decide) (by decide), g3]),
    (by rw [r93 1, r92 1 (by decide) (by decide), r91 1 (by decide) (by decide), x90]),
    (by rw [r93 4, x92]),
    (by rw [r93 0, r92 0 (by decide) (by decide), r91 0 (by decide) (by decide), r90 0 (by decide) (by decide), g0]),
    (by rw [r93 5, r92 5 (by decide) (by decide), x91]),
    (by rw [r93 6, r92 6 (by decide) (by decide), r91 6 (by decide) (by decide), r90 6 (by decide) (by decide), g6]),
    (by rw [r93 7, r92 7 (by decide) (by decide), r91 7 (by decide) (by decide), r90 7 (by decide) (by decide), g7]),
    (by rw [r93 11, r92 11 (by decide) (by decide), r91 11 (by decide) (by decide), r90 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
