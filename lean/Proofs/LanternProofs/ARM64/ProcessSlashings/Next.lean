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
def nextLog (e : Env) (_a : Args) : List Event := [
    ev e 24,
    ev e 25,
    ev e 26]


theorem runNext (ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.validators)
    (h : Ready e 24 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (a.validators - idx))
    (g1 : get s 1 = addr (record a idx))
    (g2 : get s 2 = addr (current a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e 14 t ∧
      Segment e s t (nextLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (a.validators-(idx+1)) ∧
      get t 1 = addr (record a (idx+1)) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (acc) := by
  let s24 := s
  have h24 : Ready e 24 s24 := h
  have b24 : s24.mem.read8 = s.mem.read8 := rfl
  have cpu24 : e.prog.evalInst (immOp .ADD 1 1 0x80) s24 = (put s24 1 (addr (record a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g1];exact congrArg (fun w => (put s24 1 w).advancePC) (plusAddr (record a idx) (128) (record a (idx+1)) (by unfold record;omega))
  obtain ⟨s25,h25,p24,x24,r24,m24⟩ := register ha h24 (by decide)
    (op:=immOp .ADD 1 1 0x80) rfl rfl rfl 1 (by decide) _ cpu24 [] (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have b25 : s25.mem.read8 = s.mem.read8 := by rw [m24]
  have cpu25 : e.prog.evalInst (immOp .SUB 4 4 0x1) s25 = (put s25 4 (addr (a.validators-(idx+1)))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 4 4 1) s25 = (put s25 4 (get s25 4 - 1)).advancePC := by
      change (put s25 4 (AddWithCarry64 (get s25 4) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,r24 4 (by decide) (by decide),g4,decLeft hi]
  obtain ⟨s26,h26,p25,x25,r25,m25⟩ := register ha h25 (by decide)
    (op:=immOp .SUB 4 4 0x1) rfl rfl rfl 4 (by decide) _ cpu25 [] (Event.mk.injEq .. |>.mpr ⟨h25.pc,h25.sp,rfl,rfl⟩)
  have b26 : s26.mem.read8 = s.mem.read8 := by rw [m25];exact b25
  obtain ⟨s27,h27,p26,m26,r26⟩ := back26 ha h26
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26];exact b26
  exact ⟨_,
    h27,
    ((p24.join p25).join p26),
    b27,
    (by rw [r26 0, r25 0 (by decide) (by decide), r24 0 (by decide) (by decide), g0]),
    (by rw [r26 3, r25 3 (by decide) (by decide), r24 3 (by decide) (by decide), g3]),
    (by rw [r26 10, r25 10 (by decide) (by decide), r24 10 (by decide) (by decide), g10]),
    (by rw [r26 4, x25]),
    (by rw [r26 1, r25 1 (by decide) (by decide), x24]),
    (by rw [r26 2, r25 2 (by decide) (by decide), r24 2 (by decide) (by decide), g2]),
    (by rw [r26 7, r25 7 (by decide) (by decide), r24 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
