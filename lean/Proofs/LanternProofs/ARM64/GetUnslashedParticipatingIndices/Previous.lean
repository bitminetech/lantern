import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.ARM64.GetUnslashedParticipatingIndices.Branches

namespace Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.GetUnslashedParticipatingIndices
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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

def previousLog (e : Env) (_a : Args) : List Event := [
    ev e 23,
    ev e 24,
    ev e 25]


theorem runPrevious (ha : admitted e m a) (he : Entry m a)
    (nz : current a ≠ 0)
    (h : Ready e 23 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g9 : get s 9 = addr (field a))
    (g10 : get s 10 = addr (flagsField a))
    (g8 : get s 8 = addr (current a)) :
    ∃ t, Ready e (if a.epoch ≠ current a-1 then 63 else 26) t ∧
      Segment e s t (previousLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (flagsField a) := by
  let s23 := s
  have h23 : Ready e 23 s23 := h
  have b23 : s23.mem.read8 = s.mem.read8 := rfl
  have cpu23 : e.prog.evalInst (immOp .SUB 8 8 0x1) s23 = (put s23 8 (addr (current a-1))).advancePC := by
    have step : e.prog.evalInst (immOp .SUB 8 8 1) s23 = (put s23 8 (get s23 8 - 1)).advancePC := by
      change (put s23 8 (AddWithCarry64 (get s23 8) (~~~1) true).1).advancePC = _
      rw [subResult]
    rw [step,g8,subOne nz]
  obtain ⟨s24,h24,p23,x23,r23,m23⟩ := register ha h23 (by decide)
    (op:=immOp .SUB 8 8 0x1) rfl rfl rfl 8 (by decide) _ cpu23 [] (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)
  have b24 : s24.mem.read8 = s.mem.read8 := by rw [m23]
  obtain ⟨s25,h25,p24,flags24,m24,r24⟩ := compareStep ha h24 (by decide) 2 8 rfl
  have b25 : s25.mem.read8 = s.mem.read8 := by rw [m24];exact b24
  obtain ⟨s26,h26,p25,m25,r25⟩ := branch ha h25 (by decide) (j:=63) .NE 152
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.epoch ≠ current a-1)
    (by rw [flags24,r23 2 (by decide) (by decide),g2,x23];simp only [ConditionHolds,subZ];exact notEq he.epochLt (show current a-1 < 2^64 by have := currentLt he;omega))
  have b26 : s26.mem.read8 = s.mem.read8 := by rw [m25];exact b25
  exact ⟨_,
    h26,
    ((p23.join p24).join p25),
    b26,
    (by rw [r25 0, r24 0, r23 0 (by decide) (by decide), g0]),
    (by rw [r25 2, r24 2, r23 2 (by decide) (by decide), g2]),
    (by rw [r25 3, r24 3, r23 3 (by decide) (by decide), g3]),
    (by rw [r25 4, r24 4, r23 4 (by decide) (by decide), g4]),
    (by rw [r25 5, r24 5, r23 5 (by decide) (by decide), g5]),
    (by rw [r25 9, r24 9, r23 9 (by decide) (by decide), g9]),
    (by rw [r25 10, r24 10, r23 10 (by decide) (by decide), g10])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
