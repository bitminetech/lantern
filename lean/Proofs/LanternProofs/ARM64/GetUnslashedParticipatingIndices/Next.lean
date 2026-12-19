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

def nextLog (e : Env) (_a : Args) : List Event := [
    ev e 54,
    ev e 55,
    ev e 56,
    ev e 57]


theorem runNext (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 54 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (atFlag a idx))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e 36 t ∧
      Segment e s t (nextLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a (idx+1)) ∧
      get t 1 = addr (atFlag a (idx+1)) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (idx+1) ∧
      get t 7 = addr (j) := by
  let s54 := s
  have h54 : Ready e 54 s54 := h
  have b54 : s54.mem.read8 = s.mem.read8 := rfl
  have cpu54 : e.prog.evalInst (immOp .ADD 0 0 0x80) s54 = (put s54 0 (addr (source a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,g0];exact congrArg (fun w => (put s54 0 w).advancePC) (sourceNext a idx)
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := register ha h54 (by decide)
    (op:=immOp .ADD 0 0 0x80) rfl rfl rfl 0 (by decide) _ cpu54 [] (Event.mk.injEq .. |>.mpr ⟨h54.pc,h54.sp,rfl,rfl⟩)
  have b55 : s55.mem.read8 = s.mem.read8 := by rw [m54]
  have cpu55 : e.prog.evalInst (immOp .ADD 1 1 0x1) s55 = (put s55 1 (addr (atFlag a (idx+1)))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r54 1 (by decide) (by decide),g1];exact congrArg (fun w => (put s55 1 w).advancePC) (flagNext a idx)
  obtain ⟨s56,h56,p55,x55,r55,m55⟩ := register ha h55 (by decide)
    (op:=immOp .ADD 1 1 0x1) rfl rfl rfl 1 (by decide) _ cpu55 [] (Event.mk.injEq .. |>.mpr ⟨h55.pc,h55.sp,rfl,rfl⟩)
  have b56 : s56.mem.read8 = s.mem.read8 := by rw [m55];exact b55
  have cpu56 : e.prog.evalInst (immOp .ADD 6 6 0x1) s56 = (put s56 6 (addr (idx+1))).advancePC := by
    rw [Lantern.ARM64.ForkDataRoot.addImm,r55 6 (by decide) (by decide),r54 6 (by decide) (by decide),g6];exact congrArg (fun w => (put s56 6 w).advancePC) ((BitVec.ofNat_add (idx) 1).symm)
  obtain ⟨s57,h57,p56,x56,r56,m56⟩ := register ha h56 (by decide)
    (op:=immOp .ADD 6 6 0x1) rfl rfl rfl 6 (by decide) _ cpu56 [] (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have b57 : s57.mem.read8 = s.mem.read8 := by rw [m56];exact b56
  obtain ⟨s58,h58,p57,m57,r57⟩ := back57 ha h57
  have b58 : s58.mem.read8 = s.mem.read8 := by rw [m57];exact b57
  exact ⟨_,
    h58,
    (((p54.join p55).join p56).join p57),
    b58,
    (by rw [r57 0, r56 0 (by decide) (by decide), r55 0 (by decide) (by decide), x54]),
    (by rw [r57 1, r56 1 (by decide) (by decide), x55]),
    (by rw [r57 2, r56 2 (by decide) (by decide), r55 2 (by decide) (by decide), r54 2 (by decide) (by decide), g2]),
    (by rw [r57 3, r56 3 (by decide) (by decide), r55 3 (by decide) (by decide), r54 3 (by decide) (by decide), g3]),
    (by rw [r57 4, r56 4 (by decide) (by decide), r55 4 (by decide) (by decide), r54 4 (by decide) (by decide), g4]),
    (by rw [r57 5, r56 5 (by decide) (by decide), r55 5 (by decide) (by decide), r54 5 (by decide) (by decide), g5]),
    (by rw [r57 6, x56]),
    (by rw [r57 7, r56 7 (by decide) (by decide), r55 7 (by decide) (by decide), r54 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
