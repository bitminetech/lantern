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

def emitLog (e : Env) (a : Args) (j : Nat) : List Event := [
    ev e 50,
    ev e 51,
    ev e 52 (wr (dest a j+24) 8)]


theorem runEmit (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.validators)
    (room : extent a ≤ a.room)
    (hj : j < a.validators)
    (h : Ready e 50 s)
    (g0 : get s 0 = addr (source a idx))
    (g1 : get s 1 = addr (atFlag a idx))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (idx))
    (g7 : get s 7 = addr (j)) :
    ∃ t, Ready e 53 t ∧
      Segment e s t (emitLog e a j) ∧
      Wrote s.mem.read8 t.mem.read8 (dest a j+24) 8 (idx) ∧
      get t 0 = addr (source a idx) ∧
      get t 1 = addr (atFlag a idx) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (j) := by
  let s50 := s
  have h50 : Ready e 50 s50 := h
  have b50 : s50.mem.read8 = s.mem.read8 := rfl
  have cpu50 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 7) 61 60) s50 = (put s50 8 (addr (j*8))).advancePC := by
    change (put s50 8 (get s50 7 <<< (3:Nat))).advancePC = _
    rw [g7,leftShift]
  obtain ⟨s51,h51,p50,x50,r50,m50⟩ := register ha h50 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 7) 61 60) rfl rfl rfl 8 (by decide) _ cpu50 [] (Event.mk.injEq .. |>.mpr ⟨h50.pc,h50.sp,rfl,rfl⟩)
  have b51 : s51.mem.read8 = s.mem.read8 := by rw [m50]
  have cpu51 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 4) (r 8) .LSL 0) s51 = (put s51 8 (addr (dest a j))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 4) (r 8)) s51 = _
    rw [addRegStep,r50 4 (by decide) (by decide),g4,x50]
    exact congrArg (fun w => (put s51 8 w).advancePC) ((BitVec.ofNat_add (a.out) (j*8)).symm)
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := register ha h51 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 4) (r 8) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu51 [] (Event.mk.injEq .. |>.mpr ⟨h51.pc,h51.sp,rfl,rfl⟩)
  have b52 : s52.mem.read8 = s.mem.read8 := by rw [m51];exact b51
  obtain ⟨s53,h53,p52,wr52,r52⟩ := publish ha h52 (by decide)
    (destSpan he room hj).fit (destSpan he room hj).wr 6 8 24 rfl
    (by rw [x51];exact (BitVec.ofNat_add (dest a j) 24).symm) (v:=idx) (Nat.lt_trans hi he.validatorsLt) (by rw [ite_eq_right (by decide)];exact (by rw [r51 6 (by decide) (by decide), r50 6 (by decide) (by decide), g6]))
  rw [b52] at wr52
  have b53 := wr52
  exact ⟨_,
    h53,
    ((p50.join p51).join p52),
    b53,
    (by rw [r52 0, r51 0 (by decide) (by decide), r50 0 (by decide) (by decide), g0]),
    (by rw [r52 1, r51 1 (by decide) (by decide), r50 1 (by decide) (by decide), g1]),
    (by rw [r52 2, r51 2 (by decide) (by decide), r50 2 (by decide) (by decide), g2]),
    (by rw [r52 3, r51 3 (by decide) (by decide), r50 3 (by decide) (by decide), g3]),
    (by rw [r52 4, r51 4 (by decide) (by decide), r50 4 (by decide) (by decide), g4]),
    (by rw [r52 5, r51 5 (by decide) (by decide), r50 5 (by decide) (by decide), g5]),
    (by rw [r52 6, r51 6 (by decide) (by decide), r50 6 (by decide) (by decide), g6]),
    (by rw [r52 7, r51 7 (by decide) (by decide), r50 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
