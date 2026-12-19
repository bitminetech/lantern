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

def initLog (e : Env) (a : Args) : List Event := [
    ev e 29,
    ev e 30 (rd (field a) 8),
    ev e 31,
    ev e 32,
    ev e 33 (wr (a.out+8) 8)]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem.read8)
    (room : extent a ≤ a.room)
    (h : Ready e 29 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.epoch))
    (g3 : get s 3 = addr (a.bit))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g9 : get s 9 = addr (field a))
    (_g10 : get s 10 = addr (flagsField a))
    (g1 : get s 1 = addr (selected a)) :
    ∃ t, Ready e 34 t ∧
      Segment e s t (initLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out+8) 8 (24) ∧
      get t 0 = addr (source a 0) ∧
      get t 1 = addr (atFlag a 0) ∧
      get t 2 = addr (a.epoch) ∧
      get t 3 = addr (a.bit) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (a.validators) := by
  let s29 := s
  have h29 : Ready e 29 s29 := h
  have b29 : s29.mem.read8 = s.mem.read8 := rfl
  have cpu29 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s29 = (put s29 1 (addr (atFlag a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s29 = _
    rw [addRegStep,g0,g1]
    exact congrArg (fun w => (put s29 1 w).advancePC) ((BitVec.ofNat_add (a.state) (selected a)).symm)
  obtain ⟨s30,h30,p29,x29,r29,m29⟩ := register ha h29 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu29 [] (Event.mk.injEq .. |>.mpr ⟨h29.pc,h29.sp,rfl,rfl⟩)
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29]
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := readAt ha h30 (by decide) 8 9 0 (by decide) rfl
    (inRead ha h30 (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).rd)
    (by rw [r29 9 (by decide) (by decide),g9];exact BitVec.add_zero _) (a.offset) (by rw [b30];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off)
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30];exact b30
  have cpu31 : e.prog.evalInst (.addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0) s31 = (put s31 0 (addr (source a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 8)) s31 = _
    rw [addRegStep,r30 0 (by decide) (by decide),r29 0 (by decide) (by decide),g0,x30]
    exact congrArg (fun w => (put s31 0 w).advancePC) ((BitVec.ofNat_add (a.state) (a.offset)).symm)
  obtain ⟨s32,h32,p31,x31,r31,m31⟩ := register ha h31 (by decide)
    (op:=.addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0) rfl rfl rfl 0 (by decide) _ cpu31 [] (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩)
  have b32 : s32.mem.read8 = s.mem.read8 := by rw [m31];exact b31
  have cpu32 : e.prog.evalInst (movZ 8 0x18) s32 = (put s32 8 (addr (24))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := register ha h32 (by decide)
    (op:=movZ 8 0x18) rfl rfl rfl 8 (by decide) _ cpu32 [] (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have b33 : s33.mem.read8 = s.mem.read8 := by rw [m32];exact b32
  obtain ⟨s34,h34,p33,wr33,r33⟩ := publish ha h33 (by decide)
    (outSpan he room (off:=8) (by decide)).fit (outSpan he room (off:=8) (by decide)).wr 8 4 8 rfl
    (by rw [r32 4 (by decide) (by decide),r31 4 (by decide) (by decide),r30 4 (by decide) (by decide),r29 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 8).symm) (v:=24) (by decide) (by rw [ite_eq_right (by decide)];exact x32)
  rw [b33] at wr33
  have b34 := wr33
  exact ⟨_,
    h34,
    ((((p29.join p30).join p31).join p32).join p33),
    b34,
    (by rw [r33 0, r32 0 (by decide) (by decide), x31]),
    (by rw [r33 1, r32 1 (by decide) (by decide), r31 1 (by decide) (by decide), r30 1 (by decide) (by decide), x29]),
    (by rw [r33 2, r32 2 (by decide) (by decide), r31 2 (by decide) (by decide), r30 2 (by decide) (by decide), r29 2 (by decide) (by decide), g2]),
    (by rw [r33 3, r32 3 (by decide) (by decide), r31 3 (by decide) (by decide), r30 3 (by decide) (by decide), r29 3 (by decide) (by decide), g3]),
    (by rw [r33 4, r32 4 (by decide) (by decide), r31 4 (by decide) (by decide), r30 4 (by decide) (by decide), r29 4 (by decide) (by decide), g4]),
    (by rw [r33 5, r32 5 (by decide) (by decide), r31 5 (by decide) (by decide), r30 5 (by decide) (by decide), r29 5 (by decide) (by decide), g5])⟩

end Lantern.Proofs.ARM64.GetUnslashedParticipatingIndices
