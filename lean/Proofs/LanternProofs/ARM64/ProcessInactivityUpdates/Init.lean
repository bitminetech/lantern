import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.ARM64.ProcessInactivityUpdates.Branches

namespace Lantern.Proofs.ARM64.ProcessInactivityUpdates

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.ProcessInactivityUpdates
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
open EthLib.Consensus (hasFlag)
def initLog (e : Env) (a : Args) : List Event := [
    ev e 29 (rd (flagsField a) 8),
    ev e 30,
    ev e 31 (rd (flagsField a+160) 8),
    ev e 32,
    ev e 33 (rd (field a) 8),
    ev e 34]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem.read8 0)
    (h : Ready e 29 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (biasPtr a))
    (g3 : get s 3 = addr (a.out))
    (g7 : get s 7 = addr (a.validators))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (current a))
    (g2 : get s 2 = addr (recovery a))
    (g11 : get s 11 = addr (flagsField a)) :
    ∃ t, Ready e 35 t ∧
      Segment e s t (initLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (source a 0) ∧
      get t 1 = addr (biasPtr a) ∧
      get t 2 = addr (recovery a) ∧
      get t 3 = addr (a.out) ∧
      get t 4 = addr (current a) ∧
      get t 5 = addr (atFlag a 0) ∧
      get t 6 = addr (dest a 0) ∧
      get t 7 = addr (a.validators) := by
  let s29 := s
  have h29 : Ready e 29 s29 := h
  have b29 : s29.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s30,h30,p29,x29,r29,m29⟩ := readAt ha h29 (by decide) 5 11 0 (by decide) rfl
    (inRead ha h29 (flagsSpan he (off:=0) (by decide)).fit (flagsSpan he (off:=0) (by decide)).rd)
    (by rw [g11];exact BitVec.add_zero _) (a.prev) (by rw [b29];exact (read.read (Nat.zero_le _) (flagsSpan he (off:=0) (by decide)).toInput).trans he.prevRef)
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29]
  have cpu30 : e.prog.evalInst (.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) s30 = (put s30 5 (addr (atFlag a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) s30 = _
    rw [addRegStep,r29 0 (by decide) (by decide),g0,x29]
    exact congrArg (fun w => (put s30 5 w).advancePC) ((BitVec.ofNat_add (a.state) (a.prev)).symm)
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := register ha h30 (by decide)
    (op:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu30 [] (Event.mk.injEq .. |>.mpr ⟨h30.pc,h30.sp,rfl,rfl⟩)
  have b31 : s31.mem.read8 = s.mem.read8 := by rw [m30];exact b30
  obtain ⟨s32,h32,p31,x31,r31,m31⟩ := readAt ha h31 (by decide) 6 11 160 (by decide) rfl
    (inRead ha h31 (flagsSpan he (off:=160) (by decide)).fit (flagsSpan he (off:=160) (by decide)).rd)
    (by rw [r30 11 (by decide) (by decide),r29 11 (by decide) (by decide),g11];exact (BitVec.ofNat_add (flagsField a) 160).symm) (a.start) (by rw [b31];exact (read.read (Nat.zero_le _) (flagsSpan he (off:=160) (by decide)).toInput).trans he.scoresRef)
  have b32 : s32.mem.read8 = s.mem.read8 := by rw [m31];exact b31
  have cpu32 : e.prog.evalInst (.addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0) s32 = (put s32 6 (addr (dest a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 6) (r 0) (r 6)) s32 = _
    rw [addRegStep,r31 0 (by decide) (by decide),r30 0 (by decide) (by decide),r29 0 (by decide) (by decide),g0,x31]
    exact congrArg (fun w => (put s32 6 w).advancePC) ((BitVec.ofNat_add (a.state) (a.start)).symm)
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := register ha h32 (by decide)
    (op:=.addSubShift .W64 .ADD (r 6) (r 0) (r 6) .LSL 0) rfl rfl rfl 6 (by decide) _ cpu32 [] (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  have b33 : s33.mem.read8 = s.mem.read8 := by rw [m32];exact b32
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := readAt ha h33 (by decide) 8 10 0 (by decide) rfl
    (inRead ha h33 (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd)
    (by rw [r32 10 (by decide) (by decide),r31 10 (by decide) (by decide),r30 10 (by decide) (by decide),r29 10 (by decide) (by decide),g10];exact BitVec.add_zero _) (a.offset) (by rw [b33];exact (read.read (Nat.zero_le _) (fieldSpan he (off:=0) (by decide)).toInput).trans he.validators.offsetEq)
  have b34 : s34.mem.read8 = s.mem.read8 := by rw [m33];exact b33
  have cpu34 : e.prog.evalInst (.addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0) s34 = (put s34 0 (addr (source a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 8)) s34 = _
    rw [addRegStep,r33 0 (by decide) (by decide),r32 0 (by decide) (by decide),r31 0 (by decide) (by decide),r30 0 (by decide) (by decide),r29 0 (by decide) (by decide),g0,x33]
    exact congrArg (fun w => (put s34 0 w).advancePC) ((BitVec.ofNat_add (a.state) (a.offset)).symm)
  obtain ⟨s35,h35,p34,x34,r34,m34⟩ := register ha h34 (by decide)
    (op:=.addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0) rfl rfl rfl 0 (by decide) _ cpu34 [] (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩)
  have b35 : s35.mem.read8 = s.mem.read8 := by rw [m34];exact b34
  exact ⟨_,
    h35,
    (((((p29.join p30).join p31).join p32).join p33).join p34),
    b35,
    x34,
    (by rw [r34 1 (by decide) (by decide), r33 1 (by decide) (by decide), r32 1 (by decide) (by decide), r31 1 (by decide) (by decide), r30 1 (by decide) (by decide), r29 1 (by decide) (by decide), g1]),
    (by rw [r34 2 (by decide) (by decide), r33 2 (by decide) (by decide), r32 2 (by decide) (by decide), r31 2 (by decide) (by decide), r30 2 (by decide) (by decide), r29 2 (by decide) (by decide), g2]),
    (by rw [r34 3 (by decide) (by decide), r33 3 (by decide) (by decide), r32 3 (by decide) (by decide), r31 3 (by decide) (by decide), r30 3 (by decide) (by decide), r29 3 (by decide) (by decide), g3]),
    (by rw [r34 4 (by decide) (by decide), r33 4 (by decide) (by decide), r32 4 (by decide) (by decide), r31 4 (by decide) (by decide), r30 4 (by decide) (by decide), r29 4 (by decide) (by decide), g4]),
    (by rw [r34 5 (by decide) (by decide), r33 5 (by decide) (by decide), r32 5 (by decide) (by decide), r31 5 (by decide) (by decide), x30]),
    (by rw [r34 6 (by decide) (by decide), r33 6 (by decide) (by decide), x32]),
    (by rw [r34 7 (by decide) (by decide), r33 7 (by decide) (by decide), r32 7 (by decide) (by decide), r31 7 (by decide) (by decide), r30 7 (by decide) (by decide), r29 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.ProcessInactivityUpdates
