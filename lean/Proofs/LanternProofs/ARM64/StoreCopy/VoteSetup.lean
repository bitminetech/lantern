import LanternProofs.StoreResizeArithmetic
import LanternProofs.ARM64.StoreCopy.CpuLemmas

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def votesetupLog (e : Env) (a : Args) : List Event := [
    ev e 68 (rd (a.store+280) 8),
    ev e 69,
    ev e 70,
    ev e 71 (rd (a.store+288) 8),
    ev e 72,
    ev e 73]


theorem runVoteSetup (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem.read8)
    (en : sufficient a)
    (h : Ready e 68 s)
    (g0 : get s 0 = addr (a.store))
    (g2 : get s 2 = addr (a.out))
    (g5 : get s 5 = addr (a.validators))
    (g6 : get s 6 = addr (offsetOf a))
    (_g8 : get s 8 = addr (nodeStride a.preset)) :
    ∃ t, Ready e 74 t ∧
      Segment e s t (votesetupLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 1 = addr (votesAt a) ∧
      get t 7 = addr (a.out+offsetOf a) ∧
      get t 3 = addr (used a) ∧
      get t 5 = addr (a.validators-a.count) := by
  let s68 := s
  have h68 : Ready e 68 s68 := h
  have b68 : s68.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s69,h69,p68,x68,r68,m68⟩ := readAt ha h68 (by decide) 1 0 280 (by decide) rfl
    (inRead ha h68 (storeSpan he (off:=280) (by decide) (by decide)).fit (storeSpan he (off:=280) (by decide) (by decide)).rd)
    (by rw [g0];apply plusAddr (y:=280);omega) (a.validatorOffset) (by rw [b68];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.validatorOffset)
  have b69 : s69.mem.read8 = s.mem.read8 := by rw [m68]
  have cpu69 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s69 = (put s69 1 (addr (votesAt a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s69 = _
    rw [addRegStep,r68 0 (by decide) (by decide),g0,x68]
    exact congrArg (fun w => (put s69 1 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s70,h70,p69,x69,r69,m69⟩ := register ha h69 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu69 [] (Event.mk.injEq .. |>.mpr ⟨h69.pc,h69.sp,rfl,rfl⟩)
  have b70 : s70.mem.read8 = s.mem.read8 := by rw [m69];exact b69
  have cpu70 : e.prog.evalInst (.addSubShift .W64 .ADD (r 7) (r 2) (r 6) .LSL 0) s70 = (put s70 7 (addr (a.out+offsetOf a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 7) (r 2) (r 6)) s70 = _
    rw [addRegStep,r69 2 (by decide) (by decide),r68 2 (by decide) (by decide),g2,r69 6 (by decide) (by decide),r68 6 (by decide) (by decide),g6]
    exact congrArg (fun w => (put s70 7 w).advancePC) (plusAddr _ _ _ rfl)
  obtain ⟨s71,h71,p70,x70,r70,m70⟩ := register ha h70 (by decide)
    (op:=.addSubShift .W64 .ADD (r 7) (r 2) (r 6) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu70 [] (Event.mk.injEq .. |>.mpr ⟨h70.pc,h70.sp,rfl,rfl⟩)
  have b71 : s71.mem.read8 = s.mem.read8 := by rw [m70];exact b70
  obtain ⟨s72,h72,p71,x71,r71,m71⟩ := readAt ha h71 (by decide) 4 0 288 (by decide) rfl
    (inRead ha h71 (storeSpan he (off:=288) (by decide) (by decide)).fit (storeSpan he (off:=288) (by decide) (by decide)).rd)
    (by rw [r70 0 (by decide) (by decide),r69 0 (by decide) (by decide),r68 0 (by decide) (by decide),g0];apply plusAddr (y:=288);omega) (a.count) (by rw [b71];exact (read.read he (by omega) (by have := bounds he;omega)).trans he.count)
  have b72 : s72.mem.read8 = s.mem.read8 := by rw [m71];exact b71
  have cpu72 : e.prog.evalInst (.addSubShift .W64 .SUB (r 5) (r 5) (r 4) .LSL 0) s72 = (put s72 5 (addr (a.validators-a.count))).advancePC := by
    change e.prog.evalInst (regOp .SUB (r 5) (r 5) (r 4)) s72 = _
    rw [subRegStep,r71 5 (by decide) (by decide),r70 5 (by decide) (by decide),r69 5 (by decide) (by decide),r68 5 (by decide) (by decide),g5,x71,addrDiff en.2.1]
  obtain ⟨s73,h73,p72,x72,r72,m72⟩ := register ha h72 (by decide)
    (op:=.addSubShift .W64 .SUB (r 5) (r 5) (r 4) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu72 [] (Event.mk.injEq .. |>.mpr ⟨h72.pc,h72.sp,rfl,rfl⟩)
  have b73 : s73.mem.read8 = s.mem.read8 := by rw [m72];exact b72
  have cpu73 : e.prog.evalInst (.bitfield .W64 .UBFM (r 3) (r 4) 59 58) s73 = (put s73 3 (addr (used a))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 3) (r 4) 59 58) s73 = (put s73 3 (get s73 4 <<< (5:Nat))).advancePC := by
      generalize a.preset = pr
      cases pr <;> rfl
    rw [mv,r72 4 (by decide) (by decide),x71];exact congrArg (fun w => (put s73 3 w).advancePC) (leftShift a.count 5)
  obtain ⟨s74,h74,p73,x73,r73,m73⟩ := register ha h73 (by decide)
    (op:=.bitfield .W64 .UBFM (r 3) (r 4) 59 58) rfl rfl rfl 3 (by decide) _ cpu73 [] (Event.mk.injEq .. |>.mpr ⟨h73.pc,h73.sp,rfl,rfl⟩)
  have b74 : s74.mem.read8 = s.mem.read8 := by rw [m73];exact b73
  exact ⟨_,
    h74,
    (((((p68.join p69).join p70).join p71).join p72).join p73),
    b74,
    (by rw [r73 1 (by decide) (by decide), r72 1 (by decide) (by decide), r71 1 (by decide) (by decide), r70 1 (by decide) (by decide), x69]),
    (by rw [r73 7 (by decide) (by decide), r72 7 (by decide) (by decide), r71 7 (by decide) (by decide), x70]),
    x73,
    (by rw [r73 5 (by decide) (by decide), x72])⟩

end Lantern.Proofs.ARM64.StoreCopy
