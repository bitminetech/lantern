import LanternProofs.BuilderPaymentsArithmetic
import LanternProofs.BuilderPaymentsRotation
import LanternProofs.ARM64.ProcessBuilderPendingPayments.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderPendingPayments

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderPendingPayments
open Lantern.Proofs.ProcessBuilderPendingPayments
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

variable {acc : Nat}
def scaleLog (e : Env) (_a : Args) : List Event := [
    ev e 47,
    ev e 48,
    ev e 49,
    ev e 50,
    ev e 51]


theorem runScale (ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e 47 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g7 : get s 7 = addr (acc)) :
    ∃ t, Ready e 52 t ∧
      Segment e s t (scaleLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 8 = addr (scaled a acc) ∧
      get t 4 = addr (10) := by
  let s47 := s
  have h47 : Ready e 47 s47 := h
  have b47 : s47.mem.read8 = s.mem.read8 := rfl
  have cpu47 : e.prog.evalInst (.bitfield .W64 .UBFM (r 7) (r 7) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) s47 = (put s47 7 (addr (unit a acc))).advancePC := by
    rw [shiftSlot,g7,unitShift a small]
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := register ha h47 (by decide)
    (op:=.bitfield .W64 .UBFM (r 7) (r 7) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 7 (by decide) _ cpu47 [] (Event.mk.injEq .. |>.mpr ⟨h47.pc,h47.sp,rfl,rfl⟩)
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47]
  have cpu48 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 7) 63 62) s48 = (put s48 8 (addr (2*(unit a acc)))).advancePC := by
    change (put s48 8 (get s48 7 <<< (1:Nat))).advancePC = _
    rw [x47,leftShift,Nat.mul_comm]
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := register ha h48 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 7) 63 62) rfl rfl rfl 8 (by decide) _ cpu48 [] (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48];exact b48
  have cpu49 : e.prog.evalInst (.bitfield .W64 .UBFM (r 7) (r 7) 62 61) s49 = (put s49 7 (addr (4*(unit a acc)))).advancePC := by
    change (put s49 7 (get s49 7 <<< (2:Nat))).advancePC = _
    rw [r48 7 (by decide) (by decide),x47,leftShift,Nat.mul_comm]
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := register ha h49 (by decide)
    (op:=.bitfield .W64 .UBFM (r 7) (r 7) 62 61) rfl rfl rfl 7 (by decide) _ cpu49 [] (Event.mk.injEq .. |>.mpr ⟨h49.pc,h49.sp,rfl,rfl⟩)
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49];exact b49
  have cpu50 : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0) s50 = (put s50 8 (addr (scaled a acc))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 8) (r 8) (r 7)) s50 = _
    rw [addRegStep,r49 8 (by decide) (by decide),x48,x49]
    exact congrArg (fun w => (put s50 8 w).advancePC) (plusAddr (2*(unit a acc)) (4*(unit a acc)) (scaled a acc) (by unfold scaled;omega))
  obtain ⟨s51,h51,p50,x50,r50,m50⟩ := register ha h50 (by decide)
    (op:=.addSubShift .W64 .ADD (r 8) (r 8) (r 7) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu50 [] (Event.mk.injEq .. |>.mpr ⟨h50.pc,h50.sp,rfl,rfl⟩)
  have b51 : s51.mem.read8 = s.mem.read8 := by rw [m50];exact b50
  have cpu51 : e.prog.evalInst (movZ 4 0xa) s51 = (put s51 4 (addr (10))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := register ha h51 (by decide)
    (op:=movZ 4 0xa) rfl rfl rfl 4 (by decide) _ cpu51 [] (Event.mk.injEq .. |>.mpr ⟨h51.pc,h51.sp,rfl,rfl⟩)
  have b52 : s52.mem.read8 = s.mem.read8 := by rw [m51];exact b51
  exact ⟨_,
    h52,
    ((((p47.join p48).join p49).join p50).join p51),
    b52,
    (by rw [r51 0 (by decide) (by decide), r50 0 (by decide) (by decide), r49 0 (by decide) (by decide), r48 0 (by decide) (by decide), r47 0 (by decide) (by decide), g0]),
    (by rw [r51 3 (by decide) (by decide), r50 3 (by decide) (by decide), r49 3 (by decide) (by decide), r48 3 (by decide) (by decide), r47 3 (by decide) (by decide), g3]),
    (by rw [r51 5 (by decide) (by decide), r50 5 (by decide) (by decide), r49 5 (by decide) (by decide), r48 5 (by decide) (by decide), r47 5 (by decide) (by decide), g5]),
    (by rw [r51 6 (by decide) (by decide), r50 6 (by decide) (by decide), r49 6 (by decide) (by decide), r48 6 (by decide) (by decide), r47 6 (by decide) (by decide), g6]),
    (by rw [r51 11 (by decide) (by decide), r50 11 (by decide) (by decide), r49 11 (by decide) (by decide), r48 11 (by decide) (by decide), r47 11 (by decide) (by decide), g11]),
    (by rw [r51 8 (by decide) (by decide), x50]),
    x51⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
