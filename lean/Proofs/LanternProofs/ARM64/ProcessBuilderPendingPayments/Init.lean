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
def initLog (e : Env) (a : Args) : List Event := [
    ev e 24 (rd (field a) 8),
    ev e 25,
    ev e 26 (rd (a.state+48) 8),
    ev e 27,
    ev e 28]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 24 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g5 : get s 5 = addr (entryAt a a.count))
    (g6 : get s 6 = addr (a.count))
    (g11 : get s 11 = addr (header a))
    (g4 : get s 4 = addr (a.validators))
    (g10 : get s 10 = addr (field a)) :
    ∃ t, Ready e 29 t ∧
      Segment e s t (initLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 5 = addr (entryAt a a.count) ∧
      get t 6 = addr (a.count) ∧
      get t 11 = addr (header a) ∧
      get t 4 = addr (a.validators-0) ∧
      get t 1 = addr (record a 0) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (0) := by
  let s24 := s
  have h24 : Ready e 24 s24 := h
  have b24 : s24.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s25,h25,p24,x24,r24,m24⟩ := readAt ha h24 (by decide) 1 10 0 (by decide) rfl
    (inRead ha h24 (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd)
    (by rw [g10];exact BitVec.add_zero _) (a.offset) (by rw [b24,orig];exact he.offset)
  have b25 : s25.mem.read8 = s.mem.read8 := by rw [m24]
  have cpu25 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s25 = (put s25 1 (addr (record a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s25 = _
    rw [addRegStep,r24 0 (by decide) (by decide),g0,x24]
    exact congrArg (fun w => (put s25 1 w).advancePC) (plusAddr (a.state) (a.offset) (record a 0) (by unfold record;omega))
  obtain ⟨s26,h26,p25,x25,r25,m25⟩ := register ha h25 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu25 [] (Event.mk.injEq .. |>.mpr ⟨h25.pc,h25.sp,rfl,rfl⟩)
  have b26 : s26.mem.read8 = s.mem.read8 := by rw [m25];exact b25
  obtain ⟨s27,h27,p26,x26,r26,m26⟩ := readAt ha h26 (by decide) 2 0 48 (by decide) rfl
    (inRead ha h26 (slotSpan he).fit (slotSpan he).rd)
    (by rw [r25 0 (by decide) (by decide),r24 0 (by decide) (by decide),g0];apply plusAddr (y:=48);omega) (a.slot.toNat) (by rw [b26,orig];exact he.slot)
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26];exact b26
  have cpu27 : e.prog.evalInst (.bitfield .W64 .UBFM (r 2) (r 2) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) s27 = (put s27 2 (addr (current a))).advancePC := by
    rw [shiftSlot,x26,unitShift a a.slot.toNat_lt];rfl
  obtain ⟨s28,h28,p27,x27,r27,m27⟩ := register ha h27 (by decide)
    (op:=.bitfield .W64 .UBFM (r 2) (r 2) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 2 (by decide) _ cpu27 [] (Event.mk.injEq .. |>.mpr ⟨h27.pc,h27.sp,rfl,rfl⟩)
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27];exact b27
  have cpu28 : e.prog.evalInst (movZ 7 0x0) s28 = (put s28 7 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s29,h29,p28,x28,r28,m28⟩ := register ha h28 (by decide)
    (op:=movZ 7 0x0) rfl rfl rfl 7 (by decide) _ cpu28 [] (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28];exact b28
  exact ⟨_,
    h29,
    ((((p24.join p25).join p26).join p27).join p28),
    b29,
    (by rw [r28 0 (by decide) (by decide), r27 0 (by decide) (by decide), r26 0 (by decide) (by decide), r25 0 (by decide) (by decide), r24 0 (by decide) (by decide), g0]),
    (by rw [r28 3 (by decide) (by decide), r27 3 (by decide) (by decide), r26 3 (by decide) (by decide), r25 3 (by decide) (by decide), r24 3 (by decide) (by decide), g3]),
    (by rw [r28 5 (by decide) (by decide), r27 5 (by decide) (by decide), r26 5 (by decide) (by decide), r25 5 (by decide) (by decide), r24 5 (by decide) (by decide), g5]),
    (by rw [r28 6 (by decide) (by decide), r27 6 (by decide) (by decide), r26 6 (by decide) (by decide), r25 6 (by decide) (by decide), r24 6 (by decide) (by decide), g6]),
    (by rw [r28 11 (by decide) (by decide), r27 11 (by decide) (by decide), r26 11 (by decide) (by decide), r25 11 (by decide) (by decide), r24 11 (by decide) (by decide), g11]),
    (by rw [r28 4 (by decide) (by decide),r27 4 (by decide) (by decide),r26 4 (by decide) (by decide),r25 4 (by decide) (by decide),r24 4 (by decide) (by decide),g4];rfl),
    (by rw [r28 1 (by decide) (by decide), r27 1 (by decide) (by decide), r26 1 (by decide) (by decide), x25]),
    (by rw [r28 2 (by decide) (by decide), x27]),
    x28⟩

end Lantern.Proofs.ARM64.ProcessBuilderPendingPayments
