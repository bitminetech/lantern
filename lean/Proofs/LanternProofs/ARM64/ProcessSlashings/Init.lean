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
def initLog (e : Env) (a : Args) : List Event := [
    ev e 9 (rd (field a) 8),
    ev e 10,
    ev e 11 (rd (a.state+48) 8),
    ev e 12,
    ev e 13]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 9 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g4 : get s 4 = addr (a.validators)) :
    ∃ t, Ready e 14 t ∧
      Segment e s t (initLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 3 = addr (a.out) ∧
      get t 10 = addr (field a) ∧
      get t 4 = addr (a.validators-0) ∧
      get t 1 = addr (record a 0) ∧
      get t 2 = addr (current a) ∧
      get t 7 = addr (0) := by
  let s9 := s
  have h9 : Ready e 9 s9 := h
  have b9 : s9.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := readAt ha h9 (by decide) 1 10 0 (by decide) rfl
    (inRead ha h9 (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd)
    (by rw [g10];exact BitVec.add_zero _) (a.offset) (by rw [b9,orig];exact he.validators.offsetEq)
  have b10 : s10.mem.read8 = s.mem.read8 := by rw [m9]
  have cpu10 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s10 = (put s10 1 (addr (record a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s10 = _
    rw [addRegStep,r9 0 (by decide) (by decide),g0,x9]
    exact congrArg (fun w => (put s10 1 w).advancePC) (plusAddr (a.state) (a.offset) (record a 0) (by unfold record;omega))
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := register ha h10 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu10 [] (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
  have b11 : s11.mem.read8 = s.mem.read8 := by rw [m10];exact b10
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := readAt ha h11 (by decide) 2 0 48 (by decide) rfl
    (inRead ha h11 (slotSpan he).fit (slotSpan he).rd)
    (by rw [r10 0 (by decide) (by decide),r9 0 (by decide) (by decide),g0];apply plusAddr (y:=48);omega) (a.slot.toNat) (by rw [b11,orig];exact he.validators.slotEq)
  have b12 : s12.mem.read8 = s.mem.read8 := by rw [m11];exact b11
  have cpu12 : e.prog.evalInst (.bitfield .W64 .UBFM (r 2) (r 2) (GetIndexForNewBuilder.log2SlotsPerEpoch a.mode.preset) 63) s12 = (put s12 2 (addr (current a))).advancePC := by
    rw [shiftSlot,x11,modePreset,unitShift a a.slot.toNat_lt];rfl
  obtain ⟨s13,h13,p12,x12,r12,m12⟩ := register ha h12 (by decide)
    (op:=.bitfield .W64 .UBFM (r 2) (r 2) (GetIndexForNewBuilder.log2SlotsPerEpoch a.mode.preset) 63) rfl rfl rfl 2 (by decide) _ cpu12 [] (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  have b13 : s13.mem.read8 = s.mem.read8 := by rw [m12];exact b12
  have cpu13 : e.prog.evalInst (movZ 7 0x0) s13 = (put s13 7 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s14,h14,p13,x13,r13,m13⟩ := register ha h13 (by decide)
    (op:=movZ 7 0x0) rfl rfl rfl 7 (by decide) _ cpu13 [] (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩)
  have b14 : s14.mem.read8 = s.mem.read8 := by rw [m13];exact b13
  exact ⟨_,
    h14,
    ((((p9.join p10).join p11).join p12).join p13),
    b14,
    (by rw [r13 0 (by decide) (by decide), r12 0 (by decide) (by decide), r11 0 (by decide) (by decide), r10 0 (by decide) (by decide), r9 0 (by decide) (by decide), g0]),
    (by rw [r13 3 (by decide) (by decide), r12 3 (by decide) (by decide), r11 3 (by decide) (by decide), r10 3 (by decide) (by decide), r9 3 (by decide) (by decide), g3]),
    (by rw [r13 10 (by decide) (by decide), r12 10 (by decide) (by decide), r11 10 (by decide) (by decide), r10 10 (by decide) (by decide), r9 10 (by decide) (by decide), g10]),
    (by rw [r13 4 (by decide) (by decide),r12 4 (by decide) (by decide),r11 4 (by decide) (by decide),r10 4 (by decide) (by decide),r9 4 (by decide) (by decide),g4];rfl),
    (by rw [r13 1 (by decide) (by decide), r12 1 (by decide) (by decide), r11 1 (by decide) (by decide), x10]),
    (by rw [r13 2 (by decide) (by decide), x12]),
    x13⟩

end Lantern.Proofs.ARM64.ProcessSlashings
