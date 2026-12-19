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
def enterLog (e : Env) (a : Args) : List Event := [
    ev e 58 (rd (field a) 8),
    ev e 59,
    ev e 60 (rd (field a+8) 8),
    ev e 61 (rd (field a+16) 8),
    ev e 62,
    ev e 63 (rd (a.state+48) 8),
    ev e 64,
    ev e 65,
    ev e 66]


theorem runEnter (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 58 s)
    (g0 : get s 0 = addr (a.state))
    (g3 : get s 3 = addr (a.out))
    (g10 : get s 10 = addr (field a))
    (g6 : get s 6 = addr (rate a))
    (g7 : get s 7 = addr (divisor a))
    (g11 : get s 11 = addr (1000000000)) :
    ∃ t, Ready e 67 t ∧
      Segment e s t (enterLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 3 = addr (a.out) ∧
      get t 1 = addr (record a 0) ∧
      get t 4 = addr (a.validators-0) ∧
      get t 0 = addr (due a) ∧
      get t 5 = addr (cell a 0) ∧
      get t 6 = addr (rate a) ∧
      get t 7 = addr (divisor a) ∧
      get t 11 = addr (1000000000) := by
  let s58 := s
  have h58 : Ready e 58 s58 := h
  have b58 : s58.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s59,h59,p58,x58,r58,m58⟩ := readAt ha h58 (by decide) 1 10 0 (by decide) rfl
    (inRead ha h58 (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).rd)
    (by rw [g10];exact BitVec.add_zero _) (a.offset) (by rw [b58,orig];exact he.validators.offsetEq)
  have b59 : s59.mem.read8 = s.mem.read8 := by rw [m58]
  have cpu59 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s59 = (put s59 1 (addr (record a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s59 = _
    rw [addRegStep,r58 0 (by decide) (by decide),g0,x58]
    exact congrArg (fun w => (put s59 1 w).advancePC) (plusAddr (a.state) (a.offset) (record a 0) (by unfold record;omega))
  obtain ⟨s60,h60,p59,x59,r59,m59⟩ := register ha h59 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu59 [] (Event.mk.injEq .. |>.mpr ⟨h59.pc,h59.sp,rfl,rfl⟩)
  have b60 : s60.mem.read8 = s.mem.read8 := by rw [m59];exact b59
  obtain ⟨s61,h61,p60,x60,r60,m60⟩ := readAt ha h60 (by decide) 4 10 8 (by decide) rfl
    (inRead ha h60 (fieldSpan he (off:=8) (by decide)).fit (fieldSpan he (off:=8) (by decide)).rd)
    (by rw [r59 10 (by decide) (by decide),r58 10 (by decide) (by decide),g10];apply plusAddr (y:=8);omega) (a.validators) (by rw [b60,orig];exact he.validators.countEq)
  have b61 : s61.mem.read8 = s.mem.read8 := by rw [m60];exact b60
  obtain ⟨s62,h62,p61,x61,r61,m61⟩ := readAt ha h61 (by decide) 5 10 16 (by decide) rfl
    (inRead ha h61 (fieldSpan he (off:=16) (by decide)).fit (fieldSpan he (off:=16) (by decide)).rd)
    (by rw [r60 10 (by decide) (by decide),r59 10 (by decide) (by decide),r58 10 (by decide) (by decide),g10];apply plusAddr (y:=16);omega) (a.start) (by rw [b61,orig];exact he.balanceOffset)
  have b62 : s62.mem.read8 = s.mem.read8 := by rw [m61];exact b61
  have cpu62 : e.prog.evalInst (.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) s62 = (put s62 5 (addr (cell a 0))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) s62 = _
    rw [addRegStep,r61 0 (by decide) (by decide),r60 0 (by decide) (by decide),r59 0 (by decide) (by decide),r58 0 (by decide) (by decide),g0,x61]
    exact congrArg (fun w => (put s62 5 w).advancePC) (plusAddr (a.state) (a.start) (cell a 0) (by unfold cell;omega))
  obtain ⟨s63,h63,p62,x62,r62,m62⟩ := register ha h62 (by decide)
    (op:=.addSubShift .W64 .ADD (r 5) (r 0) (r 5) .LSL 0) rfl rfl rfl 5 (by decide) _ cpu62 [] (Event.mk.injEq .. |>.mpr ⟨h62.pc,h62.sp,rfl,rfl⟩)
  have b63 : s63.mem.read8 = s.mem.read8 := by rw [m62];exact b62
  obtain ⟨s64,h64,p63,x63,r63,m63⟩ := readAt ha h63 (by decide) 0 0 48 (by decide) rfl
    (inRead ha h63 (slotSpan he).fit (slotSpan he).rd)
    (by rw [r62 0 (by decide) (by decide),r61 0 (by decide) (by decide),r60 0 (by decide) (by decide),r59 0 (by decide) (by decide),r58 0 (by decide) (by decide),g0];apply plusAddr (y:=48);omega) (a.slot.toNat) (by rw [b63,orig];exact he.validators.slotEq)
  have b64 : s64.mem.read8 = s.mem.read8 := by rw [m63];exact b63
  have cpu64 : e.prog.evalInst (.bitfield .W64 .UBFM (r 0) (r 0) (GetIndexForNewBuilder.log2SlotsPerEpoch a.mode.preset) 63) s64 = (put s64 0 (addr (current a))).advancePC := by
    rw [shiftSlot,x63,modePreset,unitShift a a.slot.toNat_lt];rfl
  obtain ⟨s65,h65,p64,x64,r64,m64⟩ := register ha h64 (by decide)
    (op:=.bitfield .W64 .UBFM (r 0) (r 0) (GetIndexForNewBuilder.log2SlotsPerEpoch a.mode.preset) 63) rfl rfl rfl 0 (by decide) _ cpu64 [] (Event.mk.injEq .. |>.mpr ⟨h64.pc,h64.sp,rfl,rfl⟩)
  have b65 : s65.mem.read8 = s.mem.read8 := by rw [m64];exact b64
  have cpu65 : e.prog.evalInst (movZ 8 (match a.mode with | .phase0 => 4096 | .altair => 4096 | .bellatrix => 4096 | .electra => 4096 | .smallAltair => 32 | .smallBellatrix => 32 | .smallElectra => 32)) s65 = (put s65 8 (addr (window a.preset / 2))).advancePC := by
    rw [movZStep];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  obtain ⟨s66,h66,p65,x65,r65,m65⟩ := register ha h65 (by decide)
    (op:=movZ 8 (match a.mode with | .phase0 => 4096 | .altair => 4096 | .bellatrix => 4096 | .electra => 4096 | .smallAltair => 32 | .smallBellatrix => 32 | .smallElectra => 32)) rfl rfl rfl 8 (by decide) _ cpu65 [] (Event.mk.injEq .. |>.mpr ⟨h65.pc,h65.sp,rfl,rfl⟩)
  have b66 : s66.mem.read8 = s.mem.read8 := by rw [m65];exact b65
  have cpu66 : e.prog.evalInst (.addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0) s66 = (put s66 0 (addr (due a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 0) (r 0) (r 8)) s66 = _
    rw [addRegStep,r65 0 (by decide) (by decide),x64,x65]
    exact congrArg (fun w => (put s66 0 w).advancePC) (plusAddr (current a) (window a.preset / 2) (due a) (by unfold due;omega))
  obtain ⟨s67,h67,p66,x66,r66,m66⟩ := register ha h66 (by decide)
    (op:=.addSubShift .W64 .ADD (r 0) (r 0) (r 8) .LSL 0) rfl rfl rfl 0 (by decide) _ cpu66 [] (Event.mk.injEq .. |>.mpr ⟨h66.pc,h66.sp,rfl,rfl⟩)
  have b67 : s67.mem.read8 = s.mem.read8 := by rw [m66];exact b66
  exact ⟨_,
    h67,
    ((((((((p58.join p59).join p60).join p61).join p62).join p63).join p64).join p65).join p66),
    b67,
    (by rw [r66 3 (by decide) (by decide), r65 3 (by decide) (by decide), r64 3 (by decide) (by decide), r63 3 (by decide) (by decide), r62 3 (by decide) (by decide), r61 3 (by decide) (by decide), r60 3 (by decide) (by decide), r59 3 (by decide) (by decide), r58 3 (by decide) (by decide), g3]),
    (by rw [r66 1 (by decide) (by decide), r65 1 (by decide) (by decide), r64 1 (by decide) (by decide), r63 1 (by decide) (by decide), r62 1 (by decide) (by decide), r61 1 (by decide) (by decide), r60 1 (by decide) (by decide), x59]),
    (by rw [r66 4 (by decide) (by decide),r65 4 (by decide) (by decide),r64 4 (by decide) (by decide),r63 4 (by decide) (by decide),r62 4 (by decide) (by decide),r61 4 (by decide) (by decide),x60];rfl),
    x66,
    (by rw [r66 5 (by decide) (by decide), r65 5 (by decide) (by decide), r64 5 (by decide) (by decide), r63 5 (by decide) (by decide), x62]),
    (by rw [r66 6 (by decide) (by decide), r65 6 (by decide) (by decide), r64 6 (by decide) (by decide), r63 6 (by decide) (by decide), r62 6 (by decide) (by decide), r61 6 (by decide) (by decide), r60 6 (by decide) (by decide), r59 6 (by decide) (by decide), r58 6 (by decide) (by decide), g6]),
    (by rw [r66 7 (by decide) (by decide), r65 7 (by decide) (by decide), r64 7 (by decide) (by decide), r63 7 (by decide) (by decide), r62 7 (by decide) (by decide), r61 7 (by decide) (by decide), r60 7 (by decide) (by decide), r59 7 (by decide) (by decide), r58 7 (by decide) (by decide), g7]),
    (by rw [r66 11 (by decide) (by decide), r65 11 (by decide) (by decide), r64 11 (by decide) (by decide), r63 11 (by decide) (by decide), r62 11 (by decide) (by decide), r61 11 (by decide) (by decide), r60 11 (by decide) (by decide), r59 11 (by decide) (by decide), r58 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.ProcessSlashings
