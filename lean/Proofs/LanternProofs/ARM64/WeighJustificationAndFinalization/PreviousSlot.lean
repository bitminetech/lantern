import LanternProofs.JustificationSpans
import LanternProofs.ARM64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.ARM64.WeighJustificationAndFinalization

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.WeighJustificationAndFinalization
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



open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def previousslotLog (e : Env) (a : Args) : List Event := [
    ev e 24,
    ev e 25,
    ev e 26 (rd (a.state+48) 8),
    ev e 27,
    ev e 28]


theorem runPreviousSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 24 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g2 : get s 2 = addr (previous a))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (shifted a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if a.slot.toNat ≤ firstSlot a (previous a) then 141 else 29) t ∧
      Segment e s t (previousslotLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr ((a.total.toNat+a.total.toNat)) ∧
      get t 2 = addr (previous a) ∧
      get t 3 = addr (a.currPtr) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (shifted a) ∧
      get t 7 = addr (header a) ∧
      get t 8 = addr (firstSlot a (previous a)) := by
  let s24 := s
  have h24 : Ready e 24 s24 := h
  have b24 : s24.mem.read8 = s.mem.read8 := rfl
  have cpu24 : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) s24 = (put s24 8 (addr (previous a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) s24 = (put s24 8 (get s24 2)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s24.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g2]
  obtain ⟨s25,h25,p24,x24,r24,m24⟩ := register ha h24 (by decide)
    (op:=.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu24 [] (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have b25 : s25.mem.read8 = s.mem.read8 := by rw [m24]
  have cpu25 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 8) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) s25 = (put s25 8 (addr (firstSlot a (previous a)))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 8) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) s25 =
        (put s25 8 (get s25 8 <<< GetIndexForNewBuilder.log2SlotsPerEpoch a.preset)).advancePC := by
      generalize a.preset = pr;cases pr <;> rfl
    rw [mv,x24,shiftStart]
  obtain ⟨s26,h26,p25,x25,r25,m25⟩ := register ha h25 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 8) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) rfl rfl rfl 8 (by decide) _ cpu25 [] (Event.mk.injEq .. |>.mpr ⟨h25.pc,h25.sp,rfl,rfl⟩)
  have b26 : s26.mem.read8 = s.mem.read8 := by rw [m25];exact b25
  obtain ⟨s27,h27,p26,x26,r26,m26⟩ := readAt ha h26 (by decide) 9 0 48 (by decide) rfl
    (inRead ha h26 (slotSpan he).fit (slotSpan he).rd)
    (by rw [r25 0 (by decide) (by decide),r24 0 (by decide) (by decide),g0];apply plusAddr (y:=48);omega) (a.slot.toNat) (by rw [b26,orig];exact he.slot)
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26];exact b26
  obtain ⟨s28,h28,p27,flags27,m27,r27⟩ := compareStep ha h27 (by decide) 8 9 rfl
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27];exact b27
  obtain ⟨s29,h29,p28,m28,r28⟩ := branch ha h28 (by decide) (j:=141) .CS 452
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.slot.toNat ≤ firstSlot a (previous a))
    (by rw [flags27];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [r26 8 (by decide) (by decide),x25,x26,addrVal (firstLt (a:=a) (Nat.le_refl _) (Nat.sub_le _ 1)),addrVal a.slot.toNat_lt])
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28];exact b28
  exact ⟨_,
    h29,
    ((((p24.join p25).join p26).join p27).join p28),
    b29,
    (by rw [r28 0, r27 0, r26 0 (by decide) (by decide), r25 0 (by decide) (by decide), r24 0 (by decide) (by decide), g0]),
    (by rw [r28 1, r27 1, r26 1 (by decide) (by decide), r25 1 (by decide) (by decide), r24 1 (by decide) (by decide), g1]),
    (by rw [r28 2, r27 2, r26 2 (by decide) (by decide), r25 2 (by decide) (by decide), r24 2 (by decide) (by decide), g2]),
    (by rw [r28 3, r27 3, r26 3 (by decide) (by decide), r25 3 (by decide) (by decide), r24 3 (by decide) (by decide), g3]),
    (by rw [r28 4, r27 4, r26 4 (by decide) (by decide), r25 4 (by decide) (by decide), r24 4 (by decide) (by decide), g4]),
    (by rw [r28 5, r27 5, r26 5 (by decide) (by decide), r25 5 (by decide) (by decide), r24 5 (by decide) (by decide), g5]),
    (by rw [r28 6, r27 6, r26 6 (by decide) (by decide), r25 6 (by decide) (by decide), r24 6 (by decide) (by decide), g6]),
    (by rw [r28 7, r27 7, r26 7 (by decide) (by decide), r25 7 (by decide) (by decide), r24 7 (by decide) (by decide), g7]),
    (by rw [r28 8, r27 8, r26 8 (by decide) (by decide), x25])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
