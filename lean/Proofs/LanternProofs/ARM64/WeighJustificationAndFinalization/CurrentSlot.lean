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

def currentslotLog (e : Env) (a : Args) : List Event := [
    ev e 42,
    ev e 43,
    ev e 44,
    ev e 45 (rd (a.state+48) 8),
    ev e 46,
    ev e 47]


theorem runCurrentSlot (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read8 = m)
    (h : Ready e 42 s)
    (g0 : get s 0 = addr (a.state))
    (_g2 : get s 2 = addr (prevPick a))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (current a))
    (g6 : get s 6 = addr (before a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e (if a.slot.toNat ≤ firstSlot a (current a) then 141 else 48) t ∧
      Segment e s t (currentslotLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (current a) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (before a) ∧
      get t 7 = addr (header a) ∧
      get t 8 = addr (firstSlot a (current a)) := by
  let s42 := s
  have h42 : Ready e 42 s42 := h
  have b42 : s42.mem.read8 = s.mem.read8 := rfl
  have cpu42 : e.prog.evalInst (.logicalShift .W64 .ORR (r 2) .xzr (r 5) .LSL 0) s42 = (put s42 2 (addr (current a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 2) .xzr (r 5) .LSL 0) s42 = (put s42 2 (get s42 5)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s42.readReg64 .xzr = 0#64 from rfl]
    rw [mv,g5]
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := register ha h42 (by decide)
    (op:=.logicalShift .W64 .ORR (r 2) .xzr (r 5) .LSL 0) rfl rfl rfl 2 (by decide) _ cpu42 [] (Event.mk.injEq .. |>.mpr ⟨h42.pc,h42.sp,rfl,rfl⟩)
  have b43 : s43.mem.read8 = s.mem.read8 := by rw [m42]
  have cpu43 : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) s43 = (put s43 8 (addr (current a))).advancePC := by
    have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) s43 = (put s43 8 (get s43 2)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,
        shiftVal,shift64,State.writeReg,State.readReg,show s43.readReg64 .xzr = 0#64 from rfl]
    rw [mv,x42]
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op:=.logicalShift .W64 .ORR (r 8) .xzr (r 2) .LSL 0) rfl rfl rfl 8 (by decide) _ cpu43 [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43];exact b43
  have cpu44 : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 8) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) s44 = (put s44 8 (addr (firstSlot a (current a)))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 8) (r 8) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) s44 =
        (put s44 8 (get s44 8 <<< GetIndexForNewBuilder.log2SlotsPerEpoch a.preset)).advancePC := by
      generalize a.preset = pr;cases pr <;> rfl
    rw [mv,x43,shiftStart]
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := register ha h44 (by decide)
    (op:=.bitfield .W64 .UBFM (r 8) (r 8) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) rfl rfl rfl 8 (by decide) _ cpu44 [] (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have b45 : s45.mem.read8 = s.mem.read8 := by rw [m44];exact b44
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := readAt ha h45 (by decide) 9 0 48 (by decide) rfl
    (inRead ha h45 (slotSpan he).fit (slotSpan he).rd)
    (by rw [r44 0 (by decide) (by decide),r43 0 (by decide) (by decide),r42 0 (by decide) (by decide),g0];apply plusAddr (y:=48);omega) (a.slot.toNat) (by rw [b45,orig];exact he.slot)
  have b46 : s46.mem.read8 = s.mem.read8 := by rw [m45];exact b45
  obtain ⟨s47,h47,p46,flags46,m46,r46⟩ := compareStep ha h46 (by decide) 8 9 rfl
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46];exact b46
  obtain ⟨s48,h48,p47,m47,r47⟩ := branch ha h47 (by decide) (j:=141) .CS 376
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (a.slot.toNat ≤ firstSlot a (current a))
    (by rw [flags46];simp only [ConditionHolds,subC,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,Nat.not_le];rw [r45 8 (by decide) (by decide),x44,x45,addrVal (firstLt (a:=a) (Nat.sub_le _ 1) (Nat.le_refl _)),addrVal a.slot.toNat_lt])
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47];exact b47
  exact ⟨_,
    h48,
    (((((p42.join p43).join p44).join p45).join p46).join p47),
    b48,
    (by rw [r47 0, r46 0, r45 0 (by decide) (by decide), r44 0 (by decide) (by decide), r43 0 (by decide) (by decide), r42 0 (by decide) (by decide), g0]),
    (by rw [r47 2, r46 2, r45 2 (by decide) (by decide), r44 2 (by decide) (by decide), r43 2 (by decide) (by decide), x42]),
    (by rw [r47 4, r46 4, r45 4 (by decide) (by decide), r44 4 (by decide) (by decide), r43 4 (by decide) (by decide), r42 4 (by decide) (by decide), g4]),
    (by rw [r47 5, r46 5, r45 5 (by decide) (by decide), r44 5 (by decide) (by decide), r43 5 (by decide) (by decide), r42 5 (by decide) (by decide), g5]),
    (by rw [r47 6, r46 6, r45 6 (by decide) (by decide), r44 6 (by decide) (by decide), r43 6 (by decide) (by decide), r42 6 (by decide) (by decide), g6]),
    (by rw [r47 7, r46 7, r45 7 (by decide) (by decide), r44 7 (by decide) (by decide), r43 7 (by decide) (by decide), r42 7 (by decide) (by decide), g7]),
    (by rw [r47 8, r46 8, r45 8 (by decide) (by decide), x44])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
