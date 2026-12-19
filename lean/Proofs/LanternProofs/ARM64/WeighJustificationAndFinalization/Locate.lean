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

def locateLog (e : Env) (_a : Args) : List Event := [
    ev e 125,
    ev e 126,
    ev e 127,
    ev e 128]


theorem runLocate (ha : admitted e m a) (_he : Entry m a)
    (h : Ready e 125 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (chosen a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 129 t ∧
      Segment e s t (locateLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 2 = addr (rowBase a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s125 := s
  have h125 : Ready e 125 s125 := h
  have b125 : s125.mem.read8 = s.mem.read8 := rfl
  have cpu125 : e.prog.evalInst (.bitfield .W64 .UBFM (r 2) (r 2) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) s125 = (put s125 2 (addr (firstSlot a (chosen a)))).advancePC := by
    have mv : e.prog.evalInst (.bitfield .W64 .UBFM (r 2) (r 2) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) s125 =
        (put s125 2 (get s125 2 <<< GetIndexForNewBuilder.log2SlotsPerEpoch a.preset)).advancePC := by
      generalize a.preset = pr;cases pr <;> rfl
    rw [mv,g2,shiftStart]
  obtain ⟨s126,h126,p125,x125,r125,m125⟩ := register ha h125 (by decide)
    (op:=.bitfield .W64 .UBFM (r 2) (r 2) (if a.preset = .mainnet then 59 else 61) (if a.preset = .mainnet then 58 else 60)) rfl rfl rfl 2 (by decide) _ cpu125 [] (Event.mk.injEq .. |>.mpr ⟨h125.pc,h125.sp,rfl,rfl⟩)
  have b126 : s126.mem.read8 = s.mem.read8 := by rw [m125]
  have cpu126 : e.prog.evalInst (.logicalImm .W64 .AND (r 2) (r 2) (if a.preset = .mainnet then 8191 else 63)) s126 = (put s126 2 (addr (rowIndex a))).advancePC := by
    have mv : e.prog.evalInst (.logicalImm .W64 .AND (r 2) (r 2) (if a.preset = .mainnet then 8191 else 63)) s126 =
        (put s126 2 (get s126 2 &&& addr (history a-1))).advancePC := by
      unfold history;generalize a.preset = pr;cases pr <;> rfl
    rw [mv,x125]
    exact congrArg (fun w => (put s126 2 w).advancePC) (ring a)
  obtain ⟨s127,h127,p126,x126,r126,m126⟩ := register ha h126 (by decide)
    (op:=.logicalImm .W64 .AND (r 2) (r 2) (if a.preset = .mainnet then 8191 else 63)) rfl rfl rfl 2 (by decide) _ cpu126 [] (Event.mk.injEq .. |>.mpr ⟨h126.pc,h126.sp,rfl,rfl⟩)
  have b127 : s127.mem.read8 = s.mem.read8 := by rw [m126];exact b126
  have cpu127 : e.prog.evalInst (.bitfield .W64 .UBFM (r 2) (r 2) 59 58) s127 = (put s127 2 (addr (rowIndex a*32))).advancePC := by
    change (put s127 2 (get s127 2 <<< (5:Nat))).advancePC = _
    rw [x126,leftShift]
  obtain ⟨s128,h128,p127,x127,r127,m127⟩ := register ha h127 (by decide)
    (op:=.bitfield .W64 .UBFM (r 2) (r 2) 59 58) rfl rfl rfl 2 (by decide) _ cpu127 [] (Event.mk.injEq .. |>.mpr ⟨h127.pc,h127.sp,rfl,rfl⟩)
  have b128 : s128.mem.read8 = s.mem.read8 := by rw [m127];exact b127
  have cpu128 : e.prog.evalInst (.addSubShift .W64 .ADD (r 2) (r 2) (r 0) .LSL 0) s128 = (put s128 2 (addr (rowBase a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 2) (r 2) (r 0)) s128 = _
    rw [addRegStep,x127,r127 0 (by decide) (by decide),r126 0 (by decide) (by decide),r125 0 (by decide) (by decide),g0]
    exact congrArg (fun w => (put s128 2 w).advancePC) (plusAddr (rowIndex a*32) (a.state) (rowBase a) (by unfold rowBase;omega))
  obtain ⟨s129,h129,p128,x128,r128,m128⟩ := register ha h128 (by decide)
    (op:=.addSubShift .W64 .ADD (r 2) (r 2) (r 0) .LSL 0) rfl rfl rfl 2 (by decide) _ cpu128 [] (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have b129 : s129.mem.read8 = s.mem.read8 := by rw [m128];exact b128
  exact ⟨_,
    h129,
    (((p125.join p126).join p127).join p128),
    b129,
    x128,
    (by rw [r128 4 (by decide) (by decide), r127 4 (by decide) (by decide), r126 4 (by decide) (by decide), r125 4 (by decide) (by decide), g4]),
    (by rw [r128 7 (by decide) (by decide), r127 7 (by decide) (by decide), r126 7 (by decide) (by decide), r125 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
