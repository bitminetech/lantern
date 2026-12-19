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

def sloterrorLog (e : Env) (a : Args) : List Event := [
    ev e 141,
    ev e 142 (wr (a.out) 8),
    ev e 143]


theorem runSlotError (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 141 s)
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e 144 t ∧
      Segment e s t (sloterrorLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (2) ∧
      get t 0 = addr (0) := by
  let s141 := s
  have h141 : Ready e 141 s141 := h
  have b141 : s141.mem.read8 = s.mem.read8 := rfl
  have cpu141 : e.prog.evalInst (movZ 8 0x2) s141 = (put s141 8 (addr (2))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s142,h142,p141,x141,r141,m141⟩ := register ha h141 (by decide)
    (op:=movZ 8 0x2) rfl rfl rfl 8 (by decide) _ cpu141 [] (Event.mk.injEq .. |>.mpr ⟨h141.pc,h141.sp,rfl,rfl⟩)
  have b142 : s142.mem.read8 = s.mem.read8 := by rw [m141]
  obtain ⟨s143,h143,p142,wr142,r142⟩ := publish ha h142 (by decide)
    (outSpan he).fit (outSpan he).wr 8 4 0 rfl
    (by rw [r141 4 (by decide) (by decide),g4];apply plusAddr (y:=0);omega) (v:=2) (by decide) (by rw [ite_eq_right (by decide)];exact x141)
  rw [b142] at wr142
  have b143 := wr142
  have cpu143 : e.prog.evalInst (movZ 0 0x0) s143 = (put s143 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s144,h144,p143,x143,r143,m143⟩ := register ha h143 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu143 [] (Event.mk.injEq .. |>.mpr ⟨h143.pc,h143.sp,rfl,rfl⟩)
  have b144 : Wrote s.mem.read8 s144.mem.read8 (a.out) 8 (2) := by rw [m143];exact b143
  exact ⟨_,
    h144,
    ((p141.join p142).join p143),
    b144,
    x143⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
