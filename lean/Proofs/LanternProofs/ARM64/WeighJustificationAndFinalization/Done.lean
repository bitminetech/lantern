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

def doneLog (e : Env) (a : Args) : List Event := [
    ev e 137,
    ev e 138 (wr (a.out) 8),
    ev e 139]


theorem runDone (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 137 s)
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e 140 t ∧
      Segment e s t (doneLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (0) ∧
      get t 0 = addr (0) := by
  let s137 := s
  have h137 : Ready e 137 s137 := h
  have b137 : s137.mem.read8 = s.mem.read8 := rfl
  have cpu137 : e.prog.evalInst (movZ 8 0x0) s137 = (put s137 8 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s138,h138,p137,x137,r137,m137⟩ := register ha h137 (by decide)
    (op:=movZ 8 0x0) rfl rfl rfl 8 (by decide) _ cpu137 [] (Event.mk.injEq .. |>.mpr ⟨h137.pc,h137.sp,rfl,rfl⟩)
  have b138 : s138.mem.read8 = s.mem.read8 := by rw [m137]
  obtain ⟨s139,h139,p138,wr138,r138⟩ := publish ha h138 (by decide)
    (outSpan he).fit (outSpan he).wr 8 4 0 rfl
    (by rw [r137 4 (by decide) (by decide),g4];apply plusAddr (y:=0);omega) (v:=0) (by decide) (by rw [ite_eq_right (by decide)];exact x137)
  rw [b138] at wr138
  have b139 := wr138
  have cpu139 : e.prog.evalInst (movZ 0 0x0) s139 = (put s139 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s140,h140,p139,x139,r139,m139⟩ := register ha h139 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu139 [] (Event.mk.injEq .. |>.mpr ⟨h139.pc,h139.sp,rfl,rfl⟩)
  have b140 : Wrote s.mem.read8 s140.mem.read8 (a.out) 8 (0) := by rw [m139];exact b139
  exact ⟨_,
    h140,
    ((p137.join p138).join p139),
    b140,
    x139⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
