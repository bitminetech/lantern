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

def overflowLog (e : Env) (a : Args) : List Event := [
    ev e 145,
    ev e 146 (wr (a.out) 8),
    ev e 147]


theorem runOverflow (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 145 s)
    (g4 : get s 4 = addr (a.out)) :
    ∃ t, Ready e 148 t ∧
      Segment e s t (overflowLog e a) ∧
      Wrote s.mem.read8 t.mem.read8 (a.out) 8 (4) ∧
      get t 0 = addr (0) := by
  let s145 := s
  have h145 : Ready e 145 s145 := h
  have b145 : s145.mem.read8 = s.mem.read8 := rfl
  have cpu145 : e.prog.evalInst (movZ 8 0x4) s145 = (put s145 8 (addr (4))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s146,h146,p145,x145,r145,m145⟩ := register ha h145 (by decide)
    (op:=movZ 8 0x4) rfl rfl rfl 8 (by decide) _ cpu145 [] (Event.mk.injEq .. |>.mpr ⟨h145.pc,h145.sp,rfl,rfl⟩)
  have b146 : s146.mem.read8 = s.mem.read8 := by rw [m145]
  obtain ⟨s147,h147,p146,wr146,r146⟩ := publish ha h146 (by decide)
    (outSpan he).fit (outSpan he).wr 8 4 0 rfl
    (by rw [r145 4 (by decide) (by decide),g4];apply plusAddr (y:=0);omega) (v:=4) (by decide) (by rw [ite_eq_right (by decide)];exact x145)
  rw [b146] at wr146
  have b147 := wr146
  have cpu147 : e.prog.evalInst (movZ 0 0x0) s147 = (put s147 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s148,h148,p147,x147,r147,m147⟩ := register ha h147 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu147 [] (Event.mk.injEq .. |>.mpr ⟨h147.pc,h147.sp,rfl,rfl⟩)
  have b148 : Wrote s.mem.read8 s148.mem.read8 (a.out) 8 (4) := by rw [m147];exact b147
  exact ⟨_,
    h148,
    ((p145.join p146).join p147),
    b148,
    x147⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
