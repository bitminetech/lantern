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

def root3Log (e : Env) (a : Args) : List Event := [
    ev e 135 (rd (table a (rowIndex a) 3) 8),
    ev e 136 (wr (cell a 10) 8)]


theorem runRoot3 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (table a (rowIndex a) 3) = (a.roots (rowIndex a) 3).toNat)
    (h : Ready e 135 s)
    (g2 : get s 2 = addr (rowBase a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 137 t ∧
      Segment e s t (root3Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 10) 8 ((a.roots (rowIndex a) 3).toNat) ∧
      get t 2 = addr (rowBase a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s135 := s
  have h135 : Ready e 135 s135 := h
  have b135 : s135.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s136,h136,p135,x135,r135,m135⟩ := readAt ha h135 (by decide) 8 2 208 (by decide) rfl
    (inRead ha h135 (tableSpan he (rowIndex a) 3 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 3 (indexLt a) (by decide)).rd)
    (by rw [g2];apply plusAddr (y:=208);unfold rowBase table;omega) ((a.roots (rowIndex a) 3).toNat) (by rw [b135];exact load)
  have b136 : s136.mem.read8 = s.mem.read8 := by rw [m135]
  obtain ⟨s137,h137,p136,wr136,r136⟩ := publish ha h136 (by decide)
    (cellSpan he 10 (by decide)).fit (cellSpan he 10 (by decide)).wr 8 7 80 rfl
    (by rw [r135 7 (by decide) (by decide),g7];apply plusAddr (y:=80);unfold cell;omega) (v:=(a.roots (rowIndex a) 3).toNat) (a.roots (rowIndex a) 3).toNat_lt (by rw [ite_eq_right (by decide)];exact x135)
  rw [b136] at wr136
  have b137 := wr136
  exact ⟨_,
    h137,
    (p135.join p136),
    b137,
    (by rw [r136 2, r135 2 (by decide) (by decide), g2]),
    (by rw [r136 4, r135 4 (by decide) (by decide), g4]),
    (by rw [r136 7, r135 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
