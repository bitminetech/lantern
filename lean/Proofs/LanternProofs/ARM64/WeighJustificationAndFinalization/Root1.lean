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

def root1Log (e : Env) (a : Args) : List Event := [
    ev e 131 (rd (table a (rowIndex a) 1) 8),
    ev e 132 (wr (cell a 8) 8)]


theorem runRoot1 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (table a (rowIndex a) 1) = (a.roots (rowIndex a) 1).toNat)
    (h : Ready e 131 s)
    (g2 : get s 2 = addr (rowBase a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 133 t ∧
      Segment e s t (root1Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 8) 8 ((a.roots (rowIndex a) 1).toNat) ∧
      get t 2 = addr (rowBase a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s131 := s
  have h131 : Ready e 131 s131 := h
  have b131 : s131.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s132,h132,p131,x131,r131,m131⟩ := readAt ha h131 (by decide) 8 2 192 (by decide) rfl
    (inRead ha h131 (tableSpan he (rowIndex a) 1 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 1 (indexLt a) (by decide)).rd)
    (by rw [g2];apply plusAddr (y:=192);unfold rowBase table;omega) ((a.roots (rowIndex a) 1).toNat) (by rw [b131];exact load)
  have b132 : s132.mem.read8 = s.mem.read8 := by rw [m131]
  obtain ⟨s133,h133,p132,wr132,r132⟩ := publish ha h132 (by decide)
    (cellSpan he 8 (by decide)).fit (cellSpan he 8 (by decide)).wr 8 7 64 rfl
    (by rw [r131 7 (by decide) (by decide),g7];apply plusAddr (y:=64);unfold cell;omega) (v:=(a.roots (rowIndex a) 1).toNat) (a.roots (rowIndex a) 1).toNat_lt (by rw [ite_eq_right (by decide)];exact x131)
  rw [b132] at wr132
  have b133 := wr132
  exact ⟨_,
    h133,
    (p131.join p132),
    b133,
    (by rw [r132 2, r131 2 (by decide) (by decide), g2]),
    (by rw [r132 4, r131 4 (by decide) (by decide), g4]),
    (by rw [r132 7, r131 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
