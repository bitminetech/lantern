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

def root2Log (e : Env) (a : Args) : List Event := [
    ev e 133 (rd (table a (rowIndex a) 2) 8),
    ev e 134 (wr (cell a 9) 8)]


theorem runRoot2 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (table a (rowIndex a) 2) = (a.roots (rowIndex a) 2).toNat)
    (h : Ready e 133 s)
    (g2 : get s 2 = addr (rowBase a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 135 t ∧
      Segment e s t (root2Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 9) 8 ((a.roots (rowIndex a) 2).toNat) ∧
      get t 2 = addr (rowBase a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s133 := s
  have h133 : Ready e 133 s133 := h
  have b133 : s133.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s134,h134,p133,x133,r133,m133⟩ := readAt ha h133 (by decide) 8 2 200 (by decide) rfl
    (inRead ha h133 (tableSpan he (rowIndex a) 2 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 2 (indexLt a) (by decide)).rd)
    (by rw [g2];apply plusAddr (y:=200);unfold rowBase table;omega) ((a.roots (rowIndex a) 2).toNat) (by rw [b133];exact load)
  have b134 : s134.mem.read8 = s.mem.read8 := by rw [m133]
  obtain ⟨s135,h135,p134,wr134,r134⟩ := publish ha h134 (by decide)
    (cellSpan he 9 (by decide)).fit (cellSpan he 9 (by decide)).wr 8 7 72 rfl
    (by rw [r133 7 (by decide) (by decide),g7];apply plusAddr (y:=72);unfold cell;omega) (v:=(a.roots (rowIndex a) 2).toNat) (a.roots (rowIndex a) 2).toNat_lt (by rw [ite_eq_right (by decide)];exact x133)
  rw [b134] at wr134
  have b135 := wr134
  exact ⟨_,
    h135,
    (p133.join p134),
    b135,
    (by rw [r134 2, r133 2 (by decide) (by decide), g2]),
    (by rw [r134 4, r133 4 (by decide) (by decide), g4]),
    (by rw [r134 7, r133 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
