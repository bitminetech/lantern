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

def root0Log (e : Env) (a : Args) : List Event := [
    ev e 129 (rd (table a (rowIndex a) 0) 8),
    ev e 130 (wr (cell a 7) 8)]


theorem runRoot0 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (table a (rowIndex a) 0) = (a.roots (rowIndex a) 0).toNat)
    (h : Ready e 129 s)
    (g2 : get s 2 = addr (rowBase a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 131 t ∧
      Segment e s t (root0Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 7) 8 ((a.roots (rowIndex a) 0).toNat) ∧
      get t 2 = addr (rowBase a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s129 := s
  have h129 : Ready e 129 s129 := h
  have b129 : s129.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s130,h130,p129,x129,r129,m129⟩ := readAt ha h129 (by decide) 8 2 184 (by decide) rfl
    (inRead ha h129 (tableSpan he (rowIndex a) 0 (indexLt a) (by decide)).fit (tableSpan he (rowIndex a) 0 (indexLt a) (by decide)).rd)
    (by rw [g2];apply plusAddr (y:=184);unfold rowBase table;omega) ((a.roots (rowIndex a) 0).toNat) (by rw [b129];exact load)
  have b130 : s130.mem.read8 = s.mem.read8 := by rw [m129]
  obtain ⟨s131,h131,p130,wr130,r130⟩ := publish ha h130 (by decide)
    (cellSpan he 7 (by decide)).fit (cellSpan he 7 (by decide)).wr 8 7 56 rfl
    (by rw [r129 7 (by decide) (by decide),g7];apply plusAddr (y:=56);unfold cell;omega) (v:=(a.roots (rowIndex a) 0).toNat) (a.roots (rowIndex a) 0).toNat_lt (by rw [ite_eq_right (by decide)];exact x129)
  rw [b130] at wr130
  have b131 := wr130
  exact ⟨_,
    h131,
    (p129.join p130),
    b131,
    (by rw [r130 2, r129 2 (by decide) (by decide), g2]),
    (by rw [r130 4, r129 4 (by decide) (by decide), g4]),
    (by rw [r130 7, r129 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
