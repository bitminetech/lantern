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

def commit3Log (e : Env) (a : Args) : List Event := [
    ev e 106 (rd (cell a (finalIndex a+3)) 8),
    ev e 107 (wr (cell a 14) 8)]


theorem runCommit3 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem.read8 (cell a (finalIndex a+3)) = (a.words (finalIndex a+3)).toNat)
    (h : Ready e 106 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 108 t ∧
      Segment e s t (commit3Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 14) 8 ((a.words (finalIndex a+3)).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (source a) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s106 := s
  have h106 : Ready e 106 s106 := h
  have b106 : s106.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s107,h107,p106,x106,r106,m106⟩ := readAt ha h106 (by decide) 8 1 24 (by decide) rfl
    (inRead ha h106 (cellSpan he (finalIndex a+3) (by have := srcOK ok;omega)).fit (cellSpan he (finalIndex a+3) (by have := srcOK ok;omega)).rd)
    (by rw [g1];rw [srcEq ok];apply plusAddr (y:=24);unfold cell;omega) ((a.words (finalIndex a+3)).toNat) (by rw [b106];exact load)
  have b107 : s107.mem.read8 = s.mem.read8 := by rw [m106]
  obtain ⟨s108,h108,p107,wr107,r107⟩ := publish ha h107 (by decide)
    (cellSpan he 14 (by decide)).fit (cellSpan he 14 (by decide)).wr 8 7 112 rfl
    (by rw [r106 7 (by decide) (by decide),g7];apply plusAddr (y:=112);unfold cell;omega) (v:=(a.words (finalIndex a+3)).toNat) (a.words (finalIndex a+3)).toNat_lt (by rw [ite_eq_right (by decide)];exact x106)
  rw [b107] at wr107
  have b108 := wr107
  exact ⟨_,
    h108,
    (p106.join p107),
    b108,
    (by rw [r107 0, r106 0 (by decide) (by decide), g0]),
    (by rw [r107 1, r106 1 (by decide) (by decide), g1]),
    (by rw [r107 2, r106 2 (by decide) (by decide), g2]),
    (by rw [r107 4, r106 4 (by decide) (by decide), g4]),
    (by rw [r107 6, r106 6 (by decide) (by decide), g6]),
    (by rw [r107 7, r106 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
