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

def commit2Log (e : Env) (a : Args) : List Event := [
    ev e 104 (rd (cell a (finalIndex a+2)) 8),
    ev e 105 (wr (cell a 13) 8)]


theorem runCommit2 (ha : admitted e m a) (he : Entry m a)
    (ok : source a ≠ 0)
    (load : u64At s.mem.read8 (cell a (finalIndex a+2)) = (a.words (finalIndex a+2)).toNat)
    (h : Ready e 104 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (source a))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g6 : get s 6 = addr (bits a))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 106 t ∧
      Segment e s t (commit2Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 13) 8 ((a.words (finalIndex a+2)).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (source a) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 6 = addr (bits a) ∧
      get t 7 = addr (header a) := by
  let s104 := s
  have h104 : Ready e 104 s104 := h
  have b104 : s104.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s105,h105,p104,x104,r104,m104⟩ := readAt ha h104 (by decide) 8 1 16 (by decide) rfl
    (inRead ha h104 (cellSpan he (finalIndex a+2) (by have := srcOK ok;omega)).fit (cellSpan he (finalIndex a+2) (by have := srcOK ok;omega)).rd)
    (by rw [g1];rw [srcEq ok];apply plusAddr (y:=16);unfold cell;omega) ((a.words (finalIndex a+2)).toNat) (by rw [b104];exact load)
  have b105 : s105.mem.read8 = s.mem.read8 := by rw [m104]
  obtain ⟨s106,h106,p105,wr105,r105⟩ := publish ha h105 (by decide)
    (cellSpan he 13 (by decide)).fit (cellSpan he 13 (by decide)).wr 8 7 104 rfl
    (by rw [r104 7 (by decide) (by decide),g7];apply plusAddr (y:=104);unfold cell;omega) (v:=(a.words (finalIndex a+2)).toNat) (a.words (finalIndex a+2)).toNat_lt (by rw [ite_eq_right (by decide)];exact x104)
  rw [b105] at wr105
  have b106 := wr105
  exact ⟨_,
    h106,
    (p104.join p105),
    b106,
    (by rw [r105 0, r104 0 (by decide) (by decide), g0]),
    (by rw [r105 1, r104 1 (by decide) (by decide), g1]),
    (by rw [r105 2, r104 2 (by decide) (by decide), g2]),
    (by rw [r105 4, r104 4 (by decide) (by decide), g4]),
    (by rw [r105 6, r104 6 (by decide) (by decide), g6]),
    (by rw [r105 7, r104 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
