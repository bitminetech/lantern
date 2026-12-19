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

def move4Log (e : Env) (a : Args) : List Event := [
    ev e 119 (rd (cell a 10) 8),
    ev e 120 (wr (cell a 5) 8)]


theorem runMove4 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (cell a 10) = (a.words 10).toNat)
    (h : Ready e 119 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 121 t ∧
      Segment e s t (move4Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 5) 8 ((a.words 10).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s119 := s
  have h119 : Ready e 119 s119 := h
  have b119 : s119.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s120,h120,p119,x119,r119,m119⟩ := readAt ha h119 (by decide) 8 7 80 (by decide) rfl
    (inRead ha h119 (cellSpan he 10 (by decide)).fit (cellSpan he 10 (by decide)).rd)
    (by rw [g7];apply plusAddr (y:=80);unfold cell;omega) ((a.words 10).toNat) (by rw [b119];exact load)
  have b120 : s120.mem.read8 = s.mem.read8 := by rw [m119]
  obtain ⟨s121,h121,p120,wr120,r120⟩ := publish ha h120 (by decide)
    (cellSpan he 5 (by decide)).fit (cellSpan he 5 (by decide)).wr 8 7 40 rfl
    (by rw [r119 7 (by decide) (by decide),g7];apply plusAddr (y:=40);unfold cell;omega) (v:=(a.words 10).toNat) (a.words 10).toNat_lt (by rw [ite_eq_right (by decide)];exact x119)
  rw [b120] at wr120
  have b121 := wr120
  exact ⟨_,
    h121,
    (p119.join p120),
    b121,
    (by rw [r120 0, r119 0 (by decide) (by decide), g0]),
    (by rw [r120 2, r119 2 (by decide) (by decide), g2]),
    (by rw [r120 4, r119 4 (by decide) (by decide), g4]),
    (by rw [r120 7, r119 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
