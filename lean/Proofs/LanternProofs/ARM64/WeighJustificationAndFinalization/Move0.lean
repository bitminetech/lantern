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

def move0Log (e : Env) (a : Args) : List Event := [
    ev e 111 (rd (cell a 6) 8),
    ev e 112 (wr (cell a 1) 8)]


theorem runMove0 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (cell a 6) = (a.words 6).toNat)
    (h : Ready e 111 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 113 t ∧
      Segment e s t (move0Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 1) 8 ((a.words 6).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s111 := s
  have h111 : Ready e 111 s111 := h
  have b111 : s111.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s112,h112,p111,x111,r111,m111⟩ := readAt ha h111 (by decide) 8 7 48 (by decide) rfl
    (inRead ha h111 (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).rd)
    (by rw [g7];apply plusAddr (y:=48);unfold cell;omega) ((a.words 6).toNat) (by rw [b111];exact load)
  have b112 : s112.mem.read8 = s.mem.read8 := by rw [m111]
  obtain ⟨s113,h113,p112,wr112,r112⟩ := publish ha h112 (by decide)
    (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).wr 8 7 8 rfl
    (by rw [r111 7 (by decide) (by decide),g7];apply plusAddr (y:=8);unfold cell;omega) (v:=(a.words 6).toNat) (a.words 6).toNat_lt (by rw [ite_eq_right (by decide)];exact x111)
  rw [b112] at wr112
  have b113 := wr112
  exact ⟨_,
    h113,
    (p111.join p112),
    b113,
    (by rw [r112 0, r111 0 (by decide) (by decide), g0]),
    (by rw [r112 2, r111 2 (by decide) (by decide), g2]),
    (by rw [r112 4, r111 4 (by decide) (by decide), g4]),
    (by rw [r112 7, r111 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
