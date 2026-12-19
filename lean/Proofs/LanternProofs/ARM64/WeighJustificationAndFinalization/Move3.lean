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

def move3Log (e : Env) (a : Args) : List Event := [
    ev e 117 (rd (cell a 9) 8),
    ev e 118 (wr (cell a 4) 8)]


theorem runMove3 (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem.read8 (cell a 9) = (a.words 9).toNat)
    (h : Ready e 117 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (pick a))
    (g4 : get s 4 = addr (a.out))
    (g7 : get s 7 = addr (header a)) :
    ∃ t, Ready e 119 t ∧
      Segment e s t (move3Log e a) ∧
      Wrote s.mem.read8 t.mem.read8 (cell a 4) 8 ((a.words 9).toNat) ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (pick a) ∧
      get t 4 = addr (a.out) ∧
      get t 7 = addr (header a) := by
  let s117 := s
  have h117 : Ready e 117 s117 := h
  have b117 : s117.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s118,h118,p117,x117,r117,m117⟩ := readAt ha h117 (by decide) 8 7 72 (by decide) rfl
    (inRead ha h117 (cellSpan he 9 (by decide)).fit (cellSpan he 9 (by decide)).rd)
    (by rw [g7];apply plusAddr (y:=72);unfold cell;omega) ((a.words 9).toNat) (by rw [b117];exact load)
  have b118 : s118.mem.read8 = s.mem.read8 := by rw [m117]
  obtain ⟨s119,h119,p118,wr118,r118⟩ := publish ha h118 (by decide)
    (cellSpan he 4 (by decide)).fit (cellSpan he 4 (by decide)).wr 8 7 32 rfl
    (by rw [r117 7 (by decide) (by decide),g7];apply plusAddr (y:=32);unfold cell;omega) (v:=(a.words 9).toNat) (a.words 9).toNat_lt (by rw [ite_eq_right (by decide)];exact x117)
  rw [b118] at wr118
  have b119 := wr118
  exact ⟨_,
    h119,
    (p117.join p118),
    b119,
    (by rw [r118 0, r117 0 (by decide) (by decide), g0]),
    (by rw [r118 2, r117 2 (by decide) (by decide), g2]),
    (by rw [r118 4, r117 4 (by decide) (by decide), g4]),
    (by rw [r118 7, r117 7 (by decide) (by decide), g7])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
