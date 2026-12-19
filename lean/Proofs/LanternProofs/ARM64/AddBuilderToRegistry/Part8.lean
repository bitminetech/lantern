import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Basic

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry hiding field
open Lantern.Proofs.AddBuilderToRegistry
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


def log8 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    ev e 83 (rd (a.amount+0) 8),
    ev e 84 (wr (target m a+72) 8)]

theorem run8 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 83 s) (bank : Bank m a 28 s.mem.read8)
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 85 t ∧
      Segment e s t (log8 e m a) ∧
      Bank m a 29 t.mem.read8 ∧
      get t 5 = addr (a.slot) ∧
      get t 8 = addr (target m a) := by
  let s83 := s
  have h83 : Ready e 83 s83 := h
  have b83 : Bank m a 28 s83.mem.read8 := bank
  have fit83 : Fits (a.amount+0) 8 := by
    have := he.amountFit
    unfold Fits at *
    omega
  have span83 (q : Reference.Address) (hq : Within (a.amount+0) 8 q) : Input a q := by
    right; right; right; left; unfold Within at *;omega
  obtain ⟨s84,h84,p83,x83,r83,m83⟩ := readAt ha h83 (by decide) 9 4 0 (by decide) rfl
    (inRead ha h83 fit83 (fun q hq => Or.inr (span83 q hq)))
    (by rw [g4];exact BitVec.add_zero _) (u64At m (a.amount+0)) ((b83.input he fit83 span83))
  have b84 : Bank m a 28 s84.mem.read8 := by rw [m83]; exact b83
  obtain ⟨s85,h85,p84,wr84,r84⟩ := publish ha h84 (by decide)
    (fit he b84.ready (off:=72) (n:=8) (by decide)) (output he b84.ready (by decide)) 9 8 72 rfl
    (by rw [r83 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 72).symm) (v:=u64At m (a.amount+0)) (ComputeForkVersion.u64At_lt _ _) x83
  have b85 := record b84 he (by decide) wr84
  exact ⟨_,
    h85,
    (p83.join p84),
    b85,
    (by rw [r84 5, r83 5 (by decide) (by decide), g5]),
    (by rw [r84 8, r83 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
