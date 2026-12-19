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


def log2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    ev e 40 (rd (a.version+0) 1),
    ev e 41 (wr (target m a+48) 8),
    ev e 42 (wr (target m a+64) 8)]

theorem run2 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 40 s) (bank : Bank m a 6 s.mem.read8)
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 43 t ∧
      Segment e s t (log2 e m a) ∧
      Bank m a 8 t.mem.read8 ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 8 = addr (target m a) := by
  let s40 := s
  have h40 : Ready e 40 s40 := h
  have b40 : Bank m a 6 s40.mem.read8 := bank
  have fit40 : Fits (a.version+0) 1 := by
    have := he.versionFit
    unfold Fits at *
    omega
  have span40 (q : Reference.Address) (hq : Within (a.version+0) 1 q) : Input a q := by
    right; left; unfold Within at *;omega
  obtain ⟨s41,h41,p40,x40,r40,m40⟩ := readOne ha h40 (by decide) 9 2 0 (by decide) rfl
    fit40 (fun q hq => Or.inr (span40 q hq))
    (by rw [g2];exact BitVec.add_zero _) (u8At m (a.version+0)) ((b40.input he fit40 span40))
  have b41 : Bank m a 6 s41.mem.read8 := by rw [m40]; exact b40
  obtain ⟨s42,h42,p41,wr41,r41⟩ := publish ha h41 (by decide)
    (fit he b41.ready (off:=48) (n:=8) (by decide)) (output he b41.ready (by decide)) 9 8 48 rfl
    (by rw [r40 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 48).symm) (v:=u8At m (a.version+0)) (Nat.lt_trans (byteBound _ _) (by decide)) x40
  have b42 := record b41 he (by decide) wr41
  obtain ⟨s43,h43,p42,wr42,r42⟩ := publish ha h42 (by decide)
    (fit he b42.ready (off:=64) (n:=8) (by decide)) (output he b42.ready (by decide)) 31 8 64 rfl
    (by rw [r41 8,r40 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 64).symm) (v:=0) (by decide) rfl
  have b43 := record b42 he (by decide) wr42
  exact ⟨_,
    h43,
    ((p40.join p41).join p42),
    b43,
    (by rw [r42 3, r41 3, r40 3 (by decide) (by decide), g3]),
    (by rw [r42 4, r41 4, r40 4 (by decide) (by decide), g4]),
    (by rw [r42 5, r41 5, r40 5 (by decide) (by decide), g5]),
    (by rw [r42 8, r41 8, r40 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
