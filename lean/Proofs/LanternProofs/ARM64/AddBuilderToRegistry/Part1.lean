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


def log1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    ev e 34 (rd (a.key+24) 8),
    ev e 35 (wr (target m a+24) 8),
    ev e 36 (rd (a.key+32) 8),
    ev e 37 (wr (target m a+32) 8),
    ev e 38 (rd (a.key+40) 8),
    ev e 39 (wr (target m a+40) 8)]

theorem run1 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 34 s) (bank : Bank m a 3 s.mem.read8)
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 40 t ∧
      Segment e s t (log1 e m a) ∧
      Bank m a 6 t.mem.read8 ∧
      get t 2 = addr (a.version) ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 8 = addr (target m a) := by
  let s34 := s
  have h34 : Ready e 34 s34 := h
  have b34 : Bank m a 3 s34.mem.read8 := bank
  have fit34 : Fits (a.key+24) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span34 (q : Reference.Address) (hq : Within (a.key+24) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨s35,h35,p34,x34,r34,m34⟩ := readAt ha h34 (by decide) 9 1 24 (by decide) rfl
    (inRead ha h34 fit34 (fun q hq => Or.inr (span34 q hq)))
    (by rw [g1];exact (BitVec.ofNat_add (a.key) 24).symm) (u64At m (a.key+24)) ((b34.input he fit34 span34))
  have b35 : Bank m a 3 s35.mem.read8 := by rw [m34]; exact b34
  obtain ⟨s36,h36,p35,wr35,r35⟩ := publish ha h35 (by decide)
    (fit he b35.ready (off:=24) (n:=8) (by decide)) (output he b35.ready (by decide)) 9 8 24 rfl
    (by rw [r34 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 24).symm) (v:=u64At m (a.key+24)) (ComputeForkVersion.u64At_lt _ _) x34
  have b36 := record b35 he (by decide) wr35
  have fit36 : Fits (a.key+32) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span36 (q : Reference.Address) (hq : Within (a.key+32) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨s37,h37,p36,x36,r36,m36⟩ := readAt ha h36 (by decide) 9 1 32 (by decide) rfl
    (inRead ha h36 fit36 (fun q hq => Or.inr (span36 q hq)))
    (by rw [r35 1,r34 1 (by decide) (by decide),g1];exact (BitVec.ofNat_add (a.key) 32).symm) (u64At m (a.key+32)) ((b36.input he fit36 span36))
  have b37 : Bank m a 4 s37.mem.read8 := by rw [m36]; exact b36
  obtain ⟨s38,h38,p37,wr37,r37⟩ := publish ha h37 (by decide)
    (fit he b37.ready (off:=32) (n:=8) (by decide)) (output he b37.ready (by decide)) 9 8 32 rfl
    (by rw [r36 8 (by decide) (by decide),r35 8,r34 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 32).symm) (v:=u64At m (a.key+32)) (ComputeForkVersion.u64At_lt _ _) x36
  have b38 := record b37 he (by decide) wr37
  have fit38 : Fits (a.key+40) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span38 (q : Reference.Address) (hq : Within (a.key+40) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨s39,h39,p38,x38,r38,m38⟩ := readAt ha h38 (by decide) 9 1 40 (by decide) rfl
    (inRead ha h38 fit38 (fun q hq => Or.inr (span38 q hq)))
    (by rw [r37 1,r36 1 (by decide) (by decide),r35 1,r34 1 (by decide) (by decide),g1];exact (BitVec.ofNat_add (a.key) 40).symm) (u64At m (a.key+40)) ((b38.input he fit38 span38))
  have b39 : Bank m a 5 s39.mem.read8 := by rw [m38]; exact b38
  obtain ⟨s40,h40,p39,wr39,r39⟩ := publish ha h39 (by decide)
    (fit he b39.ready (off:=40) (n:=8) (by decide)) (output he b39.ready (by decide)) 9 8 40 rfl
    (by rw [r38 8 (by decide) (by decide),r37 8,r36 8 (by decide) (by decide),r35 8,r34 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 40).symm) (v:=u64At m (a.key+40)) (ComputeForkVersion.u64At_lt _ _) x38
  have b40 := record b39 he (by decide) wr39
  exact ⟨_,
    h40,
    (((((p34.join p35).join p36).join p37).join p38).join p39),
    b40,
    (by rw [r39 2, r38 2 (by decide) (by decide), r37 2, r36 2 (by decide) (by decide), r35 2, r34 2 (by decide) (by decide), g2]),
    (by rw [r39 3, r38 3 (by decide) (by decide), r37 3, r36 3 (by decide) (by decide), r35 3, r34 3 (by decide) (by decide), g3]),
    (by rw [r39 4, r38 4 (by decide) (by decide), r37 4, r36 4 (by decide) (by decide), r35 4, r34 4 (by decide) (by decide), g4]),
    (by rw [r39 5, r38 5 (by decide) (by decide), r37 5, r36 5 (by decide) (by decide), r35 5, r34 5 (by decide) (by decide), g5]),
    (by rw [r39 8, r38 8 (by decide) (by decide), r37 8, r36 8 (by decide) (by decide), r35 8, r34 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
