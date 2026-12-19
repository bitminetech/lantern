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


def log0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    ev e 28 (rd (a.key+0) 8),
    ev e 29 (wr (target m a+0) 8),
    ev e 30 (rd (a.key+8) 8),
    ev e 31 (wr (target m a+8) 8),
    ev e 32 (rd (a.key+16) 8),
    ev e 33 (wr (target m a+16) 8)]

theorem run0 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 28 s) (bank : Bank m a 0 s.mem.read8)
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.version))
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 34 t ∧
      Segment e s t (log0 e m a) ∧
      Bank m a 3 t.mem.read8 ∧
      get t 1 = addr (a.key) ∧
      get t 2 = addr (a.version) ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 8 = addr (target m a) := by
  let s28 := s
  have h28 : Ready e 28 s28 := h
  have b28 : Bank m a 0 s28.mem.read8 := bank
  have fit28 : Fits (a.key+0) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span28 (q : Reference.Address) (hq : Within (a.key+0) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨s29,h29,p28,x28,r28,m28⟩ := readAt ha h28 (by decide) 9 1 0 (by decide) rfl
    (inRead ha h28 fit28 (fun q hq => Or.inr (span28 q hq)))
    (by rw [g1];exact BitVec.add_zero _) (u64At m (a.key+0)) ((b28.input he fit28 span28))
  have b29 : Bank m a 0 s29.mem.read8 := by rw [m28]; exact b28
  obtain ⟨s30,h30,p29,wr29,r29⟩ := publish ha h29 (by decide)
    (fit he b29.ready (off:=0) (n:=8) (by decide)) (output he b29.ready (by decide)) 9 8 0 rfl
    (by rw [r28 8 (by decide) (by decide),g8];exact BitVec.add_zero _) (v:=u64At m (a.key+0)) (ComputeForkVersion.u64At_lt _ _) x28
  have b30 := record b29 he (by decide) wr29
  have fit30 : Fits (a.key+8) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span30 (q : Reference.Address) (hq : Within (a.key+8) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := readAt ha h30 (by decide) 9 1 8 (by decide) rfl
    (inRead ha h30 fit30 (fun q hq => Or.inr (span30 q hq)))
    (by rw [r29 1,r28 1 (by decide) (by decide),g1];exact (BitVec.ofNat_add (a.key) 8).symm) (u64At m (a.key+8)) ((b30.input he fit30 span30))
  have b31 : Bank m a 1 s31.mem.read8 := by rw [m30]; exact b30
  obtain ⟨s32,h32,p31,wr31,r31⟩ := publish ha h31 (by decide)
    (fit he b31.ready (off:=8) (n:=8) (by decide)) (output he b31.ready (by decide)) 9 8 8 rfl
    (by rw [r30 8 (by decide) (by decide),r29 8,r28 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 8).symm) (v:=u64At m (a.key+8)) (ComputeForkVersion.u64At_lt _ _) x30
  have b32 := record b31 he (by decide) wr31
  have fit32 : Fits (a.key+16) 8 := by
    have := he.keyFit
    unfold Fits at *
    omega
  have span32 (q : Reference.Address) (hq : Within (a.key+16) 8 q) : Input a q := by
    left; unfold Within at *;omega
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := readAt ha h32 (by decide) 9 1 16 (by decide) rfl
    (inRead ha h32 fit32 (fun q hq => Or.inr (span32 q hq)))
    (by rw [r31 1,r30 1 (by decide) (by decide),r29 1,r28 1 (by decide) (by decide),g1];exact (BitVec.ofNat_add (a.key) 16).symm) (u64At m (a.key+16)) ((b32.input he fit32 span32))
  have b33 : Bank m a 2 s33.mem.read8 := by rw [m32]; exact b32
  obtain ⟨s34,h34,p33,wr33,r33⟩ := publish ha h33 (by decide)
    (fit he b33.ready (off:=16) (n:=8) (by decide)) (output he b33.ready (by decide)) 9 8 16 rfl
    (by rw [r32 8 (by decide) (by decide),r31 8,r30 8 (by decide) (by decide),r29 8,r28 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 16).symm) (v:=u64At m (a.key+16)) (ComputeForkVersion.u64At_lt _ _) x32
  have b34 := record b33 he (by decide) wr33
  exact ⟨_,
    h34,
    (((((p28.join p29).join p30).join p31).join p32).join p33),
    b34,
    (by rw [r33 1, r32 1 (by decide) (by decide), r31 1, r30 1 (by decide) (by decide), r29 1, r28 1 (by decide) (by decide), g1]),
    (by rw [r33 2, r32 2 (by decide) (by decide), r31 2, r30 2 (by decide) (by decide), r29 2, r28 2 (by decide) (by decide), g2]),
    (by rw [r33 3, r32 3 (by decide) (by decide), r31 3, r30 3 (by decide) (by decide), r29 3, r28 3 (by decide) (by decide), g3]),
    (by rw [r33 4, r32 4 (by decide) (by decide), r31 4, r30 4 (by decide) (by decide), r29 4, r28 4 (by decide) (by decide), g4]),
    (by rw [r33 5, r32 5 (by decide) (by decide), r31 5, r30 5 (by decide) (by decide), r29 5, r28 5 (by decide) (by decide), g5]),
    (by rw [r33 8, r32 8 (by decide) (by decide), r31 8, r30 8 (by decide) (by decide), r29 8, r28 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
