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


def log6 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    ev e 67 (rd (a.recipient+12) 1),
    ev e 68 (wr (target m a+61) 1),
    ev e 69 (rd (a.recipient+13) 1),
    ev e 70 (wr (target m a+62) 1),
    ev e 71 (rd (a.recipient+14) 1),
    ev e 72 (wr (target m a+63) 1),
    ev e 73 (rd (a.recipient+15) 1),
    ev e 74 (wr (target m a+64) 1)]

theorem run6 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 67 s) (bank : Bank m a 20 s.mem.read8)
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 75 t ∧
      Segment e s t (log6 e m a) ∧
      Bank m a 24 t.mem.read8 ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 8 = addr (target m a) := by
  let s67 := s
  have h67 : Ready e 67 s67 := h
  have b67 : Bank m a 20 s67.mem.read8 := bank
  have fit67 : Fits (a.recipient+12) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span67 (q : Reference.Address) (hq : Within (a.recipient+12) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s68,h68,p67,x67,r67,m67⟩ := readOne ha h67 (by decide) 9 3 12 (by decide) rfl
    fit67 (fun q hq => Or.inr (span67 q hq))
    (by rw [g3];exact (BitVec.ofNat_add (a.recipient) 12).symm) (u8At m (a.recipient+12)) ((b67.input he fit67 span67))
  have b68 : Bank m a 20 s68.mem.read8 := by rw [m67]; exact b67
  obtain ⟨s69,h69,p68,wr68,r68⟩ := publishByte ha h68 (by decide)
    (fit he b68.ready (off:=61) (n:=1) (by decide)) (output he b68.ready (by decide)) 9 8 61 rfl
    (by rw [r67 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 61).symm) (v:=u8At m (a.recipient+12)) (byteBound _ _) x67
  have b69 := record b68 he (by decide) wr68
  have fit69 : Fits (a.recipient+13) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span69 (q : Reference.Address) (hq : Within (a.recipient+13) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s70,h70,p69,x69,r69,m69⟩ := readOne ha h69 (by decide) 9 3 13 (by decide) rfl
    fit69 (fun q hq => Or.inr (span69 q hq))
    (by rw [r68 3,r67 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 13).symm) (u8At m (a.recipient+13)) ((b69.input he fit69 span69))
  have b70 : Bank m a 21 s70.mem.read8 := by rw [m69]; exact b69
  obtain ⟨s71,h71,p70,wr70,r70⟩ := publishByte ha h70 (by decide)
    (fit he b70.ready (off:=62) (n:=1) (by decide)) (output he b70.ready (by decide)) 9 8 62 rfl
    (by rw [r69 8 (by decide) (by decide),r68 8,r67 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 62).symm) (v:=u8At m (a.recipient+13)) (byteBound _ _) x69
  have b71 := record b70 he (by decide) wr70
  have fit71 : Fits (a.recipient+14) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span71 (q : Reference.Address) (hq : Within (a.recipient+14) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s72,h72,p71,x71,r71,m71⟩ := readOne ha h71 (by decide) 9 3 14 (by decide) rfl
    fit71 (fun q hq => Or.inr (span71 q hq))
    (by rw [r70 3,r69 3 (by decide) (by decide),r68 3,r67 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 14).symm) (u8At m (a.recipient+14)) ((b71.input he fit71 span71))
  have b72 : Bank m a 22 s72.mem.read8 := by rw [m71]; exact b71
  obtain ⟨s73,h73,p72,wr72,r72⟩ := publishByte ha h72 (by decide)
    (fit he b72.ready (off:=63) (n:=1) (by decide)) (output he b72.ready (by decide)) 9 8 63 rfl
    (by rw [r71 8 (by decide) (by decide),r70 8,r69 8 (by decide) (by decide),r68 8,r67 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 63).symm) (v:=u8At m (a.recipient+14)) (byteBound _ _) x71
  have b73 := record b72 he (by decide) wr72
  have fit73 : Fits (a.recipient+15) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span73 (q : Reference.Address) (hq : Within (a.recipient+15) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s74,h74,p73,x73,r73,m73⟩ := readOne ha h73 (by decide) 9 3 15 (by decide) rfl
    fit73 (fun q hq => Or.inr (span73 q hq))
    (by rw [r72 3,r71 3 (by decide) (by decide),r70 3,r69 3 (by decide) (by decide),r68 3,r67 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 15).symm) (u8At m (a.recipient+15)) ((b73.input he fit73 span73))
  have b74 : Bank m a 23 s74.mem.read8 := by rw [m73]; exact b73
  obtain ⟨s75,h75,p74,wr74,r74⟩ := publishByte ha h74 (by decide)
    (fit he b74.ready (off:=64) (n:=1) (by decide)) (output he b74.ready (by decide)) 9 8 64 rfl
    (by rw [r73 8 (by decide) (by decide),r72 8,r71 8 (by decide) (by decide),r70 8,r69 8 (by decide) (by decide),r68 8,r67 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 64).symm) (v:=u8At m (a.recipient+15)) (byteBound _ _) x73
  have b75 := record b74 he (by decide) wr74
  exact ⟨_,
    h75,
    (((((((p67.join p68).join p69).join p70).join p71).join p72).join p73).join p74),
    b75,
    (by rw [r74 3, r73 3 (by decide) (by decide), r72 3, r71 3 (by decide) (by decide), r70 3, r69 3 (by decide) (by decide), r68 3, r67 3 (by decide) (by decide), g3]),
    (by rw [r74 4, r73 4 (by decide) (by decide), r72 4, r71 4 (by decide) (by decide), r70 4, r69 4 (by decide) (by decide), r68 4, r67 4 (by decide) (by decide), g4]),
    (by rw [r74 5, r73 5 (by decide) (by decide), r72 5, r71 5 (by decide) (by decide), r70 5, r69 5 (by decide) (by decide), r68 5, r67 5 (by decide) (by decide), g5]),
    (by rw [r74 8, r73 8 (by decide) (by decide), r72 8, r71 8 (by decide) (by decide), r70 8, r69 8 (by decide) (by decide), r68 8, r67 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
