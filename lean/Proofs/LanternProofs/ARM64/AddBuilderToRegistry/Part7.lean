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


def log7 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    ev e 75 (rd (a.recipient+16) 1),
    ev e 76 (wr (target m a+65) 1),
    ev e 77 (rd (a.recipient+17) 1),
    ev e 78 (wr (target m a+66) 1),
    ev e 79 (rd (a.recipient+18) 1),
    ev e 80 (wr (target m a+67) 1),
    ev e 81 (rd (a.recipient+19) 1),
    ev e 82 (wr (target m a+68) 1)]

theorem run7 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 75 s) (bank : Bank m a 24 s.mem.read8)
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 83 t ∧
      Segment e s t (log7 e m a) ∧
      Bank m a 28 t.mem.read8 ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 8 = addr (target m a) := by
  let s75 := s
  have h75 : Ready e 75 s75 := h
  have b75 : Bank m a 24 s75.mem.read8 := bank
  have fit75 : Fits (a.recipient+16) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span75 (q : Reference.Address) (hq : Within (a.recipient+16) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s76,h76,p75,x75,r75,m75⟩ := readOne ha h75 (by decide) 9 3 16 (by decide) rfl
    fit75 (fun q hq => Or.inr (span75 q hq))
    (by rw [g3];exact (BitVec.ofNat_add (a.recipient) 16).symm) (u8At m (a.recipient+16)) ((b75.input he fit75 span75))
  have b76 : Bank m a 24 s76.mem.read8 := by rw [m75]; exact b75
  obtain ⟨s77,h77,p76,wr76,r76⟩ := publishByte ha h76 (by decide)
    (fit he b76.ready (off:=65) (n:=1) (by decide)) (output he b76.ready (by decide)) 9 8 65 rfl
    (by rw [r75 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 65).symm) (v:=u8At m (a.recipient+16)) (byteBound _ _) x75
  have b77 := record b76 he (by decide) wr76
  have fit77 : Fits (a.recipient+17) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span77 (q : Reference.Address) (hq : Within (a.recipient+17) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s78,h78,p77,x77,r77,m77⟩ := readOne ha h77 (by decide) 9 3 17 (by decide) rfl
    fit77 (fun q hq => Or.inr (span77 q hq))
    (by rw [r76 3,r75 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 17).symm) (u8At m (a.recipient+17)) ((b77.input he fit77 span77))
  have b78 : Bank m a 25 s78.mem.read8 := by rw [m77]; exact b77
  obtain ⟨s79,h79,p78,wr78,r78⟩ := publishByte ha h78 (by decide)
    (fit he b78.ready (off:=66) (n:=1) (by decide)) (output he b78.ready (by decide)) 9 8 66 rfl
    (by rw [r77 8 (by decide) (by decide),r76 8,r75 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 66).symm) (v:=u8At m (a.recipient+17)) (byteBound _ _) x77
  have b79 := record b78 he (by decide) wr78
  have fit79 : Fits (a.recipient+18) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span79 (q : Reference.Address) (hq : Within (a.recipient+18) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s80,h80,p79,x79,r79,m79⟩ := readOne ha h79 (by decide) 9 3 18 (by decide) rfl
    fit79 (fun q hq => Or.inr (span79 q hq))
    (by rw [r78 3,r77 3 (by decide) (by decide),r76 3,r75 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 18).symm) (u8At m (a.recipient+18)) ((b79.input he fit79 span79))
  have b80 : Bank m a 26 s80.mem.read8 := by rw [m79]; exact b79
  obtain ⟨s81,h81,p80,wr80,r80⟩ := publishByte ha h80 (by decide)
    (fit he b80.ready (off:=67) (n:=1) (by decide)) (output he b80.ready (by decide)) 9 8 67 rfl
    (by rw [r79 8 (by decide) (by decide),r78 8,r77 8 (by decide) (by decide),r76 8,r75 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 67).symm) (v:=u8At m (a.recipient+18)) (byteBound _ _) x79
  have b81 := record b80 he (by decide) wr80
  have fit81 : Fits (a.recipient+19) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span81 (q : Reference.Address) (hq : Within (a.recipient+19) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s82,h82,p81,x81,r81,m81⟩ := readOne ha h81 (by decide) 9 3 19 (by decide) rfl
    fit81 (fun q hq => Or.inr (span81 q hq))
    (by rw [r80 3,r79 3 (by decide) (by decide),r78 3,r77 3 (by decide) (by decide),r76 3,r75 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 19).symm) (u8At m (a.recipient+19)) ((b81.input he fit81 span81))
  have b82 : Bank m a 27 s82.mem.read8 := by rw [m81]; exact b81
  obtain ⟨s83,h83,p82,wr82,r82⟩ := publishByte ha h82 (by decide)
    (fit he b82.ready (off:=68) (n:=1) (by decide)) (output he b82.ready (by decide)) 9 8 68 rfl
    (by rw [r81 8 (by decide) (by decide),r80 8,r79 8 (by decide) (by decide),r78 8,r77 8 (by decide) (by decide),r76 8,r75 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 68).symm) (v:=u8At m (a.recipient+19)) (byteBound _ _) x81
  have b83 := record b82 he (by decide) wr82
  exact ⟨_,
    h83,
    (((((((p75.join p76).join p77).join p78).join p79).join p80).join p81).join p82),
    b83,
    (by rw [r82 4, r81 4 (by decide) (by decide), r80 4, r79 4 (by decide) (by decide), r78 4, r77 4 (by decide) (by decide), r76 4, r75 4 (by decide) (by decide), g4]),
    (by rw [r82 5, r81 5 (by decide) (by decide), r80 5, r79 5 (by decide) (by decide), r78 5, r77 5 (by decide) (by decide), r76 5, r75 5 (by decide) (by decide), g5]),
    (by rw [r82 8, r81 8 (by decide) (by decide), r80 8, r79 8 (by decide) (by decide), r78 8, r77 8 (by decide) (by decide), r76 8, r75 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
