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


def log5 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    ev e 59 (rd (a.recipient+8) 1),
    ev e 60 (wr (target m a+57) 1),
    ev e 61 (rd (a.recipient+9) 1),
    ev e 62 (wr (target m a+58) 1),
    ev e 63 (rd (a.recipient+10) 1),
    ev e 64 (wr (target m a+59) 1),
    ev e 65 (rd (a.recipient+11) 1),
    ev e 66 (wr (target m a+60) 1)]

theorem run5 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 59 s) (bank : Bank m a 16 s.mem.read8)
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 67 t ∧
      Segment e s t (log5 e m a) ∧
      Bank m a 20 t.mem.read8 ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 8 = addr (target m a) := by
  let s59 := s
  have h59 : Ready e 59 s59 := h
  have b59 : Bank m a 16 s59.mem.read8 := bank
  have fit59 : Fits (a.recipient+8) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span59 (q : Reference.Address) (hq : Within (a.recipient+8) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s60,h60,p59,x59,r59,m59⟩ := readOne ha h59 (by decide) 9 3 8 (by decide) rfl
    fit59 (fun q hq => Or.inr (span59 q hq))
    (by rw [g3];exact (BitVec.ofNat_add (a.recipient) 8).symm) (u8At m (a.recipient+8)) ((b59.input he fit59 span59))
  have b60 : Bank m a 16 s60.mem.read8 := by rw [m59]; exact b59
  obtain ⟨s61,h61,p60,wr60,r60⟩ := publishByte ha h60 (by decide)
    (fit he b60.ready (off:=57) (n:=1) (by decide)) (output he b60.ready (by decide)) 9 8 57 rfl
    (by rw [r59 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 57).symm) (v:=u8At m (a.recipient+8)) (byteBound _ _) x59
  have b61 := record b60 he (by decide) wr60
  have fit61 : Fits (a.recipient+9) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span61 (q : Reference.Address) (hq : Within (a.recipient+9) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s62,h62,p61,x61,r61,m61⟩ := readOne ha h61 (by decide) 9 3 9 (by decide) rfl
    fit61 (fun q hq => Or.inr (span61 q hq))
    (by rw [r60 3,r59 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 9).symm) (u8At m (a.recipient+9)) ((b61.input he fit61 span61))
  have b62 : Bank m a 17 s62.mem.read8 := by rw [m61]; exact b61
  obtain ⟨s63,h63,p62,wr62,r62⟩ := publishByte ha h62 (by decide)
    (fit he b62.ready (off:=58) (n:=1) (by decide)) (output he b62.ready (by decide)) 9 8 58 rfl
    (by rw [r61 8 (by decide) (by decide),r60 8,r59 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 58).symm) (v:=u8At m (a.recipient+9)) (byteBound _ _) x61
  have b63 := record b62 he (by decide) wr62
  have fit63 : Fits (a.recipient+10) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span63 (q : Reference.Address) (hq : Within (a.recipient+10) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s64,h64,p63,x63,r63,m63⟩ := readOne ha h63 (by decide) 9 3 10 (by decide) rfl
    fit63 (fun q hq => Or.inr (span63 q hq))
    (by rw [r62 3,r61 3 (by decide) (by decide),r60 3,r59 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 10).symm) (u8At m (a.recipient+10)) ((b63.input he fit63 span63))
  have b64 : Bank m a 18 s64.mem.read8 := by rw [m63]; exact b63
  obtain ⟨s65,h65,p64,wr64,r64⟩ := publishByte ha h64 (by decide)
    (fit he b64.ready (off:=59) (n:=1) (by decide)) (output he b64.ready (by decide)) 9 8 59 rfl
    (by rw [r63 8 (by decide) (by decide),r62 8,r61 8 (by decide) (by decide),r60 8,r59 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 59).symm) (v:=u8At m (a.recipient+10)) (byteBound _ _) x63
  have b65 := record b64 he (by decide) wr64
  have fit65 : Fits (a.recipient+11) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span65 (q : Reference.Address) (hq : Within (a.recipient+11) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s66,h66,p65,x65,r65,m65⟩ := readOne ha h65 (by decide) 9 3 11 (by decide) rfl
    fit65 (fun q hq => Or.inr (span65 q hq))
    (by rw [r64 3,r63 3 (by decide) (by decide),r62 3,r61 3 (by decide) (by decide),r60 3,r59 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 11).symm) (u8At m (a.recipient+11)) ((b65.input he fit65 span65))
  have b66 : Bank m a 19 s66.mem.read8 := by rw [m65]; exact b65
  obtain ⟨s67,h67,p66,wr66,r66⟩ := publishByte ha h66 (by decide)
    (fit he b66.ready (off:=60) (n:=1) (by decide)) (output he b66.ready (by decide)) 9 8 60 rfl
    (by rw [r65 8 (by decide) (by decide),r64 8,r63 8 (by decide) (by decide),r62 8,r61 8 (by decide) (by decide),r60 8,r59 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 60).symm) (v:=u8At m (a.recipient+11)) (byteBound _ _) x65
  have b67 := record b66 he (by decide) wr66
  exact ⟨_,
    h67,
    (((((((p59.join p60).join p61).join p62).join p63).join p64).join p65).join p66),
    b67,
    (by rw [r66 3, r65 3 (by decide) (by decide), r64 3, r63 3 (by decide) (by decide), r62 3, r61 3 (by decide) (by decide), r60 3, r59 3 (by decide) (by decide), g3]),
    (by rw [r66 4, r65 4 (by decide) (by decide), r64 4, r63 4 (by decide) (by decide), r62 4, r61 4 (by decide) (by decide), r60 4, r59 4 (by decide) (by decide), g4]),
    (by rw [r66 5, r65 5 (by decide) (by decide), r64 5, r63 5 (by decide) (by decide), r62 5, r61 5 (by decide) (by decide), r60 5, r59 5 (by decide) (by decide), g5]),
    (by rw [r66 8, r65 8 (by decide) (by decide), r64 8, r63 8 (by decide) (by decide), r62 8, r61 8 (by decide) (by decide), r60 8, r59 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
