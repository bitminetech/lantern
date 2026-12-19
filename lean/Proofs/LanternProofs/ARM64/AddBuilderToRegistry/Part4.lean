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


def log4 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    ev e 51 (rd (a.recipient+4) 1),
    ev e 52 (wr (target m a+53) 1),
    ev e 53 (rd (a.recipient+5) 1),
    ev e 54 (wr (target m a+54) 1),
    ev e 55 (rd (a.recipient+6) 1),
    ev e 56 (wr (target m a+55) 1),
    ev e 57 (rd (a.recipient+7) 1),
    ev e 58 (wr (target m a+56) 1)]

theorem run4 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 51 s) (bank : Bank m a 12 s.mem.read8)
    (g3 : get s 3 = addr (a.recipient))
    (g4 : get s 4 = addr (a.amount))
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 59 t ∧
      Segment e s t (log4 e m a) ∧
      Bank m a 16 t.mem.read8 ∧
      get t 3 = addr (a.recipient) ∧
      get t 4 = addr (a.amount) ∧
      get t 5 = addr (a.slot) ∧
      get t 8 = addr (target m a) := by
  let s51 := s
  have h51 : Ready e 51 s51 := h
  have b51 : Bank m a 12 s51.mem.read8 := bank
  have fit51 : Fits (a.recipient+4) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span51 (q : Reference.Address) (hq : Within (a.recipient+4) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := readOne ha h51 (by decide) 9 3 4 (by decide) rfl
    fit51 (fun q hq => Or.inr (span51 q hq))
    (by rw [g3];exact (BitVec.ofNat_add (a.recipient) 4).symm) (u8At m (a.recipient+4)) ((b51.input he fit51 span51))
  have b52 : Bank m a 12 s52.mem.read8 := by rw [m51]; exact b51
  obtain ⟨s53,h53,p52,wr52,r52⟩ := publishByte ha h52 (by decide)
    (fit he b52.ready (off:=53) (n:=1) (by decide)) (output he b52.ready (by decide)) 9 8 53 rfl
    (by rw [r51 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 53).symm) (v:=u8At m (a.recipient+4)) (byteBound _ _) x51
  have b53 := record b52 he (by decide) wr52
  have fit53 : Fits (a.recipient+5) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span53 (q : Reference.Address) (hq : Within (a.recipient+5) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s54,h54,p53,x53,r53,m53⟩ := readOne ha h53 (by decide) 9 3 5 (by decide) rfl
    fit53 (fun q hq => Or.inr (span53 q hq))
    (by rw [r52 3,r51 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 5).symm) (u8At m (a.recipient+5)) ((b53.input he fit53 span53))
  have b54 : Bank m a 13 s54.mem.read8 := by rw [m53]; exact b53
  obtain ⟨s55,h55,p54,wr54,r54⟩ := publishByte ha h54 (by decide)
    (fit he b54.ready (off:=54) (n:=1) (by decide)) (output he b54.ready (by decide)) 9 8 54 rfl
    (by rw [r53 8 (by decide) (by decide),r52 8,r51 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 54).symm) (v:=u8At m (a.recipient+5)) (byteBound _ _) x53
  have b55 := record b54 he (by decide) wr54
  have fit55 : Fits (a.recipient+6) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span55 (q : Reference.Address) (hq : Within (a.recipient+6) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s56,h56,p55,x55,r55,m55⟩ := readOne ha h55 (by decide) 9 3 6 (by decide) rfl
    fit55 (fun q hq => Or.inr (span55 q hq))
    (by rw [r54 3,r53 3 (by decide) (by decide),r52 3,r51 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 6).symm) (u8At m (a.recipient+6)) ((b55.input he fit55 span55))
  have b56 : Bank m a 14 s56.mem.read8 := by rw [m55]; exact b55
  obtain ⟨s57,h57,p56,wr56,r56⟩ := publishByte ha h56 (by decide)
    (fit he b56.ready (off:=55) (n:=1) (by decide)) (output he b56.ready (by decide)) 9 8 55 rfl
    (by rw [r55 8 (by decide) (by decide),r54 8,r53 8 (by decide) (by decide),r52 8,r51 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 55).symm) (v:=u8At m (a.recipient+6)) (byteBound _ _) x55
  have b57 := record b56 he (by decide) wr56
  have fit57 : Fits (a.recipient+7) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span57 (q : Reference.Address) (hq : Within (a.recipient+7) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  obtain ⟨s58,h58,p57,x57,r57,m57⟩ := readOne ha h57 (by decide) 9 3 7 (by decide) rfl
    fit57 (fun q hq => Or.inr (span57 q hq))
    (by rw [r56 3,r55 3 (by decide) (by decide),r54 3,r53 3 (by decide) (by decide),r52 3,r51 3 (by decide) (by decide),g3];exact (BitVec.ofNat_add (a.recipient) 7).symm) (u8At m (a.recipient+7)) ((b57.input he fit57 span57))
  have b58 : Bank m a 15 s58.mem.read8 := by rw [m57]; exact b57
  obtain ⟨s59,h59,p58,wr58,r58⟩ := publishByte ha h58 (by decide)
    (fit he b58.ready (off:=56) (n:=1) (by decide)) (output he b58.ready (by decide)) 9 8 56 rfl
    (by rw [r57 8 (by decide) (by decide),r56 8,r55 8 (by decide) (by decide),r54 8,r53 8 (by decide) (by decide),r52 8,r51 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 56).symm) (v:=u8At m (a.recipient+7)) (byteBound _ _) x57
  have b59 := record b58 he (by decide) wr58
  exact ⟨_,
    h59,
    (((((((p51.join p52).join p53).join p54).join p55).join p56).join p57).join p58),
    b59,
    (by rw [r58 3, r57 3 (by decide) (by decide), r56 3, r55 3 (by decide) (by decide), r54 3, r53 3 (by decide) (by decide), r52 3, r51 3 (by decide) (by decide), g3]),
    (by rw [r58 4, r57 4 (by decide) (by decide), r56 4, r55 4 (by decide) (by decide), r54 4, r53 4 (by decide) (by decide), r52 4, r51 4 (by decide) (by decide), g4]),
    (by rw [r58 5, r57 5 (by decide) (by decide), r56 5, r55 5 (by decide) (by decide), r54 5, r53 5 (by decide) (by decide), r52 5, r51 5 (by decide) (by decide), g5]),
    (by rw [r58 8, r57 8 (by decide) (by decide), r56 8, r55 8 (by decide) (by decide), r54 8, r53 8 (by decide) (by decide), r52 8, r51 8 (by decide) (by decide), g8])⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
